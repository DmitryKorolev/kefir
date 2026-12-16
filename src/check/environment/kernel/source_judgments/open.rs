//! Installed open applications in one monotone State. No graph-local value or
//! environment ID escapes the attempt. Only the active cursor contains such an ID.
use super::{Budget, NameId, PENDING, ResourceError, SLOTS};
use crate::resource::charged::{bytes, charged};

pub(in super::super) const DEPTH: usize = 16;
pub(in super::super) const EXPENSIVE: u64 = 1 << 17;
const EXTRA_PENDING: usize = 8;
const EXTRA_SLOTS: usize = 512;
const PARAMS: usize = 8;
type Frame = [u32; 2];

#[derive(Default, Clone, Copy)]
pub(in super::super) struct Cursor {
    pub(in super::super) env: u32,
    pub(in super::super) depth: u8,
    pub(in super::super) locals: u8,
}

const _: () = assert!(size_of::<Cursor>() == 8);

pub(in super::super) struct Lexical {
    pub(in super::super) cursor: Cursor,
    frames: [Frame; DEPTH],
}

impl Default for Lexical {
    fn default() -> Self {
        Self {
            cursor: Cursor {
                depth: DEPTH as u8 + 1,
                ..Cursor::default()
            },
            frames: [[0; 2]; DEPTH],
        }
    }
}
impl Lexical {
    pub(in super::super) fn enable(&mut self) {
        self.cursor = Cursor::default();
    }

    pub(in super::super) fn enter(&mut self, env: u32, locals: usize, frame: Frame) {
        self.frames[usize::from(self.cursor.depth)] = frame;
        self.cursor = Cursor {
            env,
            depth: self.cursor.depth + 1,
            // An eligible chain starts with zero locals and adds at most one per frame.
            locals: locals as u8,
        };
    }

    pub(in super::super) fn can_extend(&self, parent: u32, locals: usize, variable: bool) -> bool {
        let c = self.cursor;
        usize::from(c.depth) < DEPTH
            && c.env == parent
            && usize::from(c.locals) + usize::from(variable) == locals
    }

    pub(in super::super) fn active(&self, env: u32, locals: usize) -> Option<&[Frame]> {
        let c = self.cursor;
        (env != 0
            && usize::from(c.depth) <= DEPTH
            && c.env == env
            && usize::from(c.locals) == locals)
            .then(|| &self.frames[..usize::from(c.depth)])
    }

    pub(in super::super) fn disable(&mut self) {
        self.cursor.depth = DEPTH as u8 + 1;
    }
}

#[derive(Default, Clone, Copy, Eq, PartialEq)]
struct Row {
    expr: u32,
    depth: u8,
    arity: u8,
    dependencies: u16,
    overflow_tag: u32,
    params: [u32; PARAMS],
    frames: [Frame; DEPTH],
}
charged! { Row => 172 }

#[derive(Default)]
pub(in super::super) struct Open {
    rows: Vec<Row>,
    pending: Vec<Row>,
    overflow: Vec<Row>,
    pending_overflow: Vec<Row>,
}
fn slot(expr: u32) -> usize {
    let x = expr.wrapping_mul(0x85ebca6b);
    ((x ^ (x >> 16)) as usize) & (SLOTS - 1)
}
impl Open {
    pub(in super::super) fn might_match(&self, expr: u32) -> bool {
        self.rows
            .get(slot(expr))
            .is_some_and(|row| (row.expr == expr && row.depth != 0) || row.overflow_tag == expr)
    }

    pub(in super::super) fn contains(
        &self,
        expr: u32,
        frames: &[Frame],
        params: &[NameId],
        b: &mut Budget,
    ) -> Result<bool, ResourceError> {
        if !(1..=DEPTH).contains(&frames.len()) || params.len() > PARAMS {
            return Ok(false);
        }
        let Some(row) = self.rows.get(slot(expr)) else {
            return Ok(false);
        };
        if row.expr == expr && row.matches(expr, frames, params, b)? {
            return Ok(true);
        }
        if row.overflow_tag == expr
            && let Some(extra) = self.overflow.get(slot(expr) & (EXTRA_SLOTS - 1))
        {
            return extra.matches(expr, frames, params, b);
        }
        Ok(false)
    }

    pub(in super::super) fn has_primary_pending(&self) -> bool {
        !self.pending.is_empty()
    }

    pub(in super::super) fn pending_original_body(
        &self,
        expr: u32,
        frames: &[Frame],
        params: &[NameId],
        b: &mut Budget,
    ) -> Result<bool, ResourceError> {
        b.charge_work(1 + self.pending.len() as u64)?;
        // Only the completed producer's actual pending rows can certify its
        // original body. Compare every frame, including those unused by the
        // expression and omitted by ordinary overflow lookups.
        if let Some(row) = self.pending.iter().find(|row| row.expr == expr)
            && row.matches_frames(expr, frames, params, b, true)?
        {
            return Ok(true);
        }
        if !self.pending_overflow.is_empty() {
            b.charge_work(self.pending_overflow.len() as u64)?;
            if let Some(row) = self.pending_overflow.iter().find(|row| row.expr == expr) {
                let matched = row.matches_frames(expr, frames, params, b, true)?;
                return Ok(matched);
            }
        }
        Ok(false)
    }

    // The primary and overflow queues normally supply the exact original
    // body witness. Saturation only selects a direct probe. It cannot
    // establish that any particular application has been checked.
    pub(in super::super) fn needs_body_probe(&self, work: u64) -> bool {
        (super::MIN_WORK..EXPENSIVE).contains(&work)
            && (work < super::OPEN_MIN_WORK || self.pending.len() == PENDING)
    }

    pub(in super::super) fn can_stage_overflow(&self) -> bool {
        self.pending.len() == PENDING && self.pending_overflow.len() < EXTRA_PENDING
    }

    pub(in super::super) fn stage(
        &mut self,
        expr: u32,
        frames: &[Frame],
        params: &[NameId],
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        self.stage_with_dependencies(expr, frames, params, None, b)
    }

    pub(in super::super) fn stage_with_dependencies(
        &mut self,
        expr: u32,
        frames: &[Frame],
        params: &[NameId],
        dependencies: Option<u16>,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        let (pending, limit) = if dependencies.is_some() {
            (&mut self.pending_overflow, EXTRA_PENDING)
        } else {
            (&mut self.pending, PENDING)
        };
        if !(1..=DEPTH).contains(&frames.len()) || pending.len() >= limit || params.len() > PARAMS {
            return Ok(());
        }
        // A duplicate source can suppress admission in a different context.
        // This positive-only heuristic never authorizes a lookup.
        b.charge_work(1 + pending.len() as u64)?;
        if pending.iter().any(|r| r.expr == expr) {
            return Ok(());
        }
        // Prepay key construction and the installation copy in u32 words.
        const WORDS: u64 = (bytes::<Row>() / 4) as u64;
        b.charge_work(2 * WORDS)?;
        let mut row = Row {
            expr,
            depth: frames.len() as u8,
            arity: params.len() as u8,
            dependencies: dependencies.unwrap_or(u16::MAX),
            ..Row::default()
        };
        row.frames[..frames.len()].copy_from_slice(frames);
        for (a, b) in row.params.iter_mut().zip(params) {
            *a = b.0;
        }
        if self.rows.is_empty() {
            b.grow_vec(&mut self.rows, SLOTS)?;
            b.charge_work(SLOTS as u64 * WORDS)?;
            self.rows.resize(SLOTS, Row::default());
        }
        if dependencies.is_some() && self.overflow.is_empty() {
            b.grow_vec(&mut self.overflow, EXTRA_SLOTS)?;
            b.charge_work(EXTRA_SLOTS as u64 * WORDS)?;
            self.overflow.resize(EXTRA_SLOTS, Row::default());
        }
        if pending.capacity() == 0 {
            b.grow_vec(pending, limit)?;
        }
        pending.push(row);
        Ok(())
    }
    pub(super) fn clear(&mut self) {
        self.pending.clear();
        self.pending_overflow.clear();
    }
    pub(super) fn publish(&mut self) {
        for mut row in self.pending.drain(..) {
            let entry = &mut self.rows[slot(row.expr)];
            row.overflow_tag = entry.overflow_tag;
            *entry = row;
        }
        for row in self.pending_overflow.drain(..) {
            let index = slot(row.expr);
            // A later overflow collision may leave a stale tag. Lookup compares
            // the owning row's full expression and lexical witness on every hit.
            self.rows[index].overflow_tag = row.expr;
            self.overflow[index & (EXTRA_SLOTS - 1)] = row;
        }
    }
    pub(super) fn held(&self) -> usize {
        (self.rows.capacity()
            + self.pending.capacity()
            + self.overflow.capacity()
            + self.pending_overflow.capacity())
            * bytes::<Row>()
    }
}

impl Row {
    fn matches(
        &self,
        expr: u32,
        frames: &[Frame],
        params: &[NameId],
        b: &mut Budget,
    ) -> Result<bool, ResourceError> {
        self.matches_frames(expr, frames, params, b, false)
    }

    fn matches_frames(
        &self,
        expr: u32,
        frames: &[Frame],
        params: &[NameId],
        b: &mut Budget,
        all_frames: bool,
    ) -> Result<bool, ResourceError> {
        if self.expr != expr
            || self.depth as usize != frames.len()
            || self.arity as usize != params.len()
        {
            return Ok(false);
        }
        b.charge_work(3 + 2 * frames.len() as u64 + params.len() as u64)?;
        if !self.params.iter().zip(params).all(|(a, b)| *a == b.0) {
            return Ok(false);
        }
        if all_frames || self.dependencies == u16::MAX {
            return Ok(self.frames[..frames.len()] == *frames);
        }
        // Bit zero denotes the newest frame. The producer included all
        // bindings read by the selected frames' domains and let values.
        Ok(self.frames[..frames.len()]
            .iter()
            .zip(frames)
            .rev()
            .enumerate()
            .all(|(i, (a, b))| self.dependencies & (1 << i) == 0 || a == b))
    }
}
