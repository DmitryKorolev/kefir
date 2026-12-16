//! One fixed-manifest query over immutable original stores. All obligations must succeed together.
//! No partial result is published; raw binders are never opened, so depth is not part of the key.
use super::manifest;
use crate::resource::{Budget, ResourceError};
use crate::syntax::expressions::{ExprId, Expressions};
use crate::syntax::levels::{Levels, NameId};
use crate::syntax::names::Names;
use crate::syntax::{expressions::ExprKind, levels::LevelKind, names::Component};
use std::hash::{Hash, Hasher};
#[cfg(target_pointer_width = "64")]
use std::mem::size_of;

#[derive(Clone, Copy, Default, Eq, PartialEq)]
struct Pair {
    expected: u32,
    actual: u32,
}
#[derive(Clone, Copy)]
struct Frame {
    pair: Pair,
    mode: u32,
}
#[derive(Default)]
struct Scan {
    pairs: Vec<Pair>,
    frames: Vec<Frame>,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Pair>() == 8 && size_of::<Frame>() == 12);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Scan>() == 48);

fn row<const N: usize>(rows: &[[u32; N]], id: u32) -> Result<[u32; N], ResourceError> {
    let index = id.checked_sub(1).ok_or(ResourceError::Invariant)? as usize;
    rows.get(index).copied().ok_or(ResourceError::Invariant)
}

fn bytes(start: u32, len: u32) -> Result<&'static [u8], ResourceError> {
    let end = (start as usize)
        .checked_add(len as usize)
        .ok_or(ResourceError::Counter)?;
    manifest::UTF8_BYTES
        .get(start as usize..end)
        .ok_or(ResourceError::Invariant)
}

pub(super) fn sequence(id: u32) -> Result<&'static [u32], ResourceError> {
    let [start, len] = row(&manifest::SEQUENCES, id)?;
    let end = (start as usize)
        .checked_add(len as usize)
        .ok_or(ResourceError::Counter)?;
    manifest::SEQUENCE_WORDS
        .get(start as usize..end)
        .ok_or(ResourceError::Invariant)
}

pub(super) fn name(
    mut expected: u32,
    mut actual: NameId,
    n: &Names,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    while expected != 0 {
        let [parent, tag, a, c] = row(&manifest::NAMES, expected)?;
        b.charge_work(1)?;
        let Some((actual_parent, component)) = n.view(actual, b)? else {
            return Ok(false);
        };
        let matched = match (tag, component) {
            (0, Component::String(value)) => {
                let expected = bytes(a, c)?;
                b.charge_work(expected.len() as u64 + 1)?;
                value.as_bytes() == expected
            }
            (1, Component::Number(value)) => {
                // Names validates canonical decimal payloads. Overflow is a
                // completed mismatch with this finite u64 descriptor, not error.
                b.charge_work(value.len() as u64 + 1)?;
                let number = std::str::from_utf8(value)
                    .ok()
                    .and_then(|s| s.parse::<u64>().ok());
                number == Some(u64::from(a) | (u64::from(c) << 32))
            }
            (0 | 1, _) => false,
            _ => return Err(ResourceError::Invariant),
        };
        if !matched {
            return Ok(false);
        }
        actual = actual_parent;
        expected = parent;
    }
    Ok(actual == NameId::ANONYMOUS)
}
impl Scan {
    fn position(entries: &[Pair], pair: Pair, b: &mut Budget) -> Result<usize, ResourceError> {
        let count = entries
            .len()
            .checked_sub(1)
            .ok_or(ResourceError::Invariant)?;
        if count == 0 || !count.is_power_of_two() {
            return Err(ResourceError::Invariant);
        }
        let mut hash = crate::syntax::hash::FastHasher::new();
        (pair.expected, pair.actual).hash(&mut hash);
        let mut at = hash.finish() as usize & (count - 1);
        for _ in 0..count {
            b.charge_work(1)?;
            let value = entries[at + 1];
            if value.expected == 0 || value == pair {
                return Ok(at + 1);
            }
            at = (at + 1) & (count - 1);
        }
        Err(ResourceError::Invariant)
    }
    fn contains(&self, pair: Pair, b: &mut Budget) -> Result<bool, ResourceError> {
        if self.pairs.is_empty() {
            return Ok(false);
        }
        Ok(self.pairs[Self::position(&self.pairs, pair, b)?].expected != 0)
    }
    fn insert(&mut self, pair: Pair, b: &mut Budget) -> Result<(), ResourceError> {
        // Reuse the vacant probe unless growth changes bucket positions. Full
        // keys still decide every hit; no computation intervenes between this
        // probe and insertion except the explicitly handled rehash.
        let mut vacant = if self.pairs.is_empty() {
            None
        } else {
            let at = Self::position(&self.pairs, pair, b)?;
            if self.pairs[at].expected != 0 {
                return Ok(());
            }
            Some(at)
        };
        // Bucket zero is an occupancy header, never an expression pair. Expected
        // descriptors are one-based; all probes remain in slots 1..len.
        if self.pairs.is_empty() || self.pairs[0].actual as usize + 1 > (self.pairs.len() - 1) / 2 {
            let count = self
                .pairs
                .len()
                .saturating_sub(1)
                .checked_mul(2)
                .ok_or(ResourceError::Counter)?
                .max(16);
            let mut next = Vec::new();
            let result = (|| {
                b.grow_vec(&mut next, count + 1)?;
                b.charge_work((count + 1) as u64)?;
                next.resize(count + 1, Pair::default());
                for value in self
                    .pairs
                    .iter()
                    .skip(1)
                    .copied()
                    .filter(|x| x.expected != 0)
                {
                    let at = Self::position(&next, value, b)?;
                    next[at] = value;
                    next[0].actual += 1;
                }
                Ok(())
            })();
            if let Err(error) = result {
                let bytes = next.capacity() * crate::resource::charged::bytes::<Pair>();
                drop(next);
                b.release(bytes as u64)?;
                return Err(error);
            }
            let old = std::mem::replace(&mut self.pairs, next);
            let bytes = old.capacity() * crate::resource::charged::bytes::<Pair>();
            drop(old);
            b.release(bytes as u64)?;
            vacant = None;
        }
        let at = match vacant {
            Some(at) => at,
            None => Self::position(&self.pairs, pair, b)?,
        };
        self.pairs[at] = pair;
        self.pairs[0].actual += 1;
        Ok(())
    }
    fn push(
        &mut self,
        expected: u32,
        actual: u32,
        mode: u32,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        b.charge_work(1)?;
        let required = self.frames.len() + 1;
        b.grow_vec(&mut self.frames, required)?;
        b.reserve_frames(1)?;
        self.frames.push(Frame {
            pair: Pair { expected, actual },
            mode,
        });
        Ok(())
    }
    fn retire(self, b: &mut Budget) -> Result<(), ResourceError> {
        let frames = self.frames.len();
        let bytes = self.frames.capacity() * crate::resource::charged::bytes::<Frame>()
            + self.pairs.capacity() * crate::resource::charged::bytes::<Pair>();
        drop(self);
        let storage = b.release(bytes as u64);
        let frames = b.release_frames(frames);
        storage.and(frames)
    }
}
trait Walk {
    const POSTORDER: bool;
    fn finished(&self) -> bool;
    fn push(
        &mut self,
        expected: u32,
        actual: u32,
        mode: u32,
        b: &mut Budget,
    ) -> Result<(), ResourceError>;
    fn pop(&mut self) -> Option<Frame>;
    fn seen(&mut self, pair: Pair, b: &mut Budget) -> Result<bool, ResourceError>;
    fn complete(&mut self, pair: Pair, b: &mut Budget) -> Result<(), ResourceError>;
    fn level_children(
        &mut self,
        [tag, a, c]: [u32; 3],
        actual: LevelKind,
        names: &Names,
        budget: &mut Budget,
    ) -> Result<bool, ResourceError> {
        match (tag, actual) {
            (0, LevelKind::Zero) => {}
            (1, LevelKind::Succ(x)) => self.push(a, x.slot(), 2, budget)?,
            (2, LevelKind::Param(x)) if name(a, x, names, budget)? => {}
            (3, LevelKind::Max(x, y)) | (4, LevelKind::IMax(x, y)) => {
                self.push(c, y.slot(), 2, budget)?;
                self.push(a, x.slot(), 2, budget)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
    fn run(
        &mut self,
        expected: u32,
        actual: ExprId,
        e: &Expressions,
        l: &Levels,
        n: &Names,
        b: &mut Budget,
    ) -> Result<bool, ResourceError> {
        self.push(expected, actual.slot(), 0, b)?;
        while let Some(Frame { pair, mode }) = self.pop() {
            b.release_frames(1)?;
            b.charge_work(1)?;
            if mode == 1 {
                self.complete(pair, b)?;
                continue;
            }
            if mode == 2 {
                let [tag, a, c] = row(&manifest::LEVELS, pair.expected)?;
                let id = l.resolve_slot(pair.actual, b)?;
                if !self.level_children([tag, a, c], l.get(id, b)?.kind(), n, b)? {
                    return Ok(false);
                }
                continue;
            }
            let [tag, a, c, d] = row(&manifest::EXPRESSIONS, pair.expected)?;
            // A raw bound leaf has no children or universe scope to revisit.
            // Comparing its complete shape is cheaper than memoizing that fact;
            // every occurrence still performs the checked original-store read.
            if tag == 0 {
                let actual = e.resolve_slot(pair.actual, b)?;
                if !matches!(e.get(actual, b)?.kind(e, l, b)?, ExprKind::Bound(x) if x == a) {
                    return Ok(false);
                }
                continue;
            }
            if self.seen(pair, b)? {
                continue;
            }
            let actual = e.resolve_slot(pair.actual, b)?;
            let kind = e.get(actual, b)?.kind(e, l, b)?;
            // Completion is below every child (including exact universe checks).
            if Self::POSTORDER {
                self.push(pair.expected, pair.actual, 1, b)?;
            }
            match (tag, kind) {
                (0, ExprKind::Bound(x)) if a == x => {}
                (7, ExprKind::Natural(value)) | (9, ExprKind::String(value)) => {
                    let expected = bytes(a, c)?;
                    b.charge_work(expected.len() as u64 + 1)?;
                    if value != expected {
                        return Ok(false);
                    }
                }
                (1, ExprKind::Sort(x)) => self.push(a, x.slot(), 2, b)?,
                (2, ExprKind::App(x, y))
                | (3, ExprKind::Pi(_, x, y, _))
                | (4, ExprKind::Lambda(_, x, y, _)) => {
                    self.push(c, y.slot(), 0, b)?;
                    self.push(a, x.slot(), 0, b)?;
                }
                (5, ExprKind::Constant(x, us)) => {
                    let expected = sequence(c)?;
                    if !name(a, x, n, b)? || us.len() != expected.len() {
                        return Ok(false);
                    }
                    for (&expected, actual) in expected.iter().zip(us).rev() {
                        self.push(expected, actual.slot(), 2, b)?;
                    }
                }
                (8 | 264, ExprKind::Let(_, ty, value, body, nondep)) => {
                    if nondep != (tag == 264) {
                        return Ok(false);
                    }
                    self.push(d, body.slot(), 0, b)?;
                    self.push(c, value.slot(), 0, b)?;
                    self.push(a, ty.slot(), 0, b)?;
                }
                (6, ExprKind::Projection(x, i, source)) if name(a, x, n, b)? && c == i => {
                    self.push(d, source.slot(), 0, b)?
                }
                _ => return Ok(false),
            }
        }
        Ok(self.finished())
    }
}

impl Walk for Scan {
    const POSTORDER: bool = true;
    fn finished(&self) -> bool {
        self.frames.is_empty()
    }
    fn push(
        &mut self,
        expected: u32,
        actual: u32,
        mode: u32,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        Scan::push(self, expected, actual, mode, b)
    }
    fn pop(&mut self) -> Option<Frame> {
        self.frames.pop()
    }
    fn seen(&mut self, pair: Pair, b: &mut Budget) -> Result<bool, ResourceError> {
        self.contains(pair, b)
    }
    fn complete(&mut self, pair: Pair, b: &mut Budget) -> Result<(), ResourceError> {
        self.insert(pair, b)
    }
}

// The byte pin uses the same structural comparison with a small, query-local
// worklist. One root, one immutable syntax store, no opened binders. Every
// obligation is conjunctive. Once a pair is visited, all its children must
// succeed before the root can return true. No individual match is exported.
// A collision can only require another visit. On saturation discard the
// entire partial comparison and retry the original growable walk.
struct Inline {
    stack: [Frame; 96],
    len: usize,
    visited: [Pair; 128],
    remaining: u32,
    retry: bool,
}
impl Walk for Inline {
    const POSTORDER: bool = false;
    fn finished(&self) -> bool {
        !self.retry && self.len == 0
    }
    fn push(
        &mut self,
        expected: u32,
        actual: u32,
        mode: u32,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        if self.len == self.stack.len() || self.remaining == 0 {
            self.retry = true;
            return Ok(());
        }
        self.remaining -= 1;
        b.charge_work(1)?;
        b.reserve_frames(1)?;
        self.stack[self.len] = Frame {
            pair: Pair { expected, actual },
            mode,
        };
        self.len += 1;
        Ok(())
    }
    fn pop(&mut self) -> Option<Frame> {
        if self.retry || self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.stack[self.len])
    }
    fn seen(&mut self, pair: Pair, _: &mut Budget) -> Result<bool, ResourceError> {
        let entry = &mut self.visited[pair.expected as usize & 127];
        Ok(std::mem::replace(entry, pair) == pair)
    }
    fn complete(&mut self, _: Pair, _: &mut Budget) -> Result<(), ResourceError> {
        Err(ResourceError::Invariant)
    }
}
#[inline(never)]
pub(super) fn byte_expression(
    expected: u32,
    actual: ExprId,
    e: &Expressions,
    l: &Levels,
    n: &Names,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    byte_walk(expected, actual, e, l, n, b, 4096)
}
fn byte_walk(
    expected: u32,
    actual: ExprId,
    e: &Expressions,
    l: &Levels,
    n: &Names,
    b: &mut Budget,
    limit: u32,
) -> Result<bool, ResourceError> {
    b.charge_work(224)?;
    let mut scan = Inline {
        stack: [Frame {
            pair: Pair::default(),
            mode: 0,
        }; 96],
        len: 0,
        visited: [Pair::default(); 128],
        remaining: limit,
        retry: false,
    };
    let result = scan.run(expected, actual, e, l, n, b);
    b.release_frames(scan.len)?;
    if scan.retry && result.is_ok() {
        return expression(expected, actual, e, l, n, b);
    }
    result
}
pub(super) fn expression(
    expected: u32,
    actual: ExprId,
    e: &Expressions,
    l: &Levels,
    n: &Names,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    let mut scan = Scan::default();
    let result = scan.run(expected, actual, e, l, n, b);
    scan.retire(b)?;
    result
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    Pair => 8,
    Frame => 12,
}
