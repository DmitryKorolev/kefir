//! One fixed-manifest query over immutable original stores. Completed expression
//! pairs only; raw binders are never opened, so depth is not part of the key.
use super::{manifest, rc_rows};
macro_rules! table {
    ($rc:expr, $rows:ident) => {
        if $rc {
            &rc_rows::$rows[..]
        } else {
            &manifest::$rows[..]
        }
    };
}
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

pub(super) fn bytes_in<const RC: bool>(
    start: u32,
    len: u32,
) -> Result<&'static [u8], ResourceError> {
    let end = (start as usize)
        .checked_add(len as usize)
        .ok_or(ResourceError::Counter)?;
    table!(RC, UTF8_BYTES)
        .get(start as usize..end)
        .ok_or(ResourceError::Invariant)
}

pub(super) fn sequence_in<const RC: bool>(id: u32) -> Result<&'static [u32], ResourceError> {
    let [start, len] = row(table!(RC, SEQUENCES), id)?;
    let end = (start as usize)
        .checked_add(len as usize)
        .ok_or(ResourceError::Counter)?;
    table!(RC, SEQUENCE_WORDS)
        .get(start as usize..end)
        .ok_or(ResourceError::Invariant)
}

pub(super) fn name_in<const RC: bool>(
    mut expected: u32,
    mut actual: NameId,
    n: &Names,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    while expected != 0 {
        let [parent, tag, a, c] = row(table!(RC, NAMES), expected)?;
        b.charge_work(1)?;
        let Some((actual_parent, component)) = n.view(actual, b)? else {
            return Ok(false);
        };
        let matched = match (tag, component) {
            (0, Component::String(value)) => {
                let expected = bytes_in::<RC>(a, c)?;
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
    fn position<const RC: bool>(
        entries: &[Pair],
        pair: Pair,
        b: &mut Budget,
    ) -> Result<usize, ResourceError> {
        let count = entries
            .len()
            .checked_sub(1)
            .ok_or(ResourceError::Invariant)?;
        if count == 0 || !count.is_power_of_two() {
            return Err(ResourceError::Invariant);
        }
        // Only a bucket choice. Every occupied slot still compares
        // the entire pair and charges a step, even on a collision.
        let seed = if RC {
            let key = (u64::from(pair.expected) << 32) | u64::from(pair.actual);
            let z = (key ^ (key >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        } else {
            let mut hash = std::collections::hash_map::DefaultHasher::new();
            (pair.expected, pair.actual).hash(&mut hash);
            hash.finish()
        };
        let mut at = seed as usize & (count - 1);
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
    fn contains<const RC: bool>(&self, pair: Pair, b: &mut Budget) -> Result<bool, ResourceError> {
        if self.pairs.is_empty() {
            return Ok(false);
        }
        Ok(self.pairs[Self::position::<RC>(&self.pairs, pair, b)?].expected != 0)
    }
    fn insert<const RC: bool>(&mut self, pair: Pair, b: &mut Budget) -> Result<(), ResourceError> {
        if !self.pairs.is_empty() {
            let at = Self::position::<RC>(&self.pairs, pair, b)?;
            if self.pairs[at].expected != 0 {
                return Ok(());
            }
            // No resize or mutation between probe and insertion.
            if RC && (self.pairs[0].actual as usize) < (self.pairs.len() - 1) / 2 {
                self.pairs[at] = pair;
                self.pairs[0].actual += 1;
                return Ok(());
            }
        }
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
                    let at = Self::position::<RC>(&next, value, b)?;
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
        }
        let at = Self::position::<RC>(&self.pairs, pair, b)?;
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
    fn level_children_in<const RC: bool>(
        &mut self,
        [tag, a, c]: [u32; 3],
        actual: LevelKind,
        names: &Names,
        budget: &mut Budget,
    ) -> Result<bool, ResourceError> {
        match (tag, actual) {
            (0, LevelKind::Zero) => {}
            (1, LevelKind::Succ(x)) => self.push(a, x.slot(), 2, budget)?,
            (2, LevelKind::Param(x)) if name_in::<RC>(a, x, names, budget)? => {}
            (3, LevelKind::Max(x, y)) | (4, LevelKind::IMax(x, y)) => {
                self.push(c, y.slot(), 2, budget)?;
                self.push(a, x.slot(), 2, budget)?;
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
    fn run_in<const RC: bool>(
        &mut self,
        expected: u32,
        actual: ExprId,
        e: &Expressions,
        l: &Levels,
        n: &Names,
        b: &mut Budget,
    ) -> Result<bool, ResourceError> {
        // A primary slot is immutable after completion. Only exact pairs
        // within this syntax comparison may bypass descent. Overflow entries
        // remain in the charged dictionary for the lifetime of this scan.
        let mut primary = [Pair::default(); 64];
        self.push(expected, actual.slot(), 0, b)?;
        while let Some(Frame { pair, mode }) = self.frames.pop() {
            b.release_frames(1)?;
            b.charge_work(1)?;
            if mode == 1 {
                let at = pair.actual as usize & 63;
                if RC && primary[at].expected == 0 {
                    primary[at] = pair;
                } else {
                    self.insert::<RC>(pair, b)?;
                }
                continue;
            }
            if mode == 2 {
                let [tag, a, c] = row(table!(RC, LEVELS), pair.expected)?;
                let id = l.resolve_slot(pair.actual, b)?;
                if !self.level_children_in::<RC>([tag, a, c], l.get(id, b)?.kind(), n, b)? {
                    return Ok(false);
                }
                continue;
            }
            if RC {
                b.charge_work(1)?;
                let hit = primary[pair.actual as usize & 63];
                if hit.expected != 0 && (hit == pair || self.contains::<RC>(pair, b)?) {
                    continue;
                }
            } else if self.contains::<RC>(pair, b)? {
                continue;
            }
            let [tag, a, c, d] = row(table!(RC, EXPRESSIONS), pair.expected)?;
            let actual = e.resolve_slot(pair.actual, b)?;
            let kind = e.get(actual, b)?.kind(e, l, b)?;
            // Completion is below every child (including exact universe checks).
            self.push(pair.expected, pair.actual, 1, b)?;
            match (tag, kind) {
                (3, ExprKind::Pi(_, _, _, info)) | (4, ExprKind::Lambda(_, _, _, info))
                    if RC && d != info as u32 =>
                {
                    return Ok(false);
                }
                (0, ExprKind::Bound(x)) if a == x => {}
                (7, ExprKind::Natural(value)) | (9, ExprKind::String(value)) => {
                    let expected = bytes_in::<RC>(a, c)?;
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
                    let expected = sequence_in::<RC>(c)?;
                    if !name_in::<RC>(a, x, n, b)? || us.len() != expected.len() {
                        return Ok(false);
                    }
                    for (&expected, actual) in expected.iter().zip(us).rev() {
                        self.push(expected, actual.slot(), 2, b)?;
                    }
                }
                (8, ExprKind::Let(actual_name, ty, value, body, nondep)) => {
                    if c != 0 || d != 0 {
                        return Err(ResourceError::Invariant);
                    }
                    let [name_id, type_id, value_id, body_id, flags] =
                        row(table!(RC, LET_PAYLOADS), a)?;
                    if flags > 1 || name_id as usize > table!(RC, NAMES).len() {
                        return Err(ResourceError::Invariant);
                    }
                    if nondep != (flags == 1) || !name_in::<RC>(name_id, actual_name, n, b)? {
                        return Ok(false);
                    }
                    self.push(body_id, body.slot(), 0, b)?;
                    self.push(value_id, value.slot(), 0, b)?;
                    self.push(type_id, ty.slot(), 0, b)?;
                }
                (6, ExprKind::Projection(x, i, source)) if name_in::<RC>(a, x, n, b)? && c == i => {
                    self.push(d, source.slot(), 0, b)?
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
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
pub(super) fn expression_in<const RC: bool>(
    expected: u32,
    actual: ExprId,
    e: &Expressions,
    l: &Levels,
    n: &Names,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    let mut scan = Scan::default();
    let result = scan.run_in::<RC>(expected, actual, e, l, n, b);
    scan.retire(b)?;
    result
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    Pair => 8,
    Frame => 12,
}

pub(super) fn name(
    expected: u32,
    actual: NameId,
    n: &Names,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    name_in::<false>(expected, actual, n, b)
}
pub(super) fn sequence(i: u32) -> Result<&'static [u32], ResourceError> {
    sequence_in::<false>(i)
}
pub(super) fn expression(
    i: u32,
    x: ExprId,
    e: &Expressions,
    l: &Levels,
    n: &Names,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    expression_in::<false>(i, x, e, l, n, b)
}
