//! Raw universe reconstruction, scoped to the declarations that can
//! observe it.
//!
//! Official Lean keeps a decoded parameter-bearing `imax` whose right argument
//! is provably positive, or a raw `max`, in its original shape until a
//! substitution rebuilds it; the value kernel rebuilds such levels eagerly and
//! can therefore accept where Lean rejects. Declarations that can observe such
//! a level stay on the ordinary route. A declaration can observe one only
//! through its own original roots (a `Sort` or constant instance containing a
//! marked level) or through a constant whose installation was marked, so a
//! declaration that reaches neither behaves exactly as in an input without
//! such a level.
//!
//! Invariant (by construction, to be proven): every installed entry whose
//! original roots reach a marked level, or a marked entry, is itself marked.
//! Ordinary declarations are marked from their own roots at publication;
//! inductive stages are marked as a whole from the original types of every
//! staged member, so constructors and generated recursors share the group's
//! mark; quotient packages are fixed shapes and are never marked; unsafe
//! candidates are marked whenever a marked level exists, because safe
//! declarations cannot use them and the mark only withholds the value kernel.

use super::Environment;
use crate::resource::{Budget, ResourceError};
use crate::syntax::expressions::{ExprId, ExprKind, Expressions};
use crate::syntax::levels::{LevelId, Levels};
use crate::syntax::names::Names;
use std::collections::BinaryHeap;

impl Environment<'_> {
    /// Whether the committed or staged entry at `slot` was marked.
    pub(crate) fn raw_universe(&self, slot: u32) -> bool {
        self.entries
            .get(slot as usize)
            .is_some_and(super::Template::raw_universe)
    }

    /// Mark the ordinary entry `publish_validated` has just appended.
    pub(super) fn mark_published_raw_universe(&mut self) -> Result<(), ResourceError> {
        self.entries
            .owned()?
            .last_mut()
            .ok_or(ResourceError::Invariant)?
            .marks |= super::RAW_UNIVERSE;
        Ok(())
    }

    /// Mark every member of the current inductive stage when any staged
    /// original signature reaches a marked level or a marked entry. Called
    /// after the last member is staged and before the stage is prepared for
    /// commit; an abandoned stage discards its entries with their marks.
    pub(super) fn mark_stage_raw_universe(
        &mut self,
        names: &Names,
        exprs: &Expressions,
        levels: &Levels,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        if !levels.has_raw_imax_rebuild() {
            return Ok(());
        }
        let stage = self.stage.ok_or(ResourceError::Invariant)?;
        let committed = self.len();
        // Generated auxiliary templates are not original roots: mark the
        // whole stage rather than trust them.
        let mut mark = stage.auxiliary.is_some();
        let mut index = committed;
        while !mark && index < self.entries.len() {
            let entry = self.entries[index];
            index += 1;
            if !matches!(entry.kind, super::StoredKind::Signature(_)) {
                return Err(ResourceError::Invariant);
            }
            let root = ExprId::from_stored_original(entry.type_slot);
            mark = reaches(self, committed, &[root], names, exprs, levels, b)?;
        }
        if mark {
            for entry in &mut self.entries.owned()?[committed..] {
                entry.marks |= super::RAW_UNIVERSE;
            }
        }
        Ok(())
    }

    /// Mark every entry from `from` once a marked level exists. Used where no
    /// original roots are walked: unsafe candidates, before their commit, and
    /// nested inductive groups, whose staged signatures are generated, right
    /// after theirs. A failure here is an internal failure of the declaration.
    pub(super) fn mark_all_raw_universe(
        &mut self,
        from: usize,
        levels: &Levels,
    ) -> Result<(), ResourceError> {
        if levels.has_raw_imax_rebuild() {
            for entry in self
                .entries
                .owned()?
                .get_mut(from..)
                .ok_or(ResourceError::Invariant)?
            {
                entry.marks |= super::RAW_UNIVERSE;
            }
        }
        Ok(())
    }
}

fn marked(levels: &Levels, ids: &[LevelId], b: &mut Budget) -> Result<bool, ResourceError> {
    for &id in ids {
        if levels.get(id, b)?.has_raw_imax() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `roots` can observe a marked level: directly, or through a constant
/// visible below `before` whose entry is marked. Returns `false` at once while
/// the level store has decoded no marked level. A name not visible below
/// `before` contributes nothing here: the checker cannot use it, and a member
/// of the same inductive stage is covered by the stage's shared mark.
///
/// Expression children precede their parents, so visiting slots in descending
/// order reaches every duplicate consecutively and needs no visited set. A
/// child that does not precede its parent ends the walk conservatively marked.
#[allow(clippy::too_many_arguments)]
pub(super) fn reaches(
    env: &Environment,
    before: usize,
    roots: &[ExprId],
    names: &Names,
    exprs: &Expressions,
    levels: &Levels,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    if !levels.has_raw_imax_rebuild() {
        return Ok(false);
    }
    let mut heap = BinaryHeap::<u32>::new();
    let result = walk(env, before, roots, names, exprs, levels, b, &mut heap);
    let bytes = heap.capacity() as u64 * crate::resource::charged::bytes::<u32>() as u64;
    drop(heap);
    b.release(bytes)?;
    result
}

fn push(heap: &mut BinaryHeap<u32>, slot: u32, b: &mut Budget) -> Result<(), ResourceError> {
    if heap.len() == heap.capacity() {
        let mut values = std::mem::take(heap).into_vec();
        let required = values.len() + 1;
        // On refused growth the old capacity is still charged. Restore
        // ownership before propagating the error so reaches retires it.
        let growth = b.grow_vec(&mut values, required);
        *heap = BinaryHeap::from(values);
        growth?;
    }
    heap.push(slot);
    Ok(())
}

trait Frontier {
    fn enqueue(&mut self, slot: u32, b: &mut Budget) -> Result<(), ResourceError>;
    fn next_slot(&mut self) -> Option<u32>;
}

impl Frontier for BinaryHeap<u32> {
    fn enqueue(&mut self, slot: u32, b: &mut Budget) -> Result<(), ResourceError> {
        push(self, slot, b)
    }
    fn next_slot(&mut self) -> Option<u32> {
        self.pop()
    }
}

#[derive(Default)]
pub(super) struct Scratch {
    bits: Vec<u64>,
    rows: Vec<u32>,
    cursor: usize,
}
impl Frontier for Scratch {
    fn enqueue(&mut self, slot: u32, b: &mut Budget) -> Result<(), ResourceError> {
        let index = slot as usize / 64;
        let mask = 1u64 << (slot % 64);
        let word = self.bits.get_mut(index).ok_or(ResourceError::Invariant)?;
        if *word & mask == 0 {
            let n = self.rows.len() + 1;
            b.grow_vec(&mut self.rows, n)?;
            self.rows.push(slot);
            *word |= mask;
        }
        Ok(())
    }
    fn next_slot(&mut self) -> Option<u32> {
        let slot = *self.rows.get(self.cursor)?;
        self.cursor += 1;
        Some(slot)
    }
}
impl Scratch {
    pub(super) fn retire(&mut self, b: &mut Budget) -> Result<(), ResourceError> {
        let bytes = self.bits.capacity() as u64 * 8 + self.rows.capacity() as u64 * 4;
        *self = Self::default();
        b.release(bytes)
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn scan(
        &mut self,
        env: &Environment,
        roots: &[ExprId],
        names: &Names,
        exprs: &Expressions,
        levels: &Levels,
        b: &mut Budget,
    ) -> Result<bool, ResourceError> {
        if !levels.has_raw_imax_rebuild() {
            return Ok(false);
        }
        let words = roots
            .iter()
            .map(|r| r.slot() as usize / 64 + 1)
            .max()
            .unwrap_or(0);
        if words > self.bits.len() {
            b.charge_work((words - self.bits.len()) as u64)?;
            b.grow_vec(&mut self.bits, words)?;
            self.bits.resize(words, 0);
        }
        let answer = walk(env, env.len(), roots, names, exprs, levels, b, self);
        // Every set bit has a queued row even on early exit or exhaustion.
        // No other walk can observe these words until cleanup completes.
        for &row in &self.rows {
            self.bits[row as usize / 64] = 0;
        }
        self.rows.clear();
        self.cursor = 0;
        answer
    }
}

#[allow(clippy::too_many_arguments)]
fn walk<F: Frontier>(
    env: &Environment,
    before: usize,
    roots: &[ExprId],
    names: &Names,
    exprs: &Expressions,
    levels: &Levels,
    b: &mut Budget,
    heap: &mut F,
) -> Result<bool, ResourceError> {
    for root in roots {
        heap.enqueue(root.slot(), b)?;
    }
    let mut last = None;
    while let Some(slot) = heap.next_slot() {
        if last == Some(slot) {
            continue;
        }
        last = Some(slot);
        b.charge_work(1)?;
        let id = ExprId::from_stored_original(slot);
        let child = |c: ExprId, heap: &mut F, b: &mut Budget| {
            if c.slot() >= slot {
                return Ok(false);
            }
            heap.enqueue(c.slot(), b).map(|()| true)
        };
        let row = exprs.get(id, b)?;
        if let Some([first, second]) = row.dependency_pair(exprs, b)? {
            if !child(first, heap, b)? || !child(second, heap, b)? {
                return Ok(true);
            }
            continue;
        }
        let ordered = match row.kind(exprs, levels, b)? {
            ExprKind::Bound(_)
            | ExprKind::Free(_)
            | ExprKind::Natural(_)
            | ExprKind::String(_)
            | ExprKind::ByteArray(_) => true,
            ExprKind::Sort(level) => {
                if marked(levels, &[level], b)? {
                    return Ok(true);
                }
                true
            }
            ExprKind::Constant(name, args) => {
                if marked(levels, args, b)? {
                    return Ok(true);
                }
                if let Some(sig) = env.lookup(name, before, names, b)?
                    && sig.slot.is_some_and(|s| env.raw_universe(s))
                {
                    return Ok(true);
                }
                true
            }
            ExprKind::App(f, a) => child(f, heap, b)? && child(a, heap, b)?,
            ExprKind::Lambda(_, d, body, _) | ExprKind::Pi(_, d, body, _) => {
                child(d, heap, b)? && child(body, heap, b)?
            }
            ExprKind::Let(_, t, v, body, _) => {
                child(t, heap, b)? && child(v, heap, b)? && child(body, heap, b)?
            }
            ExprKind::Projection(name, _, target) => {
                if let Some(sig) = env.lookup(name, before, names, b)?
                    && sig.slot.is_some_and(|s| env.raw_universe(s))
                {
                    return Ok(true);
                }
                child(target, heap, b)?
            }
            ExprKind::MData(_, inner) => child(inner, heap, b)?,
        };
        if !ordered {
            return Ok(true);
        }
    }
    Ok(false)
}
