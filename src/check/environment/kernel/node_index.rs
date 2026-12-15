//! Exact index for persistent environment extensions, spine cells and completed neutral steps in one value
//! graph. A hash selects candidates. Only full immediate-field equality in
//! the owning arena can return an ID. Zero is the empty cell/environment. Indexed neutral values are
//! nonzero because their head already exists before an extension is built.
//! Snapshot transfer moves the index with those arenas. Capacity reuse clears
//! all entries before the next graph assigns its first ID.
use super::*;

#[derive(Default)]
pub(super) struct NodeIndex {
    slots: Vec<(u32, u32)>,
    used: usize,
}

pub(super) enum Probe {
    Found(u32),
    Vacant(usize),
}

impl NodeIndex {
    pub(super) fn clear(&mut self) {
        self.slots.clear();
        self.used = 0;
    }

    pub(super) fn retire(&mut self) -> Self {
        let owner = std::mem::take(self);
        if owner.slots.capacity() * 8 <= RETAIN {
            owner
        } else {
            Self::default()
        }
    }

    #[inline]
    pub(super) fn probe(&self, hash: u32, same: impl Fn(u32) -> bool) -> Probe {
        if self.slots.is_empty() {
            return Probe::Vacant(0);
        }
        let mask = self.slots.len() - 1;
        let mut at = hash as usize & mask;
        loop {
            let (tag, id) = self.slots[at];
            if id == 0 {
                return Probe::Vacant(at);
            }
            if tag == hash && same(id) {
                return Probe::Found(id);
            }
            at = (at + 1) & mask;
        }
    }

    /// The adjacent edge occupies no slot but still counts toward
    /// exactly the same growth and storage admission as an indexed edge.
    #[inline]
    pub(super) fn admit_link(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        if self.used >= self.slots.len() - self.slots.len() / 4 {
            self.grow(b, reserved)?;
        }
        self.used += 1;
        Ok(())
    }

    /// No index mutation may intervene between a vacant probe and insertion.
    /// The caller finishes any fallible arena reservation before publishing an ID.
    #[inline]
    pub(super) fn insert(
        &mut self,
        mut at: usize,
        hash: u32,
        id: u32,
        b: &mut Budget,
        reserved: &mut u64,
    ) -> R<()> {
        if self.used >= self.slots.len() - self.slots.len() / 4 {
            self.grow(b, reserved)?;
            let mask = self.slots.len() - 1;
            at = hash as usize & mask;
            while self.slots[at].1 != 0 {
                at = (at + 1) & mask;
            }
        }
        self.slots[at] = (hash, id);
        self.used += 1;
        Ok(())
    }

    #[cold]
    fn grow(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        let old = self.slots.len();
        let size = old.checked_mul(2).ok_or(ResourceError::Counter)?.max(16);
        let bytes = size.checked_mul(8).ok_or(ResourceError::Counter)?;
        charge_bytes(b, reserved, bytes)?;
        // Retain the existing allocation when possible. The old logical
        // buffer stays charged alongside the new one until migration ends.
        self.slots
            .try_reserve_exact(size - old)
            .map_err(|_| alloc_failed())?;
        self.slots.resize(size, (0, 0));
        if old != 0 {
            // At most 3/4 of the old slots can be occupied. Start just
            // after a vacancy so old homes precede their rows in this
            // cyclic order, including for clusters wrapping past zero.
            let gap = self.slots[..old]
                .iter()
                .position(|&(_, id)| id == 0)
                .ok_or(ResourceError::Invariant)?;
            // The active prefix has exactly the doubled power-of-two size.
            // A probe index is below that length. Its successor cannot
            // overflow usize, and the mask wraps the last bucket to zero.
            let slots = &mut self.slots[..size];
            let mask = slots.len() - 1;
            for range in [gap + 1..old, 0..gap] {
                // Each range ends at or before the old length, within
                // the doubled slice. Make that bound explicit before scanning.
                assert!(range.end <= slots.len());
                for i in range {
                    let (hash, id) = slots[i];
                    let mut dst = hash as usize & mask;
                    if id == 0 || i == dst {
                        continue;
                    }
                    // Project the new probe sequence modulo old. It
                    // starts at the old home and stops by i: i is vacant
                    // below, and no earlier row could have reached i+old.
                    // Thus no unvisited slot moves and no later removal
                    // can break a lookup path we have already built.
                    slots[i].1 = 0;
                    while slots[dst].1 != 0 {
                        dst = dst.wrapping_add(1) & mask;
                    }
                    slots[dst] = (hash, id);
                }
            }
        }
        let old_bytes = (old as u64) * 8;
        b.release(old_bytes)?;
        *reserved = reserved
            .checked_sub(old_bytes)
            .ok_or(ResourceError::Invariant)?;
        Ok(())
    }
}
