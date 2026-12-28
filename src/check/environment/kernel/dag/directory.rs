//! Append-only index for the value graph. A group fits eight full hashes
//! and eight one-based IDs into one cache line. Linear probing advances by
//! whole groups. With no deletion, a vacancy rules out all later groups.
//! IDs still come from the arenas. Only the caller's exact match can return one.
use super::*;

#[repr(C, align(64))]
#[derive(Clone, Copy, Default)]
struct Group {
    hashes: [u32; 8],
    ids: [u32; 8],
}
crate::resource::charged::charged! { Group => 64 }
const OWNER_BITS: u32 = 12;
const BYTES: usize = crate::resource::charged::bytes::<Group>();

#[inline(always)]
fn find_eight(keys: &[u32; 8], target: u32) -> u32 {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        use std::arch::x86_64::*;
        // SAFETY: x86-64 AVX2 build and eight initialized words, no alignment constraint.
        unsafe {
            let values = _mm256_loadu_si256(keys.as_ptr().cast());
            let bits = _mm256_cmpeq_epi32(values, _mm256_set1_epi32(target as i32));
            _mm256_movemask_ps(_mm256_castsi256_ps(bits)) as u32
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        let mut mask = 0;
        for (i, &v) in keys.iter().enumerate() {
            mask |= u32::from(v == target) << i;
        }
        mask
    }
}

#[derive(Default)]
pub(super) struct Page {
    groups: Vec<Group>,
    // Six slots per group less the number of published ids. Pages
    // only grow on exhaustion and never delete an individual id.
    spare: usize,
}

impl Page {
    // Start even a sparse range with just two groups. On its first
    // overflow allocate one slot per possible owner, then double as
    // usual. Even if every range overflows, these initial tables use
    // at most eight bytes per owner, plus a partial final range.
    fn next_groups(&self) -> usize {
        match self.groups.len() {
            0 => 2,
            2 => (1 << OWNER_BITS) / 8,
            n => n * 2,
        }
    }

    pub(super) fn replacement_bytes(&self) -> u64 {
        self.next_groups() as u64 * BYTES as u64
    }

    #[inline]
    pub(super) fn probe(&self, hash: u32, same: impl Fn(u32) -> bool) -> Probe {
        if self.groups.is_empty() {
            return Probe::Vacant(0);
        }
        let mask = self.groups.len() - 1;
        let mut group = hash as usize & mask;
        loop {
            let g = &self.groups[group];
            let mut candidates = find_eight(&g.hashes, hash);
            while candidates != 0 {
                let i = candidates.trailing_zeros() as usize & 7;
                let id = g.ids[i];
                // Hash zero also matches the cleared tail of a group.
                if id != 0 && same(id) {
                    return Probe::Found(id);
                }
                candidates &= candidates - 1;
            }
            let free = find_eight(&g.ids, 0);
            if free != 0 {
                return Probe::Vacant(group * 8 + free.trailing_zeros() as usize);
            }
            group = (group + 1) & mask;
        }
    }

    /// The caller has reserved the arena row and made no index changes
    /// since the vacant probe. Grow at the same 3/4 load as NodeIndex.
    #[inline(always)]
    pub(super) fn insert(
        &mut self,
        mut at: usize,
        hash: u32,
        id: u32,
        b: &mut Budget,
        reserved: &mut u64,
    ) -> R<bool> {
        let resized = self.spare == 0;
        if resized {
            self.grow(b, reserved)?;
            at = Self::empty(&self.groups, hash);
        }
        let g = &mut self.groups[at / 8];
        debug_assert_ne!(id, 0);
        debug_assert_eq!(g.ids[at % 8], 0);
        g.hashes[at % 8] = hash;
        g.ids[at % 8] = id;
        self.spare -= 1;
        Ok(resized)
    }

    fn empty(groups: &[Group], hash: u32) -> usize {
        let mask = groups.len() - 1;
        let mut j = hash as usize & mask;
        loop {
            let free = find_eight(&groups[j].ids, 0);
            if free != 0 {
                return 8 * j + free.trailing_zeros() as usize;
            }
            j = (j + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        let old = self.groups.len();
        let size = self.next_groups();
        charge_bytes(
            b,
            reserved,
            size.checked_mul(BYTES).ok_or(ResourceError::Counter)?,
        )?;
        let mut next = Vec::new();
        next.try_reserve_exact(size).map_err(|_| alloc_failed())?;
        next.resize(size, Group::default());
        for g in &self.groups {
            for (&id, &hash) in g.ids.iter().zip(&g.hashes) {
                if id == 0 {
                    break;
                }
                let i = Self::empty(&next, hash);
                next[i / 8].hashes[i % 8] = hash;
                next[i / 8].ids[i % 8] = id;
            }
        }
        debug_assert_eq!(self.spare, 0);
        self.spare = 6 * (size - old);
        self.groups = next;
        let freed = old as u64 * BYTES as u64;
        b.release(freed)?;
        *reserved = reserved
            .checked_sub(freed)
            .ok_or(ResourceError::Invariant)?;
        Ok(())
    }
}

crate::resource::charged::charged! { Page => 32 }

// Equal keys must select the same page regardless of the graph's current size.
// Keep recent applications and environment extensions in small working sets,
// even when a graph survives many declarations. Each page grows independently.
#[derive(Default)]
pub(super) struct Directory {
    pages: Vec<Page>,
    replacement: u64,
}
impl Directory {
    #[inline(always)]
    fn page(owner: u32) -> usize {
        // At one key per ID, a block of 4,096 typically takes 64 KiB.
        // Skew changes only the size of this particular table.
        (owner >> OWNER_BITS) as usize
    }

    pub(super) fn replacement_bytes(&self) -> u64 {
        self.replacement.max(
            logical(self.pages.len()) as u64 * crate::resource::charged::bytes::<Page>() as u64,
        )
    }

    #[inline]
    pub(super) fn probe(&self, owner: u32, hash: u32, same: impl Fn(u32) -> bool) -> Probe {
        match self.pages.get(Self::page(owner)) {
            Some(page) => page.probe(hash, same),
            None => Probe::Vacant(0),
        }
    }

    // Pushing environment rows can move or fill a vacancy but cannot
    // create a value. For a known absent value just relocate its slot.
    pub(super) fn vacancy(&self, owner: u32, hash: u32) -> usize {
        match self.pages.get(Self::page(owner)) {
            Some(page) if !page.groups.is_empty() => Page::empty(&page.groups, hash),
            _ => 0,
        }
    }

    #[cold]
    #[inline(never)]
    fn ensure_page(&mut self, i: usize, b: &mut Budget, reserved: &mut u64) -> R<()> {
        let extra = i + 1 - self.pages.len();
        room(b, reserved, &mut self.pages, extra)?;
        self.pages.resize_with(i + 1, Page::default);
        Ok(())
    }

    #[inline(always)]
    pub(super) fn insert(
        &mut self,
        owner: u32,
        at: usize,
        hash: u32,
        id: u32,
        b: &mut Budget,
        reserved: &mut u64,
    ) -> R<()> {
        let i = Self::page(owner);
        if i >= self.pages.len() {
            self.ensure_page(i, b, reserved)?;
        }
        let page = &mut self.pages[i];
        if page.insert(at, hash, id, b, reserved)? {
            self.replacement = self.replacement.max(page.replacement_bytes());
        }
        Ok(())
    }
}
