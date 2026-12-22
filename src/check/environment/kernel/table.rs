//! Bounded cache operations and charged storage growth.

use super::*;

/// Native CRC32C, on builds whose target guarantees the instruction:
/// SSE4.2 on x86-64, the CRC extension on AArch64. Hashes only choose
/// probes; every hit still compares the complete key.
#[cfg(any(
    all(target_arch = "x86_64", target_feature = "sse4.2"),
    all(target_arch = "aarch64", target_feature = "crc")
))]
pub(super) mod crc {
    #[inline(always)]
    #[allow(unused_unsafe)]
    pub(in super::super) fn u64(hash: u32, word: u64) -> u32 {
        // SAFETY: the enclosing cfg requires the instruction on this target.
        #[cfg(target_arch = "x86_64")]
        unsafe {
            std::arch::x86_64::_mm_crc32_u64(u64::from(hash), word) as u32
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            std::arch::aarch64::__crc32cd(hash, word)
        }
    }
    #[inline(always)]
    #[allow(unused_unsafe)]
    pub(in super::super) fn u32(hash: u32, word: u32) -> u32 {
        // SAFETY: as above.
        #[cfg(target_arch = "x86_64")]
        unsafe {
            std::arch::x86_64::_mm_crc32_u32(hash, word)
        }
        #[cfg(target_arch = "aarch64")]
        unsafe {
            std::arch::aarch64::__crc32cw(hash, word)
        }
    }
}

#[inline]
fn hash_words<const N: usize>(words: [u32; N]) -> u64 {
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "sse4.2"),
        all(target_arch = "aarch64", target_feature = "crc")
    ))]
    {
        // One instruction per pair of words, as arena-minute 9a2324c9f.
        let (pairs, last) = words.as_chunks::<2>();
        let mut hash = 0x243f_6a88u32;
        for &[lo, hi] in pairs {
            hash = crc::u64(hash, u64::from(lo) | (u64::from(hi) << 32));
        }
        if let &[word] = last {
            hash = crc::u32(hash, word);
        }
        u64::from(hash)
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "sse4.2"),
        all(target_arch = "aarch64", target_feature = "crc")
    )))]
    {
        words.into_iter().fold(0x243f_6a88u64, |h, x| {
            (h ^ u64::from(x))
                .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                .rotate_left(29)
        })
    }
}
/// Stored keys include a nonzero epoch. Before an epoch repeats the
/// entire allocation is cleared, including any retained high buckets.
pub(super) trait Stamp<K>: Copy + Eq {
    const MAX_EPOCH: u32;
    fn pack(epoch: NonZeroU32, key: K) -> Self;
    fn epoch(self) -> u32;
    fn key(self) -> K;
}
impl<K: Copy + Eq> Stamp<K> for (NonZeroU32, K) {
    const MAX_EPOCH: u32 = u32::MAX;
    fn pack(epoch: NonZeroU32, key: K) -> Self {
        (epoch, key)
    }
    fn epoch(self) -> u32 {
        self.0.get()
    }
    fn key(self) -> K {
        self.1
    }
}
// Keep every hash bit used to choose a bucket, even after the last
// doubling. A value ID identifies the original operands. Only a closure
// additionally needs its two binding words, since a projection of the
// captured environment need not be recoverable from the closure alone.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Candidate<T>(u32, T);

const HASH_BITS: u32 = u32::BITS - u8::BITS;
const CLOSURE_BITS: u32 = HASH_BITS - 4;
const _: () = assert!(LOSSY_CAP <= 1 << CLOSURE_BITS);

impl Candidate<()> {
    #[inline]
    pub(super) fn value(k: ValueKey) -> Self {
        let h = Lossy::<ValueKey, u32>::key_hash(&k);
        Self(h as u32 & ((1 << HASH_BITS) - 1), ())
    }
}

impl Candidate<[u32; 2]> {
    #[inline]
    pub(super) fn closure(form: u32, c: Clo, (kind, x, y): (u32, u32, u32)) -> Self {
        // Both the constructor and the binding-key kind are exact.
        // They are independent of the shortened bucket fingerprint.
        debug_assert!(kind < 4 && form < 3);
        let tag = 4 * form + kind;
        let full = (tag, c.dom.slot(), c.body.slot(), c.li, x, y);
        let h = Lossy::<_, u32>::key_hash(&full) as u32;
        Self(
            (h & ((1 << CLOSURE_BITS) - 1)) | (tag << CLOSURE_BITS),
            [x, y],
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct CandidateStamp<T>(NonZeroU32, T);

impl<T: Copy + Eq> Stamp<Candidate<T>> for CandidateStamp<T> {
    const MAX_EPOCH: u32 = u8::MAX as u32;
    #[inline]
    fn pack(epoch: NonZeroU32, k: Candidate<T>) -> Self {
        debug_assert!(epoch.get() <= Self::MAX_EPOCH && k.0 < (1 << HASH_BITS));
        Self(
            NonZeroU32::new(epoch.get().rotate_left(HASH_BITS) | k.0)
                .expect("a rotated nonzero epoch is nonzero"),
            k.1,
        )
    }
    #[inline]
    fn key(self) -> Candidate<T> {
        Candidate(self.0.get() & ((1 << HASH_BITS) - 1), self.1)
    }
    #[inline]
    fn epoch(self) -> u32 {
        self.0.get() >> HASH_BITS
    }
}

impl<T: Copy + Eq> LossyKey for Candidate<T> {
    type Stamp = CandidateStamp<T>;

    #[inline]
    fn mix(&self) -> u64 {
        self.0.into()
    }
}
// The argument sequence is rechecked in the cell arena. Its lookup
// fingerprint leaves room for an eight-bit epoch in the same word.
impl Stamp<SequenceKey> for NonZeroU32 {
    const MAX_EPOCH: u32 = u8::MAX as u32;
    fn pack(epoch: NonZeroU32, key: SequenceKey) -> Self {
        debug_assert!(
            epoch.get() <= Self::MAX_EPOCH && key.0 & (Self::MAX_EPOCH << SEQUENCE_BITS) == 0
        );
        NonZeroU32::new(epoch.get().rotate_left(SEQUENCE_BITS) | key.0)
            .expect("rotating a nonzero epoch preserves a set bit")
    }
    fn epoch(self) -> u32 {
        self.get() >> SEQUENCE_BITS & Self::MAX_EPOCH
    }
    fn key(self) -> SequenceKey {
        SequenceKey(self.get() & !(Self::MAX_EPOCH << SEQUENCE_BITS))
    }
}
impl LossyKey for SequenceKey {
    type Stamp = NonZeroU32;

    #[inline]
    fn mix(&self) -> u64 {
        u64::from(self.0)
    }
}
impl LossyKey for (u32, u32) {
    type Stamp = (NonZeroU32, Self);

    #[inline]
    fn mix(&self) -> u64 {
        hash_words([self.0, self.1])
    }
}
impl LossyKey for (u32, u32, u32) {
    type Stamp = (NonZeroU32, Self);

    #[inline]
    fn mix(&self) -> u64 {
        hash_words([self.0, self.1, self.2])
    }
}
impl LossyKey for (u32, u32, u32, u32, u32, u32) {
    type Stamp = (NonZeroU32, Self);

    #[inline]
    fn mix(&self) -> u64 {
        hash_words([self.0, self.1, self.2, self.3, self.4, self.5])
    }
}
impl LossyKey for (u32, u32, u32, u32, u32) {
    type Stamp = (NonZeroU32, Self);

    #[inline]
    fn mix(&self) -> u64 {
        hash_words([self.0, self.1, self.2, self.3, self.4])
    }
}
impl<K: LossyKey, V: Copy> Default for Lossy<K, V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            size: 0,
            used: 0,
            lookups: 0,
            hits: 0,
            off: false,
            generation: NonZeroU32::MIN,
        }
    }
}
impl<K: LossyKey, V: Copy> Lossy<K, V> {
    /// Reuse the same folded full-key hash, never an old
    /// bucket index. A later growth still masks with the new logical size.
    /// Every hit still compares the complete key in the original cache scope.
    #[inline]
    pub(super) fn key_hash(k: &K) -> usize {
        let h = k.mix();
        (h ^ (h >> 31)) as usize
    }
}
impl<K: LossyKey, V: Copy> Lossy<K, V>
where
    Option<(K::Stamp, V)>: crate::resource::charged::Charged,
{
    // Charge the adopted packed bucket representation. Logical live slots,
    // rather than allocator slack kept across attempts, decide reservations.
    pub(super) const SLOT: usize = crate::resource::charged::bytes::<Option<(K::Stamp, V)>>();
    #[inline]
    pub(super) fn index(&self, k: &K, size: usize) -> usize {
        Self::key_hash(k) & (size - 1)
    }
    #[inline]
    pub(super) fn get(&self, k: &K) -> Option<&V> {
        if self.size == 0 {
            return None;
        }
        self.get_hashed(k, Self::key_hash(k))
    }
    #[inline]
    pub(super) fn get_hashed(&self, k: &K, hash: usize) -> Option<&V> {
        self.candidate_hashed(k, hash)
    }

    #[inline]
    pub(super) fn candidate_hashed(&self, k: &K, hash: usize) -> Option<&V> {
        debug_assert_eq!(hash, Self::key_hash(k));
        if self.size == 0 {
            return None;
        }
        match &self.slots[hash & (self.size - 1)] {
            Some((stamp, v)) if *stamp == K::Stamp::pack(self.generation, *k) => Some(v),
            _ => None,
        }
    }
    /// Forget every entry and return to logical size zero, keeping capacity.
    pub(super) fn reset(&mut self) {
        self.next_generation();
        self.size = 0;
        self.used = 0;
        self.lookups = 0;
        self.hits = 0;
        self.off = false;
    }
    pub(super) fn next_generation(&mut self) {
        if let Some(next) = self
            .generation
            .checked_add(1)
            .filter(|n| n.get() <= K::Stamp::MAX_EPOCH)
        {
            self.generation = next;
        } else {
            // Before reusing epoch one, clear every physically held bucket.
            // This is also the old generation-wrap rule; zero is never live.
            self.slots.iter_mut().for_each(|s| *s = None);
            self.generation = NonZeroU32::MIN;
        }
    }
    /// Off after enough lookups with a hit rate below 1/50 (sticky).
    pub(super) fn review(&mut self) {
        if !self.off && self.lookups > LOSSY_REVIEW && self.hits * 50 < self.lookups {
            self.off = true;
            self.used = 0;
        }
    }
    #[inline]
    pub(super) fn contains(&self, k: &K) -> bool {
        self.get(k).is_some()
    }
    /// Optional publishers may use only vacant current-generation buckets.
    /// Placement depends on logical size, even when physical slots are reused.
    #[inline]
    pub(super) fn bucket_vacant(&self, k: &K) -> bool {
        !self.off
            && (self.size == 0
                || !matches!(self.slots[self.index(k, self.size)], Some((s, _)) if s.epoch() == self.generation.get()))
    }
    /// Insert, growing the logical table with its storage reserved first.
    #[inline(always)]
    pub(super) fn insert(&mut self, k: K, v: V, b: &mut Budget, reserved: &mut u64) -> R<()> {
        if self.off {
            return Ok(());
        }
        let hash = Self::key_hash(&k);
        self.insert_hashed(k, v, hash, b, reserved)
    }
    /// Caller hash is for exactly k; remask after any fallible logical growth.
    #[inline(always)]
    pub(super) fn insert_hashed(
        &mut self,
        k: K,
        v: V,
        hash: usize,
        b: &mut Budget,
        reserved: &mut u64,
    ) -> R<()> {
        if self.off {
            return Ok(());
        }
        if self.size == 0 || (self.used * 4 > self.size && self.size < LOSSY_CAP) {
            self.grow_for_insert(b, reserved)?;
        }
        let g = self.generation;
        debug_assert_eq!(hash, Self::key_hash(&k));
        let i = hash & (self.size - 1);
        // Once the table stops growing, only instrumentation needs
        // the occupancy count. Avoid a demand read on a blind insertion.
        if self.size < LOSSY_CAP && !matches!(self.slots[i], Some((x, _)) if x.epoch() == g.get()) {
            self.used += 1;
        }

        self.slots[i] = Some((K::Stamp::pack(g, k), v));
        Ok(())
    }
    #[cold]
    #[inline(never)]
    fn grow_for_insert(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        if self.size == 0 {
            charge_bytes(b, reserved, LOSSY_START * Self::SLOT)?;
            physical(&mut self.slots, LOSSY_START)?;
            self.size = LOSSY_START;
        } else if self.used * 4 > self.size && self.size < LOSSY_CAP {
            let grown = self.size * 2;
            charge_bytes(b, reserved, (grown - self.size) * Self::SLOT)?;
            physical(&mut self.slots, grown)?;
            // Doubling the mask splits old bucket i into i or i+size. Only
            // reset changes the generation, and size never shrinks within one,
            // so no upper-half bucket holds a current row: a row whose new
            // bit is set moves up and leaves its bucket vacant, every other
            // row stays. Migration preserves exactly `used` live rows and the
            // placement a fresh insertion at the grown size would choose.
            let g = self.generation;
            let (low, high) = self.slots[..grown].split_at_mut(self.size);
            for (row, up) in low.iter_mut().zip(high.iter_mut()) {
                if let Some((entry, _)) = row
                    && entry.epoch() == g.get()
                    && Self::key_hash(&entry.key()) & self.size != 0
                {
                    debug_assert!(!matches!(up, Some((e, _)) if e.epoch() == g.get()));
                    *up = row.take();
                }
            }
            self.size = grown;
        }
        Ok(())
    }
    /// Physical capacity held for reuse.
    pub(super) fn held(&self) -> usize {
        self.slots.capacity() * Self::SLOT
    }
}

// Only evaluated sorts and constants are here. There is no binding
// context or suspension to encode. Constant decoding can intern levels
// and values but cannot change the expression memo.
impl LeafTable {
    pub(super) const BYTES: usize = crate::resource::charged::bytes::<((u32, u32), u32)>();
    #[inline(always)]
    pub(super) fn probe(&self, key: (u32, u32)) -> (usize, u32) {
        if self.rows.is_empty() {
            return (0, NONE);
        }
        let mask = self.rows.len() - 1;
        let mut at = hash_words([key.0, key.1]) as usize & mask;
        loop {
            let (other, v) = self.rows[at];
            if other == key || v == NONE {
                return (at, v);
            }
            at = (at + 1) & mask;
        }
    }
    #[inline]
    pub(super) fn insert(
        &mut self,
        mut at: usize,
        key: (u32, u32),
        v: u32,
        b: &mut Budget,
        reserved: &mut u64,
    ) -> R<()> {
        if v == NONE {
            return Err(ResourceError::Invariant.into());
        }
        if self.len >= self.rows.len() / 2 {
            self.grow(b, reserved)?;
            at = self.probe(key).0;
        }
        debug_assert_eq!(self.rows[at].1, NONE);
        self.rows[at] = (key, v);
        self.len += 1;

        Ok(())
    }
    #[inline(never)]
    fn grow(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        let old = self.rows.len();
        let size = old
            .checked_mul(2)
            .ok_or(ResourceError::Counter)?
            .max(LOSSY_START);
        charge_bytes(
            b,
            reserved,
            size.checked_mul(Self::BYTES)
                .ok_or(ResourceError::Counter)?,
        )?;
        let mut rows = if old == 0 {
            std::mem::take(&mut self.rows)
        } else {
            Vec::new()
        };
        rows.try_reserve_exact(size).map_err(|_| alloc_failed())?;
        rows.resize(size, ((NONE, NONE), NONE));
        for row in std::mem::replace(&mut self.rows, rows) {
            if row.1 != NONE {
                let at = self.probe(row.0).0;
                self.rows[at] = row;
            }
        }
        let charge = (old * Self::BYTES) as u64;
        b.release(charge)?;
        *reserved = reserved
            .checked_sub(charge)
            .ok_or(ResourceError::Invariant)?;
        Ok(())
    }
}

impl MemoRows {
    // Keep the first dense allocation for the lifetime of this table.
    // Even while split_groups borrows spare rows, the first part must
    // fill before the second can hold any entries.
    const FIRST: usize = Exact::grow_at(MEMO_DENSE);

    #[inline(always)]
    pub(super) fn len(&self) -> usize {
        self.first.len() + self.overflow.len()
    }
    #[inline]
    fn capacity(&self) -> usize {
        self.first.capacity() + self.overflow.capacity()
    }
    fn ensure(&mut self, n: usize) -> R<()> {
        debug_assert!(n >= self.len());
        // Once the first vector can hold the first dense table it
        // cannot grow again. Use any spare capacity it actually got.
        self.first
            .try_reserve_exact(Self::FIRST.min(n).saturating_sub(self.first.len()))
            .map_err(|_| alloc_failed())?;
        let first = self.first.capacity();
        if n > first {
            self.overflow
                .try_reserve_exact(n - first - self.overflow.len())
                .map_err(|_| alloc_failed())?;
        }
        Ok(())
    }
    #[inline]
    fn clear(&mut self) {
        self.overflow.clear();
        self.first.clear();
    }
    #[inline(always)]
    fn push(&mut self, value: MemoSlot) {
        if self.first.len() < self.first.capacity() {
            self.first.push(value)
        } else {
            self.overflow.push(value)
        }
    }
    fn pop(&mut self) -> Option<MemoSlot> {
        self.overflow.pop().or_else(|| self.first.pop())
    }
}
impl std::ops::Index<usize> for MemoRows {
    type Output = MemoSlot;
    #[inline(always)]
    fn index(&self, i: usize) -> &MemoSlot {
        if i < self.first.len() {
            &self.first[i]
        } else {
            &self.overflow[i - self.first.len()]
        }
    }
}
impl std::ops::IndexMut<usize> for MemoRows {
    #[inline(always)]
    fn index_mut(&mut self, i: usize) -> &mut MemoSlot {
        if i < self.first.len() {
            &mut self.first[i]
        } else {
            &mut self.overflow[i - self.first.len()]
        }
    }
}

impl Resettable for Exact {
    /// Forget the previous attempt in constant time. Growth initializes
    /// each bucket before it can be probed again.
    fn reset_table(&mut self) {
        self.slots.clear();
        self.entries.clear();
        self.leaves.rows.clear();
        self.leaves.len = 0;
    }
}
const _: () = assert!(
    4 * crate::resource::charged::bytes::<u32>()
        + 3 * crate::resource::charged::bytes::<MemoSlot>()
        <= 4 * Exact::SLOT
);
impl Exact {
    // Preserve the previous per-bucket reservation, including replacement
    // headroom. Each four buckets need four u32 words and at most three
    // MemoSlots. This bound also covers the smaller half-full tables.
    pub(super) const SLOT: usize = crate::resource::charged::bytes::<MemoSlot>();
    /// Double at half load, or three quarters from `MEMO_DENSE` onward,
    /// so a vacancy remains for migration and probing.
    #[inline]
    const fn grow_at(size: usize) -> usize {
        if size >= MEMO_DENSE {
            size / 4 * 3
        } else {
            size / 2
        }
    }
    #[inline]
    pub(super) fn pack(k: &MemoKey) -> Option<[u32; 4]> {
        let (e, li, tag, k1, k2) = *k;
        // Every expression now uses the same source word. Only the
        // universe instance shares its word with the binding tag.
        (li < MEMO_LEVEL_INSTANCES && tag < 4).then_some([e, li | tag << 30, k1, k2])
    }
    /// For fixed tail words every step on the expression word is reversible:
    /// a fixed xor, odd multiplication, or xor with a right shift. Equality
    /// of all four stored words is therefore exactly equality of packed keys.
    /// The first word alone is only a bucket hash, including after doubling.
    #[inline]
    pub(super) fn encode([expression, instance, first, second]: [u32; 4]) -> [u32; 4] {
        // Source recipes put their raw environment in the third word,
        // and a digest of the bindings they read in the fourth. Ignore
        // the raw scope for placement. For a fixed tail this remains a
        // reversible transform, including keys with this marker.
        let place = if second >= 1 << 31 { 0 } else { first };
        let salt = Self::salt(instance, place, second);
        let x = (expression ^ salt).wrapping_mul(0x9e37_79b1);
        [x ^ (x >> 16), instance, first, second]
    }

    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "sse4.2"),
        all(target_arch = "aarch64", target_feature = "crc")
    ))]
    #[inline]
    fn salt(instance: u32, first: u32, second: u32) -> u32 {
        // The instance seeds the CRC; both binding words form one operand.
        // The expression permutation below still keeps the complete key.
        crc::u64(instance, u64::from(first) | (u64::from(second) << 32))
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "sse4.2"),
        all(target_arch = "aarch64", target_feature = "crc")
    )))]
    #[inline]
    fn salt(instance: u32, first: u32, second: u32) -> u32 {
        let bindings = (u64::from(second) << 32) | u64::from(first);
        let scope = u64::from(instance).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let h = (bindings ^ scope).wrapping_mul(0xd6e8_feb8_6659_fd93);
        (h ^ (h >> 32)) as u32
    }

    // There can be holes in a group after a split. Compare all matching
    // fingerprints before taking the first available lane. A key in a
    // following group is possible only after every earlier group fills.
    #[inline(always)]
    fn locate_where(&self, key: &[u32; 4], same: &impl Fn(&[u32; 4], &[u32; 4]) -> bool) -> Probe {
        let mask = self.slots.len() - 1;
        let (groups, tail) = self.slots.as_chunks::<8>();
        debug_assert!(tail.is_empty());
        let mut at = key[0] as usize & mask & !7;
        loop {
            let lanes = &groups[at >> 3];
            let (mut hits, vacant) = Self::masks(lanes, key[0], mask as u32);
            while hits != 0 {
                let word = lanes[hits.trailing_zeros() as usize];
                let id = word & mask as u32;
                if same(&self.entries[id as usize].key, key) {
                    return Probe::Found(id);
                }
                hits &= hits - 1;
            }
            if vacant != 0 {
                return Probe::Vacant(at + vacant.trailing_zeros() as usize);
            }
            at = (at + 8) & mask;
        }
    }
    const HOME: u32 = 1 << 31;
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    #[inline(always)]
    fn masks(lanes: &[u32; 8], hash: u32, mask: u32) -> (u32, u32) {
        use std::arch::x86_64::*;
        // SAFETY: one group has eight initialized 32-bit words, the load
        // is unaligned, and this binary requires AVX2.
        unsafe {
            let block = _mm256_loadu_si256(lanes.as_ptr().cast());
            let different = _mm256_xor_si256(block, _mm256_set1_epi32(hash as i32));
            let tags =
                _mm256_andnot_si256(_mm256_set1_epi32((mask | Self::HOME) as i32), different);
            let hits = _mm256_cmpeq_epi32(tags, _mm256_setzero_si256());
            let free = _mm256_cmpeq_epi32(block, _mm256_set1_epi32(-1));
            let matching = _mm256_andnot_si256(free, hits);
            (
                _mm256_movemask_ps(_mm256_castsi256_ps(matching)) as u32,
                _mm256_movemask_ps(_mm256_castsi256_ps(free)) as u32,
            )
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    #[inline(always)]
    fn masks(lanes: &[u32; 8], hash: u32, mask: u32) -> (u32, u32) {
        let mut hits = 0;
        let mut free = 0;
        for (i, &word) in lanes.iter().enumerate() {
            if word == NONE {
                free |= 1 << i;
            } else if (word ^ hash) & !(mask | Self::HOME) == 0 {
                hits |= 1 << i;
            }
        }
        (hits, free)
    }
    // The high bit marks an entry in its home group. The low bits index
    // dense rows. The unused all-ones index distinguishes a vacant lane.
    #[inline(always)]
    fn word(hash: u32, id: u32, mask: u32, at: usize) -> u32 {
        let home = (hash & mask) >> 3 == at as u32 >> 3;
        (hash & !(mask | Self::HOME)) | id | ((home as u32) << 31)
    }
    fn migrate(&mut self, id: u32, mask: u32) {
        let hash = self.entries[id as usize].key[0];
        let mut at = (hash & mask & !7) as usize;
        while self.slots[at] != NONE {
            at = (at + 1) & mask as usize;
        }
        self.slots[at] = Self::word(hash, id, mask, at);
    }
    #[inline]
    fn locate(&self, key: &[u32; 4]) -> Probe {
        self.locate_where(key, &|a, b| a == b)
    }

    #[inline]
    pub(super) fn dag_source(&self, e: u32, capture: u32, li: u32) -> MemoProbe {
        // This table belongs exclusively to the graph. Store both high
        // universe ID bits in the tag so NONE remains distinct from zero.
        self.probe(&(e, li & 0x3fff_ffff, li >> 30, capture, 0))
    }

    pub(super) fn probe(&self, k: &MemoKey) -> MemoProbe {
        self.probe_where(k, &|a, b| a == b)
    }

    // Tag 3 denotes an ordinary environment. Its suffix field can hold
    // a skip below 2^31 or zero. The high marker keeps these source
    // recipes separate from exact and suffix environments.
    #[inline]
    pub(super) fn source_recipe(
        &self,
        e: u32,
        li: u32,
        env: u32,
        digest: u32,
        same: impl Fn(u32) -> bool,
    ) -> MemoProbe {
        let key = (e, li, 3, env, digest | (1 << 31));
        self.probe_where(&key, &|old, new| {
            old[0] == new[0] && old[1] == new[1] && old[3] == new[3] && same(old[2])
        })
    }

    #[inline]
    fn probe_where(&self, k: &MemoKey, same: &impl Fn(&[u32; 4], &[u32; 4]) -> bool) -> MemoProbe {
        self.probe_key(k, same)
    }
    #[inline]
    fn probe_key(&self, k: &MemoKey, same: &impl Fn(&[u32; 4], &[u32; 4]) -> bool) -> MemoProbe {
        let Some(k) = Self::pack(k) else {
            return MemoProbe::Miss(None);
        };
        let k = Self::encode(k);
        // A zero-sized table has no slot. Keep the encoded key for the
        // ordinary insert. The zero growth threshold rules out direct use.
        if self.slots.is_empty() {
            return MemoProbe::Miss(Some(MemoVacancy {
                size: 0,
                index: 0,
                key: k,
            }));
        }
        match self.locate_where(&k, same) {
            Probe::Found(id) => MemoProbe::Hit(self.entries[id as usize].val),
            Probe::Vacant(index) => MemoProbe::Miss(Some(MemoVacancy {
                size: self.slots.len(),
                index,
                key: k,
            })),
        }
    }
    /// Reuse the vacant slot from this key's probe in the current attempt.
    /// Entries are never removed or moved without a resize during an attempt.
    /// A filled vacancy or a resize therefore needs the ordinary insertion.
    #[inline]
    pub(super) fn insert_probed(
        &mut self,
        v: u32,
        vacancy: Option<MemoVacancy>,
        b: &mut Budget,
        reserved: &mut u64,
    ) -> R<()> {
        if v == NONE {
            return Err(KErr::Resource(ResourceError::Invariant));
        }
        let Some(vacancy) = vacancy else {
            return Ok(());
        };
        let size = self.slots.len();
        if vacancy.size == size
            && self.entries.len() < Self::grow_at(size)
            && self.slots[vacancy.index] == NONE
        {
            self.publish(vacancy.index, vacancy.key, v);
            Ok(())
        } else {
            self.insert_encoded(vacancy.key, v, b, reserved)
        }
    }
    fn insert_encoded(&mut self, k: [u32; 4], v: u32, b: &mut Budget, reserved: &mut u64) -> R<()> {
        if self.slots.is_empty() {
            charge_bytes(b, reserved, LOSSY_START * Self::SLOT)?;
            self.grow_to(LOSSY_START)?;
        } else if self.entries.len() >= Self::grow_at(self.slots.len()) {
            let old_size = self.slots.len();
            let grown = old_size.checked_mul(2).ok_or(ResourceError::Counter)?;
            // SLOT is exactly one MemoSlot. Once the first part is
            // full, it stays in place and remains charged. Only the
            // directory and the later rows can need replacements.
            let keep = if old_size >= MEMO_DENSE {
                MemoRows::FIRST
            } else {
                0
            };
            let new_bytes = (grown - keep)
                .checked_mul(Self::SLOT)
                .ok_or(ResourceError::Counter)?;
            let old_bytes = (old_size - keep)
                .checked_mul(Self::SLOT)
                .ok_or(ResourceError::Counter)?;
            // Reserve before either allocation. On failure the attempt
            // owner retires every successful reservation.
            charge_bytes(b, reserved, new_bytes)?;
            self.grow_to(grown)?;
            let old_bytes = u64::try_from(old_bytes).map_err(|_| ResourceError::Counter)?;
            let remaining = reserved
                .checked_sub(old_bytes)
                .ok_or(ResourceError::Invariant)?;
            b.release(old_bytes)?;
            *reserved = remaining;
        }
        match self.locate(&k) {
            Probe::Found(id) => self.entries[id as usize].val = v,
            Probe::Vacant(at) => self.publish(at, k, v),
        }
        Ok(())
    }
    #[inline]
    fn publish(&mut self, at: usize, key: [u32; 4], val: u32) {
        let size = self.slots.len();
        let id = self.entries.len();
        debug_assert!(id < Self::grow_at(size) && id < self.entries.capacity());
        self.entries.push(MemoSlot { key, val });
        self.slots[at] = Self::word(key[0], id as u32, (size - 1) as u32, at);
    }
    // Rebuild just the directory. Each key keeps its insertion index.
    fn split_groups(&mut self, split: u32, mask: u32) {
        // Each entry stored in its home group stays in the same lane
        // or moves to its twin in the upper half. The directory still
        // carries the distinguishing hash bit. Only displaced keys need
        // a fresh probe, after both halves have received all home keys.
        let (lo, hi) = self.slots.split_at_mut(split as usize);
        let n = self.entries.len();
        // One extra row per displaced key fits the newly reserved half.
        debug_assert!(self.entries.capacity() >= 2 * n);
        for (low, high) in lo
            .as_chunks_mut::<8>()
            .0
            .iter_mut()
            .zip(hi.as_chunks_mut::<8>().0)
        {
            let words = *low;
            if words.iter().copied().fold(u32::MAX, |a, b| a & b) & Self::HOME == 0 {
                for word in words {
                    if word & Self::HOME == 0 {
                        self.entries.push(MemoSlot {
                            key: [0; 4],
                            val: word & (split - 1),
                        });
                    }
                }
            }
            // Clear the split bit where it becomes part of the row index.
            // Test the empty sentinel separately since it has both bits set.
            for i in 0..8 {
                let word = words[i];
                low[i] = if word & (Self::HOME | split) == Self::HOME {
                    word
                } else {
                    NONE
                };
                high[i] = if (word & (Self::HOME | split) == Self::HOME | split) & (word != NONE) {
                    word & !split
                } else {
                    NONE
                };
            }
        }
        while self.entries.len() > n {
            let id = self.entries.pop().unwrap().val;
            self.migrate(id, mask);
        }
    }

    fn grow_to(&mut self, size: usize) -> R<()> {
        // Keep the high bit available for HOME even with a larger budget.
        // The 96 GiB profile would already decline the 120 GiB reservation.
        if size > Self::HOME as usize {
            return Err(ResourceError::Storage.into());
        }
        let mask = (size - 1) as u32;
        self.entries.ensure(Self::grow_at(size))?;
        self.slots
            .try_reserve_exact(size - self.slots.len())
            .map_err(|_| alloc_failed())?;
        let old = self.slots.len();
        self.slots.resize(size, NONE);
        if old != 0 {
            debug_assert_eq!(size, 2 * old);
            self.split_groups(old as u32, mask);
        }
        Ok(())
    }
    pub(super) fn held(&self) -> usize {
        self.slots.capacity() * size_of::<u32>()
            + self.entries.capacity() * size_of::<MemoSlot>()
            + self.leaves.rows.capacity() * LeafTable::BYTES
    }
}
/// At least `n` physical slots (fallible); new slots are vacant.
pub(super) fn physical<T: Copy>(v: &mut Vec<Option<T>>, n: usize) -> R<()> {
    if v.len() < n {
        v.try_reserve_exact(n - v.len())
            .map_err(|_| alloc_failed())?;
        v.resize(n, None);
    }
    Ok(())
}

pub(super) fn alloc_failed() -> KErr {
    KErr::Resource(ResourceError::Allocation)
}
/// Reserve `bytes` of storage before the allocator is entered.
pub(super) fn charge_bytes(b: &mut Budget, reserved: &mut u64, bytes: usize) -> R<()> {
    let bytes = u64::try_from(bytes).map_err(|_| KErr::Resource(ResourceError::Counter))?;
    b.reserve(bytes)?;
    *reserved += bytes;
    Ok(())
}
/// Logical capacity of a store holding `n` elements.
pub(super) fn logical(n: usize) -> usize {
    n.max(4).next_power_of_two()
}
/// Room for `extra` more elements of a long-lived store. Charges follow the
/// logical capacity, which depends only on this attempt's length: storage is
/// reserved whenever it doubles, before any fallible reallocation. Capacity
/// kept from earlier attempts is reused. Copying on growth is not charged as
/// work: it is bounded by twice the reserved storage.
#[inline]
pub(super) fn room<T: crate::resource::charged::Charged>(
    b: &mut Budget,
    reserved: &mut u64,
    v: &mut Vec<T>,
    extra: usize,
) -> R<()> {
    let n = v.len();
    // Only an empty store or a power-of-two length can cross a logical step.
    if extra == 1 && n != 0 && (n < 4 || !n.is_power_of_two()) && v.capacity() > n {
        return Ok(());
    }
    room_slow(b, reserved, v, extra)
}
#[cold]
fn room_slow<T: crate::resource::charged::Charged>(
    b: &mut Budget,
    reserved: &mut u64,
    v: &mut Vec<T>,
    extra: usize,
) -> R<()> {
    let (now, next) = (logical(v.len()), logical(v.len() + extra));
    if next > now || v.is_empty() {
        let from = if v.is_empty() { 0 } else { now };
        charge_bytes(
            b,
            reserved,
            (next - from) * crate::resource::charged::bytes::<T>(),
        )?;
    }
    if v.capacity() - v.len() < extra {
        v.try_reserve_exact(next - v.len())
            .map_err(|_| alloc_failed())?;
    }
    Ok(())
}
/// Fallible physical growth with no storage reservation of its own. The caller
/// must supply the owner's charge or an explicit fixed bound. In particular,
/// a bound on one spine does not bound nested buffers: all pooled u32 traversal
/// buffers use `scratch_room` instead of this helper.
pub(super) fn spare<T>(v: &mut Vec<T>, extra: usize) -> R<()> {
    if v.capacity() - v.len() >= extra {
        return Ok(());
    }
    let want = (v.len() + extra).max(v.capacity() * 2).max(8);
    v.try_reserve_exact(want - v.len())
        .map_err(|_| alloc_failed())
}
/// A fallible copy of a short slice (level instances, literal digits).
pub(super) fn copied<T: Copy>(s: &[T]) -> R<Vec<T>> {
    let mut v = Vec::new();
    spare(&mut v, s.len())?;
    v.extend_from_slice(s);
    Ok(v)
}
/// Bytes charged for a hash table able to hold `capacity` entries (at most
/// two buckets per entry, one control byte each, plus a group of slack).
pub(super) fn map_bytes<K, V>(capacity: usize) -> usize
where
    (K, V): crate::resource::charged::Charged,
{
    2 * capacity * (crate::resource::charged::bytes::<(K, V)>() + 1) + 16
}
/// Insert into an exact table, growing it fallibly with storage reserved first.
pub(super) fn map_put<K: std::hash::Hash + Eq, V>(
    b: &mut Budget,
    reserved: &mut u64,
    m: &mut Map<K, V>,
    k: K,
    v: V,
) -> R<()>
where
    (K, V): crate::resource::charged::Charged,
{
    let n = m.len();
    if n != 0 && (n < 4 || !n.is_power_of_two()) && n < m.capacity() {
        m.insert(k, v);
        return Ok(());
    }
    // Replacing an existing inline value creates no slot: neither logical
    // storage nor physical capacity grows, even at an admission checkpoint.
    if n != 0
        && let Some(old) = m.get_mut(&k)
    {
        *old = v;
        return Ok(());
    }
    // A nonempty physical rehash owns old and replacement buffers together,
    // even when logical capacity is unchanged (for example, at length seven).
    // Reuse the existing coarse replacement bound; failed admission/allocation
    // leaves every successful reservation with the attempt's cleanup owner.
    let overlap = if n != 0 && n == m.capacity() {
        map_bytes::<K, V>(logical(n + 1))
    } else {
        0
    };
    if overlap != 0 {
        charge_bytes(b, reserved, overlap)?;
    }
    // Charged by logical capacity, as `room` does.
    let (now, next) = (logical(m.len()), logical(m.len() + 1));
    if next > now || m.is_empty() {
        let from = if m.is_empty() {
            0
        } else {
            map_bytes::<K, V>(now)
        };
        charge_bytes(b, reserved, map_bytes::<K, V>(next) - from)?;
    }
    if m.len() == m.capacity() {
        m.try_reserve(next - m.len()).map_err(|_| alloc_failed())?;
    }
    m.insert(k, v);
    if overlap != 0 {
        let remaining = reserved
            .checked_sub(overlap as u64)
            .ok_or(ResourceError::Invariant)?;
        b.release(overlap as u64)?;
        *reserved = remaining;
    }
    Ok(())
}
