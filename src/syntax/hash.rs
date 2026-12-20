//! Deterministic, non-cryptographic hashing for kefir's own lookup tables.
//!
//! Every table that uses this hasher verifies full keys on a hash match, so a
//! collision costs probes, never a wrong answer. Some tables charge probes. Others
//! reserve by cardinality and can slow down under collisions. Both variants
//! have fixed seeds, keeping placement reproducible for each table.
//!
//! Integers are absorbed whole with a multiply-rotate step. FastHasher keeps
//! the pinned avalanche for tables where placement can affect charges or
//! hits. Only exact maps with unobservable placement may use folded mixing.
use std::hash::Hasher;

const SEED: u64 = 0x243f_6a88_85a3_08d3;
const MULTIPLY: u64 = 0x9e37_79b9_7f4a_7c15;

#[derive(Clone, Copy)]
pub(crate) struct WordHasher<const FOLD: bool>(u64);

pub(crate) type FastHasher = WordHasher<false>;

impl<const FOLD: bool> WordHasher<FOLD> {
    pub(crate) fn new() -> Self {
        Self(SEED)
    }

    fn absorb(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(23) ^ word).wrapping_mul(MULTIPLY);
    }
}

impl<const FOLD: bool> Default for WordHasher<FOLD> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const FOLD: bool> Hasher for WordHasher<FOLD> {
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, tail) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.absorb(u64::from_le_bytes(*chunk));
        }
        let mut last = [0u8; 8];
        last[..tail.len()].copy_from_slice(tail);
        // The tail length lands in the top byte, so inputs that differ only
        // by trailing zero bytes still differ.
        last[7] ^= tail.len() as u8;
        self.absorb(u64::from_le_bytes(last));
    }

    fn write_u8(&mut self, value: u8) {
        self.absorb(u64::from(value));
    }

    fn write_u16(&mut self, value: u16) {
        self.absorb(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.absorb(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.absorb(value);
    }

    fn write_usize(&mut self, value: usize) {
        self.absorb(value as u64);
    }

    fn finish(&self) -> u64 {
        if FOLD {
            // The full product feeds high state bits into low bucket bits
            // and low state bits into the high table fingerprint.
            let p = u128::from(self.0) * u128::from(0xd6e8_feb8_6659_fd93u64);
            return (p >> 64) as u64 ^ p as u64;
        }
        let mut x = self.0;
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        x ^ (x >> 33)
    }
}

/// Shorter mixing for the evaluator's exact maps, whose placement is
/// unobservable (see the module comment): each integer handle is added after
/// a small rotation and multiplied, and `finish` only rotates the mixed bits
/// into the bucket index and the control tag.
#[derive(Clone, Copy, Default)]
pub(crate) struct GraphHasher(u64);

impl GraphHasher {
    fn absorb(&mut self, word: u64) {
        self.0 = self
            .0
            .rotate_left(5)
            .wrapping_add(word)
            .wrapping_mul(MULTIPLY);
    }
}

impl Hasher for GraphHasher {
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, tail) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.absorb(u64::from_le_bytes(*chunk));
        }
        let mut last = [0u8; 8];
        last[..tail.len()].copy_from_slice(tail);
        last[7] ^= tail.len() as u8;
        self.absorb(u64::from_le_bytes(last));
    }

    fn write_u8(&mut self, value: u8) {
        self.absorb(u64::from(value));
    }

    fn write_u16(&mut self, value: u16) {
        self.absorb(u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.absorb(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.absorb(value);
    }

    fn write_usize(&mut self, value: usize) {
        self.absorb(value as u64);
    }

    fn finish(&self) -> u64 {
        self.0.rotate_left(23)
    }
}
