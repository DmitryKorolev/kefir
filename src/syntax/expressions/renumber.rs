//! Renumbered expression ids.
//!
//! A pre-scan hint classes each export row (numbered `0..rows` in file order)
//! as proof or permanent. Ids are assigned once, at decode:
//! - permanent rows take `0..P` in emission order;
//! - proof rows take `proof_lo..proof_hi` in emission order, from the first
//!   page boundary after `P`;
//! - generated rows start at `generated_base`, the first page boundary after
//!   the proof rows.
//!
//! Page boundaries are multiples of the operand block, so no third-operand
//! block straddles two regions. Each export reference is translated once,
//! through one directory entry per 64 rows: the class bits and the count of
//! proof rows before them. Reads index internal ids directly.
//!
//! The hint is never authority. Decode verifies it: a permanent row
//! or a root other than a theorem value naming a proof row, a proof row naming
//! a proof row of an earlier block, or an export row numbered out of order
//! contradicts it. A contradiction stops the run, which restarts in streaming
//! mode with nothing published.
/// Proof rows of an input, from the pre-scan: bit `e % 64` of word `e / 64`
/// is set when export row `e` is a proof row. Rows `0..rows`.
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "renumbered mode is Linux-only")
)]
#[derive(Clone)]
pub(crate) struct Hint {
    pub(crate) words: Vec<u64>,
    pub(crate) rows: u32,
}

#[derive(Clone, Copy)]
struct Entry {
    word: u64,
    rank: u32,
}

pub(super) struct Plan {
    dir: Vec<Entry>,
    rows: u32,
    pub(super) proof_lo: u32,
    pub(super) proof_hi: u32,
    #[cfg_attr(
        not(target_os = "linux"),
        allow(dead_code, reason = "renumbered mode is Linux-only")
    )]
    pub(super) generated_base: u32,
    /// The next export row's number, how many proof rows precede it, its
    /// class, and the internal id it takes.
    next_export: u32,
    proof_next: u32,
    next_is_proof: bool,
    next_slot: u32,
    /// The class word of the 64 rows holding the next export row.
    word: u64,
    /// Proof rows decoded before the latest declaration record: rows of the
    /// current block have this rank or more, and internal ids from
    /// `block_lo = proof_lo + block_start`.
    block_start: u32,
    block_lo: u32,
    /// Escaped third operands written by permanent and proof rows. They live
    /// in the store's single list, pre-sized to `proof_hi`: permanent rows'
    /// operands from index 0, proof rows' from `proof_lo` (each row escapes
    /// at most one operand, so the ranges cannot meet), generated rows' after
    /// `proof_hi`. A read is then one index in either mode.
    pub(super) permanent_escapes: u32,
    pub(super) proof_escapes: u32,
    /// Charged capacities of the streaming store's operand-block directory and
    /// escaped-operand list, which renumbered mode follows.
    pub(super) bases_logical: usize,
    pub(super) operands_logical: usize,
}

/// Round up to a whole page of rows (also a whole operand block).
#[cfg_attr(
    not(target_os = "linux"),
    allow(dead_code, reason = "renumbered mode is Linux-only")
)]
fn page_align(rows: u32, page: u32) -> Option<u32> {
    rows.checked_next_multiple_of(page)
}

impl Plan {
    #[cfg_attr(
        not(target_os = "linux"),
        allow(dead_code, reason = "renumbered mode is Linux-only")
    )]
    pub(super) fn new(hint: Hint, page: u32) -> Option<Self> {
        let words = (hint.rows as usize).div_ceil(64);
        if hint.words.len() != words {
            return None;
        }
        let mut dir = Vec::new();
        dir.try_reserve_exact(words).ok()?;
        let mut proof = 0u32;
        for (index, &word) in hint.words.iter().enumerate() {
            // Bits past the last row are not rows.
            let valid = hint.rows as usize - index * 64;
            let word = if valid < 64 {
                word & ((1u64 << valid) - 1)
            } else {
                word
            };
            dir.push(Entry { word, rank: proof });
            proof = proof.checked_add(word.count_ones())?;
        }
        let permanent = hint.rows - proof;
        let proof_lo = page_align(permanent, page)?;
        let proof_hi = proof_lo.checked_add(proof)?;
        let generated_base = page_align(proof_hi, page)?;
        let word = dir.first().map_or(0, |e| e.word);
        let next_is_proof = word & 1 == 1;
        Some(Self {
            dir,
            rows: hint.rows,
            proof_lo,
            proof_hi,
            generated_base,
            next_export: 0,
            proof_next: 0,
            next_is_proof,
            next_slot: if next_is_proof { proof_lo } else { 0 },
            word,
            block_start: 0,
            block_lo: proof_lo,
            permanent_escapes: 0,
            proof_escapes: 0,
            bases_logical: 0,
            operands_logical: 0,
        })
    }
    pub(super) fn exports(&self) -> u32 {
        self.next_export
    }
    /// End of the proof interval for a decoded export prefix. Scheduling
    /// and residency only. This does not authorize reading a syntax row.
    #[cfg(target_os = "linux")]
    pub(super) fn proof_end(&self, exports: u32) -> Option<u32> {
        if exports == self.next_export {
            return self.proof_lo.checked_add(self.proof_next);
        }
        if exports > self.next_export {
            return None;
        }
        let entry = self.dir.get(exports as usize >> 6)?;
        let mask = (1u64 << (exports & 63)) - 1;
        self.proof_lo
            .checked_add(entry.rank + (entry.word & mask).count_ones())
    }
    /// The internal id of an already decoded export row. The decoder's id
    /// index admits only decoded rows (dense recognition requires a smaller
    /// number, and the general path finds only inserted ids), so this is
    /// checked in debug builds only; the directory lookup stays bounded.
    #[inline(always)]
    pub(super) fn internal(&self, export: u32) -> Option<u32> {
        debug_assert!(export < self.next_export);
        let entry = self.dir.get(export as usize >> 6)?;
        let bit = export & 63;
        let rank = entry.rank + (entry.word & ((1u64 << bit) - 1)).count_ones();
        Some(if entry.word >> bit & 1 == 1 {
            self.proof_lo + rank
        } else {
            export - rank
        })
    }
    /// Whether the next export row may carry this number.
    #[inline(always)]
    pub(super) fn expected(&self, export: u32) -> bool {
        export == self.next_export && export < self.rows
    }
    /// The internal id the next export row takes.
    #[inline(always)]
    pub(super) fn next_internal(&self) -> u32 {
        self.next_slot
    }
    /// Each advance consumes one export and at most one proof slot.
    /// Permanent IDs are assigned densely from zero, without page padding.
    pub(super) fn permanent_end(&self) -> u32 {
        self.next_export - self.proof_next
    }
    #[inline(always)]
    pub(super) fn advance(&mut self) {
        self.proof_next += u32::from(self.next_is_proof);
        self.next_export += 1;
        let bit = self.next_export & 63;
        if bit == 0 {
            self.word = self
                .dir
                .get(self.next_export as usize >> 6)
                .map_or(0, |e| e.word);
        }
        self.next_is_proof = self.word >> bit & 1 == 1;
        self.next_slot = if self.next_is_proof {
            self.proof_lo + self.proof_next
        } else {
            self.next_export - self.proof_next
        };
    }
    /// Whether the next export row may name the export row with internal id
    /// `child`: a permanent row names only permanent rows, and a proof row
    /// names permanent rows or proof rows of its own block.
    #[inline(always)]
    pub(super) fn child_allowed(&self, child: u32) -> bool {
        child < self.proof_lo || self.next_is_proof && child >= self.block_lo
    }
    /// Whether a declaration record may name `root`: only a theorem's value
    /// may be a proof row, and then only of the current block.
    pub(super) fn root_allowed(&self, root: u32, theorem_value: bool) -> bool {
        root < self.proof_lo || theorem_value && root >= self.block_lo
    }
    /// A declaration record was decoded: earlier blocks are complete. Returns
    /// the internal id below which every proof row belongs to an earlier
    /// block, then opens the next block.
    pub(super) fn declaration(&mut self) -> u32 {
        let below = self.block_lo;
        self.block_start = self.proof_next;
        self.block_lo = self.proof_lo + self.block_start;
        below
    }
    /// Logical length of the escaped-operand list a streaming store would
    /// hold, given the physical list's length.
    pub(super) fn operands(&self, physical: usize) -> usize {
        self.permanent_escapes as usize
            + self.proof_escapes as usize
            + physical.saturating_sub(self.proof_hi as usize)
    }
    /// The list index of the next escaped operand of export row `slot`.
    pub(super) fn next_escape(&self, slot: u32) -> u32 {
        if slot >= self.proof_lo {
            self.proof_lo + self.proof_escapes
        } else {
            self.permanent_escapes
        }
    }
    pub(super) fn escaped(&mut self, slot: u32) {
        if slot >= self.proof_lo {
            self.proof_escapes += 1;
        } else {
            self.permanent_escapes += 1;
        }
    }
}
