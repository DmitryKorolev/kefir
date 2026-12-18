//! Wide dependency-sensitive ordinary evaluation keys.
use super::*;

pub(super) type RepresentativeKey = ([u64; 4], [u32; 16]);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Map<RepresentativeKey, u32>>() <= 64);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<(RepresentativeKey, u32)>() <= 104);

impl eval::Bindings<{ 4 * u64::BITS as usize }> {
    fn gather(
        &mut self,
        envs: &[EnvNode],
        env: u32,
        mask: [u64; 4],
        highest: u32,
    ) -> Option<[u32; 16]> {
        let prefix = self.read(envs, env, highest);
        // Only the root has a missing value and it is its own parent.
        // The highest requested position therefore checks the whole walk.
        if prefix[highest as usize - 1] == NONE {
            return None;
        }
        let mut values = [0; 16];
        let mut used = 0;
        for (i, mut word) in mask.into_iter().enumerate() {
            while word != 0 {
                let position = i * u64::BITS as usize + word.trailing_zeros() as usize;
                values[used] = prefix[position];
                used += 1;
                word &= word - 1;
            }
        }
        Some(values)
    }
}

// A superset of the positions an immutable expression reads. Nonempty
// bounds include both endpoints. When interior is false there is no
// third position. An imprecise range may lose sharing but cannot omit
// any required binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ReadBounds {
    low: u32,
    high: u32,
    interior: bool,
}
impl ReadBounds {
    const EMPTY: Self = Self {
        low: u32::MAX,
        high: 0,
        interior: false,
    };

    fn union(self, other: Self) -> Self {
        if self.low == u32::MAX {
            return other;
        }
        if other.low == u32::MAX {
            return self;
        }
        let low = self.low.min(other.low);
        let high = self.high.max(other.high);
        let between = |i| low < i && i < high;
        let interior = self.interior
            || other.interior
            || between(self.low.max(other.low))
            || between(self.high.min(other.high));
        Self {
            low,
            high,
            interior,
        }
    }
}

impl Kernel<'_, '_> {
    // Every descent here is through application operands. The highest
    // possible read only decreases. A binder is an opaque interval.
    fn lookup_bounds(&mut self, e: ExprId) -> R<Option<ReadBounds>> {
        let row = self.exprs.get(e, self.b)?;
        let Some(high) = row.loose_range().checked_sub(1) else {
            return Ok(Some(ReadBounds::EMPTY));
        };
        if let Some(bits) = row.binding_mask() {
            return Ok(Some(ReadBounds {
                low: bits.trailing_zeros(),
                high,
                interior: bits.count_ones() > 2,
            }));
        }
        if row.bound_index().is_some() {
            return Ok(Some(ReadBounds {
                low: high,
                high,
                interior: false,
            }));
        }
        if !row.is_application() {
            return Ok(Some(ReadBounds {
                low: 0,
                high,
                interior: high > 1,
            }));
        }
        // The row already carries high. Tag the low position to record
        // whether other positions between the endpoints are possible.
        Ok(self.read_bounds.get(&e.slot()).map(|&bits| ReadBounds {
            low: bits as u32,
            high,
            interior: bits >> 32 != 0,
        }))
    }

    #[inline(never)]
    fn distant_reads(&mut self, e: ExprId) -> R<Option<ReadBounds>> {
        if let Some(p) = self.lookup_bounds(e)? {
            return Ok(Some(p));
        }
        let mut parents = self.scratch.pop().unwrap_or_default();
        parents.clear();
        let mut current = e;
        let result = (|| loop {
            self.step()?;
            let row = self.exprs.get(current, self.b)?;
            let (f, a) = row
                .application_operands(self.b)
                .ok_or(ResourceError::Invariant)?;
            let left = self.lookup_bounds(f)?;
            let right = if left.is_some() {
                self.lookup_bounds(a)?
            } else {
                None
            };
            if let (Some(x), Some(y)) = (left, right) {
                let p = x.union(y);
                debug_assert_eq!(p.high + 1, row.loose_range());
                let bits = u64::from(p.low) | (u64::from(p.interior) << 32);
                map_put(
                    self.b,
                    &mut self.reserved,
                    &mut self.read_bounds,
                    current.slot(),
                    bits,
                )?;
                if let Some(slot) = parents.pop() {
                    current = ExprId::from_stored_original(slot);
                } else {
                    return Ok(Some(p));
                }
            } else {
                self.scratch_room(&mut parents, 1)?;
                parents.push(current.slot());
                current = if left.is_none() { f } else { a };
            }
        })();
        self.scratch_finish(result, [parents])
    }

    // Only an application at a fixed source and universe can enter here.
    // Both suspension and strict evaluation use the same probe. This
    // key never attests that an operand has been type checked.
    #[inline(never)]
    pub(super) fn distant_probe(
        &mut self,
        e: ExprId,
        env: u32,
        li: u32,
        first: MemoProbe,
    ) -> R<MemoProbe> {
        if self.steps < EVAL_READ_MIN_STEPS
            || self.formation.is_some()
            || self.checked_context.is_some()
        {
            return Ok(first);
        }
        let Some(ReadBounds {
            low,
            high,
            interior,
        }) = self.distant_reads(e)?
        else {
            return Ok(first);
        };
        if high >= env || low == NONE || high > u16::MAX as u32 {
            return Ok(first);
        }
        let (tag, a, b) = if interior {
            // All reads agree when the entire tail starting at low
            // agrees. A positive skip distinguishes it from the raw
            // environment. The high bit belongs to source recipes.
            if low == 0 {
                return Ok(first);
            }
            let suffix = self.binding_position(env, low)?;
            if suffix == 0 {
                return Ok(first);
            }
            (3, suffix, low)
        } else {
            // At most two positions. Resume the second read from the
            // first and charge each visited binding exactly once.
            let pos = self.binding_position(env, low)?;
            if pos == 0 {
                return Ok(first);
            }
            let left = self.envs[pos as usize];
            if low == high {
                (1, left.val, 0)
            } else {
                let last = self.binding_position(left.parent, high - low - 1)?;
                if last == 0 {
                    return Ok(first);
                }
                (2, left.val, self.envs[last as usize].val)
            }
        };
        let result = self.memo.probe(&(e.slot(), li, tag, a, b));

        Ok(result)
    }
}

impl Kernel<'_, '_> {
    /// Called after an exact miss, for ordinary sources with loose range 64–256,
    /// no Free variables/checked context, and the existing activation work.
    /// Equal exact source and universes fix the referenced positions. Raw value
    /// IDs preserve denotation when forced. Later LamTy inference additionally
    /// relies on the checked-entry valid-annotation/NONE premise;
    /// this key does not certify an arbitrary internal environment's types.
    pub(super) fn wide_evaluation_read_key(&mut self, e: ExprId, env: u32) -> R<(u32, u32, u32)> {
        let original = (3, env, 0);
        // None is incomplete eligibility, never equality. Every error, including
        // an inherited Abort, propagates; there is no new local allowance.
        let plan = if let Some(&plan) = self.read_plans.get(&e.slot()) {
            plan
        } else {
            // A direct beta step can expose a much smaller source. Avoid
            // recursively preparing a new plan for its lambda body first.
            // This is only a sharing refusal, never a failed equality fact.
            let kind = self
                .exprs
                .get(e, self.b)?
                .kind(self.exprs, self.levels, self.b)?;
            if let ExprKind::App(f, _) = kind
                && matches!(
                    self.exprs
                        .get(f, self.b)?
                        .kind(self.exprs, self.levels, self.b)?,
                    ExprKind::Lambda(..)
                )
            {
                return Ok(original);
            }
            self.read_plan(e)?
        };
        let Some(mask) = plan else {
            return Ok(original);
        };
        let reads = mask.iter().map(|word| word.count_ones()).sum::<u32>();
        if !(1..=16).contains(&reads) {
            return Ok(original);
        }
        let highest = mask
            .iter()
            .enumerate()
            .rev()
            .find(|(_, word)| **word != 0)
            .map_or(0, |(i, word)| i as u32 * 64 + 64 - word.leading_zeros());
        // Only the current immutable owner can supply links already read.
        // Charge the remaining walk and every selected value before
        // collection, even on a miss or failed capture. No per-hop Budget calls.
        let missing = self
            .wide_bindings
            .as_ref()
            .map_or(highest, |b| b.missing(env, highest));
        self.steps_by(u64::from(missing + reads))?;
        let bindings = self.wide_bindings.get_or_insert_default();
        let Some(values) = bindings.gather(&self.envs, env, mask, highest) else {
            return Ok(original);
        };
        // Full memo-key equality checks both values, exact source and universes;
        // a hash collision never supplies an equality or checkedness fact.
        if reads <= 2 {
            return Ok((reads, values[0], values[1]));
        }
        let key = (mask, values);
        // Full Eq compares all four mask words and all sixteen value slots;
        // unused slots are zero-filled. Look up before testing the shared cap,
        // so saturation loses only new opportunities, never existing facts.
        if let Some(&representative) = self.wide_read_environments.get(&key) {
            return Ok((3, representative, 0));
        }
        if self.read_environments.len() + self.wide_read_environments.len() < 131_072 {
            self.insert_wide_read_environment(key, env)?;
        }
        Ok(original)
    }

    /// Generic exact-table admission includes physical rehash overlap. Failed
    /// operations keep all successful reservations with normal cleanup.
    fn insert_wide_read_environment(&mut self, key: RepresentativeKey, env: u32) -> R<()> {
        map_put(
            self.b,
            &mut self.reserved,
            &mut self.wide_read_environments,
            key,
            env,
        )
    }
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    (([u64; 4], [u32; 16]), u32) => 104,
}
