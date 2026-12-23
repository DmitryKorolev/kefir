use super::*;
use std::cmp::Ordering;

impl<'e, 'w> Kernel<'e, 'w> {
    pub(super) fn natural_arguments(&self, spine: u32) -> Option<(u32, u32)> {
        let end = self.cells.get(spine);
        if end.len != 2 {
            return None;
        }
        Some((self.arg_item(end.prev)?, self.arg_item(spine)?))
    }

    pub(super) fn predicate_answer(&mut self, answer: bool) -> R<Option<u32>> {
        let Some(name) = self.env.natural_predicate_constructor(answer) else {
            return no();
        };
        let ci = self.const_info(name)?;
        self.push(Val::constant(ci, 0, 0)).map(Some)
    }

    // Expose ordinary forwarding definitions and projections through the same
    // checked reductions as whnf. Stop at arithmetic before it builds a literal.
    // The only source of arithmetic authority is the committed kernel descriptor.
    pub(super) fn arithmetic_application(
        &mut self,
        mut value: u32,
        allow_successor: bool,
        lazy: bool,
    ) -> R<Option<(Operation, u32, u32, bool)>> {
        let mut successor = false;
        loop {
            self.step()?;
            if lazy && !self.let_fold_allowed(value)? {
                return Ok(None);
            }
            value = self.whnf_core(value)?;
            match self.vals[value as usize] {
                Val::Proj { x, idx, sci, .. } => value = self.proj(x, idx, sci)?,
                Val::Const { ci, spine, .. } => {
                    let len = self.cells.get(spine).len;
                    if len == 2
                        && let Some(op) = self.natop(ci)?
                    {
                        return Ok(self
                            .natural_arguments(spine)
                            .map(|(a, b)| (op, a, b, successor)));
                    }
                    if allow_successor
                        && !successor
                        && len == 1
                        && self.nat_ctors()?.is_some_and(|(_, _, succ)| succ == ci)
                    {
                        let Some(arg) = self.arg_item(spine) else {
                            return Ok(None);
                        };
                        value = arg;
                        successor = true;
                    } else if self.const_view(ci)?.delta().is_some() {
                        value = self.unfold_value(value)?;
                    } else {
                        return Ok(None);
                    }
                }
                _ => return Ok(None),
            }
        }
    }

    fn factors(&mut self, term: u32, strict_ok: bool, lazy: bool) -> R<Option<Factors>> {
        let Some((op, x, y, strict)) = self.arithmetic_application(term, strict_ok, lazy)? else {
            return Ok(None);
        };
        let mut powers = [(x, y); 2];
        let count = match op {
            Operation::Pow => 1,
            Operation::Mul => {
                for (slot, child) in powers.iter_mut().zip([x, y]) {
                    let Some((Operation::Pow, base, n, false)) =
                        self.arithmetic_application(child, false, lazy)?
                    else {
                        return Ok(None);
                    };
                    *slot = (base, n);
                }
                2
            }
            _ => return Ok(None),
        };
        Ok(Some(Factors {
            powers,
            count,
            strict,
        }))
    }

    fn word_operand(&mut self, v: u32, lazy: bool) -> R<Option<u64>> {
        let Some(id) = self.nat_value_in(v, lazy)? else {
            return Ok(None);
        };
        Ok(match nat_literal(&self.nats, id) {
            NatLit::Small(word) => Some(*word),
            _ => None,
        })
    }

    pub(super) fn compare_power_terms(
        &mut self,
        lhs: u32,
        rhs: u32,
        equality: bool,
        lazy: bool,
    ) -> R<Option<bool>> {
        if matches!(self.vals[lhs as usize], Val::Nat(_))
            || matches!(self.vals[rhs as usize], Val::Nat(_))
        {
            return Ok(None);
        }
        // Inspect both shapes before asking for any numeric operands. Share the
        // existing optional fold allowance and preserve outer comparison bounds.
        let room = self.limit.saturating_sub(self.steps) / 2;
        if room == 0 {
            return Ok(None);
        }
        let saved = self.bounds;
        let depth = self.binders.len();
        self.limit_total(self.steps.saturating_add(LET_FOLD_BUDGET.min(room)));
        let shapes = (|| {
            let Some(left) = self.factors(lhs, !equality, lazy)? else {
                return Ok(None);
            };
            Ok(self.factors(rhs, false, lazy)?.map(|right| (left, right)))
        })();
        self.restore_bounds(saved);
        self.binders.truncate(depth);
        let (left, right) = match shapes {
            Ok(Some(pair)) => pair,
            // A mandatory arithmetic failure survives speculative recognition.
            Ok(None) | Err(KErr::Unsupported) => return Ok(None),
            Err(KErr::Abort) if self.steps <= self.limit => return Ok(None),
            Err(err) => return Err(err),
        };
        if left.count != right.count {
            return Ok(None);
        }
        let mut words = [(0, 0); 4];
        for (shape, out) in [left, right].into_iter().zip(words.as_chunks_mut::<2>().0) {
            for (&(x, y), pair) in shape.powers[..shape.count].iter().zip(out) {
                let Some(base) = self.word_operand(x, lazy)? else {
                    return Ok(None);
                };
                let Some(exp) = self.word_operand(y, lazy)? else {
                    return Ok(None);
                };
                *pair = (base, exp);
            }
        }
        let [(a, b), _, (c, d), _] = words;
        let order = if left.count == 1 {
            self.step()?;
            compare_word_powers(a, b, c, d)
        } else {
            // At most two interval multiplications per exponent bit,
            // two endpoint products each, then compare both directions.
            let bits = words
                .iter()
                .map(|(_, n)| u64::from(64 - n.leading_zeros()))
                .sum::<u64>();
            self.steps_by(4 * bits + 4)?;
            let [a, b, c, d] = words.map(|(base, n)| Range::pow(base, n));
            a.mul(b).separate(c.mul(d))
        };
        let strict = left.strict;
        Ok(order.map(|o| {
            if equality {
                o.is_eq()
            } else if strict {
                o.is_lt()
            } else {
                !o.is_gt()
            }
        }))
    }
}

#[derive(Clone, Copy)]
struct Factors {
    powers: [(u32, u32); 2],
    count: usize,
    strict: bool,
}

// The exact natural lies in [lo, hi] * 2^scale. Both endpoints
// use one scale so rounding never requires a second power walk.
#[derive(Clone, Copy)]
struct Range {
    lo: u64,
    hi: u64,
    scale: u128,
}
impl Range {
    fn exact(x: u64) -> Self {
        Self {
            lo: x,
            hi: x,
            scale: 0,
        }
    }
    fn mul(self, rhs: Self) -> Self {
        let upper = u128::from(self.hi) * u128::from(rhs.hi);
        let lower = u128::from(self.lo) * u128::from(rhs.lo);
        // Keep 62 significant bits in the upper endpoint plus a carry.
        // The smaller endpoint is rounded down at that same precision.
        let discard = 66u32.saturating_sub(upper.leading_zeros());
        Self {
            lo: (lower >> discard) as u64,
            hi: upper.div_ceil(1u128 << discard) as u64,
            scale: self.scale + rhs.scale + u128::from(discard),
        }
    }
    fn pow(base: u64, mut n: u64) -> Self {
        // Each multiplication contributes at most 66 to the scale.
        // The expanded product has at most 2*u64::MAX factors per
        // side, so even the fully expanded scale fits u128.
        let mut factor = Self::exact(base);
        let mut acc = Self::exact(1);
        while n != 0 {
            if n & 1 != 0 {
                acc = acc.mul(factor)
            }
            n >>= 1;
            if n != 0 {
                factor = factor.mul(factor)
            }
        }
        acc
    }
    fn below(self, rhs: Self) -> bool {
        if rhs.lo == 0 {
            return false;
        }
        if self.hi == 0 {
            return true;
        }
        // For a scale difference >=64 the nonzero operand with larger
        // scale wins even against the largest possible 64-bit endpoint.
        if self.scale > rhs.scale {
            let gap = self.scale - rhs.scale;
            gap < 64 && (u128::from(self.hi) << gap) < u128::from(rhs.lo)
        } else {
            let gap = rhs.scale - self.scale;
            gap >= 64 || u128::from(self.hi) < (u128::from(rhs.lo) << gap)
        }
    }
    fn separate(self, rhs: Self) -> Option<Ordering> {
        if self.below(rhs) {
            Some(Ordering::Less)
        } else if rhs.below(self) {
            Some(Ordering::Greater)
        } else {
            None
        }
    }
}
fn compare_word_powers(a: u64, b: u64, c: u64, d: u64) -> Option<Ordering> {
    // Zero is the only result outside the logarithmic intervals. Nat has 0^0 = 1.
    let (zero_left, zero_right) = (a == 0 && b != 0, c == 0 && d != 0);
    if zero_left || zero_right {
        return Some(zero_right.cmp(&zero_left));
    }
    if b == d {
        return Some(if b == 0 { Ordering::Equal } else { a.cmp(&c) });
    }
    if a == c && a > 1 {
        return Some(b.cmp(&d));
    }

    // For a positive power, its base-2 logarithm is exactly lo if lo == hi.
    // Otherwise it lies strictly between lo and hi. The largest endpoint is
    // 64 * u64::MAX, which fits u128. An overlapping pair remains undecided.
    fn bounds(base: u64, exponent: u64) -> (u128, u128) {
        if exponent == 0 {
            return (0, 0);
        }
        let floor = u128::from(base.ilog2());
        let lo = floor * u128::from(exponent);
        let hi = if base.is_power_of_two() {
            lo
        } else {
            lo + u128::from(exponent)
        };
        (lo, hi)
    }
    let ((lo, hi), (other_lo, other_hi)) = (bounds(a, b), bounds(c, d));
    if lo == hi && lo == other_lo && other_lo == other_hi {
        Some(Ordering::Equal)
    } else if hi <= other_lo {
        Some(Ordering::Less)
    } else if other_hi <= lo {
        Some(Ordering::Greater)
    } else {
        None
    }
}
