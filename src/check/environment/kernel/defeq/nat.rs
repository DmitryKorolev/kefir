//! Natural successor comparison and bounded exposure before arithmetic reduction.

use super::*;

impl<'e, 'w> Kernel<'e, 'w> {
    pub(in super::super) fn expose_natural_successors(
        &mut self,
        mut n: u32,
        projections: bool,
    ) -> R<(u32, u32)> {
        let mut count = 0u32;
        for _ in 0..64 {
            self.steps_by(1)?;
            n = self.whnf_core(n)?;
            if projections && let Some(next) = self.expose_stuck_projection(n)? {
                n = next;
                continue;
            }
            let Val::Const { ci, spine, .. } = self.vals[n as usize] else {
                break;
            };
            if spine == 0 {
                break;
            }
            if self.cells.get(spine).len == 1
                && let Some(argument) = self.arg_item(spine)
                && self.nat_ctors()?.is_some_and(|(_, _, succ)| succ == ci)
            {
                count += 1;
                n = argument;
            } else if self.const_view(ci)?.delta().is_some() {
                n = self.unfold_value(n)?;
            } else {
                break;
            }
        }
        Ok((n, count))
    }
    // Both operands are forced heads. A positive literal
    // raised to any natural literal is positive, including exponent zero.
    pub(in super::super) fn positive_power_vs_zero(&mut self, a: u32, b: u32) -> R<bool> {
        let (ci, spine, z) = match (self.vals[a as usize], self.vals[b as usize]) {
            (Val::Const { ci, spine, .. }, Val::Nat(z))
            | (Val::Nat(z), Val::Const { ci, spine, .. }) => (ci, spine, z),
            _ => return Ok(false),
        };
        if !matches!(self.nats[z as usize], NatLit::Small(0))
            || self.cells.get(spine).len != 2
            || self.natop(ci)? != Some(Operation::Pow)
        {
            return Ok(false);
        }
        let (Some(base), Some(exponent)) = (
            self.arg_item(self.cells.get(spine).prev),
            self.arg_item(spine),
        ) else {
            return Ok(false);
        };
        let base = self.force(base)?;
        let Val::Nat(x) = self.vals[base as usize] else {
            return Ok(false);
        };
        if !matches!(self.nats[x as usize], NatLit::Small(1..)) {
            return Ok(false);
        }
        let exponent = self.force(exponent)?;
        Ok(matches!(self.vals[exponent as usize], Val::Nat(n)
            if matches!(self.nats[n as usize], NatLit::Small(_) | NatLit::Big(_))))
    }

    /// None resumes reduction. Some(false) retires this positive pair
    /// only. Neither result is authority to reject a declaration.
    pub(super) fn compare_before_natural_reduction(&mut self, a: u32, c: u32) -> R<Option<bool>> {
        if self.positive_power_vs_zero(a, c)? {
            return Ok(Some(false));
        }
        let (
            Val::Const {
                ci: ca, spine: sa, ..
            },
            Val::Const {
                ci: cc, spine: sc, ..
            },
        ) = (self.vals[a as usize], self.vals[c as usize])
        else {
            return Ok(None);
        };
        let ordinary_pair = |spine: u32| {
            let last = self.cells.get(spine);
            last.len == 2 && last.tag == 0 && self.cells.get(last.prev).tag == 0
        };
        let left_pair = ordinary_pair(sa);
        let right_pair = ordinary_pair(sc);
        let selected = |op| matches!(op, Some(Operation::Add | Operation::Div | Operation::Mod));
        let left_op =
            left_pair && self.const_view(ca)?.params.is_empty() && selected(self.natop(ca)?);
        let right_op =
            right_pair && self.const_view(cc)?.params.is_empty() && selected(self.natop(cc)?);
        if !left_op && !right_op {
            return Ok(None);
        }
        // The ordinary let-fold policy already bounds evaluation through a let.
        // Leave either marked argument to that route.
        let spine = if left_op { sa } else { sc };
        let last = self.cells.get(spine);
        if !self.let_marks.is_empty()
            && [last.item, self.cells.get(last.prev).item]
                .into_iter()
                .any(|mut value| {
                    for _ in 0..4 {
                        if self.let_bit(2 * u64::from(value)) {
                            return true;
                        }
                        match self.vals[value as usize] {
                            Val::Ind(next) => value = next,
                            _ => return false,
                        }
                    }
                    true
                })
        {
            return Ok(None);
        }
        let nesting = self.natural_probe_depth;
        // A nullary definition may name exactly this sum. Comparing the
        // summands can avoid computing either, even under an argument
        // probe. limit_arguments below only tightens its inherited bound.
        if nesting >= 3
            || (nesting == 0
                && self.bounds.arguments != u64::MAX
                && !(left_op && sc == 0 && self.natop(ca)? == Some(Operation::Add)
                    || right_op && sa == 0 && self.natop(cc)? == Some(Operation::Add)))
        {
            return Ok(None);
        }
        self.natural_probe_depth = nesting + 1;
        let saved = self.bounds;
        let depth = self.binders.len();
        self.limit_arguments(self.argument_steps().saturating_add(ARGS_BUDGET));
        let outcome = (|| -> R<Option<bool>> {
            let (target, mut other) = if left_op { (a, c) } else { (c, a) };
            for _ in 0..12 {
                self.steps_by(1)?;
                if other == target {
                    return Ok(Some(true));
                }
                if let Some(exposed) = self.expose_stuck_projection(other)? {
                    other = exposed;
                    continue;
                }
                let Val::Const {
                    ci: x,
                    li: lx,
                    spine: sx,
                    ..
                } = self.vals[other as usize]
                else {
                    break;
                };
                let Val::Const {
                    ci: y,
                    li: ly,
                    spine: sy,
                    ..
                } = self.vals[target as usize]
                else {
                    break;
                };
                if x == y {
                    if self.cells.get(sx).len != self.cells.get(sy).len
                        || !self.same_levels(lx, ly)?
                    {
                        break;
                    }
                    if [sx, sy].iter().any(|&spine| {
                        let last = self.cells.get(spine);
                        last.tag != 0 || self.cells.get(last.prev).tag != 0
                    }) {
                        break;
                    }
                    self.steps_by(u64::from(self.cells.get(sx).len))?;
                    let (left, right, ls, rs) = if left_op {
                        (target, other, sy, sx)
                    } else {
                        (other, target, sx, sy)
                    };
                    let left_base = self.whnf_core(self.cells.get(self.cells.get(ls).prev).item)?;
                    let right_base =
                        self.whnf_core(self.cells.get(self.cells.get(rs).prev).item)?;
                    if left_base != right_base
                        && self.quick(left_base, right_base)? != Some(true)
                        && self.natop(x)? == Some(Operation::Add)
                    {
                        let (u, m) = self.expose_natural_successors(left, false)?;
                        let (v, n) = self.expose_natural_successors(right, false)?;
                        if m != 0 && m == n && (u == v || self.defeq(u, v)?) {
                            return Ok(Some(true));
                        }
                    }
                    if self.spines(left, right, 0)? == Some(true) {
                        return Ok(Some(true));
                    }
                    if left_base == right_base
                        && self.natop(x)? == Some(Operation::Add)
                        && self.unequal_value_offsets(left, right, false)?
                    {
                        // A shared base with distinct successor counts cannot
                        // coincide. End only this positive search. No negative
                        // fact escapes the pair or enters the equality memo.
                        self.prefer_ordinary = true;
                        return Ok(Some(false));
                    }
                    return Ok(None);
                }
                if self.const_view(x)?.delta().is_none() {
                    break;
                }
                self.steps_by(u64::from(self.cells.get(sx).len) + 1)?;
                other = self.unfold_value(other)?;
            }
            Ok(None)
        })();
        self.natural_probe_depth = nesting;
        self.restore_bounds(saved);
        self.binders.truncate(depth);
        match outcome {
            Err(e @ (KErr::Resource(_) | KErr::LiteralArithmetic | KErr::StepLimit)) => Err(e),
            Err(KErr::Abort) if self.steps > self.limit => Err(KErr::Abort),
            _ if over_step_cap(self.steps, self.progress_blocks()) => step_limit(),
            Err(KErr::Unsupported | KErr::Abort) => Ok(None),
            r => r,
        }
    }
    pub(super) fn nat_succ(&mut self, lit: u32, other: u32) -> R<bool> {
        let Val::Nat(n) = self.vals[lit as usize] else {
            return Ok(false);
        };
        let Some((_, zero, succ)) = self.nat_ctors()? else {
            return Ok(false);
        };
        let Val::Const { ci, spine, .. } = self.vals[other as usize] else {
            return Ok(false);
        };
        self.observe_natural(n, NONE)?;
        let lit = &self.nats[n as usize];
        if ci == zero && spine == 0 {
            return Ok(matches!(lit, NatLit::Small(0)));
        }
        if ci == succ && self.cells.get(spine).len == 1 && !matches!(lit, NatLit::Small(0)) {
            let Some(arg) = self.arg_item(spine) else {
                return Ok(false);
            };
            let p = self.predecessor_value(n)?;
            return self.defeq(p, arg);
        }
        Ok(false)
    }
}
