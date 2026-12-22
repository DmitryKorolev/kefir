//! Definition exposure and lazy delta comparison.

use super::*;

impl<'e, 'w> Kernel<'e, 'w> {
    /// Lazy delta: unfold the side with the higher definitional priority one
    /// step at a time, trying cheap decisions after each step.
    pub(in super::super) fn lazy_delta(
        &mut self,
        a: u32,
        c: u32,
        arguments: bool,
        types: bool,
    ) -> R<Lazy> {
        self.lazy_delta_from(a, c, arguments, types, None)
    }
    pub(super) fn lazy_delta_from(
        &mut self,
        mut a: u32,
        mut c: u32,
        arguments: bool,
        types: bool,
        mut heads: Option<(CoreHead, CoreHead)>,
    ) -> R<Lazy> {
        loop {
            // The first iteration may reuse defeq_slow's head classification:
            // both heads are in core form and rule out recursor, quotient and
            // natural-number reductions, so none of the steps below applies.
            let priorities = if let Some((left, right)) = heads.take() {
                (left.priority, right.priority)
            } else {
                if !types {
                    if let Some(equal) = self.compare_before_natural_reduction(a, c)? {
                        return Ok(Lazy::Decided(equal));
                    }
                    let mut reduced = false;
                    if let Some(n) = self.nat_reduce_in(a, true)? {
                        a = self.whnf_core(n)?;
                        reduced = true;
                    }
                    if let Some(n) = self.nat_reduce_in(c, true)? {
                        c = self.whnf_core(n)?;
                        reduced = true;
                    }
                    // A literal reduction can settle the comparison by itself.
                    if reduced {
                        if a == c {
                            return Ok(Lazy::Decided(true));
                        }
                        if let Some(r) = self.quick(a, c)? {
                            return Ok(Lazy::Decided(r));
                        }
                    }
                }
                (self.delta_of(a)?, self.delta_of(c)?)
            };
            match priorities {
                (None, None) => return Ok(Lazy::Stuck(a, c)),
                (Some(_), None) => {
                    if let Some(exposed) = self.expose_stuck_projection(c)? {
                        c = exposed;
                    } else {
                        a = self.unfold_value(a)?;
                    }
                }
                (None, Some(_)) => {
                    if let Some(exposed) = self.expose_stuck_projection(a)? {
                        a = exposed;
                    } else {
                        c = self.unfold_value(c)?;
                    }
                }
                (Some(x), Some(y)) => {
                    // Positive typed congruence for committed abbreviations can
                    // settle the pair before unfolding exposes an expensive major.
                    // No argument is erased on this route.
                    if arguments
                        && x.0 == 2
                        && (self.try_abbrev_congruence(a, c)?
                            || self.try_alternative_exposure(a, c)?)
                    {
                        return Ok(Lazy::Decided(true));
                    }
                    // Regular definitions retain their ordinary argument route;
                    // other heads unfold after optional positive probes fail.
                    if let (
                        Val::Const {
                            ci: ca,
                            li: la,
                            spine: sa,
                            ..
                        },
                        Val::Const {
                            ci: cc,
                            li: lc,
                            spine: sc,
                            ..
                        },
                    ) = (self.vals[a as usize], self.vals[c as usize])
                        && ca == cc
                        && x.0 == 1
                        && !self.args_fail.contains_key(&(a, c))
                    {
                        // Outside the argument allowance: computed once per head.
                        let skip = self.absent_args(ca)?;
                        let saved = self.bounds;
                        let depth = self.binders.len();
                        // Only the last spine step can differ after a shared prefix.
                        // Give that outer probe one short allowance before unfolding
                        // duplicates the remaining comparison. Enclosing limits hold.
                        let deadline = if self.bounds.arguments == u64::MAX
                            && self.argument_steps() >= self.full_argument_probe_after
                            && self.cells.get(sa).prev != 0
                            && self.cells.get(sa).prev == self.cells.get(sc).prev
                        {
                            let end = self.argument_steps().saturating_add(
                                self.full_argument_allowance(ARGS_BUDGET + SYN_BUDGET),
                            );
                            self.limit_arguments(end);
                            Some(end)
                        } else {
                            self.begin_argument_congruence()
                        };
                        let r = self.same_levels(la, lc).and_then(|eq| {
                            if eq {
                                self.same_spines_skipping(a, c, skip)
                            } else {
                                Ok(false)
                            }
                        });
                        self.restore_bounds(saved);
                        self.binders.truncate(depth);
                        // A successful probe can cross the global cap before a block flush.
                        if !matches!(
                            r,
                            Err(KErr::Resource(_) | KErr::LiteralArithmetic | KErr::StepLimit)
                        ) && !(matches!(r, Err(KErr::Abort)) && self.steps > self.limit)
                            && self.exhausted()?
                        {
                            return step_limit();
                        }
                        match r {
                            Ok(true) => {
                                self.argument_congruence_succeeded();
                                return Ok(Lazy::Decided(true));
                            }
                            Ok(false) => {
                                self.remember_failed_argument_probe(a, c)?;
                            }
                            // Our own allowance ran out: unfold instead, which is
                            // the complete route. An outer allowance propagates.
                            Err(KErr::Abort) if self.steps <= self.limit => {
                                if self.exhausted()? {
                                    return step_limit();
                                }
                                self.argument_congruence_overran(deadline);
                            }
                            Err(e) => return Err(e),
                        }
                    }
                    if let Some((left, exposed)) = self.expose_shared_argument(a, c)? {
                        if left {
                            a = exposed;
                        } else {
                            c = exposed;
                        }
                    } else if x != y {
                        let mut left = x > y;
                        if x.0 == 1 && y.0 == 1 {
                            let (first, other) = if left { (a, c) } else { (c, a) };
                            if self.prefer_unary_wrapper(first, other)? {
                                left = !left;
                            }
                        }
                        if left {
                            a = self.unfold_value(a)?;
                        } else {
                            c = self.unfold_value(c)?;
                        }
                    } else {
                        a = self.unfold_value(a)?;
                        c = self.unfold_value(c)?;
                    }
                }
            }
            if a == c {
                return Ok(Lazy::Decided(true));
            }
            if let Some(r) = self.quick(a, c)? {
                return Ok(Lazy::Decided(r));
            }
        }
    }
    // Both regular heads already have current constant views
    // from delta_of. Syntax only predicts cost. Even a perfect match
    // selects one ordinary delta step and proves nothing about its result.
    #[inline(never)]
    pub(in super::super) fn prefer_unary_wrapper(&mut self, first: u32, other: u32) -> R<bool> {
        let (
            Val::Const {
                ci: head,
                spine: args,
                ..
            },
            Val::Const {
                ci: wrapper,
                spine: arg,
                ..
            },
        ) = (self.vals[first as usize], self.vals[other as usize])
        else {
            return Ok(false);
        };
        if self.cells.get(arg).len != 1
            || self.cells.get(arg).tag != 0
            || self.cells.get(args).len < 2
            || matches!(self.vals[first as usize], Val::Const { reduction: delta, .. } if delta!=NONE)
        {
            return Ok(false);
        }
        let Some(body) = self.const_view(wrapper)?.value() else {
            return Ok(false);
        };
        let ExprKind::Lambda(_, _, body, _) =
            self.exprs
                .get(body, self.b)?
                .kind(self.exprs, self.levels, self.b)?
        else {
            return Ok(false);
        };
        let result = self.exprs.get(body, self.b)?;
        let binder = if let ExprKind::Projection(_, _, v) =
            result.kind(self.exprs, self.levels, self.b)?
        {
            v
        } else {
            let Some((f, inner)) = result.application_operands(self.b) else {
                return Ok(false);
            };
            let Some((g, v)) = self.exprs.get(inner, self.b)?.application_operands(self.b) else {
                return Ok(false);
            };
            if !self.exprs.get(f, self.b)?.is_constant()
                || !self.exprs.get(g, self.b)?.is_constant()
            {
                return Ok(false);
            }
            v
        };
        if self.exprs.get(binder, self.b)?.bound_index() != Some(0) {
            return Ok(false);
        }
        // Two lambda arguments suggest multiple branches. Never traverse
        // their bodies or an unbounded telescope to make this decision.
        let Some(mut body) = self.const_view(head)?.value() else {
            return Ok(false);
        };
        for _ in 0..4 {
            let ExprKind::Lambda(_, _, next, _) =
                self.exprs
                    .get(body, self.b)?
                    .kind(self.exprs, self.levels, self.b)?
            else {
                break;
            };
            body = next;
        }
        let mut seen = false;
        for _ in 0..4 {
            let Some((next, arg)) = self.exprs.get(body, self.b)?.application_operands(self.b)
            else {
                break;
            };
            if matches!(
                self.exprs
                    .get(arg, self.b)?
                    .kind(self.exprs, self.levels, self.b)?,
                ExprKind::Lambda(..)
            ) {
                if seen {
                    return Ok(true);
                }
                seen = true;
            }
            body = next;
        }
        Ok(false)
    }
    /// A visible argument is only a scheduling hint. Keep the opposite head
    /// intact through a short chain of reductions, then resume ordinary
    /// comparison, including its universe checks, on the actual reduct.
    pub(in super::super) fn expose_shared_argument(
        &mut self,
        a: u32,
        c: u32,
    ) -> R<Option<(bool, u32)>> {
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
        let (left, mut exposed, spine, target) = match (sa, sc) {
            (0, s) if s != 0 => (false, c, s, ca),
            (s, 0) if s != 0 => (true, a, s, cc),
            _ => return Ok(None),
        };
        let last = self.cells.get(spine);
        if ca == cc || ![last, self.cells.get(last.prev)].iter().any(|cell|
            cell.len != 0 && cell.tag == 0 &&
            matches!(self.vals[cell.item as usize], Val::Const { ci, spine: 0, .. } if ci == target)
        ) {
            return Ok(None);
        }
        let saved = self.bounds;
        let depth = self.binders.len();
        self.limit_total(self.steps.saturating_add(512));
        let result = (|| {
            for _ in 0..4 {
                let Val::Const { ci, spine, .. } = self.vals[exposed as usize] else {
                    break;
                };
                if spine == 0 || self.const_view(ci)?.delta().is_none() {
                    break;
                }
                self.steps_by(1 + u64::from(self.cells.get(spine).len))?;
                exposed = self.unfold_value(exposed)?;
                if matches!(self.vals[exposed as usize], Val::Const { ci, spine: 0, .. } if ci == target)
                {
                    return Ok(Some((left, exposed)));
                }
            }
            Ok(None)
        })();
        self.restore_bounds(saved);
        self.binders.truncate(depth);
        match result {
            Err(e @ (KErr::Resource(_) | KErr::LiteralArithmetic | KErr::StepLimit)) => Err(e),
            Err(KErr::Abort) if self.steps > self.limit => Err(KErr::Abort),
            _ if self.exhausted()? => step_limit(),
            Err(KErr::Unsupported | KErr::Abort) => Ok(None),
            r => r,
        }
    }
    /// A projection opposite a delta head may hide the same cheap head. Expose
    /// it before demanding the opposite definition's computation.
    /// All values retain the existing validated projection-typing premises;
    /// this reduction grants no checkedness or comparison result. Each retry
    /// charges a step, and all inner normalization shares the enclosing limits.
    /// Alternative exposure and abbreviation argument comparison re-enter
    /// defeq/lazy_delta, so their one-sided projection pairs use this route too.
    pub(in super::super) fn expose_stuck_projection(&mut self, v: u32) -> R<Option<u32>> {
        let Val::Proj { x, idx, sci, .. } = self.vals[v as usize] else {
            return Ok(None);
        };
        self.step()?;
        match self.proj(x, idx, sci).and_then(|next| self.whnf_core(next)) {
            Ok(next) => Ok((next != v).then_some(next)),
            Err(KErr::Unsupported) => Ok(None),
            Err(error) => Err(error),
        }
    }
    /// Bounded sequential exposure, not resumable interleaving. Only the
    /// unrestricted attempt may open this schedule; children share its finite
    /// allowance and cannot recursively start another alternative-order probe.
    /// Failed pairs are attempt-local scheduling facts, never inequality.
    pub(in super::super) fn try_alternative_exposure(&mut self, a: u32, c: u32) -> R<bool> {
        if self.bounds.total != u64::MAX
            || self.bounds.arguments != u64::MAX
            || self.args_fail.contains_key(&(a, c))
        {
            return Ok(false);
        }
        let (Val::Const { ci: ca, .. }, Val::Const { ci: cc, .. }) =
            (self.vals[a as usize], self.vals[c as usize])
        else {
            return Ok(false);
        };
        if ca == cc
            || !matches!(self.const_view(ca)?.delta(), Some((2, _)))
            || !matches!(self.const_view(cc)?.delta(), Some((2, _)))
        {
            return Ok(false);
        }
        let saved = self.bounds;
        let start = self.argument_steps();
        let end = start.saturating_add(ARGS_BUDGET).min(saved.arguments);
        for (right, allowance) in [(true, start.saturating_add(ARGS_BUDGET / 2)), (false, end)] {
            let depth = self.binders.len();
            self.limit_arguments(allowance.min(end));
            let result = (|| {
                let selected = if right { c } else { a };
                let Val::Const { spine, .. } = self.vals[selected as usize] else {
                    return Ok(false);
                };
                let n = u64::from(self.cells.get(spine).len);
                if n > self.limit.saturating_sub(self.steps) {
                    return Ok(false);
                }
                for _ in 0..n {
                    self.step()?;
                }
                let Val::Const {
                    ci: selected_ci, ..
                } = self.vals[selected as usize]
                else {
                    return Ok(false);
                };
                // Self-delegation is another positive delta reduction, not
                // evidence about the other side. Preflight further spines
                // against the same finite allowance. A cached delta charges a
                // step; an uncached delta can reuse a cached WHNF. No new
                // checkedness is inferred by this scheduling loop.
                // Progress invariant: a committed abbreviation's closed body
                // refers only to its strict prior declaration frontier. Its
                // evaluation under the empty environment, including validated
                // generated reductions and universe substitution, cannot
                // introduce the abbreviation itself. Thus a bare selected
                // head leaves this loop after unfolding; returning that head
                // requires a nonempty input spine, which we charge below.
                let mut exposed = self.unfold_value(selected)?;
                while exposed != selected {
                    let Val::Const { ci, spine, .. } = self.vals[exposed as usize] else {
                        break;
                    };
                    if ci != selected_ci {
                        break;
                    }
                    let n = u64::from(self.cells.get(spine).len);
                    if n > self.limit.saturating_sub(self.steps) {
                        return Ok(false);
                    }
                    for _ in 0..n {
                        self.step()?;
                    }
                    let next = self.unfold_value(exposed)?;
                    if next == exposed {
                        break;
                    }
                    exposed = next;
                }
                if right {
                    self.defeq(a, exposed)
                } else {
                    self.defeq(exposed, c)
                }
            })();
            self.restore_bounds(saved);
            self.binders.truncate(depth);
            // Preserve detected exhaustion and mandatory failures before the
            // existing post-probe boundary check; neither permits a verdict.
            match &result {
                Err(KErr::Resource(_) | KErr::LiteralArithmetic | KErr::StepLimit) => {}
                Err(KErr::Abort) if self.steps > self.limit => {}
                _ if self.exhausted()? => return step_limit(),
                _ => {}
            }
            match result {
                Ok(true) => return Ok(true),
                Ok(false) | Err(KErr::Unsupported) => {}
                Err(KErr::Abort) if self.steps <= self.limit => {}
                Err(error) => return Err(error),
            }
            if self.argument_steps() >= end {
                break;
            }
        }
        self.remember_failed_argument_probe(a, c)?;
        Ok(false)
    }
    fn delta_of(&mut self, v: u32) -> R<Option<(u8, u32)>> {
        Ok(match self.vals[v as usize] {
            Val::Const { ci, .. } => self.const_view(ci)?.delta(),
            _ => None,
        })
    }
    // Cached reductions carry no checkedness.
    pub(in super::super) fn unfold_value(&mut self, v: u32) -> R<u32> {
        let Val::Const {
            ci,
            li,
            spine,
            reduction: cached,
        } = self.vals[v as usize]
        else {
            return no();
        };
        if self.vals.rows[v as usize].meta.moved() {
            return Err(ResourceError::Invariant.into());
        }
        if cached != NONE {
            // Meter a chain of cached reductions; flushes use existing blocks.
            self.step()?;
            return Ok(cached);
        }
        // Only completed positive reductions are installed. An unsupported
        // route, unmatched rule guard, exhausted allowance or resource error
        // cannot create a cached result. It remains a term, not an equality or
        // checked-inference certificate.
        let reduced = if let Some(sel) = self.derived_unfold(ci, li, spine)? {
            self.whnf_core(sel)?
        } else {
            let n = self.unfold(ci, li, spine)?;
            self.whnf_core(n)?
        };
        // Reduction may grow the graph. Reacquire this exact row by ID.
        if self.vals.rows[v as usize].meta.moved() {
            return Err(ResourceError::Invariant.into());
        }
        let Val::Const {
            reduction: delta, ..
        } = &mut self.vals[v as usize]
        else {
            return Err(ResourceError::Invariant.into());
        };
        *delta = reduced;
        Ok(reduced)
    }
}
