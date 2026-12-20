//! Positive definitional comparison of evaluated terms.

use super::*;

mod arguments;
mod congruence;
mod delta;
mod eta;
mod nat;
mod syntax;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Compared {
    Terms,
    NonProof,
    Types,
}

/// The weak core of this forced value is itself, and no natural-number
/// rewrite applies in this mode. The remaining head action is delta.
#[derive(Clone, Copy)]
pub(super) struct CoreHead {
    pub(super) priority: Option<(u8, u32)>,
}

impl<'e, 'w> Kernel<'e, 'w> {
    /// Attempt-local scheduling only. Full ordered value IDs name the same
    /// operands in this graph. A hit skips an optional argument probe and
    /// continues ordinary comparison. No entry establishes inequality.
    fn remember_failed_argument_probe(&mut self, a: u32, c: u32) -> R<()> {
        if self.args_fail.len() < MAX_FAILED_ARGUMENT_PROBES {
            map_put(self.b, &mut self.reserved, &mut self.args_fail, (a, c), ())?;
        }
        Ok(())
    }

    // Only a pair of forced values can own a direct receipt. A forced
    // value never becomes a suspension again. Its ordinary identity and
    // the completed yes answer survive the same graph transitions.
    #[inline(always)]
    fn pair_state(&self, a: u32, c: u32) -> PairState {
        self.vals.rows[a.max(c) as usize].meta.pair(a.min(c))
    }

    #[inline(always)]
    fn remember_forced(&mut self, key: (u32, u32)) -> R<()> {
        debug_assert!(key.0 < key.1);
        if self.vals.rows[key.1 as usize].meta.record_pair(key.0) {
            return Ok(());
        }
        self.eq_ok.insert(key, (), self.b, &mut self.reserved)
    }

    pub(super) fn defeq(&mut self, a: u32, c: u32) -> R<bool> {
        self.defeq_with(a, c, Compared::Terms)
    }
    /// Each operand is a type, so its own type reduces to a sort.
    /// Sorts inhabit successor universes and cannot be propositions.
    pub(super) fn defeq_types(&mut self, a: u32, c: u32) -> R<bool> {
        self.defeq_with(a, c, Compared::Types)
    }
    /// Reduction preserves the typing information supplied by the caller.
    /// Only general term comparisons need to test for proof irrelevance.
    pub(super) fn defeq_with(&mut self, a: u32, c: u32, mode: Compared) -> R<bool> {
        if a == c {
            return Ok(true);
        }
        self.enter()?;
        let r = self.defeq_inner(a, c, mode);
        self.leave();
        r
    }
    fn defeq_inner(&mut self, a: u32, c: u32, mode: Compared) -> R<bool> {
        if let (
            Val::Delayed {
                e: e1,
                env: v1,
                li: l1,
            },
            Val::Delayed {
                e: e2,
                env: v2,
                li: l2,
            },
        ) = (self.vals[a as usize], self.vals[c as usize])
            && e1 == e2
            && l1 == l2
        {
            // These original delayed values keep their denotation when forced.
            // Reuse only completed equality in this exact scoped graph:
            // congruence's early return must not bypass positive pair reuse.
            let key = (a.min(c), a.max(c));
            if self.eq_ok.contains(&key) {
                return Ok(true);
            }
            let r = self.exprs.get(e1, self.b)?.loose_range();
            let mask = self.source_support(e1)?;
            if self.env_congruent(v1, v2, r, mask)? {
                // Keep useful forced-pair entries: early congruence may fill
                // a vacant bucket, but must not displace an existing fact.
                if self.eq_ok.bucket_vacant(&key) {
                    self.vals.rows[key.1 as usize].meta.delayed_spill(key.0);
                    self.eq_ok.insert(key, (), self.b, &mut self.reserved)?;
                }
                return Ok(true);
            }
        }
        if let (
            Val::Delayed {
                e: e1,
                env: v1,
                li: l1,
            },
            Val::Delayed {
                e: e2,
                env: v2,
                li: l2,
            },
        ) = (self.vals[a as usize], self.vals[c as usize])
            && e1 != e2
            && self.syn_bounded(e1, v1, l1, e2, v2, l2)?
        {
            return Ok(true);
        }
        let a = self.force(a)?;
        let c = self.force(c)?;
        if a == c {
            return Ok(true);
        }
        let key = if a < c { (a, c) } else { (c, a) };
        // If neither argument forwarded, neither force could have
        // changed this owner's state. A fresh representable forced
        // pair has never overflowed. Delayed pairs were checked above.
        let state = self.pair_state(a, c);

        if state == PairState::Confirmed || (state == PairState::Spill && self.eq_ok.contains(&key))
        {
            return Ok(true);
        }
        let mut r = match self.quick(a, c)? {
            Some(equal) => equal,
            None => self.defeq_slow(a, c, mode)?,
        };
        if !r
            && matches!(
                self.levels.profile(),
                crate::check::rules::RuleProfile::LeanExport320
            )
        {
            r = self.renovation_eta(a, c)?;
        }
        if r {
            self.remember_forced(key)?;
        }
        Ok(r)
    }
    /// Read an already available view. A retained graph may only have a
    /// stable slot. Let the ordinary route reload it when actually demanded.
    #[inline(always)]
    fn core_head(&self, v: u32, mode: Compared) -> Option<CoreHead> {
        match self.vals[v as usize] {
            Val::Const { ci, spine, .. } => {
                let view = if self.constant_epoch == 1 {
                    ci
                } else {
                    let slot = self.constant_slots.get(ci as usize)?;
                    if slot.epoch != self.constant_epoch {
                        return None;
                    }
                    slot.view
                };
                let info = self.consts.get(view as usize)?;
                if info.rec.is_some() || info.quot.is_some() {
                    return None;
                }
                if mode != Compared::Types {
                    // Never classify an unknown natural operator by probing it
                    // before proof irrelevance. Only prior negative facts suffice.
                    match self.cells.get(spine).len {
                        1 if self.nat_ctors.is_none_or(|(_, _, succ)| ci == succ) => return None,
                        2 if info.params.is_empty() && (info.natop != 1 || info.natpred != 1) => {
                            return None;
                        }
                        _ => {}
                    }
                }
                Some(CoreHead {
                    priority: info.delta,
                })
            }
            Val::Local { .. }
            | Val::Sort(_)
            | Val::Nat(_)
            | Val::Arrow { .. }
            | Val::Lam(_)
            | Val::Pi(_)
            | Val::LamTy(_) => Some(CoreHead { priority: None }),
            _ => None,
        }
    }

    /// Keep both the charge and publication order of whnf_core. They affect
    /// graph retention even when neither value takes a reduction step.
    #[inline(always)]
    fn visit_core_head(&mut self, v: u32) -> R<()> {
        let known = self.core_result(v);
        if known == NONE {
            self.enter()?;
            self.leave();
            self.publish_core(v, v)?;
        } else {
            debug_assert_eq!(known, v);
        }
        Ok(())
    }

    // Callers have forced both IDs, ruled out identity and obtained no
    // decision from quick on these exact values (see defeq above).
    pub(super) fn defeq_slow(&mut self, a: u32, c: u32, mode: Compared) -> R<bool> {
        // A fully applied, committed inductive family has no head reduction.
        // Its parameters and indices are checked by the usual typed spine comparison.
        if mode == Compared::Types
            && let (
                Val::Const {
                    ci: x,
                    li: lx,
                    spine: sx,
                    ..
                },
                Val::Const {
                    ci: y,
                    li: ly,
                    spine: sy,
                    ..
                },
            ) = (self.vals[a as usize], self.vals[c as usize])
            && let Some(ind) = self.const_view(x)?.ind
            && Some(self.cells.get(sx).len) == ind.nparams.checked_add(ind.nidx)
            && self.cells.get(sy).len == self.cells.get(sx).len
            && x == y
            && self.same_levels(lx, ly)?
        {
            return self.same_spines(a, c);
        }
        // Both values are forced and quick did not decide. When neither
        // head can take a core or natural-number step (no recursor,
        // quotient, projection or natural operator), whnf_core, quick and
        // the recursor and projection congruences cannot change or decide
        // the pair: go to proof irrelevance and the first delta decision.
        let heads = self
            .core_head(a, mode)
            .and_then(|left| self.core_head(c, mode).map(|right| (left, right)));
        let (a, c) = if heads.is_some() {
            self.visit_core_head(a)?;
            self.visit_core_head(c)?;
            (a, c)
        } else {
            if self.try_recursor_congruence(a, c)? {
                return Ok(true);
            }
            let a = self.whnf_core(a)?;
            let c = self.whnf_core(c)?;
            if a == c {
                return Ok(true);
            }
            if let Some(r) = self.quick(a, c)? {
                return Ok(r);
            }
            if self.proj_structs(a, c)? {
                return Ok(true);
            }
            (a, c)
        };
        // Proof irrelevance before any unfolding.
        if mode == Compared::Terms
            && let Some(ta) = self.is_proof(a)?
            && let Some(tc) = self.infer_value(c)?
        {
            return self.defeq_types(ta, tc);
        }
        let offered = (a, c);
        let (a, c) = match self.lazy_delta_from(a, c, true, mode == Compared::Types, heads)? {
            Lazy::Decided(r) => return Ok(r),
            Lazy::Stuck(a, c) => (a, c),
        };
        self.finish_conversion(a, c, offered, mode)
    }

    /// Both operands have reached stuck heads. Projection, eta and
    /// proof-aware argument comparison have the same premises in both loops.
    pub(super) fn finish_conversion(
        &mut self,
        a: u32,
        c: u32,
        offered: (u32, u32),
        mode: Compared,
    ) -> R<bool> {
        if self.try_projection_congruence(a, c, offered)? {
            return Ok(true);
        }
        // Compare the selected fields (or neutral projections) before either
        // field unfolds on its own. If both normal forms are already cached,
        // reuse them below without an extra level of conversion.
        if matches!(self.vals[a as usize], Val::Proj { .. })
            && matches!(self.vals[c as usize], Val::Proj { .. })
            && (self.vals.rows[a as usize].meta.head() == NONE
                || self.vals.rows[c as usize].meta.head() == NONE)
            && let Some(wa) = self.expose_stuck_projection(a)?
            && let Some(wc) = self.expose_stuck_projection(c)?
        {
            return self.defeq_with(wa, wc, mode);
        }
        // Stuck projections reduce their structures fully before the
        // structural rules.
        if matches!(self.vals[a as usize], Val::Proj { .. })
            || matches!(self.vals[c as usize], Val::Proj { .. })
        {
            let (wa, wc) = (self.whnf(a)?, self.whnf(c)?);
            if wa != a || wc != c {
                return self.defeq_with(wa, wc, mode);
            }
        }
        // A string literal against anything else: compare its expansion.
        if let Val::Str(e) = self.vals[a as usize]
            && !matches!(self.vals[c as usize], Val::Str(_))
        {
            let x = self.expand_str(e)?;
            return self.defeq(x, c);
        }
        if let Val::Str(e) = self.vals[c as usize]
            && !matches!(self.vals[a as usize], Val::Str(_))
        {
            let x = self.expand_str(e)?;
            return self.defeq(a, x);
        }
        // Structural rules on weak head normal forms.
        let mut same_constructor_failed = false;
        match (self.vals[a as usize], self.vals[c as usize]) {
            #[allow(
                clippy::collapsible_match,
                reason = "a fallible guard would fall through to the later structural arms"
            )]
            (Val::Local { id: x, .. }, Val::Local { id: y, .. }) if x == y => {
                if self.same_spines(a, c)? {
                    return Ok(true);
                }
            }
            (Val::Const { ci: x, li: lx, .. }, Val::Const { ci: y, li: ly, .. })
                if x == y && self.same_levels(lx, ly)? =>
            {
                match self.spines(a, c, 0)? {
                    Some(true) => return Ok(true),
                    // One constructor with a visibly distinct non-proof
                    // field: structure eta would compare the same fields
                    // and unit-like equality needs none, so no later rule
                    // can succeed.
                    None if self.const_view(x)?.ctor.is_some() => return Ok(false),
                    // Arguments of one constructor compared without success
                    // structure eta in either direction would
                    // project back to these same field arguments and compare
                    // them again, with the same parameter pairs in its type
                    // premise, so skip it. This only removes an optional
                    // positive route; nothing negative is concluded.
                    Some(false) if self.const_view(x)?.ctor.is_some() => {
                        same_constructor_failed = true;
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        if mode == Compared::Types {
            // An inhabitant of a sort cannot have a function, Nat or structure type.
            return Ok(false);
        }
        if matches!(self.vals[a as usize], Val::Lam(_)) {
            return self.eta(a, c);
        }
        if matches!(self.vals[c as usize], Val::Lam(_)) {
            return self.eta(c, a);
        }
        if self.nat_succ(a, c)? || self.nat_succ(c, a)? {
            return Ok(true);
        }
        if !same_constructor_failed && (self.struct_eta(a, c)? || self.struct_eta(c, a)?) {
            return Ok(true);
        }
        self.unit_like(a, c)
    }
}
