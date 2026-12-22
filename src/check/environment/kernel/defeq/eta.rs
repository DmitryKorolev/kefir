//! Function eta, structure eta and comparison of unit-like values.

use super::*;

impl<'e, 'w> Kernel<'e, 'w> {
    pub(in super::super) fn eta(&mut self, lam: u32, other: u32) -> R<bool> {
        if !matches!(
            self.vals[other as usize],
            Val::Local { .. } | Val::Const { .. } | Val::Lam(_) | Val::Proj { .. }
        ) {
            return Ok(false);
        }
        // As in Lean, the other side's eta-expansion carries its own binder
        // domain, which must equal the lambda's.
        let Some(t) = self.infer_value(other)? else {
            return Ok(false);
        };
        let w = self.whnf(t)?;
        if !matches!(
            self.vals[w as usize],
            Val::Pi(_) | Val::LamTy(_) | Val::Arrow { .. }
        ) {
            return Ok(false);
        }
        let d = self.binder_dom(lam)?;
        let od = self.binder_dom(w)?;
        if !self.defeq_types(d, od)? {
            return Ok(false);
        }
        let x = self.open_local(d)?;
        let r = (|| {
            let l = self.apply(lam, x)?;
            let o = self.apply(other, x)?;
            self.defeq(l, o)
        })();
        self.close_local();
        r
    }
    #[allow(
        clippy::let_and_return,
        reason = "test-only observer omitted from public source"
    )]
    pub(in super::super) fn struct_eta(&mut self, x: u32, ctor: u32) -> R<bool> {
        let Val::Const { ci, spine, .. } = self.vals[ctor as usize] else {
            return Ok(false);
        };
        let Some((family, _)) = self.const_view(ci)?.ctor() else {
            return Ok(false);
        };
        let fci = match self.const_by_canon.get(&family) {
            Some(&fci) => fci,
            None => {
                // Committed constructor metadata fixes the original family.
                // Its availability cannot depend on an earlier value having
                // loaded that family's attempt-local CInfo. Resolve it under
                // the same immutable frontier and retain ordinary admission.
                let Some(c) = self.env.constructor(
                    self.const_view(ci)?.name,
                    self.before.min(self.env.len()),
                    self.names,
                    self.b,
                )?
                else {
                    return Ok(false);
                };
                let fci = self.const_info(c.family)?;
                fci
            }
        };
        let Some(ind) = self.const_view(fci)?.ind() else {
            return Ok(false);
        };
        if !ind.permissions.has_eta() {
            return Ok(false);
        }
        let total = ind.nparams + ind.ctors.rule_slice(self.env)?[0].num_fields;
        let supplied = self.cells.get(spine).len;
        if supplied > total {
            return Ok(false);
        }
        let (Some(tx), Some(tc)) = (self.infer_value(x)?, self.infer_value(ctor)?) else {
            return Ok(false);
        };
        if !self.defeq_types(tx, tc)? {
            return Ok(false);
        }
        if supplied == total {
            return self.struct_eta_fields(x, ctor, tc, fci);
        }
        self.with_partial_eta(x, ctor, tc, total - supplied, fci, |k, x, ctor, ty| {
            k.struct_eta_fields(x, ctor, ty, fci)
        })
    }

    /// The operands have checked definitionally equal types. The constructor
    /// side owns the telescope and determines the exact number of new locals.
    /// The callback sees only the saturated pair under these scoped locals.
    pub(in super::super) fn with_partial_eta(
        &mut self,
        mut other: u32,
        mut ctor: u32,
        mut ty: u32,
        missing: u32,
        family: u32,
        compare: impl FnOnce(&mut Self, u32, u32, u32) -> R<bool>,
    ) -> R<bool> {
        let Val::Const { ci, li, spine, .. } = self.vals[ctor as usize] else {
            return Ok(false);
        };
        let original_arity = self.cells.get(spine).len;
        let start_depth = self.depth;
        let start_binders = self.binders.len();
        let result = (|| {
            for _ in 0..missing {
                self.enter()?;
                let pi = self.pi_like(ty)?;
                let domain = self.binder_dom(pi)?;
                let arg = self.open_local(domain)?;
                ty = self.instantiate(pi, arg)?;
                ctor = self.apply(ctor, arg)?;
                other = self.apply(other, arg)?;
            }
            if !matches!(self.vals[ctor as usize], Val::Const { ci: head, li: levels, spine,.. }
                if head == ci && levels == li
                    && self.cells.get(spine).len == original_arity + missing)
            {
                return Ok(false);
            }
            let ty = self.whnf(ty)?;
            if !matches!(self.vals[ty as usize], Val::Const { ci, .. } if ci == family) {
                return Ok(false);
            }
            compare(self, other, ctor, ty)
        })();
        while self.binders.len() > start_binders {
            self.close_local();
        }
        while self.depth > start_depth {
            self.leave();
        }
        result
    }

    fn struct_eta_fields(&mut self, x: u32, ctor: u32, tc: u32, fci: u32) -> R<bool> {
        let Val::Const { ci, li, spine, .. } = self.vals[ctor as usize] else {
            return Ok(false);
        };
        let Some(ind) = self.const_view(fci)?.ind() else {
            return Ok(false);
        };
        let nf = ind.ctors.rule_slice(self.env)?[0].num_fields;
        let Some(args) = self.spine_args_opt(spine)? else {
            return Ok(false);
        };
        let res = (|| {
            if nf == 0 {
                return Ok(true);
            }
            // Conversion's checked-term premise supplies field typing. Equal
            // parent types and earlier compared fields transport the actual
            // constructor domain to x's projection, including dependencies on
            // earlier proofs (by proof irrelevance). Classification alone is
            // never permission to compare an unchecked constructor.
            // Keep the existing restriction on projecting data from Prop.
            let mut typed = match self.prop_status(tc) {
                Ok(Some(false)) => true,
                Ok(_) | Err(KErr::Unsupported) => false,
                Err(error) => return Err(error),
            };
            let (mut fty, mut at) = (NONE, 0usize);
            for i in 0..nf {
                if typed {
                    let status = self.arg_is_proof(
                        &mut fty,
                        &mut at,
                        Err((ci, li)),
                        &args,
                        (ind.nparams + i) as usize,
                    );
                    match status {
                        Ok(Some(true)) => {
                            continue;
                        }
                        Ok(Some(false)) => {}
                        Ok(None) | Err(KErr::Unsupported) => typed = false,
                        Err(error) => return Err(error),
                    }
                }
                let p = self.proj(x, i, fci)?;
                if !self.defeq(p, args[(ind.nparams + i) as usize])? {
                    return Ok(false);
                }
            }
            Ok(true)
        })();
        self.scratch_finish(res, [args])
    }
    pub(super) fn renovation_eta(&mut self, a: u32, c: u32) -> R<bool> {
        if self.partial_recursor_eta(a, c)? || self.partial_recursor_eta(c, a)? {
            return Ok(true);
        }
        let (Some(ta), Some(tc)) = (self.infer_value(a)?, self.infer_value(c)?) else {
            return Ok(false);
        };
        let mut memo = Map::default();
        let mut reserved = 0;
        let result = self.renovation_unit_type(ta, &mut memo, &mut reserved);
        drop(memo);
        let released = self.b.release(reserved);
        match (result, released) {
            (_, Err(error)) => Err(error.into()),
            (Ok(true), Ok(())) => self.defeq(ta, tc),
            (result, Ok(())) => result,
        }
    }

    fn renovation_unit_type(
        &mut self,
        mut ty: u32,
        memo: &mut Map<(u32, u32), ()>,
        reserved: &mut u64,
    ) -> R<bool> {
        let start_depth = self.depth;
        let start_binders = self.binders.len();
        self.enter()?;
        let result = (|| {
            loop {
                ty = self.whnf(ty)?;
                if !matches!(
                    self.vals[ty as usize],
                    Val::Pi(_) | Val::LamTy(_) | Val::Arrow { .. }
                ) {
                    break;
                }
                self.enter()?;
                let domain = self.binder_dom(ty)?;
                let local = self.open_local(domain)?;
                ty = self.instantiate(ty, local)?;
            }
            let Val::Const { ci, li, spine, .. } = self.vals[ty as usize] else {
                return Ok(false);
            };
            let Some(ind) = self.const_view(ci)?.ind() else {
                return Ok(false);
            };
            if !ind.permissions.has_eta() || self.cells.get(spine).len != ind.nparams {
                return Ok(false);
            }
            let rule = ind.ctors.rule_slice(self.env)?[0];
            if rule.num_fields == 0 {
                return Ok(true);
            }
            // A parameter-free family is closed at its exact instance.
            // Otherwise use the immutable WHNF handle, including every
            // applied argument. No values are recycled in this query.
            // Keep the two key spaces disjoint even if handle limits grow.
            if ci == NONE {
                return no();
            }
            let key = if ind.nparams == 0 {
                (ci, li)
            } else {
                (NONE, ty)
            };
            self.b.charge_work(1)?;
            if memo.contains_key(&key) {
                return Ok(true);
            }
            let constructor = self.const_info(rule.constructor)?;
            let instance = self.rebind_instance(constructor, li)?;
            let mut telescope = self.const_type(constructor, instance)?;
            let args = self.spine_args(spine)?;
            let instantiated = (|| {
                for &p in &args {
                    let pi = self.pi_like(telescope)?;
                    telescope = self.instantiate(pi, p)?;
                }
                Ok(())
            })();
            self.scratch_finish(instantiated, [args])?;
            for index in 0..rule.num_fields {
                let pi = self.pi_like(telescope)?;
                let domain = self.binder_dom(pi)?;
                if self.prop_status(domain)? != Some(true)
                    && !self.renovation_unit_type(domain, memo, reserved)?
                {
                    return Ok(false);
                }
                if index + 1 < rule.num_fields {
                    self.enter()?;
                    let local = self.open_local(domain)?;
                    telescope = self.instantiate(pi, local)?;
                }
            }
            self.b.charge_work(1)?;
            map_put(self.b, reserved, memo, key, ())?;
            Ok(true)
        })();
        while self.binders.len() > start_binders {
            self.close_local();
        }
        while self.depth > start_depth {
            self.leave();
        }
        result
    }

    fn partial_recursor_eta(&mut self, other: u32, recursor: u32) -> R<bool> {
        let Val::Const { ci, li, spine, .. } = self.vals[recursor as usize] else {
            return Ok(false);
        };
        let Some(rec) = self.const_view(ci)?.rec() else {
            return Ok(false);
        };
        let supplied = self.cells.get(spine).len;
        let arity = rec
            .common
            .checked_add(rec.nidx)
            .and_then(|n| n.checked_add(1))
            .ok_or(ResourceError::Counter)?;
        if rec.rules.is_empty() || !(rec.k || rec.eta) || supplied >= arity {
            return Ok(false);
        }
        let (Some(mut ty), Some(other_type)) =
            (self.infer_value(recursor)?, self.infer_value(other)?)
        else {
            return Ok(false);
        };
        if !self.defeq(ty, other_type)? {
            return Ok(false);
        }
        let start_depth = self.depth;
        let start_binders = self.binders.len();
        let mut recursor = recursor;
        let mut other = other;
        let result = (|| {
            for _ in supplied..arity {
                self.enter()?;
                let pi = self.pi_like(ty)?;
                let domain = self.binder_dom(pi)?;
                let local = self.open_local(domain)?;
                ty = self.instantiate(pi, local)?;
                recursor = self.apply(recursor, local)?;
                other = self.apply(other, local)?;
            }
            let Val::Const {
                ci: head,
                li: instance,
                spine,
                ..
            } = self.vals[recursor as usize]
            else {
                return Ok(false);
            };
            if head != ci || instance != li || self.cells.get(spine).len != arity {
                return Ok(false);
            }
            let Some(reduced) = self.iota(ci, li, spine)? else {
                return Ok(false);
            };
            self.defeq(other, reduced)
        })();
        while self.binders.len() > start_binders {
            self.close_local();
        }
        while self.depth > start_depth {
            self.leave();
        }
        result
    }

    pub(super) fn unit_like(&mut self, a: u32, c: u32) -> R<bool> {
        let Some(ta) = self.infer_value(a)? else {
            return Ok(false);
        };
        let w = self.whnf(ta)?;
        let Val::Const { ci, .. } = self.vals[w as usize] else {
            return Ok(false);
        };
        let Some(ind) = self.const_view(ci)?.ind() else {
            return Ok(false);
        };
        if !ind.permissions.has_eta() || ind.ctors.rule_slice(self.env)?[0].num_fields != 0 {
            return Ok(false);
        }
        let Some(tc) = self.infer_value(c)? else {
            return Ok(false);
        };
        self.defeq_types(w, tc)
    }
}
