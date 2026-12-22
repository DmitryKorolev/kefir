//! Restricted witnesses used solely by an ordinary checked comparison.
use super::super::normalization::full::comparison::Evidence;
use super::*;

/// Context locals belong to the ordinary checker. A fresh local is the single
/// value-free Nat introduced by this independently checked witness attempt.
#[derive(Clone, Copy)]
enum BlockerRoot {
    Context,
    Binders,
    Fresh(u32),
}

impl Kernel<'_, '_> {
    fn data_family(&mut self, value: u32, family: u32, bare: bool) -> R<bool> {
        let Some(ty) = self.infer_value(value)? else {
            return Ok(false);
        };
        let ty = self.whnf(ty)?;
        let Val::Const { ci, spine, .. } = self.vals[ty as usize] else {
            return Ok(false);
        };
        if (bare && spine != 0) || self.const_view(ci)?.canon != family {
            return Ok(false);
        }
        let Some(sort) = self.infer_value(ty)? else {
            return Ok(false);
        };
        let level = self.sort_of(sort)?;
        Ok(self.levels.get(level, self.b)?.positive()
            == crate::syntax::levels::LevelPositive::Proven)
    }
    /// Select the earliest checked context entry denoting this value. A let can
    /// only refer back to an earlier declaration. The minimum is independent
    /// of hash-table iteration order.
    fn context_neutral(&mut self, value: u32) -> R<bool> {
        let Some(context) = self.checked_context else {
            return Ok(false);
        };
        if self.free_values.capacity() > 128 {
            return Ok(false);
        }
        self.steps_by(129)?;
        let first = self
            .free_values
            .iter()
            .filter_map(|(&id, &v)| (v == value).then_some(id))
            .min();
        match first {
            Some(id) => Ok(context.get(id, self.b)?.value().is_none()),
            None => Ok(false),
        }
    }
    pub(super) fn symbolic_bool_difference(
        &mut self,
        a: u32,
        b: u32,
        family: u32,
        fresh: u32,
    ) -> R<bool> {
        let Some(name) = self.env.natural_predicate_constructor(false) else {
            return Ok(false);
        };
        let bci = self.const_info(name)?;
        if !matches!(self.const_view(bci)?.ctor(), Some((f, _)) if f == family) {
            return Ok(false);
        }
        let (a, b) = (self.whnf(a)?, self.whnf(b)?);
        for (candidate, neutral) in [(a, b), (b, a)] {
            let Val::Const {
                ci,
                li: 0,
                spine: 0,
                ..
            } = self.vals[candidate as usize]
            else {
                continue;
            };
            if matches!(self.const_view(ci)?.ctor(),Some((f,_)) if f==family) {
                return self.rigid_blocker(neutral, 0, BlockerRoot::Fresh(fresh));
            }
        }
        Ok(false)
    }

    fn rigid_blocker(&mut self, mut n: u32, mut trim: u8, root: BlockerRoot) -> R<bool> {
        let Some((nat, _, _)) = self.nat_ctors()? else {
            return Ok(false);
        };
        let nat = self.const_view(nat)?.canon;
        let Some(boolean) = self.env.natural_predicate_constructor(false) else {
            return Ok(false);
        };
        let bci = self.const_info(boolean)?;
        let Some((boolean, _)) = self.const_view(bci)?.ctor() else {
            return Ok(false);
        };
        let links = match root {
            BlockerRoot::Context | BlockerRoot::Binders => 10,
            BlockerRoot::Fresh(_) => 1024,
        };
        for _ in 0..links {
            self.step()?;
            let wh = self.whnf(n)?;
            if let Val::Local { spine: 0, .. } = self.vals[wh as usize] {
                return Ok(trim == 0
                    && match root {
                        BlockerRoot::Context => self.context_neutral(wh)?,
                        BlockerRoot::Binders => self.binders.contains(&wh),
                        BlockerRoot::Fresh(local) => wh == local,
                    });
            }
            let Val::Const {
                ci, li, mut spine, ..
            } = self.vals[wh as usize]
            else {
                return Ok(false);
            };
            let Some(rec) = self.const_view(ci)?.rec() else {
                return Ok(false);
            };
            // `data_major` is derived only under the 3.2.0 profile; legacy
            // permissions never carry it, so the gate is profile-scoped as at
            // the other renovation call sites.
            let renovation = matches!(
                self.levels.profile(),
                crate::check::rules::RuleProfile::LeanExport320
            );
            if rec.k
                || renovation && matches!(root, BlockerRoot::Fresh(_)) && !rec.data_major
                || rec.eta
                || rec.rules.len() != 2
                || (rec.family != nat && rec.family != boolean)
                || self.const_view(ci)?.delta().is_some()
                || self.const_view(ci)?.quot().is_some()
            {
                return Ok(false);
            }
            if !matches!(root, BlockerRoot::Context)
                && (self.natop(ci)?.is_some() || self.natpred(ci)?.is_some())
            {
                return Ok(false);
            }
            for _ in 0..trim {
                self.step()?;
                spine = self.cells.get(spine).prev;
            }
            trim = 0;
            let k = rec
                .common
                .checked_add(rec.nidx)
                .and_then(|n| n.checked_add(1))
                .ok_or(ResourceError::Invariant)?;
            if self.cells.get(spine).len < k {
                return Ok(false);
            }
            while self.cells.get(spine).len > k {
                self.step()?;
                let p = self.cells.get(spine);
                if p.tag != 0 {
                    if !matches!(root, BlockerRoot::Fresh(_)) {
                        return Ok(false);
                    }
                    // A projection is stuck only on a rigid structure. Validate
                    // its actual prefix and field in this typed local context.
                    let st = *self.const_view(p.item)?;
                    if !st.ind().is_some_and(|i| i.structure_like()) {
                        return Ok(false);
                    }
                    let prefix = self.push(Val::Const {
                        ci,
                        li,
                        spine: p.prev,
                        reduction: NONE,
                    })?;
                    if !self.data_family(prefix, st.canon, false)? {
                        return Ok(false);
                    }
                    let Some(xt) = self.infer_value(prefix)? else {
                        return Ok(false);
                    };
                    let ft = self.proj_type(prefix, xt, p.tag - 1, p.item, true)?;
                    let Some(sort) = self.infer_value(ft)? else {
                        return Ok(false);
                    };
                    let level = self.sort_of(sort)?;
                    if self.levels.get(level, self.b)?.positive()
                        != crate::syntax::levels::LevelPositive::Proven
                    {
                        return Ok(false);
                    }
                }
                spine = p.prev;
            }
            // A checked recursor prefix before its major has Pi type, so it
            // cannot be a projection target. Validate the cell representation
            // before using the major: a projection's item is a constant-info
            // ID, while an application's item is a value ID.
            let major = self.cells.get(spine);
            while spine != 0 {
                self.step()?;
                let p = self.cells.get(spine);
                if p.tag != 0 {
                    return Ok(false);
                }
                spine = p.prev;
            }
            // Only an application cell carries a value id in its item.
            n = major.item;
            if !self.data_family(n, rec.family, true)? {
                return Ok(false);
            }
        }
        Ok(false)
    }
    fn rigid_applied_field(&mut self, e: ExprId) -> R<Option<(u32, u32, u32)>> {
        let v = self.eval(e, 0, 0)?;
        self.rigid_applied_field_value(v, BlockerRoot::Context)
    }

    fn rigid_applied_field_value(
        &mut self,
        v: u32,
        context: BlockerRoot,
    ) -> R<Option<(u32, u32, u32)>> {
        let w = self.whnf(v)?;
        let Val::Const { ci, li, spine, .. } = self.vals[w as usize] else {
            return Ok(None);
        };
        let a = self.cells.get(spine);
        if a.tag != 0 || a.prev == 0 {
            return Ok(None);
        }
        let p = self.cells.get(a.prev);
        if p.tag == 0 {
            return Ok(None);
        }
        let Some(ind) = self.const_view(p.item)?.ind() else {
            return Ok(None);
        };
        if !ind.nonrecursive
            || ind.nidx != 0
            || ind.ctors.len() != 1
            || p.tag > ind.ctors.rule_slice(self.env)?[0].num_fields
        {
            return Ok(None);
        }
        let src = self.push(Val::Const {
            ci,
            li,
            spine: p.prev,
            reduction: NONE,
        })?;
        let fam = self.const_view(p.item)?.canon;
        if !self.data_family(src, fam, false)? {
            return Ok(None);
        }
        if !self.rigid_blocker(w, 2, context)? {
            return Ok(None);
        }
        if matches!(context, BlockerRoot::Binders) {
            if !ind.permissions.has_projections() {
                return Ok(None);
            }
            let Some(ty) = self.infer_value(src)? else {
                return Ok(None);
            };
            let field = self.proj_type(src, ty, p.tag - 1, p.item, true)?;
            let pi = self.pi_like(field)?;
            let domain = self.binder_dom(pi)?;
            let result = self.instantiate(pi, a.item)?;
            let nat = self.nat_type()?;
            if !self.defeq(domain, nat)? || !self.defeq(result, nat)? {
                return Ok(None);
            }
        }
        Ok(Some((self.const_view(p.item)?.canon, p.tag, a.item)))
    }

    pub(super) fn contextual_applied_projection_difference(
        &mut self,
        left: u32,
        right: u32,
    ) -> R<bool> {
        let a = self.rigid_applied_field_value(left, BlockerRoot::Binders)?;
        let b = self.rigid_applied_field_value(right, BlockerRoot::Binders)?;
        match (a, b) {
            (Some((family_a, field_a, x)), Some((family_b, field_b, y))) => {
                if family_a != family_b || field_a != field_b {
                    return Ok(true);
                }
                self.unequal_value_offsets(x, y, false)
            }
            (Some(_), None) if matches!(self.vals[right as usize], Val::Const { .. }) => {
                self.rigid_blocker(right, 0, BlockerRoot::Binders)
            }
            (None, Some(_)) if matches!(self.vals[left as usize], Val::Const { .. }) => {
                self.rigid_blocker(left, 0, BlockerRoot::Binders)
            }
            _ => Ok(false),
        }
    }

    fn unequal_applied_fields(&mut self, left: ExprId, right: ExprId) -> R<bool> {
        let Some((a, i, x)) = self.rigid_applied_field(left)? else {
            return Ok(false);
        };
        let Some((c, j, y)) = self.rigid_applied_field(right)? else {
            return Ok(false);
        };
        let Some((nat, _, succ)) = self.nat_ctors()? else {
            return Ok(false);
        };
        for e in [left, right] {
            let ty = self.infer(e, 0, 0, true)?;
            let wh = self.whnf(ty)?;
            if !matches!(self.vals[wh as usize],Val::Const{ci,spine:0,li:0, .. } if ci==nat) {
                return Ok(false);
            }
        }
        let nat_fam = self.const_view(nat)?.canon;
        if !self.data_family(x, nat_fam, true)? || !self.data_family(y, nat_fam, true)? {
            return Ok(false);
        }
        if a != c || i != j {
            return Ok(true);
        }
        let (x, y) = (self.whnf(x)?, self.whnf(y)?);
        for (u, v) in [(x, y), (y, x)] {
            let Val::Local { id, spine: 0 } = self.vals[u as usize] else {
                continue;
            };
            let Val::Const {
                ci, li: 0, spine, ..
            } = self.vals[v as usize]
            else {
                continue;
            };
            if ci != succ || spine == 0 {
                continue;
            }
            let arg = self.cells.get(spine);
            if arg.tag != 0 || arg.prev != 0 {
                continue;
            }
            let t = self.whnf(arg.item)?;
            if matches!(self.vals[t as usize],Val::Local{id:other,spine:0} if id==other)
                && self.context_neutral(u)?
                && self.context_neutral(t)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
    fn partial_eta_field_difference(&mut self, other: ExprId, ctor: ExprId) -> R<bool> {
        let other = self.eval(other, 0, 0)?;
        let Val::Local { id, spine: 0 } = self.vals[other as usize] else {
            return Ok(false);
        };
        let ctor = self.eval(ctor, 0, 0)?;
        let Val::Const { ci, spine, .. } = self.vals[ctor as usize] else {
            return Ok(false);
        };
        let Some(constructor) = self.env.constructor(
            self.const_view(ci)?.name,
            self.before.min(self.env.len()),
            self.names,
            self.b,
        )?
        else {
            return Ok(false);
        };
        let family = self.const_info(constructor.family)?;
        let Some(ind) = self.const_view(family)?.ind() else {
            return Ok(false);
        };
        if !ind.permissions.has_eta() || constructor.index != 0 {
            return Ok(false);
        }
        let parameters = ind.nparams;
        let arity = ind.ctors.rule_slice(self.env)?[0].num_fields + parameters;
        let supplied = self.cells.get(spine).len;
        if supplied >= arity {
            return Ok(false);
        }
        let (Some(other_type), Some(ctor_type)) =
            (self.infer_value(other)?, self.infer_value(ctor)?)
        else {
            return Ok(false);
        };
        if !self.defeq(other_type, ctor_type)? {
            return Ok(false);
        }
        let established = self.binders.len();
        self.with_partial_eta(
            other,
            ctor,
            ctor_type,
            arity - supplied,
            family,
            |k, other, _, result_type| {
                // A projected field can have a data type even when the parent
                // family is in Prop. Inference of the projection alone does
                // not license a negative witness in that case.
                let Some(sort) = k.infer_value(result_type)? else {
                    return Ok(false);
                };
                let sort = k.sort_of(sort)?;
                if k.levels.get(sort, k.b)?.positive()
                    != crate::syntax::levels::LevelPositive::Proven
                {
                    return Ok(false);
                }
                for position in supplied.max(parameters)..arity {
                    // Saturation appends the locals in constructor order. A
                    // newly supplied field is the exact local for that position.
                    // Its projection from the other operand stays stuck at a
                    // different value-free head.
                    k.step()?;
                    let argument = k.binders[established + (position - supplied) as usize];
                    let field = position - parameters;
                    let projection = k.proj(other, field, family)?;
                    let Val::Local { id: head, spine } = k.vals[projection as usize] else {
                        continue;
                    };
                    let tail = k.cells.get(spine);
                    if head != id || tail.item != family || tail.tag != field + 1 {
                        continue;
                    }
                    let Some(ty) = k.infer_value(argument)? else {
                        continue;
                    };
                    let ty = k.whnf(ty)?;
                    let Val::Const { ci, spine: 0, .. } = k.vals[ty as usize] else {
                        continue;
                    };
                    let view = *k.const_view(ci)?;
                    if !view
                        .ind()
                        .is_some_and(|ind| ind.ctors.len() >= 2 && !ind.permissions.has_eta())
                        || !k.data_family(argument, view.canon, true)?
                        || !k.data_family(projection, view.canon, true)?
                    {
                        continue;
                    }
                    let Some(projection_ty) = k.infer_value(projection)? else {
                        continue;
                    };
                    if k.defeq(ty, projection_ty)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            },
        )
    }

    fn unequal_offsets(&mut self, left: ExprId, right: ExprId) -> R<bool> {
        let a = self.eval(left, 0, 0)?;
        let c = self.eval(right, 0, 0)?;
        self.unequal_value_offsets(a, c, true)
    }

    pub(super) fn unequal_value_offsets(&mut self, a: u32, c: u32, projections: bool) -> R<bool> {
        let (a, m) = self.expose_natural_successors(a, projections)?;
        let (c, n) = self.expose_natural_successors(c, projections)?;
        if m == n || projections && m.min(n) == 0 {
            return Ok(false);
        }
        let (a, c) = (self.whnf_core(a)?, self.whnf_core(c)?);
        if !projections
            && a == c
            && matches!(self.vals[a as usize], Val::Local { spine: 0, .. })
            && self.binders.contains(&a)
        {
            return Ok(true);
        }
        if m == 0 || n == 0 {
            return Ok(false);
        }
        let (
            Val::Const {
                ci: x,
                li: lx,
                spine: 0,
                ..
            },
            Val::Const {
                ci: y,
                li: ly,
                spine: 0,
                ..
            },
        ) = (self.vals[a as usize], self.vals[c as usize])
        else {
            return Ok(false);
        };
        Ok(x == y && self.same_levels(lx, ly)?)
    }
}

/// Negative witness for the completed local-versus-partial-constructor route.
#[allow(clippy::too_many_arguments)]
pub(in crate::check::environment) fn partial_eta_difference(
    environment: &Environment,
    other: ExprId,
    ctor: ExprId,
    scope: &Scope<'_>,
    locals: &LocalContext,
    incoming: crate::resource::ReductionPath,
    names: &Names,
    exprs: &Expressions,
    levels: &mut Levels,
    budget: &mut Budget,
    lane: &mut super::Lane,
) -> Result<bool, super::super::normalization::HeadError> {
    if scope.mode != Mode::Safe || scope.formation.is_some() {
        return Ok(false);
    }
    let ExprKind::Free(id) = exprs.get(other, budget)?.kind(exprs, levels, budget)? else {
        return Ok(false);
    };
    if locals.get(id, budget)?.value().is_some() {
        return Ok(false);
    }
    let allowance = 4096;
    match incoming.after_height(allowance) {
        Ok(_) => {}
        Err(ResourceError::ReductionPath) => return Ok(false),
        Err(error) => return Err(error.into()),
    }
    environment.check_scope(
        scope.before,
        scope.formation,
        scope.expression_end,
        scope.level_end,
    )?;
    let mut k = Kernel::new_in(environment, names, exprs, levels, budget, scope, lane);
    k.checked_context = Some(locals);
    let result = (|| {
        k.init()?;
        k.limit_total(k.steps.saturating_add(u64::from(allowance)));
        k.partial_eta_field_difference(other, ctor)
    })();
    let steps = k.steps - k.charged;
    let reserved = k.reserved;
    k.retire_into(&mut lane.arena);
    drop(k);
    let charge = budget.charge_work(steps);
    let release = budget.release(reserved);
    let (complete, _) = finish_attempt(
        result.as_ref().map(|_| ()).map_err(|e| *e),
        charge,
        release,
        false,
    )?;
    Ok(complete && matches!(result, Ok(true)))
}

/// Both operands are checked in the supplied context. Unfinished exposures and
/// failures in an inner comparison cannot certify inequality. Retire the local
/// graph and settle its ledger before returning a completed witness.
#[allow(clippy::too_many_arguments)]
pub(in crate::check::environment) fn different(
    environment: &Environment,
    left: ExprId,
    right: ExprId,
    scope: &Scope<'_>,
    locals: &LocalContext,
    incoming: crate::resource::ReductionPath,
    names: &Names,
    exprs: &Expressions,
    levels: &mut Levels,
    budget: &mut Budget,
    lane: &mut super::Lane,
) -> Result<Option<Evidence>, super::super::normalization::HeadError> {
    if scope.mode != Mode::Safe || scope.formation.is_some() || !scope.parameters.is_empty() {
        return Ok(None);
    }
    let first = exprs.get(left, budget)?;
    let open = first.has_free();
    if !matches!(first.kind(exprs, levels, budget)?, ExprKind::App(..)) {
        return Ok(None);
    }
    let second = exprs.get(right, budget)?;
    if second.has_free() != open
        || !matches!(second.kind(exprs, levels, budget)?, ExprKind::App(..))
    {
        return Ok(None);
    }
    // Reserve room on the ordinary prefix for the whole independent witness.
    // The new graph meters its own operations, including lookup on reuse.
    let allowance = if open { 32768 } else { 4096 };
    match incoming.after_height(allowance) {
        Ok(_) => {}
        Err(ResourceError::ReductionPath) => return Ok(None),
        Err(error) => return Err(error.into()),
    }
    environment.check_scope(
        scope.before,
        scope.formation,
        scope.expression_end,
        scope.level_end,
    )?;
    let mut k = Kernel::new_in(environment, names, exprs, levels, budget, scope, lane);
    k.checked_context = open.then_some(locals);
    k.neutral_head_only = open;
    let result = (|| {
        k.init()?;
        k.limit_total(k.steps.saturating_add(u64::from(allowance)));
        if open {
            k.unequal_applied_fields(left, right)
        } else {
            k.unequal_offsets(left, right)
        }
    })();
    let steps = k.steps - k.charged;
    let reserved = k.reserved;
    k.retire_into(&mut lane.arena);
    drop(k);
    let charge = budget.charge_work(steps);
    let release = budget.release(reserved);
    let (complete, _) = finish_attempt(
        result.as_ref().map(|_| ()).map_err(|e| *e),
        charge,
        release,
        false,
    )?;
    Ok((complete && matches!(result, Ok(true))).then_some(if open {
        Evidence::RigidArguments
    } else {
        Evidence::Natural
    }))
}
