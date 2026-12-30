//! Bounded negative witnesses in the fresh context of checked Pi types.
use super::*;

impl Kernel<'_, '_> {
    pub(super) fn neutral_projection_at_nat(&mut self, a: u32, b: u32, ty: u32) -> R<bool> {
        let Val::Const {
            ci,
            li: 0,
            spine: 0,
            ..
        } = self.vals[ty as usize]
        else {
            return Ok(false);
        };
        if self.nat_ctors()?.is_none_or(|(nat, _, _)| nat != ci) {
            return Ok(false);
        }
        match self.contextual_applied_projection_difference(a, b) {
            Err(KErr::Unsupported) => Ok(false),
            outcome => outcome,
        }
    }

    pub(super) fn contextual_difference(
        &mut self,
        mut a: u32,
        mut b: u32,
        mut ty: u32,
        allow_k: bool,
    ) -> R<bool> {
        let before = self.binders.len();
        let result = (|| {
            for depth in 0..=2 {
                if !matches!(
                    self.vals[ty as usize],
                    Val::Pi(_) | Val::LamTy(_) | Val::Arrow { .. }
                ) {
                    return self.contextual_value_difference(a, b, ty, true, allow_k);
                }
                if depth == 2 {
                    break;
                }
                let domain = self.binder_dom(ty)?;
                let local = self.open_local(domain)?;
                a = self.apply(a, local)?;
                b = self.apply(b, local)?;
                ty = self.instantiate(ty, local)?;
                let Some(sort) = self.infer_value(ty)? else {
                    return Ok(false);
                };
                let level = self.sort_of(sort)?;
                if self.levels.get(level, self.b)?.positive()
                    != crate::syntax::levels::LevelPositive::Proven
                {
                    return Ok(false);
                }
                ty = self.whnf(ty)?;
            }
            Ok(false)
        })();
        self.binders.truncate(before);
        result
    }

    /// A value-free binder remains a neutral head under ordinary application.
    /// Projection spines require the separate checked-field witness below.
    fn contextual_head(&mut self, value: u32) -> R<Option<u32>> {
        let Val::Local { id, mut spine } = self.vals[value as usize] else {
            return Ok(None);
        };
        let len = self.cells.get(spine).len;
        if len > 8 {
            return Ok(None);
        }
        self.steps_by(1 + self.binders.len() as u64 + u64::from(len))?;
        if !self.binders.iter().any(|&binder| {
            matches!(self.vals[binder as usize], Val::Local { id: local, spine: 0 } if local == id)
        }) {
            return Ok(None);
        }
        while spine != 0 {
            let cell = self.cells.get(spine);
            if cell.tag != 0 {
                return Ok(None);
            }
            spine = cell.prev;
        }
        Ok(Some(id))
    }

    // The checked result and every argument are Nat. The opaque body
    // cannot supply a reduction or a reason to skip any spine position.
    fn opaque_nat_difference(&mut self, a: u32, b: u32) -> R<bool> {
        use crate::check::environment::normalization::full::comparison::intrinsic_candidate;
        let (
            Val::Const { ci, li: 0, .. },
            Val::Const {
                ci: other, li: 0, ..
            },
        ) = (self.vals[a as usize], self.vals[b as usize])
        else {
            return Ok(false);
        };
        if ci != other
            || !matches!(
                self.levels.profile(),
                crate::check::rules::RuleProfile::LeanExport320
            )
        {
            return Ok(false);
        }
        let name = self.const_view(ci)?.name;
        let Some(sig) = self.env.lookup(name, self.before, self.names, self.b)? else {
            return Ok(false);
        };
        if sig.kind != StoredKind::Ordinary(Kind::Opaque)
            || sig.safety != Safety::Safe
            || !sig.parameters.is_empty()
            || intrinsic_candidate(name, self.names, self.b)?
        {
            return Ok(false);
        }
        let TypeSource::Original(mut ty) = sig.ty else {
            return Ok(false);
        };
        let (l, r) = (self.witness_application(a)?, self.witness_application(b)?);
        if l.len != r.len || l.len == 0 {
            return Ok(false);
        }
        let Some((nat, _, _)) = self.nat_ctors()? else {
            return Ok(false);
        };
        let canon = self.const_view(nat)?.canon;
        for i in 0..=l.len {
            let arg = if i == l.len {
                ty
            } else {
                let ExprKind::Pi(_, d, body, _) =
                    self.exprs
                        .get(ty, self.b)?
                        .kind(self.exprs, self.levels, self.b)?
                else {
                    return Ok(false);
                };
                ty = body;
                d
            };
            let ExprKind::Constant(n, []) =
                self.exprs
                    .get(arg, self.b)?
                    .kind(self.exprs, self.levels, self.b)?
            else {
                return Ok(false);
            };
            if self.names.summary(n, self.b)?.canonical != canon {
                return Ok(false);
            }
        }
        for i in 0..l.len {
            if l.args[i] == r.args[i] {
                continue;
            }
            let (x, y) = (self.whnf(l.args[i])?, self.whnf(r.args[i])?);
            match (self.vals[x as usize], self.vals[y as usize]) {
                (Val::Nat(m), Val::Nat(n)) => {
                    self.observe_pair(m, n)?;
                    if !nat_eq(&self.nats[m as usize], &self.nats[n as usize], self.b)? {
                        return Ok(true);
                    }
                }
                (Val::Local { id: m, spine: 0 }, Val::Local { id: n, spine: 0 }) if m != n => {
                    self.steps_by(2 * self.binders.len() as u64)?;
                    if self.binders.contains(&x) && self.binders.contains(&y) {
                        return Ok(true);
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    fn contextual_value_difference(
        &mut self,
        a: u32,
        b: u32,
        ty: u32,
        check_spine: bool,
        allow_k: bool,
    ) -> R<bool> {
        let known_nat = if let Val::Const {
            ci,
            li: 0,
            spine: 0,
            reduction: NONE,
        } = self.vals[ty as usize]
        {
            self.nat_ctors()?.is_some_and(|(nat, _, _)| nat == ci)
        } else {
            false
        };
        if self.refute_body {
            // Rejection inside theorem inference uses only two distinct bare
            // binders at a fully applied, positive, non-eta data family.
            let (a, b) = (self.whnf(a)?, self.whnf(b)?);
            if a == b
                || !self.binders.contains(&a)
                || !self.binders.contains(&b)
                || !matches!(self.vals[ty as usize], Val::Const { .. })
            {
                return Ok(false);
            }
            let app = self.witness_application(ty)?;
            let Some(ind) = self.const_view(app.ci)?.ind() else {
                return Ok(false);
            };
            return Ok(
                !ind.permissions.has_eta() && app.len == ind.nparams as usize + ind.nidx as usize
            );
        }
        if known_nat && self.unequal_value_offsets(a, b, false)? {
            return Ok(true);
        }
        let (a, b) = (self.whnf(a)?, self.whnf(b)?);
        if known_nat {
            match self.contextual_applied_projection_difference(a, b) {
                Ok(true) => return Ok(true),
                Ok(false) | Err(KErr::Unsupported) => (),
                Err(error) => return Err(error),
            }
        }
        if a == b {
            return Ok(false);
        }
        if known_nat && self.opaque_nat_difference(a, b)? {
            return Ok(true);
        }
        let (a_head, b_head) = (self.contextual_head(a)?, self.contextual_head(b)?);
        if self.binders.contains(&ty) {
            return match (a_head, b_head) {
                (Some(x), Some(y)) => self.contextual_local_pair(a, b, x, y, check_spine),
                (Some(_), None) => self.contextual_stuck_eliminator(b, allow_k),
                (None, Some(_)) => self.contextual_stuck_eliminator(a, allow_k),
                (None, None) => Ok(false),
            };
        }
        if !matches!(self.vals[ty as usize], Val::Const { .. }) {
            return Ok(false);
        }
        let application = self.witness_application(ty)?;
        let family = *self.const_view(application.ci)?;
        if family.quot() == Some(QuotientRole::Type) && application.len == 2 {
            if a_head.is_none() && b_head.is_none() {
                return Ok(false);
            }
            if let (Some(x), Some(y)) = (a_head, b_head) {
                return self.contextual_local_pair(a, b, x, y, check_spine);
            }
            let other = if a_head.is_some() { b } else { a };
            if !matches!(self.vals[other as usize], Val::Const { .. }) {
                return Ok(false);
            }
            let other = self.witness_application(other)?;
            return Ok(other.len == 3
                && self.const_view(other.ci)?.quot() == Some(QuotientRole::Constructor));
        }
        let Some(ind) = family.ind() else {
            return Ok(false);
        };
        let arity = ind
            .nparams
            .checked_add(ind.nidx)
            .ok_or(ResourceError::Counter)?;
        if application.len != arity as usize {
            return Ok(false);
        }
        if ind.permissions.has_eta() {
            if !ind.permissions.has_projections() || a_head.is_none() && b_head.is_none() {
                return Ok(false);
            }
            return self.contextual_projection_difference(
                a,
                b,
                ty,
                application.ci,
                ind.ctors.rule_slice(self.env)?[0].num_fields,
                (a_head, b_head),
            );
        }
        if let (Some(x), Some(y)) = (a_head, b_head) {
            return self.contextual_local_pair(a, b, x, y, check_spine);
        }
        let left_ctor = self.contextual_constructor(a, family.canon, ind)?;
        let right_ctor = self.contextual_constructor(b, family.canon, ind)?;
        if let (Some(left), Some(right)) = (left_ctor, right_ctor) {
            return Ok(left != right);
        }
        if a_head.is_some() && right_ctor.is_some() || b_head.is_some() && left_ctor.is_some() {
            return Ok(true);
        }
        if a_head.is_some() || left_ctor.is_some() || self.contextual_nat(a, application.ci)? {
            return self.contextual_stuck_eliminator(b, allow_k);
        }
        if b_head.is_some() || right_ctor.is_some() || self.contextual_nat(b, application.ci)? {
            return self.contextual_stuck_eliminator(a, allow_k);
        }
        Ok(false)
    }

    pub(super) fn contextual_constructor(
        &mut self,
        value: u32,
        family: u32,
        ind: Ind,
    ) -> R<Option<u32>> {
        if !matches!(self.vals[value as usize], Val::Const { .. }) {
            return Ok(None);
        }
        let value = self.witness_application(value)?;
        let Some((of, index)) = self.const_view(value.ci)?.ctor() else {
            return Ok(None);
        };
        if of != family {
            return Ok(None);
        }
        let rule = ind
            .ctors
            .rule_slice(self.env)?
            .get(index as usize)
            .ok_or(ResourceError::Invariant)?;
        let arity = ind
            .nparams
            .checked_add(rule.num_fields)
            .ok_or(ResourceError::Counter)?;
        Ok((value.len == arity as usize).then_some(index))
    }

    fn contextual_nat(&mut self, value: u32, family: u32) -> R<bool> {
        Ok(matches!(self.vals[value as usize], Val::Nat(_))
            && self.nat_ctors()?.is_some_and(|(nat, _, _)| nat == family))
    }

    fn contextual_local_pair(
        &mut self,
        a: u32,
        b: u32,
        left_head: u32,
        right_head: u32,
        check_spine: bool,
    ) -> R<bool> {
        if left_head != right_head {
            return Ok(true);
        }
        if !check_spine {
            return Ok(false);
        }
        let (Val::Local { spine: left, .. }, Val::Local { spine: right, .. }) =
            (self.vals[a as usize], self.vals[b as usize])
        else {
            return Err(ResourceError::Invariant.into());
        };
        if self.cells.get(left).len != self.cells.get(right).len {
            return Ok(false);
        }
        let left_args = self.spine_args(left)?;
        let result = (|| {
            let right_args = self.spine_args(right)?;
            let result =
                self.contextual_spines(self.locals[left_head as usize], &left_args, &right_args);
            self.scratch_finish(result, [right_args])
        })();
        self.scratch_finish(result, [left_args])
    }

    fn contextual_spines(&mut self, ty: u32, left: &[u32], right: &[u32]) -> R<bool> {
        let (mut ta, mut tb) = (ty, ty);
        for (&a, &b) in left.iter().zip(right) {
            let (pa, pb) = (self.pi_like(ta)?, self.pi_like(tb)?);
            let (da, db) = (self.binder_dom(pa)?, self.binder_dom(pb)?);
            if a != b
                && self.defeq(da, db)?
                && let Some(sort) = self.infer_value(da)?
            {
                let level = self.sort_of(sort)?;
                if self.levels.get(level, self.b)?.positive()
                    == crate::syntax::levels::LevelPositive::Proven
                {
                    let ty = self.whnf(da)?;
                    if self.contextual_value_difference(a, b, ty, false, false)? {
                        return Ok(true);
                    }
                }
            }
            ta = self.instantiate(pa, a)?;
            tb = self.instantiate(pb, b)?;
        }
        Ok(false)
    }

    pub(in super::super) fn blocked_sort(&mut self, value: u32) -> R<bool> {
        let value = self.whnf(value)?;
        let Val::Const { ci, .. } = self.vals[value as usize] else {
            return Ok(false);
        };
        let Some(rec) = self.const_view(ci)?.rec() else {
            return Ok(false);
        };
        if !rec.k
            || self.witness_application(value)?.len != rec.common as usize + rec.nidx as usize + 1
        {
            return Ok(false);
        }
        self.contextual_stuck_eliminator(value, true)
    }

    fn contextual_stuck_eliminator(&mut self, value: u32, allow_k: bool) -> R<bool> {
        let Val::Const { ci, .. } = self.vals[value as usize] else {
            return Ok(false);
        };
        let view = *self.const_view(ci)?;
        let (major_index, recursor) = if view.quot() == Some(QuotientRole::Lift) {
            (5, None)
        } else if let Some(rec) = view.rec()
            && !rec.eta
            && ((!rec.k && rec.data_major && !rec.rules.is_empty())
                || (allow_k
                    && rec.k
                    && rec.rules.len() == 1
                    && rec.rules.rule_slice(self.env)?[0].num_fields == 0))
        {
            let slot = rec
                .common
                .checked_add(rec.nidx)
                .ok_or(ResourceError::Counter)?;
            (slot as usize, Some(rec))
        } else {
            return Ok(false);
        };
        let application = self.witness_application(value)?;
        let Some(&major) = application.args[..application.len].get(major_index) else {
            return Ok(false);
        };
        let major = self.whnf(major)?;
        if !self.binders.contains(&major)
            && !(self.refute_body && self.contextual_head(major)?.is_some())
        {
            return Ok(false);
        }
        let Some(ty) = self.infer_value(major)? else {
            return Ok(false);
        };
        let ty = self.whnf(ty)?;
        if !matches!(self.vals[ty as usize], Val::Const { .. }) {
            return Ok(false);
        }
        let app = self.witness_application(ty)?;
        let view = *self.const_view(app.ci)?;
        if let Some(rec) = recursor {
            let Some(ind) = view.ind() else {
                return Ok(false);
            };
            let arity = ind
                .nparams
                .checked_add(ind.nidx)
                .ok_or(ResourceError::Counter)?;
            if view.canon != rec.family || app.len != arity as usize {
                return Ok(false);
            }
        } else if app.len != 2 || view.quot() != Some(QuotientRole::Type) {
            return Ok(false);
        }
        let Some(sort) = self.infer_value(ty)? else {
            return Ok(false);
        };
        let level = self.sort_of(sort)?;
        if let Some(rec) = recursor
            && rec.k
        {
            if self.levels.get(level, self.b)?.zero() != LevelZero::Zero {
                return Ok(false);
            }
            let Some(candidate) = self.k_candidate(major, rec)? else {
                return Ok(false);
            };
            return self.distinct_argument_types(
                candidate.constructor_type,
                candidate.major_type,
                false,
            );
        }
        Ok(self.levels.get(level, self.b)?.positive()
            == crate::syntax::levels::LevelPositive::Proven)
    }

    fn contextual_projection_difference(
        &mut self,
        a: u32,
        b: u32,
        ty: u32,
        family: u32,
        fields: u32,
        heads: (Option<u32>, Option<u32>),
    ) -> R<bool> {
        for field in 0..fields.min(8) {
            let left = self.proj_type(a, ty, field, family, true)?;
            let right = self.proj_type(b, ty, field, family, true)?;
            if !self.defeq(left, right)? {
                continue;
            }
            let Some(sort) = self.infer_value(left)? else {
                continue;
            };
            let level = self.sort_of(sort)?;
            if self.levels.get(level, self.b)?.positive()
                != crate::syntax::levels::LevelPositive::Proven
            {
                continue;
            }
            let left = self.whnf(left)?;
            if !matches!(self.vals[left as usize], Val::Const { .. }) {
                continue;
            }
            let app = self.witness_application(left)?;
            let Some(ind) = self.const_view(app.ci)?.ind() else {
                continue;
            };
            let arity = ind
                .nparams
                .checked_add(ind.nidx)
                .ok_or(ResourceError::Counter)?;
            if ind.permissions.has_eta() || app.len != arity as usize {
                continue;
            }
            let a = self.proj(a, field, family)?;
            let b = self.proj(b, field, family)?;
            let (a, b) = (self.whnf(a)?, self.whnf(b)?);
            let x = self.projected_contextual_head(a, field, family, heads.0)?;
            let y = self.projected_contextual_head(b, field, family, heads.1)?;
            if matches!((x, y), (Some(x), Some(y)) if x != y) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn projected_contextual_head(
        &mut self,
        value: u32,
        field: u32,
        family: u32,
        source_head: Option<u32>,
    ) -> R<Option<u32>> {
        if let Val::Local { id, spine } = self.vals[value as usize]
            && source_head == Some(id)
            && self.cells.get(spine).item == family
            && self.cells.get(spine).tag == field + 1
        {
            return Ok(source_head);
        }
        self.contextual_head(value)
    }
}
