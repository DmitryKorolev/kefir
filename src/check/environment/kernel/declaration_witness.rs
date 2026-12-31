//! A concrete instance of a checked theorem type mismatch.
use super::*;

mod contextual;

const CONSTRUCTOR_DEPTH: u8 = 4;
const STRING_CONSTRUCTOR_DEPTH: u8 = 12;
const STRING_WITNESS_MAX_BYTES: usize = 64;

const NATURAL_OBSERVATION_STEPS: u64 = 1 << 16;

/// Leave headroom for both a dispatcher-bounded ordinary trial and the full
/// value witness. Actual work and storage are always charged by their owners.
pub(in crate::check::environment) fn witness_probe_fits(budget: &Budget) -> bool {
    budget.has_work_headroom(2 * MAX_STEPS)
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(in crate::check::environment) enum Witness {
    Different,
    RenovationDifferent,
    Inconclusive,
    Deferred,
}

const SYMBOLIC_STEPS: u64 = 1 << 23;
const CONTEXTUAL_STEPS: u64 = 1 << 16;
const CONTEXTUAL_BINDERS: usize = 12;

enum AttemptMode {
    ByteReader,
    Concrete,
    Symbolic,
    Contextual,
    ContextualNeutral,
}

struct Schedule {
    // None denotes the ordinary concrete schedule. NONE is replaced by the
    // exact local handle only when the second checked Nat binder is opened.
    symbolic: Option<u32>,
    bound_naturals: bool,
    deferred: bool,
    contextual: bool,
    projection_only: bool,
    allow_k: bool,
    mandatory_argument: bool,
    k_indices: bool,
    renovation_concrete: bool,
    renovation_difference: bool,
}

#[derive(Clone, Copy)]
struct Application {
    ci: u32,
    li: u32,
    len: usize,
    args: [u32; 8],
}

impl Kernel<'_, '_> {
    fn witness_application(&mut self, v: u32) -> R<Application> {
        let Val::Const {
            ci, li, mut spine, ..
        } = self.vals[v as usize]
        else {
            return no();
        };
        let len = self.cells.get(spine).len as usize;
        let mut args = [0; 8];
        if len > args.len() {
            return no();
        }
        self.steps_by(1 + len as u64)?;
        for slot in args[..len].iter_mut().rev() {
            let c = self.cells.get(spine);
            if c.tag != 0 {
                return no();
            }
            *slot = c.item;
            spine = c.prev;
        }
        Ok(Application { ci, li, len, args })
    }

    fn witness_arguments(
        &mut self,
        a: Application,
        b: Application,
        skip: usize,
        depth: u8,
        expand_literals: bool,
        schedule: &mut Schedule,
    ) -> R<bool> {
        if a.ci != b.ci || a.len != b.len || !self.same_levels(a.li, b.li)? {
            return Ok(false);
        }
        let mut ty_a = self.const_type(a.ci, a.li)?;
        let mut ty_b = self.const_type(b.ci, b.li)?;
        // Instantiate both telescopes in order. Give already visible differences
        // the first chance to supply a typed witness before unfolding other fields.
        // The scheduling hint alone carries no evidence.
        let mut deferred = [None; 8];
        for (i, slot) in deferred[..a.len].iter_mut().enumerate() {
            let pa = self.pi_like(ty_a)?;
            let pb = self.pi_like(ty_b)?;
            if i >= skip && a.args[i] != b.args[i] {
                let (da, db) = (self.binder_dom(pa)?, self.binder_dom(pb)?);
                if self.visibly_distinct(a.args[i], b.args[i])? {
                    if self.defeq(da, db)?
                        && self.witness_data(
                            a.args[i],
                            b.args[i],
                            da,
                            depth,
                            expand_literals,
                            schedule,
                        )?
                    {
                        return Ok(true);
                    }
                } else {
                    *slot = Some((da, db));
                }
            }
            ty_a = self.instantiate(pa, a.args[i])?;
            ty_b = self.instantiate(pb, b.args[i])?;
        }
        for (i, domains) in deferred[..a.len].iter().enumerate() {
            if let Some((da, db)) = *domains
                && self.defeq(da, db)?
                && self.witness_data(a.args[i], b.args[i], da, depth, expand_literals, schedule)?
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn distinct_pi_families(&mut self, a: u32, b: u32) -> R<bool> {
        let (a, b) = (self.whnf(a)?, self.whnf(b)?);
        if !matches!(
            (self.vals[a as usize], self.vals[b as usize]),
            (Val::Pi(_), Val::Pi(_))
        ) {
            return Ok(false);
        }
        let (da, db) = (self.binder_dom(a)?, self.binder_dom(b)?);
        if !self.defeq(da, db)? {
            return Ok(false);
        }
        let local = self.fresh_local(da)?;
        let (a, b) = (self.instantiate(a, local)?, self.instantiate(b, local)?);
        let (a, b) = (self.whnf(a)?, self.whnf(b)?);
        let (Val::Const { ci: x, .. }, Val::Const { ci: y, .. }) =
            (self.vals[a as usize], self.vals[b as usize])
        else {
            return Ok(false);
        };
        Ok(x != y && self.const_view(x)?.ind().is_some() && self.const_view(y)?.ind().is_some())
    }

    // Full whnf alone does not certify stuckness. A committed theorem
    // is opaque in 3.2, so ordinary iota cannot obtain a constructor.
    // K also needs an independent, completed type difference.
    fn rigid_k(&mut self, app: Application) -> R<bool> {
        let Some(rec) = self.const_view(app.ci)?.rec() else {
            return Ok(false);
        };
        if self.levels.profile().theorems_unfold()
            || !rec.k
            || rec.eta
            || rec.rules.len() != 1
            || rec.rules.rule_slice(self.env)?[0].num_fields != 0
        {
            return Ok(false);
        }
        let pos = rec.common as usize + rec.nidx as usize;
        if app.len != pos + 1 {
            return Ok(false);
        }
        let major = self.whnf(app.args[pos])?;
        let Val::Const { ci, spine: 0, .. } = self.vals[major as usize] else {
            return Ok(false);
        };
        let name = self.const_view(ci)?.name;
        if !self
            .env
            .lookup(name, self.before, self.names, self.b)?
            .is_some_and(|sig| sig.kind == StoredKind::Ordinary(Kind::Theorem))
        {
            return Ok(false);
        }
        let Some(candidate) = self.k_candidate(major, rec)? else {
            return Ok(false);
        };
        let left = self.whnf(candidate.constructor_type)?;
        let right = self.whnf(candidate.major_type)?;
        let (a, b) = (
            self.witness_application(left)?,
            self.witness_application(right)?,
        );
        let mut schedule = Schedule {
            symbolic: None,
            bound_naturals: false,
            deferred: false,
            contextual: false,
            projection_only: false,
            allow_k: false,
            mandatory_argument: false,
            renovation_concrete: false,
            renovation_difference: false,
            k_indices: true,
        };
        self.witness_arguments(a, b, 0, CONSTRUCTOR_DEPTH, false, &mut schedule)
    }

    fn witness_data(
        &mut self,
        a: u32,
        b: u32,
        ty: u32,
        depth: u8,
        expand_literals: bool,
        schedule: &mut Schedule,
    ) -> R<bool> {
        if depth == 0 || a == b {
            return Ok(false);
        }
        let Some(sort) = self.infer_value(ty)? else {
            return Ok(false);
        };
        let level = self.sort_of(sort)?;
        if self.levels.get(level, self.b)?.positive()
            != crate::syntax::levels::LevelPositive::Proven
        {
            return Ok(false);
        }
        let ty = self.whnf(ty)?;
        if schedule.contextual {
            let different = if schedule.projection_only {
                self.neutral_projection_at_nat(a, b, ty)?
            } else {
                if !schedule.allow_k
                    && self.refute_body
                    && depth > 1
                    && let Val::Const { ci, .. } = self.vals[ty as usize]
                    && let Some(ind) = self.const_view(ci)?.ind()
                {
                    let family = self.const_view(ci)?.canon;
                    let (a, b) = (self.whnf(a)?, self.whnf(b)?);
                    if let Some(i) = self.contextual_constructor(a, family, ind)?
                        && let Some(j) = self.contextual_constructor(b, family, ind)?
                    {
                        if i != j {
                            // Both endpoints were checked at convertible domains
                            // of positive sort. A bare constructor of this
                            // monomorphic family is saturated only if fieldless.
                            // K-major and speculative comparisons have no authority.
                            return Ok(schedule.mandatory_argument
                                && ind.nparams == 0
                                && ind.nidx == 0
                                && !ind.permissions.has_eta()
                                && [ty, a, b].into_iter().all(|v| {
                                    matches!(
                                        self.vals[v as usize],
                                        Val::Const {
                                            li: 0,
                                            spine: 0,
                                            ..
                                        }
                                    )
                                }));
                        }
                        let (left, right) =
                            (self.witness_application(a)?, self.witness_application(b)?);
                        return self.witness_arguments(
                            left,
                            right,
                            ind.nparams as usize,
                            depth - 1,
                            false,
                            schedule,
                        );
                    }
                }
                self.contextual_difference(a, b, ty, schedule.allow_k)?
            };
            schedule.renovation_difference = different;
            return Ok(different);
        }
        if schedule.k_indices && matches!(self.vals[ty as usize], Val::Sort(_)) {
            return self.distinct_pi_families(a, b);
        }
        let Val::Const { ci: family, .. } = self.vals[ty as usize] else {
            return Ok(false);
        };
        let info = *self.const_view(family)?;
        let Some(ind) = info.ind() else {
            return Ok(false);
        };
        if let Some(fresh) = schedule.symbolic {
            if fresh == NONE {
                return Ok(false);
            }
            let different = self.symbolic_bool_difference(a, b, info.canon, fresh)?;
            if different
                && matches!(
                    self.levels.profile(),
                    crate::check::rules::RuleProfile::LeanExport320
                )
            {
                schedule.renovation_difference = true;
            }
            return Ok(different);
        }
        let natural = self.nat_ctors()?.is_some_and(|(nat, _, _)| nat == family);
        // Include all forcing in the bounded natural observation. None
        // denotes only the completed power/zero distinction, never failure.
        let observe = |k: &mut Self| -> R<Option<(u32, u32)>> {
            if natural {
                let left = k.force(a)?;
                let right = k.force(b)?;
                if k.positive_power_vs_zero(left, right)? {
                    return Ok(None);
                }
            }
            Ok(Some((k.whnf(a)?, k.whnf(b)?)))
        };
        let observed = if schedule.bound_naturals && natural {
            let saved = self.bounds;
            self.limit_total(self.steps.saturating_add(NATURAL_OBSERVATION_STEPS));
            let result = observe(self);
            self.restore_bounds(saved);
            if matches!(result, Err(KErr::Abort)) && self.steps <= self.limit {
                schedule.deferred = true;
            }
            result?
        } else {
            observe(self)?
        };
        let Some((mut a, mut b)) = observed else {
            let nat = self.nat_type()?;
            // The only None above is a positive literal power against zero.
            // A failed observation or an unconfirmed type never reaches this return.
            let different = self.defeq(ty, nat)?;
            schedule.renovation_difference = different && schedule.renovation_concrete;
            return Ok(different);
        };
        // Typed expansion uses the profile's original String.ofList/rules.
        // It changes the descent allowance, not the authority of a completed leaf.
        let qualify_concrete = schedule.renovation_concrete;
        if qualify_concrete
            && let (Val::Str(x), Val::Str(y)) = (self.vals[a as usize], self.vals[b as usize])
        {
            let string = self.str_type()?;
            if !self.defeq(ty, string)? {
                return Ok(false);
            }
            let (ExprKind::String(x), ExprKind::String(y)) = (
                self.exprs
                    .get(x, self.b)?
                    .kind(self.exprs, self.levels, self.b)?,
                self.exprs
                    .get(y, self.b)?
                    .kind(self.exprs, self.levels, self.b)?,
            ) else {
                return Err(ResourceError::Invariant.into());
            };
            self.b.charge_work(x.len().min(y.len()) as u64)?;
            let different = x != y;
            schedule.renovation_difference = different;
            return Ok(different);
        }
        // Computed strings can expose the whole constructor chain without
        // visiting a literal. The spelling schedules extra depth only. All
        // constructor, proof-field and concrete-leaf checks still apply.
        let mut expanded = expand_literals
            && qualify_concrete
            && self.names.prefix_with_string(info.name, "String", self.b)?
                == Some(NameId::ANONYMOUS);
        if expand_literals {
            for value in [&mut a, &mut b] {
                if let Val::Str(literal) = self.vals[*value as usize] {
                    let ExprKind::String(bytes) =
                        self.exprs
                            .get(literal, self.b)?
                            .kind(self.exprs, self.levels, self.b)?
                    else {
                        return Err(ResourceError::Invariant.into());
                    };
                    if bytes.len() > STRING_WITNESS_MAX_BYTES {
                        return Ok(false);
                    }
                    // The operands were independently checked at the common
                    // data type. Expansion computes the same String via the
                    // committed interpretation. It supplies no negative by
                    // itself, even when only the typed interface is available.
                    let v = self.expand_str(literal)?;
                    *value = self.whnf(v)?;
                    expanded = true;
                }
            }
        }
        // In 3.2 an installed recursor with no visible equations stays
        // stuck even on a constructor. No K or eta, and the common type
        // is certified Nat. Missing metadata never supplies the empty range.
        if qualify_concrete
            && natural
            && !schedule.k_indices
            && let Some((value, ci)) = (match (self.vals[a as usize], self.vals[b as usize]) {
                (Val::Nat(_), Val::Const { ci, .. }) => Some((b, ci)),
                (Val::Const { ci, .. }, Val::Nat(_)) => Some((a, ci)),
                _ => None,
            })
            && let Some(rec) = self.const_view(ci)?.rec()
            && rec.data_major
            && !rec.k
            && !rec.eta
            && rec.rules.is_empty()
            // Cell counts include projections. Check every application tag.
            && rec
                .common
                .checked_add(rec.nidx)
                .and_then(|n| n.checked_add(1))
                == Some(self.witness_application(value)?.len as u32)
        {
            let nat = self.nat_type()?;
            if self.defeq(ty, nat)? {
                schedule.renovation_difference = true;
                return Ok(true);
            }
        }
        if let (Val::Nat(x), Val::Nat(y)) = (self.vals[a as usize], self.vals[b as usize]) {
            let nat = self.nat_type()?;
            if !self.defeq(ty, nat)? {
                return Ok(false);
            }
            self.observe_pair(x, y)?;
            let different = !nat_eq(&self.nats[x as usize], &self.nats[y as usize], self.b)?;
            if different {
                schedule.renovation_difference = qualify_concrete;
            }
            return Ok(different);
        }
        if !matches!(
            (self.vals[a as usize], self.vals[b as usize]),
            (Val::Const { .. }, Val::Const { .. })
        ) {
            return Ok(false);
        }
        let (a, b) = (self.witness_application(a)?, self.witness_application(b)?);
        if qualify_concrete && !schedule.k_indices && !ind.permissions.has_eta() {
            for (ctor, other) in [(a, b), (b, a)] {
                if let Some((fam, index)) = self.const_view(ctor.ci)?.ctor()
                    && fam == info.canon
                    && ind
                        .ctors
                        .rule_slice(self.env)?
                        .get(index as usize)
                        .is_some_and(|rule| {
                            ctor.len == ind.nparams as usize + rule.num_fields as usize
                        })
                    && self.rigid_k(other)?
                {
                    schedule.renovation_difference = true;
                    return Ok(true);
                }
            }
        }
        for side in [a, b] {
            let c = *self.const_view(side.ci)?;
            let Some((fam, index)) = c.ctor() else {
                return Ok(false);
            };
            if fam != info.canon {
                return Ok(false);
            }
            let rule = ind
                .ctors
                .rule_slice(self.env)?
                .get(index as usize)
                .ok_or(ResourceError::Invariant)?;
            if side.len != ind.nparams as usize + rule.num_fields as usize {
                return Ok(false);
            }
        }
        if a.ci != b.ci {
            schedule.renovation_difference = qualify_concrete;
            return Ok(true);
        }
        // Spend the additional depth only once along each path. Ordinary
        // constructor and proof-field guards still decide every child.
        if expand_literals
            && schedule.renovation_concrete
            && self.exprs.has_byte_literal()
            && self.env.is_byte_family(info.canon, self.names, self.b)?
            && let Some([byte_family, ..]) =
                self.env
                    .byte_symbols(self.before, self.formation, self.names, self.b)?
            && self.canon(byte_family)? == info.canon
        {
            expanded = true;
        }
        let depth = if expanded {
            STRING_CONSTRUCTOR_DEPTH
        } else {
            depth
        };
        self.witness_arguments(
            a,
            b,
            ind.nparams as usize,
            depth - 1,
            expand_literals && !expanded,
            schedule,
        )
    }

    pub(super) fn distinct_argument_types(
        &mut self,
        left: u32,
        right: u32,
        mandatory_argument: bool,
    ) -> R<bool> {
        let (left, right) = (self.whnf(left)?, self.whnf(right)?);
        if !matches!(
            (self.vals[left as usize], self.vals[right as usize]),
            (Val::Const { .. }, Val::Const { .. })
        ) {
            return Ok(false);
        }
        let (left, right) = (
            self.witness_application(left)?,
            self.witness_application(right)?,
        );
        let Some(ind) = self.const_view(left.ci)?.ind() else {
            return Ok(false);
        };
        let arity = ind
            .nparams
            .checked_add(ind.nidx)
            .ok_or(ResourceError::Counter)?;
        if left.len != arity as usize {
            return Ok(false);
        }
        let mut schedule = Schedule {
            k_indices: false,
            symbolic: None,
            bound_naturals: false,
            deferred: false,
            contextual: true,
            projection_only: false,
            allow_k: false,
            mandatory_argument,
            renovation_concrete: false,
            renovation_difference: false,
        };
        self.witness_arguments(left, right, 0, CONSTRUCTOR_DEPTH, false, &mut schedule)
    }

    fn witness_argument(&mut self, ty: u32, index: usize, schedule: &mut Schedule) -> R<u32> {
        if schedule.contextual {
            return self.open_local(ty);
        }
        let nat = self.nat_type()?;
        if self.defeq(ty, nat)? {
            if schedule.symbolic.is_some() {
                if index == 0 {
                    return self.nat(NatLit::Small(0));
                }
                let (_, _, succ) = self.nat_ctors()?.ok_or(KErr::Unsupported)?;
                // This is a new arbitrary Nat in the extended context, not a
                // reusable binder position from the earlier inference pass.
                let local = self.fresh_local(nat)?;
                schedule.symbolic = Some(local);
                let f = self.push(Val::Const {
                    ci: succ,
                    li: 0,
                    spine: 0,
                    reduction: NONE,
                })?;
                return self.apply(f, local);
            }
            if index == 0 {
                return self.nat(NatLit::Small(1));
            }
            // Two naturals agreeing on low bits, but distinct as unbounded naturals.
            let high = computed_nat(
                Operation::ShiftLeft,
                &NatLit::Small(1),
                &NatLit::Small(16384),
                self.b,
                &mut self.reserved,
            )?;
            let value = computed_nat(
                Operation::Add,
                &high,
                &NatLit::Small(1),
                self.b,
                &mut self.reserved,
            )?;
            return self.nat(value);
        }
        if schedule.symbolic.is_some() {
            return no();
        }
        let Some(name) = self.env.checked_le_name() else {
            return no();
        };
        let ci = self.const_info(name)?;
        if !self.const_view(ci)?.params.is_empty() {
            return no();
        }
        let actual = self.const_type(ci, 0)?;
        if !self.defeq(actual, ty)? {
            return no();
        }
        self.push(Val::Const {
            ci,
            li: 0,
            spine: 0,
            reduction: NONE,
        })
    }

    // The two constants are themselves propositions. Proof irrelevance
    // applies to their inhabitants, never to distinct family heads.
    fn bare_proposition(&mut self, value: u32) -> R<u32> {
        let head = self.whnf(value)?;
        let app = self.witness_application(head)?;
        let info = *self.const_view(app.ci)?;
        let family = info.ind().ok_or(KErr::Unsupported)?;
        if app.len != 0 || family.nparams != 0 || family.nidx != 0 {
            return no();
        }
        let ty = self.const_type(app.ci, app.li)?;
        let level = self.sort_of(ty)?;
        if !self.is_zero(level)? {
            return no();
        }
        Ok(info.canon)
    }

    fn byte_reader_witness(&mut self, request: &Request<'_>) -> R<bool> {
        self.byte_negative = true;
        self.byte_symbols()?;
        let ty = self.infer(request.ty, 0, 0, true)?;
        let sort = self.sort_of(ty)?;
        if !self.is_zero(sort)? {
            return Ok(false);
        }
        let actual = self.infer(request.value.ok_or(KErr::Unsupported)?, 0, 0, true)?;
        let expected = self.eval(request.ty, 0, 0)?;
        Ok(self.bare_proposition(actual)? != self.bare_proposition(expected)?)
    }

    fn theorem_witness(&mut self, request: &Request<'_>, schedule: &mut Schedule) -> R<bool> {
        let sort = self.infer(request.ty, 0, 0, true)?;
        let level = self.sort_of(sort)?;
        if !self.is_zero(level)? {
            return Ok(false);
        }
        // Only mandatory judgments in a freshly checked theorem body can
        // refute it. A failed optional comparison supplies no evidence.
        self.refute_body = schedule.contextual
            && !schedule.projection_only
            && request.kind == Kind::Theorem
            && matches!(
                self.levels.profile(),
                crate::check::rules::RuleProfile::LeanExport320
            );
        let inferred = self.infer(request.value.ok_or(KErr::Unsupported)?, 0, 0, true);
        self.refute_body = false;
        let mut actual = match inferred {
            Err(KErr::Refuted) => {
                schedule.renovation_difference = true;
                return Ok(true);
            }
            result => result?,
        };
        let mut expected = self.eval(request.ty, 0, 0)?;
        let binders = if schedule.contextual {
            CONTEXTUAL_BINDERS
        } else {
            2
        };
        for index in 0..=binders {
            let (a, b) = (self.whnf(actual)?, self.whnf(expected)?);
            if matches!(
                (self.vals[a as usize], self.vals[b as usize]),
                (Val::Const { .. }, Val::Const { .. })
            ) {
                let (a, b) = (self.witness_application(a)?, self.witness_application(b)?);
                let Some(ind) = self.const_view(a.ci)?.ind() else {
                    return Ok(false);
                };
                if a.len != ind.nparams as usize + ind.nidx as usize {
                    return Ok(false);
                }
                schedule.renovation_concrete = !schedule.contextual
                    && schedule.symbolic.is_none()
                    && matches!(
                        self.levels.profile(),
                        crate::check::rules::RuleProfile::LeanExport320
                    );
                return self.witness_arguments(a, b, 0, CONSTRUCTOR_DEPTH, true, schedule);
            }
            if index == binders {
                return Ok(false);
            }
            let (a, b) = (self.pi_like(a)?, self.pi_like(b)?);
            let (da, db) = (self.binder_dom(a)?, self.binder_dom(b)?);
            if !self.defeq(da, db)? {
                return Ok(false);
            }
            let arg = self.witness_argument(da, index, schedule)?;
            actual = self.instantiate(a, arg)?;
            expected = self.instantiate(b, arg)?;
        }
        Ok(false)
    }
}

#[allow(clippy::too_many_arguments)]
pub(in crate::check::environment) fn different(
    environment: &Environment,
    request: &Request<'_>,
    scope: &Scope<'_>,
    names: &Names,
    exprs: &Expressions,
    levels: &mut Levels,
    budget: &mut Budget,
    bound_naturals: bool,
    prefer_ordinary: bool,
    lane: &mut super::Lane,
) -> Result<Witness, super::super::normalization::HeadError> {
    if request.kind != Kind::Theorem || !request.parameters.is_empty() || !eligible(request, scope)
    {
        return Ok(Witness::Inconclusive);
    }
    environment.check_scope(
        scope.before,
        scope.formation,
        scope.expression_end,
        scope.level_end,
    )?;
    // The fast positive checker has already tried these roots. Double Pi
    // syntax is only an admission hint. Both domains are checked again.
    if bound_naturals
        && budget.has_work_headroom(2 * MAX_STEPS + SYMBOLIC_STEPS)
        && let ExprKind::Pi(_, _, body, _) =
            exprs.get(request.ty, budget)?.kind(exprs, levels, budget)?
        && matches!(
            exprs.get(body, budget)?.kind(exprs, levels, budget)?,
            ExprKind::Pi(..)
        )
    {
        let (witness, _) = attempt(
            environment,
            request,
            scope,
            names,
            exprs,
            levels,
            budget,
            false,
            AttemptMode::Symbolic,
            None,
            lane,
        )?;
        if matches!(witness, Witness::Different | Witness::RenovationDifferent) {
            return Ok(witness);
        }
    }
    // Keep the earlier symbolic Bool attempt. Concrete substitution
    // could force the very operand ordinary comparison leaves neutral.
    // The hint does not authorize a verdict, even for the same pair.
    if prefer_ordinary
        && bound_naturals
        && matches!(
            levels.profile(),
            crate::check::rules::RuleProfile::LeanExport310
        )
    {
        return Ok(Witness::Deferred);
    }
    attempt(
        environment,
        request,
        scope,
        names,
        exprs,
        levels,
        budget,
        bound_naturals,
        AttemptMode::Concrete,
        None,
        lane,
    )
    .map(|(witness, _)| witness)
}

/// A fresh-local attempt runs only after ordinary mismatch and retirement.
#[allow(clippy::too_many_arguments)]
pub(in crate::check::environment) fn different_open(
    environment: &Environment,
    request: &Request<'_>,
    scope: &Scope<'_>,
    names: &Names,
    exprs: &mut Expressions,
    levels: &mut Levels,
    budget: &mut Budget,
    lane: &mut super::Lane,
) -> Result<Witness, super::super::normalization::HeadError> {
    if !matches!(request.kind, Kind::Theorem | Kind::Definition)
        || !request.parameters.is_empty()
        || !eligible(request, scope)
        || !matches!(
            exprs.get(request.ty, budget)?.kind(exprs, levels, budget)?,
            ExprKind::Pi(..) | ExprKind::App(..)
        )
    {
        return Ok(Witness::Inconclusive);
    }
    environment.check_scope(
        scope.before,
        scope.formation,
        scope.expression_end,
        scope.level_end,
    )?;
    let (witness, wants_quot) = attempt(
        environment,
        request,
        scope,
        names,
        exprs,
        levels,
        budget,
        false,
        AttemptMode::Contextual,
        None,
        lane,
    )?;
    if witness == Witness::RenovationDifferent {
        return Ok(witness);
    }
    if !wants_quot {
        return attempt(
            environment,
            request,
            scope,
            names,
            exprs,
            levels,
            budget,
            false,
            AttemptMode::ContextualNeutral,
            None,
            lane,
        )
        .map(|(witness, _)| witness);
    }
    with_quotient_types(
        environment,
        exprs,
        levels,
        names,
        budget,
        |exprs, levels, budget, types| {
            attempt(
                environment,
                request,
                scope,
                names,
                exprs,
                levels,
                budget,
                false,
                AttemptMode::Contextual,
                Some(types),
                lane,
            )
            .map(|(witness, _)| witness)
        },
    )
    .map(|result| result.unwrap_or(Witness::Inconclusive))
}

#[allow(clippy::too_many_arguments)]
pub(in crate::check::environment) fn byte_reader_difference(
    environment: &Environment,
    request: &Request<'_>,
    scope: &Scope<'_>,
    names: &Names,
    exprs: &Expressions,
    levels: &mut Levels,
    budget: &mut Budget,
    lane: &mut super::Lane,
) -> Result<bool, super::super::normalization::HeadError> {
    if request.kind != Kind::Theorem
        || !request.parameters.is_empty()
        || !eligible(request, scope)
        || !matches!(
            levels.profile(),
            crate::check::rules::RuleProfile::LeanExport320
        )
    {
        return Ok(false);
    }
    environment.check_scope(
        scope.before,
        scope.formation,
        scope.expression_end,
        scope.level_end,
    )?;
    let (witness, _) = attempt(
        environment,
        request,
        scope,
        names,
        exprs,
        levels,
        budget,
        false,
        AttemptMode::ByteReader,
        None,
        lane,
    )?;
    Ok(witness == Witness::RenovationDifferent)
}

#[allow(clippy::too_many_arguments)]
fn attempt(
    environment: &Environment,
    request: &Request<'_>,
    scope: &Scope<'_>,
    names: &Names,
    exprs: &Expressions,
    levels: &mut Levels,
    budget: &mut Budget,
    bound_naturals: bool,
    mode: AttemptMode,
    quot_types: Option<[ExprId; 4]>,
    lane: &mut super::Lane,
) -> Result<(Witness, bool), super::super::normalization::HeadError> {
    let symbolic = matches!(mode, AttemptMode::Symbolic);
    let projection_only = matches!(mode, AttemptMode::ContextualNeutral);
    let contextual = matches!(mode, AttemptMode::Contextual) || projection_only;
    let mut k = Kernel::new_in(environment, names, exprs, levels, budget, scope, lane);
    k.quot_types = quot_types;
    k.neutral_head_only = projection_only;
    let mut schedule = Schedule {
        k_indices: false,
        symbolic: symbolic.then_some(NONE),
        bound_naturals,
        deferred: false,
        contextual,
        projection_only,
        allow_k: contextual && !projection_only,
        mandatory_argument: false,
        renovation_concrete: false,
        renovation_difference: false,
    };
    let result = k.init().and_then(|()| {
        if symbolic {
            k.limit_total(SYMBOLIC_STEPS);
        }
        if contextual {
            k.limit_total(k.steps.saturating_add(CONTEXTUAL_STEPS));
        }
        if matches!(mode, AttemptMode::ByteReader) {
            k.limit_total(k.steps.saturating_add(CONTEXTUAL_STEPS));
            schedule.renovation_difference = k.byte_reader_witness(request)?;
            return Ok(schedule.renovation_difference);
        }
        let binders_before = k.binders.len();
        let result = k.theorem_witness(request, &mut schedule);
        if contextual {
            k.binders.truncate(binders_before);
        }
        result
    });
    let steps = k.steps - k.charged;
    let reserved = k.reserved;
    let wants_quot = k.wants_quot && quot_types.is_none();
    k.retire_into(&mut lane.arena);
    drop(k);
    let charge = budget.charge_work(steps);
    let release = budget.release(reserved);
    let complete = finish_witness_attempt(symbolic || contextual, result, charge, release)?;
    let different = complete && matches!(result, Ok(true));
    let witness = if different && schedule.renovation_difference {
        Witness::RenovationDifferent
    } else if different {
        Witness::Different
    } else if schedule.deferred {
        Witness::Deferred
    } else {
        Witness::Inconclusive
    };
    Ok((witness, wants_quot))
}

/// Arithmetic unsupported only on the optional substitution is a local miss.
/// Mandatory work, storage and retirement failures still veto any result.
fn finish_witness_attempt(
    optional_arithmetic: bool,
    result: R<bool>,
    charge: Result<(), ResourceError>,
    release: Result<(), ResourceError>,
) -> Result<bool, super::super::normalization::HeadError> {
    let status = match (optional_arithmetic, result) {
        (true, Err(KErr::LiteralArithmetic)) => Err(KErr::Unsupported),
        (_, result) => result.map(|_| ()),
    };
    finish_attempt(status, charge, release, false).map(|(complete, _)| complete)
}
