//! Initial /15 ordinary validation. No whole-input verdict or public API.
use super::Environment;
use crate::check::environment::normalization::{Mode, Scope};
use crate::decode::primitive_decode::{
    Decoder,
    declarations::{Kind, Request, Safety, policy::Marker},
    ordinary_session::{Negative, Stop, Working},
};
use crate::report::axiom_report::Axioms;
use crate::resource::{
    Budget, Event, ReductionPath, ResourceError,
    failure::{FailureOutcome, FailureReport},
};
#[cfg(target_pointer_width = "64")]
use std::mem::size_of;

pub(crate) mod consumer;
mod copied_proposition;
mod inductives;
mod quotients;
mod schema_match;
pub(crate) mod stream;
mod theorem_judgments;
mod unsafe_candidate;

pub(crate) struct State {
    universe: super::raw_universe::Scratch,
    environment: Environment<'static>,
    retention: super::kernel::Retention,
    theorem_judgments: theorem_judgments::RootCaches,
    axioms: Axioms,
    checked: u64,
    failure: Option<FailureReport>,
}
// Declaration entries remain unchanged.
#[cfg(target_pointer_width = "64")]
const _: [(); 1416 + size_of::<theorem_judgments::RootCaches>()] = [(); size_of::<State>()];
fn unsupported() -> FailureReport {
    FailureReport {
        outcome: FailureOutcome::Decline,
        code: "support.semantic",
    }
}

#[cfg(feature = "introspection")]
fn capture_ordinary(
    work: &mut crate::decode::primitive_decode::ordinary_session::Working<'_>,
    request: &Request<'_>,
    error: Stop,
    ty: crate::syntax::expressions::ExprId,
    value: Option<crate::syntax::expressions::ExprId>,
    mismatch: Option<crate::report::failure_snapshot::Mismatch>,
) {
    use crate::check::diagnostic::Sources;
    use crate::check::environment::normalization::HeadError;
    use crate::decode::primitive_decode::ordinary_session::Negative;
    use crate::report::failure_snapshot::{Capture, Identity, Role, Rule, Snapshot};
    if work
        .budget
        .failure_snapshot()
        .is_some_and(crate::report::failure_snapshot::Snapshot::has_rules)
    {
        return;
    }
    let rules: &[Rule] = match error {
        Stop::Judgment(Negative::RenovationInductiveMismatch) => &[Rule::ConstructorValidation],
        Stop::Judgment(
            Negative::ExpectedSort
            | Negative::ExpectedPi
            | Negative::ExpectedProposition
            | Negative::RenovationRigidNonSort,
        ) => &[Rule::Formation, Rule::Inference],
        Stop::Judgment(
            Negative::TypeMismatch
            | Negative::RenovationSortMismatch
            | Negative::RenovationRigidTypeMismatch
            | Negative::RenovationConcreteMismatch,
        ) => &[Rule::Inference, Rule::Conversion],
        Stop::Judgment(
            Negative::DuplicateUniverseParameter
            | Negative::UnknownUniverseParameter
            | Negative::OpenDeclaration,
        )
        | Stop::Scope(_) => &[Rule::DeclarationPolicy],
        Stop::Judgment(
            Negative::MissingConstant
            | Negative::RenovationLiteralCarrier
            | Negative::UnsafeReference
            | Negative::UniverseArity
            | Negative::InvalidProjection
            | Negative::RenovationProjectionFamily
            | Negative::RenovationProjectionField
            | Negative::RenovationProjectionForbidden,
        )
        | Stop::Inference(_) => &[Rule::Inference],
        Stop::Normalization(HeadError::Unsupported) | Stop::Observation(HeadError::Unsupported) => {
            &[Rule::Inference, Rule::UnsupportedReduction]
        }
        Stop::Normalization(_) | Stop::Observation(_) | Stop::Expression(_) => &[Rule::Inference],
        Stop::Copy(_) => &[Rule::Formation],
        Stop::Unsupported | Stop::ProbeYield => &[Rule::Inference],
        Stop::Resource(_) => &[Rule::Inference],
    };
    let identities = [
        Identity::name(Role::Declaration, request.name),
        Identity::expression(Role::Type, ty),
        value
            .map(|value| Identity::expression(Role::Value, value))
            .unwrap_or_else(|| Identity::expression(Role::Type, ty)),
    ];
    let identities = if value.is_some() {
        &identities[..]
    } else {
        &identities[..2]
    };
    let snapshot = Snapshot::capture(Capture {
        declaration: Some(request.name),
        rules,
        identities,
        invariant: None,
        delayed: None,
        mismatch,
        sources: Sources {
            expressions: work.expressions,
            levels: work.levels,
            names: work.names,
            locals: Some(work.context),
        },
    });
    work.budget.capture_failure(snapshot);
}

#[cfg(feature = "introspection")]
fn capture_ordinary_result(
    result: &Result<Admission, FailureReport>,
    request: &Request<'_>,
    ordinal: u64,
    expected_ordinal: Option<u64>,
    decoder: &Decoder,
    budget: &mut Budget,
) {
    use crate::check::diagnostic::Sources;
    use crate::report::failure_snapshot::{
        Capture, Identity, Invariant, InvariantEvidence, Role, Rule, Snapshot, Value, ValueRole,
    };
    if budget.failure_snapshot().is_some() || matches!(result, Ok(Admission::Installed)) {
        return;
    }
    let rule = match result {
        Ok(Admission::Duplicate) => Rule::Publication,
        Err(failure) if failure.code == "support.policy" => Rule::DeclarationPolicy,
        Err(failure) if failure.code == "support.semantic" => Rule::DeclarationPolicy,
        _ => Rule::Inference,
    };
    let values = [
        Value {
            role: ValueRole::Expected,
            value: expected_ordinal.unwrap_or(0),
        },
        Value {
            role: ValueRole::Actual,
            value: ordinal,
        },
    ];
    let invariant = matches!(result, Err(failure) if failure.code == "internal.invariant")
        .then_some(expected_ordinal)
        .flatten()
        .filter(|&expected| expected != ordinal)
        .map(|_| InvariantEvidence {
            invariant: Invariant::DeclarationSequence,
            values: &values,
        })
        .or_else(|| {
            matches!(result, Err(failure) if failure.code == "internal.invariant").then_some(
                InvariantEvidence {
                    invariant: Invariant::Unavailable,
                    values: &[],
                },
            )
        });
    let (names, levels, expressions) = decoder.syntax();
    let identities = [
        Identity::name(Role::Declaration, request.name),
        Identity::expression(Role::Type, request.ty),
    ];
    budget.capture_failure(Snapshot::capture(Capture {
        declaration: Some(request.name),
        rules: &[rule],
        identities: &identities,
        invariant,
        delayed: None,
        mismatch: None,
        sources: Sources {
            expressions,
            levels,
            names,
            locals: None,
        },
    }));
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Admission {
    Installed,
    /// Prefix evidence only. The stream owns the terminality check.
    MissingConstant,
    Duplicate,
    TypeMismatch,
    /// A completed format-3.2.0 permission or exact export check failed.
    RenovationMismatch,
}
impl Admission {
    /// This owner has a legacy negative but its evidence can read rules that
    /// are still unqualified for the renovation profile.
    fn profile_dependent_mismatch(decoder: &Decoder) -> Result<Self, FailureReport> {
        if matches!(
            decoder.syntax().1.profile(),
            crate::check::rules::RuleProfile::LeanExport320
        ) {
            Err(FailureReport {
                outcome: FailureOutcome::Decline,
                code: "support.semantic",
            })
        } else {
            Ok(Self::TypeMismatch)
        }
    }
}
/// Original roots only. A failed ordinary conversion merely schedules this
/// check; only the independently established typing contradiction is returned.
fn original_type_contradiction(
    work: &mut Working<'_>,
    request: &Request<'_>,
    environment: &Environment,
) -> Result<bool, Stop> {
    use crate::syntax::expressions::ExprKind;
    let kind = |id, b: &mut Budget| {
        work.expressions
            .get(id, b)?
            .kind(work.expressions, work.levels, b)
    };
    match kind(request.ty, work.budget)? {
        ExprKind::Let(_, ty, value, _, _) if ty == value => {
            let ExprKind::Constant(name, &[]) = kind(ty, work.budget)? else {
                return Ok(false);
            };
            let Some(sig) = environment.lookup(name, environment.len(), work.names, work.budget)?
            else {
                return Ok(false);
            };
            let super::TypeSource::Original(family_type) = sig.ty else {
                return Ok(false);
            };
            Ok(sig.parameters.is_empty()
                && environment
                    .inductive(name, environment.len(), work.names, work.budget)?
                    .is_some()
                && matches!(kind(family_type, work.budget)?, ExprKind::Sort(_)))
        }
        ExprKind::Pi(_, domain, codomain, _) => {
            let Some(value) = request.value else {
                return Ok(false);
            };
            let ExprKind::Lambda(_, lambda_domain, body, _) = kind(value, work.budget)? else {
                return Ok(false);
            };
            if domain != lambda_domain || !matches!(kind(body, work.budget)?, ExprKind::Bound(0)) {
                return Ok(false);
            }
            // Under x : Sort u, the identity body has type Sort u.
            // The rigid local x cannot be definitionally equal to Sort u.
            if matches!(kind(codomain, work.budget)?, ExprKind::Bound(0)) {
                return Ok(matches!(kind(domain, work.budget)?, ExprKind::Sort(_)));
            }
            let (ExprKind::Sort(a), ExprKind::Sort(b)) =
                (kind(domain, work.budget)?, kind(codomain, work.budget)?)
            else {
                return Ok(false);
            };
            Ok(work
                .levels
                .with_helpers(work.names, work.budget, |h| h.compare_universes(a, b))?
                == crate::syntax::levels::UniverseComparison::NotEqual)
        }
        _ => Ok(false),
    }
}
/// Validation has read-only access to its historical declaration prefix.
/// Only the admitting stream can prepare certificates and publish a result.
struct Ordinary<'a> {
    raw_imax_rebuild: bool,
    environment: &'a Environment<'a>,
    retention: &'a mut super::kernel::Retention,
    theorem_judgments: &'a mut theorem_judgments::RootCaches,
}

impl Ordinary<'_> {
    // A negative blocks installation. None leaves publication to the
    // caller, subject to discharge of any queued obligations at EOF.
    fn check(
        self,
        request: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        axiom_policy: crate::AxiomPolicy,
        mut pending: Option<&mut super::frozen::Pending>,
    ) -> Result<Option<Admission>, FailureReport> {
        let (_, levels, expressions) = decoder.syntax();
        let expression_end = expressions.len();
        let level_end = levels.len();
        let before = self.environment.len();
        let mode = if request.kind == Kind::Axiom && request.safety == Safety::Unsafe {
            Mode::Unsafe
        } else {
            Mode::Safe
        };
        let scope = || Scope {
            formation: None,
            parameters: request.parameters,
            before,
            mode,
            expression_end,
            level_end,
        };
        let raw_imax_rebuild = self.raw_imax_rebuild;
        let root_key = if raw_imax_rebuild {
            None
        } else {
            self.theorem_judgments.key(request, axiom_policy)
        };
        let mut producer_key = root_key;
        let root_work_before = budget.snapshot().work_charged;
        let witness = |work: &mut Working<'_>, bound_naturals, prefer_ordinary| {
            if raw_imax_rebuild {
                return Ok(super::kernel::Witness::Inconclusive);
            }
            super::kernel::different_theorem(
                self.environment,
                request,
                &scope(),
                work.names,
                work.expressions,
                work.levels,
                work.budget,
                bound_naturals,
                prefer_ordinary,
                work.session.lane,
            )
            .map_err(Stop::Normalization)
        };
        let allow_open = |levels: &crate::syntax::levels::Levels| {
            matches!(request.kind, Kind::Theorem | Kind::Definition)
                && !raw_imax_rebuild
                && matches!(
                    levels.profile(),
                    crate::check::rules::RuleProfile::LeanExport320
                )
        };
        let open_witness = |work: &mut Working<'_>| {
            let result = super::kernel::different_open_proposition(
                self.environment,
                request,
                &scope(),
                work.names,
                work.expressions,
                work.levels,
                work.budget,
                work.session.lane,
            )
            .map_err(Stop::Normalization)?;
            if result == super::kernel::Witness::RenovationDifferent {
                return Err(Stop::Judgment(Negative::RenovationConcreteMismatch));
            }
            Ok(())
        };
        let retry_open = std::cell::Cell::new(None);
        let ordinary = |work: &mut Working<'_>| {
            #[cfg(feature = "introspection")]
            let mut captured_roots = (request.ty, request.value);
            #[cfg(feature = "introspection")]
            let mut compared = None;
            let result = (|| {
                let (value, ty) = if request.kind == Kind::Theorem {
                    let (value, ty) =
                        work.copy_theorem(request.value.ok_or(Stop::Unsupported)?, request.ty)?;
                    (Some(value), ty)
                } else {
                    (request.value, request.ty)
                };
                #[cfg(feature = "introspection")]
                {
                    captured_roots = (ty, value);
                }
                // Non-theorem roots are the originals checked above; only a
                // theorem's generated copy needs its own scope check.
                if request.kind == Kind::Theorem {
                    if let Some(value) = value {
                        work.check_root_scope(request.parameters, &[ty, value])?;
                    } else {
                        work.check_root_scope(request.parameters, &[ty])?;
                    }
                }
                let sensitive_theorem = raw_imax_rebuild && request.kind == Kind::Theorem;
                let original_path = if sensitive_theorem {
                    work.check_type(
                        request.ty,
                        false,
                        ReductionPath::start(),
                        scope(),
                        self.environment,
                    )?
                } else {
                    ReductionPath::start()
                };
                let mut checked_body = None;
                if sensitive_theorem
                    && let Some(head) = copied_proposition::constant_application(
                        work,
                        ty,
                        scope(),
                        self.environment,
                    )?
                {
                    let checked = work.infer_at(
                        value.ok_or(Stop::Unsupported)?,
                        ReductionPath::start(),
                        scope(),
                        self.environment,
                    )?;
                    // Each independent judgment has enforced its own path limit.
                    // Raw reflexivity adds no reduction step to their maximum.
                    if checked.ty == ty || schema_match::nested_key(work, checked.ty, ty)? {
                        return Ok(());
                    }
                    if copied_proposition::sort_against_rigid_proposition(
                        work,
                        checked.ty,
                        head,
                        original_path,
                        checked.path,
                        scope(),
                        self.environment,
                    )? {
                        return Err(Stop::Judgment(Negative::TypeMismatch));
                    }
                    checked_body = Some(checked);
                }
                let type_path = work
                    .check_type(
                        ty,
                        request.kind == Kind::Theorem,
                        ReductionPath::start(),
                        scope(),
                        self.environment,
                    )
                    .map_err(|stop| {
                        if sensitive_theorem {
                            stop.copied_proposition_failure()
                        } else {
                            stop
                        }
                    })?
                    .maximum(original_path);
                if let Some(value) = value {
                    let body_type = match checked_body {
                        Some(checked) => checked,
                        None => {
                            work.infer_at(value, ReductionPath::start(), scope(), self.environment)?
                        }
                    };
                    let incoming = type_path.maximum(body_type.path);
                    #[cfg(feature = "introspection")]
                    {
                        compared = Some(crate::report::failure_snapshot::Mismatch {
                            expected: ty,
                            actual: body_type.ty,
                        });
                    }
                    if matches!(
                        work.levels.profile(),
                        crate::check::rules::RuleProfile::LeanExport320
                    ) {
                        use crate::syntax::expressions::ExprKind;
                        let actual = work.expressions.get(body_type.ty, work.budget)?;
                        let expected = work.expressions.get(ty, work.budget)?;
                        if let (ExprKind::Sort(a), ExprKind::Sort(b)) = (
                            actual.kind(work.expressions, work.levels, work.budget)?,
                            expected.kind(work.expressions, work.levels, work.budget)?,
                        ) {
                            let comparison =
                                work.levels.with_helpers(work.names, work.budget, |h| {
                                    h.compare_universes(a, b)
                                })?;
                            return if comparison == crate::syntax::levels::UniverseComparison::Equal
                            {
                                Ok(())
                            } else {
                                Err(Stop::Judgment(Negative::RenovationSortMismatch))
                            };
                        }
                    }
                    work.compare_checked_types(
                        body_type.ty,
                        ty,
                        incoming,
                        scope(),
                        self.environment,
                    )?;
                }
                Ok(())
            })();
            #[cfg(feature = "introspection")]
            if let Err(error) = result {
                capture_ordinary(
                    work,
                    request,
                    error,
                    captured_roots.0,
                    captured_roots.1,
                    compared,
                );
            }
            result
        };
        let fast = |work: &mut Working<'_>, deferred: &mut bool| {
            let result = (|| {
                // The decoded roots themselves, before any route
                // copies or evaluates them.
                let kernel_scope = scope();
                let eligible = !raw_imax_rebuild && super::kernel::eligible(request, &kernel_scope);
                if eligible
                    && self
                        .theorem_judgments
                        .completed_definition_scope(root_key, self.environment, work.budget)
                        .map_err(Stop::Resource)?
                {
                    super::jobs::outcome("reused");
                    producer_key = None;
                    return Ok(());
                }
                if eligible
                    && let Some(jobs) = pending.as_deref_mut()
                    && jobs.prepare
                    && matches!(request.kind, Kind::Theorem | Kind::Definition)
                    && request.safety == Safety::Safe
                    && request.all == [request.name]
                    && request.value.is_some()
                {
                    jobs.submit(self.environment, work, expression_end, ordinal, request)
                        .map_err(Stop::Resource)?;
                    producer_key = None;
                    return Ok(());
                }
                let originals = [request.ty, request.value.unwrap_or(request.ty)];
                work.check_input_scope_with_summary(
                    request.parameters,
                    &originals,
                    pending
                        .as_deref_mut()
                        .filter(|p| !p.prepare)
                        .map(|p| &mut p.scope_summary),
                )?;
                // Isolated value-kernel trial: a completed positive check
                // replaces the ordinary route; anything else falls through
                // to it unchanged. Mandatory resource errors stay terminal.
                let mut prefer_ordinary = false;
                if eligible {
                    if self
                        .theorem_judgments
                        .lookup(root_key, self.environment, work.budget)
                        .map_err(Stop::Resource)?
                    {
                        super::jobs::outcome("reused");
                        producer_key = None; // a reused judgment is never a new producer
                        // Only the repeated typing obligations of this same kind are discharged.
                        // Session cleanup and all publication checks below
                        // remain mandatory. Admitted axioms are monotonic
                        // in this State, collected at every axiom install.
                        return Ok(());
                    }
                    if let Some(jobs) = pending.as_deref_mut()
                        && matches!(request.kind, Kind::Theorem | Kind::Definition)
                        && request.safety == Safety::Safe
                        && request.all == [request.name]
                        && request.value.is_some()
                    {
                        jobs.submit(self.environment, work, expression_end, ordinal, request)
                            .map_err(Stop::Resource)?;
                        producer_key = None;
                        return Ok(());
                    }
                    match super::kernel::check(
                        self.environment,
                        request,
                        &kernel_scope,
                        work.names,
                        work.expressions,
                        work.levels,
                        work.budget,
                        Some(&mut *self.retention),
                        work.session.lane,
                    )
                    .map_err(Stop::Normalization)?
                    {
                        super::kernel::Trial::Checked => return Ok(()),
                        super::kernel::Trial::PreferOrdinary => prefer_ordinary = true,
                        super::kernel::Trial::Unconfirmed => {}
                    }
                }
                match witness(
                    work,
                    super::kernel::witness_probe_fits(work.budget),
                    prefer_ordinary,
                )? {
                    super::kernel::Witness::Different => {
                        return Err(Stop::Judgment(Negative::TypeMismatch));
                    }
                    super::kernel::Witness::RenovationDifferent => {
                        return Err(Stop::Judgment(Negative::RenovationConcreteMismatch));
                    }
                    super::kernel::Witness::Deferred => {
                        *deferred = true;
                        work.begin_witness_probe();
                    }
                    super::kernel::Witness::Inconclusive => {}
                }
                let result = ordinary(work);
                if let Err(stop) = result
                    && stop != Stop::ProbeYield
                    && stop.semantically_inconclusive()
                    && allow_open(work.levels)
                {
                    retry_open.set(Some(stop));
                    *deferred = true;
                }
                result
            })();
            #[cfg(feature = "introspection")]
            if let Err(stop) = result {
                capture_ordinary(work, request, stop, request.ty, request.value, None);
            }
            result
        };
        let fallback = |work: &mut Working<'_>| {
            let result = (|| {
                if let Some(prior) = retry_open.get() {
                    open_witness(work)?;
                    return Err(prior);
                }
                match witness(work, false, false)? {
                    super::kernel::Witness::Different => {
                        return Err(Stop::Judgment(Negative::TypeMismatch));
                    }
                    super::kernel::Witness::RenovationDifferent => {
                        return Err(Stop::Judgment(Negative::RenovationConcreteMismatch));
                    }
                    super::kernel::Witness::Deferred | super::kernel::Witness::Inconclusive => {}
                }
                ordinary(work)
            })();
            #[cfg(feature = "introspection")]
            if let Err(stop) = result {
                capture_ordinary(work, request, stop, request.ty, request.value, None);
            }
            result
        };
        let formation_negative = decoder
            .declaration_with_deferred_witness(budget, fast, fallback)
            .map_err(|error| error.failure_report())?;
        // A captured negative is usable only after all session cleanup succeeds.
        // It never installs this declaration or enables further semantic checking.
        if let Some(negative) = formation_negative {
            if negative == Negative::TypeMismatch
                && matches!(
                    decoder.syntax().1.profile(),
                    crate::check::rules::RuleProfile::LeanExport320
                )
            {
                let contradiction = decoder
                    .declaration_session(budget, |work| {
                        if original_type_contradiction(work, request, self.environment)? {
                            return Err(Stop::Judgment(Negative::RenovationRigidTypeMismatch));
                        }
                        Ok(())
                    })
                    .map_err(|error| error.failure_report())?;
                if contradiction == Some(Negative::RenovationRigidTypeMismatch) {
                    return Ok(Some(Admission::RenovationMismatch));
                }
            }
            if negative == Negative::TypeMismatch && allow_open(decoder.syntax().1) {
                let witness = decoder
                    .declaration_session(budget, open_witness)
                    .map_err(|error| error.failure_report())?;
                if witness == Some(Negative::RenovationConcreteMismatch) {
                    return Ok(Some(Admission::RenovationMismatch));
                }
            }
            return match negative {
                Negative::RenovationInductiveMismatch => {
                    Err(ResourceError::Invariant.failure_report())
                }
                Negative::RenovationSortMismatch
                | Negative::RenovationRigidTypeMismatch
                | Negative::RenovationConcreteMismatch
                | Negative::RenovationProjectionForbidden
                | Negative::RenovationProjectionFamily
                | Negative::RenovationProjectionField
                | Negative::RenovationLiteralCarrier
                | Negative::RenovationRigidNonSort => Ok(Some(Admission::RenovationMismatch)),
                Negative::MissingConstant => {
                    // Checks this singleton body without its own fresh
                    // name. No later distinct declaration can supply that name.
                    // Inspect only the original root, after successful cleanup.
                    if request.kind == Kind::Definition
                        && request.safety == Safety::Safe
                        && request.all == [request.name]
                        && let Some(body) = request.value
                    {
                        let (_, levels, expressions) = decoder.syntax();
                        let root = expressions
                            .get(body, budget)
                            .and_then(|e| e.kind(expressions, levels, budget))
                            .map_err(ResourceError::failure_report)?;
                        if matches!(root, crate::syntax::expressions::ExprKind::Constant(name, _) if name == request.name)
                        {
                            return Ok(Some(Admission::TypeMismatch));
                        }
                    }
                    Ok(Some(Admission::MissingConstant))
                }
                Negative::ExpectedProposition
                | Negative::DuplicateUniverseParameter
                | Negative::UnknownUniverseParameter
                | Negative::OpenDeclaration
                | Negative::UnsafeReference
                | Negative::UniverseArity => Ok(Some(Admission::TypeMismatch)),
                Negative::ExpectedSort
                | Negative::ExpectedPi
                | Negative::InvalidProjection
                | Negative::TypeMismatch => {
                    Admission::profile_dependent_mismatch(decoder).map(Some)
                }
            };
        }
        let root_work = budget
            .snapshot()
            .work_charged
            .saturating_sub(root_work_before);
        self.theorem_judgments
            .prepare(producer_key, root_work, self.environment, budget)
            .map_err(ResourceError::failure_report)?;
        Ok(None)
    }
}

impl State {
    pub(crate) fn new(budget: &mut Budget) -> Result<Self, ResourceError> {
        budget.charge_work(1)?; // prepay flat final owner retirement
        Ok(Self {
            universe: Default::default(),
            environment: Environment::default(),
            retention: super::kernel::Retention::default(),
            theorem_judgments: theorem_judgments::RootCaches::new(),
            axioms: Axioms::default(),
            checked: 0,
            failure: None,
        })
    }
    // The coordinator already checked the byte reader guard, marker
    // policy and freshness at this exact prefix. Repair runs only after
    // joining. It must discharge the judgment without publishing a
    // second declaration or using caches from any later declaration.
    pub(super) fn verify_original_declaration(
        env: &Environment,
        req: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        policy: crate::AxiomPolicy,
    ) -> Option<bool> {
        if !matches!(req.kind, Kind::Theorem | Kind::Definition)
            || req.safety != Safety::Safe
            || req.value.is_none()
            || req.all != [req.name]
        {
            return None;
        }
        let raw_imax_rebuild = super::raw_universe::reaches(
            env,
            env.len(),
            &[req.ty, req.value.unwrap_or(req.ty)],
            decoder.syntax().0,
            decoder.syntax().2,
            decoder.syntax().1,
            budget,
        )
        .ok()?;
        let mut state = Self::new(budget).ok()?;
        #[cfg(all(feature = "introspection", not(target_family = "wasm")))]
        let _repair = super::kernel::proofiler::repairing(decoder.syntax().0, req.name, ordinal);
        budget.begin_declaration(ordinal, req.name, decoder.syntax().0);
        let result = Ordinary {
            raw_imax_rebuild,
            environment: env,
            retention: &mut state.retention,
            theorem_judgments: &mut state.theorem_judgments,
        }
        .check(req, ordinal, decoder, budget, policy, None);
        state.theorem_judgments.finish(matches!(result, Ok(None)));
        budget.switch_bucket(crate::resource::Bucket::Input);
        state.retire(budget).ok()?;
        Some(matches!(result, Ok(None)))
    }
    fn check_pending(
        &mut self,
        request: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        axiom_policy: crate::AxiomPolicy,
        pending: Option<&mut super::frozen::Pending>,
    ) -> Result<Admission, FailureReport> {
        if let Some(failure) = self.failure {
            return Err(failure);
        }
        self.failure = Some(ResourceError::Invariant.failure_report());
        budget.begin_declaration(ordinal, request.name, decoder.syntax().0);
        #[cfg(feature = "introspection")]
        let expected_ordinal = self.checked.checked_add(1);
        let mut result = self.check_inner(request, ordinal, decoder, budget, axiom_policy, pending);
        // The prior-only route cannot determine whether replay would
        // accept a partial body with private recursive visibility.
        if request.safety == Safety::Partial
            && matches!(
                result,
                Ok(Admission::MissingConstant
                    | Admission::TypeMismatch
                    | Admission::RenovationMismatch)
            )
        {
            result = Err(unsupported());
        }
        if matches!(result, Ok(Admission::Installed)) {
            // All fallible checks, session rollback, publication and checked-count
            // updates completed. This phase flip cannot allocate or fail.
            if self.retention.take_checked_judgment() {
                // check_inner installed this singleton and committed its checked count.
                let entry = self
                    .environment
                    .entries
                    .owned()
                    .expect("decoder owns entries")
                    .last_mut()
                    .expect("installed declaration");
                debug_assert_eq!(entry.name, request.name);
                entry.marks |= super::CHECKED_ORIGINAL_JUDGMENT;
            }
            self.retention.publish();
        } else if let Err(cleanup) = self.retention.retire(budget) {
            let cleanup = cleanup.failure_report();
            result = match result {
                Err(operation)
                    if operation.outcome == FailureOutcome::InternalError
                        || cleanup.outcome != FailureOutcome::InternalError =>
                {
                    Err(operation)
                }
                _ => Err(cleanup),
            };
        }
        self.theorem_judgments
            .finish(matches!(result, Ok(Admission::Installed)));
        #[cfg(feature = "introspection")]
        capture_ordinary_result(&result, request, ordinal, expected_ordinal, decoder, budget);
        budget.switch_bucket(crate::resource::Bucket::Input);
        self.failure = match result {
            Ok(
                Admission::MissingConstant
                | Admission::Duplicate
                | Admission::TypeMismatch
                | Admission::RenovationMismatch,
            ) => Some(ResourceError::Invariant.failure_report()),
            _ => result.as_ref().err().copied(),
        };
        result
    }
    /// A reader introduced after a literal escaped in a definition could
    /// otherwise reduce without ever forcing its argument. Recheck the current
    /// committed prefix before any new judgment, including theorem reuse.
    fn guard_byte_readers(
        &self,
        decoder: &Decoder,
        budget: &mut Budget,
    ) -> Result<(), FailureReport> {
        if decoder.syntax().2.has_byte_literal()
            && self
                .environment
                .byte_symbols(self.environment.len(), None, decoder.syntax().0, budget)
                .map_err(ResourceError::failure_report)?
                .is_none()
        {
            return Err(unsupported());
        }
        Ok(())
    }

    // No publication, queued jobs or positive replay after a failed
    // reader guard. The fresh lane can supply a single negative only.
    fn check_byte_reader_conflict(
        &mut self,
        request: &Request<'_>,
        decoder: &mut Decoder,
        budget: &mut Budget,
    ) -> Result<Admission, FailureReport> {
        let (names, levels, expressions) = decoder.syntax();
        let value = request.value.ok_or_else(unsupported)?;
        if request.kind != Kind::Theorem
            || request.safety != Safety::Safe
            || !request.parameters.is_empty()
            || self
                .environment
                .lookup(request.name, self.environment.len(), names, budget)
                .map_err(ResourceError::failure_report)?
                .is_some()
            || self
                .universe
                .scan(
                    &self.environment,
                    &[request.ty, value],
                    names,
                    expressions,
                    levels,
                    budget,
                )
                .map_err(ResourceError::failure_report)?
        {
            return Err(unsupported());
        }
        let scope = Scope {
            formation: None,
            parameters: request.parameters,
            before: self.environment.len(),
            mode: Mode::Safe,
            expression_end: expressions.len(),
            level_end: levels.len(),
        };
        let result = decoder
            .declaration_session(budget, |work| {
                work.check_input_scope_with_summary(
                    request.parameters,
                    &[request.ty, value],
                    None,
                )?;
                if super::kernel::byte_reader_difference(
                    &self.environment,
                    request,
                    &scope,
                    work.names,
                    work.expressions,
                    work.levels,
                    work.budget,
                    work.session.lane,
                )
                .map_err(Stop::Normalization)?
                {
                    return Err(Stop::Judgment(Negative::RenovationConcreteMismatch));
                }
                Ok(())
            })
            .map_err(|error| error.failure_report())?;
        if result == Some(Negative::RenovationConcreteMismatch) {
            Ok(Admission::RenovationMismatch)
        } else {
            Err(unsupported())
        }
    }

    fn check_inner(
        &mut self,
        request: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        axiom_policy: crate::AxiomPolicy,
        pending: Option<&mut super::frozen::Pending>,
    ) -> Result<Admission, FailureReport> {
        if let Err(failure) = self.guard_byte_readers(decoder, budget) {
            if failure == unsupported() && self.checked.checked_add(1) == Some(ordinal) {
                return self.check_byte_reader_conflict(request, decoder, budget);
            }
            return Err(failure);
        }
        budget
            .charge_work(1)
            .map_err(ResourceError::failure_report)?;
        let next = self
            .checked
            .checked_add(1)
            .ok_or_else(|| ResourceError::Counter.failure_report())?;
        if ordinal != next {
            return Err(ResourceError::Invariant.failure_report());
        }
        if (request.kind == Kind::Axiom) != request.value.is_none() {
            return Err(unsupported());
        }
        let (names, _, _) = decoder.syntax();
        // Policy permits an attempt only. Checkedness still comes from all
        // ordinary validation below; no policy state is installed or cached.
        if axiom_policy == crate::AxiomPolicy::ExcludeNativeMarked
            && request
                .axiom_marker(names, budget)
                .map_err(ResourceError::failure_report)?
                == Marker::Excluded
        {
            return Err(FailureReport {
                outcome: FailureOutcome::Decline,
                code: "support.policy",
            });
        }
        if self
            .environment
            .lookup(request.name, self.environment.len(), names, budget)
            .map_err(ResourceError::failure_report)?
            .is_some()
        {
            // Exact lookup found an earlier validated declaration. This is the
            // Freshness negative, not a failed typing/conversion route.
            // The owner remains poisoned; only retirement and reporting may follow.
            return Ok(Admission::Duplicate);
        }
        if request.kind == Kind::Definition {
            match request.safety {
                Safety::Safe => {}
                // With no group information keep the prior-only judgment.
                Safety::Partial if request.all.is_empty() => {}
                Safety::Partial if request.all != [request.name] => return Err(unsupported()),
                Safety::Unsafe | Safety::Partial => {
                    return self.check_unsafe_candidate(request, next, decoder, budget);
                }
            }
        }
        // The original roots and committed prefix stay fixed until publication.
        // Preparation may create temporary syntax, never change these roots.
        let (names, levels, expressions) = decoder.syntax();
        let raw_universe = self
            .universe
            .scan(
                &self.environment,
                &[request.ty, request.value.unwrap_or(request.ty)],
                names,
                expressions,
                levels,
                budget,
            )
            .map_err(ResourceError::failure_report)?;
        let judgment = Ordinary {
            raw_imax_rebuild: raw_universe,
            environment: &self.environment,
            retention: &mut self.retention,
            theorem_judgments: &mut self.theorem_judgments,
        };
        let result = judgment.check(request, ordinal, decoder, budget, axiom_policy, pending)?;
        if let Some(negative) = result {
            return Ok(negative);
        }
        // Original fields only. All generated syntax/locals/cache retirement
        // succeeded before publication; no fallible check follows insertion.
        let (names, levels, expressions) = decoder.syntax();
        let certificate =
            Environment::prepare_annotation(request, names, levels, expressions, budget)
                .map_err(ResourceError::failure_report)?;
        let predicates = self
            .environment
            .prepare_predicate_definition(request, names, levels, expressions, budget)
            .map_err(ResourceError::failure_report)?;
        let string = self
            .environment
            .prepare_string_definition(
                self.environment.string,
                request,
                names,
                levels,
                expressions,
                budget,
            )
            .map_err(ResourceError::failure_report)?;
        let native_natural = self
            .environment
            .prepare_native_natural_definition(
                self.environment.native_natural,
                &string,
                request,
                names,
                levels,
                expressions,
                budget,
            )
            .map_err(ResourceError::failure_report)?;
        let finite = self
            .environment
            .prepare_finite_definition(
                self.environment.finite,
                request,
                names,
                levels,
                expressions,
                budget,
            )
            .map_err(ResourceError::failure_report)?;
        let pending = if request.kind == Kind::Axiom {
            budget.switch_bucket(crate::resource::Bucket::Report);
            let pending = self.axioms.prepare(ordinal, request.name, names, budget);
            budget.switch_bucket(crate::resource::Bucket::Declaration);
            Some(pending.map_err(ResourceError::failure_report)?)
        } else {
            None
        };
        self.environment
            .publish_validated(request, names, budget)
            .map_err(ResourceError::failure_report)?;
        if raw_universe {
            self.environment
                .mark_published_raw_universe()
                .map_err(ResourceError::failure_report)?;
        }
        self.environment.commit_annotation(certificate);
        self.environment.commit_predicates(predicates);
        self.environment.native_natural = native_natural;
        self.environment.string = string;
        self.environment.finite = finite;
        if let Some(pending) = pending {
            pending.commit();
        }
        self.checked = next;
        budget.checked_declarations(next);
        budget.observe(Event::DeclarationsInstalled, 1);
        Ok(Admission::Installed)
    }
    /// Usable prefix only: this is not evidence of clean EOF or whole-file
    /// acceptance. An interrupted owner cannot expose a success-shaped summary.
    pub(crate) fn prefix(&self) -> Result<(u64, &[u8]), FailureReport> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        Ok((self.checked, self.axioms.encoded()))
    }
    // Stream completion calls this on EOF and early justified rejection; the
    // later State retirement is idempotent. No semantic cache enters Complete.
    pub(super) fn retire_retention(&mut self, budget: &mut Budget) -> Result<(), ResourceError> {
        let retained = self.retention.retire(budget);
        let judgments = self.theorem_judgments.retire(budget);
        super::kernel::select_cleanup([retained, judgments, self.universe.retire(budget)])
    }
    pub(crate) fn retire(self, budget: &mut Budget) -> Result<(), ResourceError> {
        let Self {
            mut universe,
            environment,
            mut retention,
            theorem_judgments: mut judgments,
            axioms,
            ..
        } = self;
        let retained_release = retention.retire(budget);
        let judgment_release = judgments.retire(budget);
        let env_release = environment.retire(budget);
        let axiom_release = axioms.retire(budget);
        super::kernel::select_cleanup([
            universe.retire(budget),
            retained_release,
            judgment_release,
            env_release,
            axiom_release,
        ])
    }
}
