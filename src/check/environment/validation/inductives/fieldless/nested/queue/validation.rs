//! Type formation for owned expanded templates, never an admission result.
//! All generated-root failures return to the terminal outer owner. No inferred
//! fact, auxiliary signature or phase token can outlive that owner.
use super::*;
use crate::check::environment::SignatureStageCheckpoint;
use crate::syntax::levels::ScopeError;

impl Queue {
    pub(super) fn check_constructor_names(
        &self,
        work: &mut Working<'_>,
        environment: &Environment,
    ) -> Result<(), Stop> {
        // A prior declaration cannot capture a generated symbolic constructor.
        // Current input names already passed the reserved-namespace scan.
        for constructor in &self.constructors {
            if environment
                .lookup(
                    constructor.helper,
                    environment.len(),
                    work.names,
                    work.budget,
                )?
                .is_some()
            {
                return Err(Stop::Unsupported);
            }
        }
        Ok(())
    }
    #[allow(clippy::too_many_arguments)]
    pub(in super::super) fn check_expanded_types(
        &self,
        request: &Request<'_>,
        order: &Order,
        work: &mut Working<'_>,
        environment: &mut Environment,
        phase: Formation,
        checkpoint: SignatureStageCheckpoint,
        ends: (usize, usize),
        publication: &mut Publication,
    ) -> Result<(), Stop> {
        let first = request.types.first().ok_or(ResourceError::Invariant)?;
        let parameters = list(request.names, first.parameters)?;
        let scope = |phase: Formation| Scope {
            parameters,
            before: phase.before(),
            mode: Mode::Safe,
            expression_end: ends.0,
            level_end: ends.1,
            formation: Some(phase),
        };
        // Discovery precedes all helper rewriting: recipes still mention only
        // committed declarations and original family signatures. Check each
        // saved dropped application once before expanded authority can hide it.
        // Closure checks it in its complete common parameter telescope; a
        // helper body has no inherited checkedness certificate here.
        if first.num_params != 0 {
            for key in &self.keys {
                work.check_root_scope(parameters, &[key.root])
                    .map_err(generated_failure)?;
                work.infer_at(key.root, ReductionPath::start(), scope(phase), environment)
                    .map_err(generated_failure)?;
            }
        }
        // Dropped applications may refer to the original signatures.
        // The helper types themselves must form without those signatures.
        environment.retire_signature_stage(checkpoint, phase, work.names, work.budget)?;
        let prior = Scope {
            parameters,
            before: environment.len(),
            mode: Mode::Safe,
            expression_end: ends.0,
            level_end: ends.1,
            formation: None,
        };
        for family in &self.families {
            check_type(family.ty, prior, work, environment)?;
        }
        let checkpoint = environment.signature_stage_checkpoint()?;
        let mut members = Vec::new();
        let mut derived = recursors::Derived::default();
        let result = (|| {
            for &index in &order.families {
                push(
                    &mut members,
                    request.types[index as usize].name,
                    work.budget,
                )?;
            }
            for family in &self.families {
                push(&mut members, family.helper, work.budget)?;
            }
            // Freeze generated lookup bounds separately from the imported
            // frontiers. This capability grants signature typing only.
            let mut phase = environment.begin_auxiliary_stage(
                ends.0,
                ends.1,
                work.expressions,
                work.levels,
                work.budget,
            )?;
            for (name, ty) in order
                .families
                .iter()
                .map(|&index| {
                    let family = &request.types[index as usize];
                    (family.name, family.ty)
                })
                .chain(
                    self.families
                        .iter()
                        .map(|family| (family.helper, family.ty)),
                )
            {
                phase = environment.stage_signature(
                    phase,
                    SignatureInput {
                        kind: SignatureKind::Inductive,
                        name,
                        parameters,
                        ty,
                        all: &members,
                    },
                    work.names,
                    work.budget,
                )?;
            }
            if self.original_constructors.len() != order.constructors.len() {
                return Err(ResourceError::Invariant.into());
            }
            let expanded = expanded::Expanded::new(self, request, order)?;
            self.check_constructor_names(work, environment)?;
            for &root in &self.original_constructors {
                work.check_root_scope(parameters, &[root])
                    .map_err(generated_failure)?;
            }
            for constructor in &self.constructors {
                work.check_root_scope(parameters, &[constructor.ty])
                    .map_err(generated_failure)?;
            }
            if !expanded.raw(work)? {
                return Err(Stop::Unsupported);
            }
            with_scratch(work, |work, scratch| {
                scratch
                    .family(work, &expanded, scope(phase), environment)
                    .map_err(|error| match error {
                        Stop::Unsupported if scratch.disjoint_sorts => {
                            Stop::Judgment(if first.renovation.is_some() {
                                Negative::RenovationInductiveMismatch
                            } else {
                                Negative::TypeMismatch
                            })
                        }
                        other => generated_derivation_failure(other),
                    })?;
                if let Some(flags) = first.renovation {
                    let level = scratch.result.ok_or(ResourceError::Invariant)?;
                    let result = work.levels.get(level, work.budget)?;
                    if flags.impredicative() && result.zero() != LevelZero::Zero {
                        publication.renovation_mismatch = true;
                        return Ok(());
                    }
                    if flags.large() && result.positive() != LevelPositive::Proven {
                        let one = work.levels.append(
                            LevelKind::Succ(LevelId::ZERO),
                            work.names,
                            work.budget,
                        )?;
                        if !work.levels.with_helpers(work.names, work.budget, |h| {
                            h.renovation_dominates(level, one)
                        })? {
                            publication.renovation_mismatch = true;
                            return Ok(());
                        }
                    }
                    if flags.impredicative() {
                        for helper in &self.families {
                            let prior = environment
                                .inductive(
                                    helper.prior,
                                    environment.len(),
                                    work.names,
                                    work.budget,
                                )?
                                .ok_or(ResourceError::Invariant)?;
                            if prior.permissions.has_projections() {
                                publication.renovation_mismatch = true;
                                return Ok(());
                            }
                        }
                    }
                    scratch.explicit_impredicativity = Some(flags.impredicative());
                }
                if !scratch
                    .constructors(work, &expanded, scope(phase), environment)
                    .map_err(generated_derivation_failure)?
                {
                    if scratch.negative_domain {
                        return Err(Stop::Judgment(if first.renovation.is_some() {
                            Negative::RenovationInductiveMismatch
                        } else {
                            Negative::TypeMismatch
                        }));
                    }
                    return Err(Stop::Unsupported);
                }
                if first.renovation.is_some() {
                    for (member, &input) in order.families.iter().enumerate() {
                        let family = &request.types[input as usize];
                        let flags = family.renovation.ok_or(ResourceError::Invariant)?;
                        if (flags.eta() && scratch.recursive)
                            || (flags.projections()
                                && (family.constructors.len != 1
                                    || scratch.family_indices(member)? != 0))
                        {
                            publication.renovation_mismatch = true;
                            return Ok(());
                        }
                    }
                }
                recursors::derive(
                    &expanded,
                    request,
                    scratch,
                    work,
                    environment,
                    scope(phase),
                    checkpoint,
                    &mut derived,
                )
                .map_err(generated_failure)?;
                Ok(())
            })?;
            if publication.renovation_mismatch {
                return Ok(());
            }
            let restored =
                self.restore_and_recheck(request, order, &mut derived, work, environment, ends);
            publication.renovation_mismatch = derived.renovation_rule_mismatch;
            restored?;
            self.capture_publication(request, order, &mut derived, publication, work, environment)?;
            // No metadata, recursor or admission certificate is prepared here.
            // The outer terminal owner retires this entire auxiliary stage
            // before the expression session is rolled back.
            Ok(())
        })();
        derived.retire(work.budget)?;
        release(members, work.budget)?;
        result
    }
}
fn check_type(
    root: ExprId,
    scope: Scope<'_>,
    work: &mut Working<'_>,
    environment: &Environment,
) -> Result<(), Stop> {
    work.check_root_scope(scope.parameters, &[root])
        .map_err(generated_failure)?;
    work.check_type(root, false, ReductionPath::start(), scope, environment)
        .map(|_| ())
        .map_err(generated_failure)
}
pub(super) fn generated_failure(error: Stop) -> Stop {
    match error {
        Stop::Judgment(_) => ResourceError::Invariant.into(),
        Stop::Scope(ScopeError::DuplicateParameter(_)) => Stop::Unsupported,
        // Required lookup failures remain inconclusive observations about our
        // generated syntax, never MissingConstant/UnsafeReference rejections.
        Stop::Inference(error) => Stop::Observation(error),
        other => other,
    }
}

// A negative judgment about the translated block is not yet a justified public
// judgment about the input: restoration/computation preservation is unfinished.
fn generated_derivation_failure(error: Stop) -> Stop {
    match error {
        Stop::Judgment(_) => Stop::Unsupported,
        other => generated_failure(other),
    }
}
