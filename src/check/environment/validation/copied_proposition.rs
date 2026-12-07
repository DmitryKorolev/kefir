//! This query is scoped to a theorem whose original statement
//! passed formation. Its result is an observation of the copied statement.
use super::{Environment, Scope, Stop, Working};
use crate::resource::{ReductionPath, ResourceError};
use crate::syntax::expressions::{ExprId, ExprKind};
use crate::syntax::levels::{LevelKind, NameId};

// Only a completed classification constructs this observation, local to the
// checked original theorem and its current copied statement.
pub(super) struct PropositionApplication {
    name: NameId,
    unary: bool,
    path: ReductionPath,
}

pub(super) fn constant_application(
    work: &mut Working<'_>,
    root: ExprId,
    scope: Scope<'_>,
    environment: &Environment,
) -> Result<Option<PropositionApplication>, Stop> {
    let mut head = root;
    let mut arity = 0usize;
    let name = loop {
        work.budget.charge_work(1)?;
        match work.expressions.get(head, work.budget)?.kind(
            work.expressions,
            work.levels,
            work.budget,
        )? {
            ExprKind::App(function, _) => {
                head = function;
                arity = arity.checked_add(1).ok_or(ResourceError::Counter)?;
            }
            ExprKind::Constant(name, _) if arity != 0 => break name,
            _ => return Ok(None),
        }
    };
    let inferred = work.infer_at(head, ReductionPath::start(), scope, environment)?;
    let mut result = inferred.ty;
    for _ in 0..arity {
        work.budget.charge_work(1)?;
        let ExprKind::Pi(_, _, body, _) = work.expressions.get(result, work.budget)?.kind(
            work.expressions,
            work.levels,
            work.budget,
        )?
        else {
            return Ok(None);
        };
        result = body;
    }
    // Substitution preserves every literal Pi constructor above and the
    // closed final sort below, even when intermediate domains are dependent.
    let (level, path) = match work.expressions.get(result, work.budget)?.kind(
        work.expressions,
        work.levels,
        work.budget,
    )? {
        ExprKind::Sort(level) => (level, inferred.path),
        ExprKind::Constant(alias, []) => {
            use super::super::StoredKind;
            use super::{Kind, Safety};
            let Some(alias) = environment.lookup(alias, scope.before, work.names, work.budget)?
            else {
                return Ok(None);
            };
            if alias.kind != StoredKind::Ordinary(Kind::Definition)
                || alias.safety != Safety::Safe
                || !alias.parameters.is_empty()
            {
                return Ok(None);
            }
            let Some(body) = alias.value else {
                return Ok(None);
            };
            // Limit the optional route to a single transparent definition of
            // a literal sort. More complex aliases keep ordinary formation.
            if !matches!(
                work.expressions.get(body, work.budget)?.kind(
                    work.expressions,
                    work.levels,
                    work.budget
                )?,
                ExprKind::Sort(_)
            ) {
                return Ok(None);
            }
            // The bare monomorphic constant has no term argument or free
            // binder. Instantiating the traversed Pis leaves it unchanged.
            let exposed = scope
                .expose(
                    result,
                    inferred.path,
                    environment,
                    work.expressions,
                    work.levels,
                    work.names,
                    work.context,
                    work.budget,
                )
                .map_err(Stop::Observation)?;
            let ExprKind::Sort(level) = work
                .expressions
                .get(exposed.expression, work.budget)?
                .kind(work.expressions, work.levels, work.budget)?
            else {
                return Ok(None);
            };
            (level, exposed.path)
        }
        _ => return Ok(None),
    };
    Ok(
        matches!(work.levels.get(level, work.budget)?.kind(), LevelKind::Zero).then_some(
            PropositionApplication {
                name,
                unary: arity == 1,
                path,
            },
        ),
    )
}

// The current proof type and the copied proposition must expose distinct
// rigid heads under one of the completed comparisons.
pub(super) fn sort_against_rigid_proposition(
    work: &mut Working<'_>,
    body_type: ExprId,
    application: PropositionApplication,
    original_path: ReductionPath,
    proof_path: ReductionPath,
    scope: Scope<'_>,
    environment: &Environment,
) -> Result<bool, Stop> {
    use super::super::{StoredKind, normalization::full::comparison::intrinsic_candidate};
    use super::{Kind, Safety};
    if !matches!(
        work.expressions.get(body_type, work.budget)?.kind(
            work.expressions,
            work.levels,
            work.budget
        )?,
        ExprKind::Sort(_)
    ) {
        return Ok(false);
    }
    let head = application.name;
    let Some(entry) = environment.lookup(head, scope.before, work.names, work.budget)? else {
        return Ok(false);
    };
    if entry.safety != Safety::Safe {
        return Ok(false);
    }
    if entry.kind == StoredKind::Ordinary(Kind::Axiom) {
        if !intrinsic_candidate(head, work.names, work.budget)? {
            return Ok(true);
        }
        // The unary Nat rule is successor. A single term cannot saturate
        // addition or any inner prefix of it. The axiom itself has no delta.
        use crate::syntax::names::Component;
        if application.unary
            && let Some((namespace, Component::String("add"))) =
                work.names.view(head, work.budget)?
            && let Some((NameId::ANONYMOUS, Component::String("Nat"))) =
                work.names.view(namespace, work.budget)?
        {
            return Ok(true);
        }
        return Ok(false);
    }
    if !application.unary
        || entry.kind != StoredKind::Ordinary(Kind::Definition)
        || intrinsic_candidate(head, work.names, work.budget)?
    {
        return Ok(false);
    }
    let value = entry.value.ok_or(ResourceError::Invariant)?;
    let ExprKind::Lambda(_, _, body, _) = work.expressions.get(value, work.budget)?.kind(
        work.expressions,
        work.levels,
        work.budget,
    )?
    else {
        return Ok(false);
    };
    let ExprKind::Constant(result, []) = work.expressions.get(body, work.budget)?.kind(
        work.expressions,
        work.levels,
        work.budget,
    )?
    else {
        return Ok(false);
    };
    let Some(axiom) = environment.lookup(result, scope.before, work.names, work.budget)? else {
        return Ok(false);
    };
    if axiom.kind != StoredKind::Ordinary(Kind::Axiom)
        || axiom.safety != Safety::Safe
        || !axiom.parameters.is_empty()
        || intrinsic_candidate(result, work.names, work.budget)?
    {
        return Ok(false);
    }
    let super::super::TypeSource::Original(ty) = axiom.ty else {
        return Ok(false);
    };
    let ExprKind::Sort(level) =
        work.expressions
            .get(ty, work.budget)?
            .kind(work.expressions, work.levels, work.budget)?
    else {
        return Ok(false);
    };
    if !matches!(work.levels.get(level, work.budget)?.kind(), LevelKind::Zero) {
        return Ok(false);
    }
    // The original definition was checked when installed. Its literal lambda
    // and bare monomorphic result are preserved by universe substitution;
    // substituting the argument cannot change the closed result either.
    work.budget.charge_work(2)?;
    rigid_result_path(original_path, application.path, proof_path)?;
    Ok(true)
}

fn rigid_result_path(
    original: ReductionPath,
    copied: ReductionPath,
    proof: ReductionPath,
) -> Result<ReductionPath, ResourceError> {
    original
        .maximum(copied)
        .maximum(proof)
        .after_reduction()?
        .after_reduction()
}
