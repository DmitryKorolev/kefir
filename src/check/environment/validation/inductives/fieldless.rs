//! One safe family with nonrecursive or supported functional recursive fields and parameters/indices.
use super::*;
use crate::check::environment::{
    EliminationPermissions, Environment, Formation, InductivePermissions, NullaryMetadata,
    NullaryRule, StoredKind,
};
use crate::decode::primitive_decode::inductives::{Inductive, RenovationFlags};
use crate::syntax::levels::{LevelPositive, LevelZero};
mod families;
mod memo;
mod mutual;
mod nested;
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<(ExprId, bool)>() == 8);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<(ExprId, u32, bool)>() == 12);
mod scheme;

#[cfg(feature = "introspection")]
fn capture_work(
    work: &mut Working<'_>,
    declaration: NameId,
    rules: &[crate::report::failure_snapshot::Rule],
    identities: &[crate::report::failure_snapshot::Identity],
) {
    use crate::check::diagnostic::Sources;
    use crate::report::failure_snapshot::{Capture, Snapshot};
    if work
        .budget
        .failure_snapshot()
        .is_some_and(crate::report::failure_snapshot::Snapshot::has_rules)
    {
        return;
    }
    let snapshot = Snapshot::capture(Capture {
        declaration: Some(declaration),
        rules,
        identities,
        invariant: None,
        delayed: None,
        mismatch: None,
        sources: Sources {
            expressions: work.expressions,
            levels: work.levels,
            names: work.names,
            locals: Some(work.context),
        },
    });
    work.budget.capture_failure(snapshot);
}

/// Single-family premises, evaluated on the checked family
/// and constructor layout. A missing positivity proof cannot refute a flag.
fn renovation_permissions(
    flags: RenovationFlags,
    result: crate::syntax::levels::LevelId,
    work: &mut Working<'_>,
    indices: usize,
    recursive: bool,
    constructors: &[NullaryRule],
) -> Result<Option<InductivePermissions>, Stop> {
    let level = work.levels.get(result, work.budget)?;
    let zero = level.zero();
    let mut data_major = level.positive() == LevelPositive::Proven;
    if (flags.impredicative() && zero != LevelZero::Zero)
        || (flags.projections()
            && (flags.impredicative() || constructors.len() != 1 || indices != 0))
        || (flags.eta() && (!flags.projections() || recursive))
        || (flags.k()
            && (zero != LevelZero::Zero || !matches!(constructors, [rule] if rule.num_fields == 0)))
        || (flags.large() && flags.impredicative())
    {
        return Ok(None);
    }
    if flags.large()
        && !data_major
        && !(constructors.is_empty() || (constructors.len() == 1 && (flags.eta() || flags.k())))
    {
        let one = work.levels.append(
            crate::syntax::levels::LevelKind::Succ(crate::syntax::levels::LevelId::ZERO),
            work.names,
            work.budget,
        )?;
        data_major = work.levels.with_helpers(work.names, work.budget, |h| {
            h.renovation_dominates(result, one)
        })?;
        if !data_major {
            return Ok(None);
        }
    }
    Ok(Some(
        InductivePermissions::renovation(
            EliminationPermissions::new(flags.large(), flags.impredicative()),
            flags.k(),
            flags.projections(),
            flags.eta(),
        )
        .with_data_major(data_major),
    ))
}

fn parameters_equal(
    names: &Names,
    a: &[NameId],
    b: &[NameId],
    budget: &mut Budget,
) -> Result<bool, ResourceError> {
    if a.len() != b.len() {
        return Ok(false);
    }
    budget.charge_work(a.len() as u64 + 1)?;
    for (&a, &b) in a.iter().zip(b) {
        if !same(names, a, b, budget)? {
            return Ok(false);
        }
    }
    Ok(true)
}
fn with_scratch<T>(
    work: &mut Working<'_>,
    f: impl FnOnce(&mut Working<'_>, &mut scheme::Scratch) -> Result<T, Stop>,
) -> Result<T, Stop> {
    let mut scratch = scheme::Scratch::default();
    let result = f(work, &mut scratch);
    scratch.retire(work, result.is_ok())?;
    result
}
fn fresh_index(
    names: &Names,
    name: NameId,
    b: &mut Budget,
) -> Result<Option<usize>, ResourceError> {
    let Some((prefix, Component::String(text))) = names.view(name, b)? else {
        return Ok(None);
    };
    if !same(names, prefix, NameId::ANONYMOUS, b)? {
        return Ok(None);
    }
    b.charge_work(text.len() as u64 + 1)?;
    if text == "u" {
        return Ok(Some(0));
    }
    let Some(digits) = text.strip_prefix("u_") else {
        return Ok(None);
    };
    if digits.is_empty() || digits.starts_with('0') {
        return Ok(None);
    }
    Ok(digits.bytes().try_fold(0usize, |n, c| {
        if c.is_ascii_digit() {
            n.checked_mul(10)?.checked_add(usize::from(c - b'0'))
        } else {
            None
        }
    }))
}
fn fresh_parameter(
    names: &Names,
    parameters: &[NameId],
    candidate: NameId,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    let Some(index) = fresh_index(names, candidate, b)? else {
        return Ok(false);
    };
    if index > parameters.len() {
        return Ok(false);
    }
    for n in 0..=index {
        let mut found = false;
        for &p in parameters {
            b.charge_work(1)?;
            found |= fresh_index(names, p, b)? == Some(n);
        }
        if !found {
            return Ok(n == index);
        }
    }
    Ok(false)
}
fn raw_kind<'a>(work: &'a mut Working<'_>, id: ExprId) -> Result<ExprKind<'a>, Stop> {
    Ok(work
        .expressions
        .get(id, work.budget)?
        .kind(work.expressions, work.levels, work.budget)?)
}
// Only the generated binder domain changes. Raw syntax has already undergone
// occurrence/uniformity traversal, and ordinary checking inspects every argument.
// A wrapped recursive occurrence unsupported by that raw pass still declines.
fn generated_domain(
    work: &mut Working<'_>,
    environment: &Environment,
    mut domain: ExprId,
) -> Result<ExprId, Stop> {
    loop {
        let mut head = domain;
        let mut first = None;
        let mut arguments = 0usize;
        while let ExprKind::App(function, argument) = raw_kind(work, head)? {
            arguments = arguments.checked_add(1).ok_or(ResourceError::Counter)?;
            first = Some(argument);
            head = function;
        }
        let ExprKind::Constant(name, _) = raw_kind(work, head)? else {
            return Ok(domain);
        };
        let Some((slot, arity)) =
            crate::check::environment::annotations::annotation(name, work.names, work.budget)?
        else {
            return Ok(domain);
        };
        if arguments != arity {
            return Ok(domain);
        }
        // Syntax support is checked through ordinary declaration validation; no
        // annotation name, including autoParam, bypasses the identity certificate.
        if !environment.certified_annotation(
            name,
            slot,
            environment.len(),
            work.names,
            work.budget,
        )? {
            return Err(Stop::Unsupported);
        }
        domain = first.ok_or(ResourceError::Invariant)?;
    }
}
fn no_block(
    work: &mut Working<'_>,
    root: ExprId,
    families: &families::FamilySet,
) -> Result<bool, Stop> {
    no_matching_family(work, root, |name, names, budget| {
        Ok(families.find(name, names, budget)?.is_some())
    })
}
fn no_matching_family(
    work: &mut Working<'_>,
    root: ExprId,
    member: impl Fn(NameId, &Names, &mut Budget) -> Result<bool, ResourceError>,
) -> Result<bool, Stop> {
    let mut todo = Vec::new();
    let mut completed = memo::Memo::default();
    fn push(
        work: &mut Working<'_>,
        todo: &mut Vec<(ExprId, bool)>,
        id: (ExprId, bool),
    ) -> Result<(), Stop> {
        work.budget.reserve_frames(1)?;
        if let Err(error) = scheme::push(work, todo, id) {
            work.budget.release_frames(1)?;
            return Err(error);
        }
        Ok(())
    }
    let result = (|| {
        push(work, &mut todo, (root, false))?;
        while let Some((id, finish)) = todo.pop() {
            work.budget.release_frames(1)?;
            work.budget.charge_work(1)?;
            work.budget.observe(Event::MachineSteps, 1);
            if finish {
                completed.insert(id, 0, work.budget)?;
                continue;
            }
            if completed.contains(id, 0, work.budget)? {
                continue;
            }
            push(work, &mut todo, (id, true))?;
            match raw_kind(work, id)? {
                #[allow(
                    clippy::collapsible_match,
                    reason = "keeps the fallible membership query out of a match guard"
                )]
                ExprKind::Constant(name, _) => {
                    if member(name, work.names, work.budget)? {
                        return Ok(false);
                    }
                }
                ExprKind::App(a, b) | ExprKind::Pi(_, a, b, _) | ExprKind::Lambda(_, a, b, _) => {
                    push(work, &mut todo, (b, false))?;
                    push(work, &mut todo, (a, false))?;
                }
                ExprKind::Let(_, a, b, c, _) => {
                    push(work, &mut todo, (c, false))?;
                    push(work, &mut todo, (b, false))?;
                    push(work, &mut todo, (a, false))?;
                }
                ExprKind::Projection(name, _, a) => {
                    if member(name, work.names, work.budget)? {
                        return Ok(false);
                    };
                    push(work, &mut todo, (a, false))?;
                }
                ExprKind::MData(..) => return Err(Stop::Unsupported),
                ExprKind::Bound(_)
                | ExprKind::Free(_)
                | ExprKind::Sort(_)
                | ExprKind::Natural(_)
                | ExprKind::String(_)
                | ExprKind::ByteArray(_) => (),
            }
        }
        Ok(true)
    })();
    let remaining = todo.len();
    let bytes = todo.capacity() * 8;
    drop(todo);
    let frames = work.budget.release_frames(remaining);
    let storage = work.budget.release(bytes as u64);
    frames?;
    storage?;
    completed.retire(work.budget)?;
    result
}
// Syntax-only family identity: the raw pass never consumes serialized flags.
#[derive(Clone, Copy)]
struct RawFamily {
    name: NameId,
    num_params: u32,
}
trait RawFamilies {
    const ORIGINAL: bool = false;
    fn raw_family(&self, index: usize) -> Result<RawFamily, ResourceError>;
}
impl RawFamilies for [Inductive] {
    const ORIGINAL: bool = true;
    fn raw_family(&self, index: usize) -> Result<RawFamily, ResourceError> {
        let family = self.get(index).ok_or(ResourceError::Invariant)?;
        Ok(RawFamily {
            name: family.name,
            num_params: family.num_params,
        })
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RawConstructor {
    LambdaParameter,
    NonuniformParameter,
    Valid,
    FieldMismatch,
    RecursiveIndexMismatch,
    ResultMismatch,
}

// The raw parameter rule uses syntax, not conversion. Each raw
// recursive occurrence must supply the original parameter binders, in order.
// Check only a full parameter spine here. Other shapes retain the fallback.
fn nonuniform_parameters(
    work: &mut Working<'_>,
    family: RawFamily,
    mut root: ExprId,
    depth: u32,
) -> Result<bool, Stop> {
    if family.num_params == 0 || depth < family.num_params {
        return Ok(false);
    }
    let mut different = false;
    for i in (0..family.num_params).rev() {
        let ExprKind::App(head, arg) = raw_kind(work, root)? else {
            return Ok(false);
        };
        different |= !matches!(raw_kind(work,arg)?,ExprKind::Bound(n) if n==depth-1-i);
        root = head;
    }
    let ExprKind::Constant(name, _) = raw_kind(work, root)? else {
        return Ok(false);
    };
    Ok(different && same(work.names, name, family.name, work.budget)?)
}

fn raw_constructor(
    work: &mut Working<'_>,
    family: &Inductive,
    members: &families::FamilySet,
    block: &[Inductive],
    parameters: &[NameId],
    ty: ExprId,
) -> Result<RawConstructor, Stop> {
    raw_constructor_template(
        work,
        RawFamily {
            name: family.name,
            num_params: family.num_params,
        },
        members,
        block,
        parameters,
        ty,
    )
}
fn raw_constructor_template<T: RawFamilies + ?Sized>(
    work: &mut Working<'_>,
    family: RawFamily,
    members: &families::FamilySet,
    block: &T,
    parameters: &[NameId],
    ty: ExprId,
) -> Result<RawConstructor, Stop> {
    let mut current = ty;
    for _ in 0..family.num_params {
        let (domain, body) = match raw_kind(work, current)? {
            ExprKind::Pi(_, domain, body, _) => (domain, body),
            // At a type position a lambda can only infer a Pi, never a Sort.
            // A generated auxiliary is not evidence about the original input.
            ExprKind::Lambda(..) if T::ORIGINAL => return Ok(RawConstructor::LambdaParameter),
            _ => return Err(Stop::Unsupported),
        };
        if !no_block(work, domain, members)? {
            return Ok(RawConstructor::FieldMismatch);
        }
        current = body;
    }
    let mut fields = 0u32;
    while let ExprKind::Pi(_, domain, body, _) = raw_kind(work, current)? {
        let depth = family
            .num_params
            .checked_add(fields)
            .ok_or(ResourceError::Counter)?;
        let shape = raw_uniform_block(work, block, members, parameters, domain, depth)?;
        if shape != RawConstructor::Valid {
            if shape == RawConstructor::NonuniformParameter {
                return Ok(shape);
            }
            if family.num_params == 0
                && matches!(
                    work.levels.profile(),
                    crate::check::rules::RuleProfile::LeanExport320
                )
                && raw_recursive_index(work, family.name, domain)?
            {
                return Ok(RawConstructor::RecursiveIndexMismatch);
            }
            return Ok(RawConstructor::FieldMismatch);
        }
        fields = fields.checked_add(1).ok_or(ResourceError::Counter)?;
        current = body;
    }
    let depth = family
        .num_params
        .checked_add(fields)
        .ok_or(ResourceError::Counter)?;
    if raw_family_template(work, family, members, parameters, current, depth)? {
        Ok(RawConstructor::Valid)
    } else {
        Ok(RawConstructor::ResultMismatch)
    }
}
/// A manifest Pi telescope ending in the new family has a rigid head
/// during positivity. The no-parameters caller makes each argument an index.
fn raw_recursive_index(
    work: &mut Working<'_>,
    family: NameId,
    mut root: ExprId,
) -> Result<bool, Stop> {
    while let ExprKind::Pi(_, _, body, _) = raw_kind(work, root)? {
        root = body;
    }
    let mut recursive = false;
    while let ExprKind::App(function, mut index) = raw_kind(work, root)? {
        if !recursive {
            while let ExprKind::App(head, _) = raw_kind(work, index)? {
                index = head;
            }
            if let ExprKind::Constant(name, _) = raw_kind(work, index)? {
                recursive = same(work.names, name, family, work.budget)?;
            }
        }
        root = function;
    }
    let ExprKind::Constant(name, _) = raw_kind(work, root)? else {
        return Ok(false);
    };
    Ok(recursive && same(work.names, name, family, work.budget)?)
}

// Original inner domains may reduce away an occurrence. Check raw maximal
// applications at their true binder depth first; WHNF positivity is separate.
fn raw_uniform_block<T: RawFamilies + ?Sized>(
    work: &mut Working<'_>,
    block: &T,
    members: &families::FamilySet,
    parameters: &[NameId],
    root: ExprId,
    depth: u32,
) -> Result<RawConstructor, Stop> {
    let mut todo = Vec::new();
    let mut completed = memo::Memo::default();
    let push =
        |work: &mut Working<'_>, todo: &mut Vec<(ExprId, u32, bool)>, item| -> Result<(), Stop> {
            work.budget.reserve_frames(1)?;
            if let Err(error) = scheme::push(work, todo, item) {
                work.budget.release_frames(1)?;
                return Err(error);
            }
            Ok(())
        };
    let result = (|| {
        push(work, &mut todo, (root, depth, false))?;
        while let Some((root, depth, finish)) = todo.pop() {
            work.budget.release_frames(1)?;
            work.budget.charge_work(1)?;
            if finish {
                completed.insert(root, depth, work.budget)?;
                continue;
            }
            if completed.contains(root, depth, work.budget)? {
                continue;
            }
            push(work, &mut todo, (root, depth, true))?;
            let mut head = root;
            while let ExprKind::App(function, argument) = raw_kind(work, head)? {
                push(work, &mut todo, (argument, depth, false))?;
                head = function;
            }
            match raw_kind(work, head)? {
                ExprKind::Constant(name, _) => {
                    // The approved annotation rule does not erase a raw family
                    // occurrence from a dropped default/tactic argument.
                    if crate::check::environment::annotations::annotation(
                        name,
                        work.names,
                        work.budget,
                    )?
                    .is_some()
                        && !no_block(work, root, members)?
                    {
                        return Err(Stop::Unsupported);
                    }
                    if let Some(member) = members.find(name, work.names, work.budget)?
                        && !raw_family_template(
                            work,
                            block.raw_family(member)?,
                            members,
                            parameters,
                            root,
                            depth,
                        )?
                    {
                        // Inspect the failing occurrence itself, even under a
                        // container. An incomplete spine supplies no witness.
                        if matches!(
                            work.levels.profile(),
                            crate::check::rules::RuleProfile::LeanExport320
                        ) && nonuniform_parameters(work, block.raw_family(member)?, root, depth)?
                        {
                            return Ok(RawConstructor::NonuniformParameter);
                        }
                        return Ok(RawConstructor::FieldMismatch);
                    }
                }
                ExprKind::Pi(_, domain, body, _) | ExprKind::Lambda(_, domain, body, _) => {
                    push(
                        work,
                        &mut todo,
                        (
                            body,
                            depth.checked_add(1).ok_or(ResourceError::Counter)?,
                            false,
                        ),
                    )?;
                    push(work, &mut todo, (domain, depth, false))?;
                }
                ExprKind::Let(_, ty, value, body, _) => {
                    push(
                        work,
                        &mut todo,
                        (
                            body,
                            depth.checked_add(1).ok_or(ResourceError::Counter)?,
                            false,
                        ),
                    )?;
                    push(work, &mut todo, (value, depth, false))?;
                    push(work, &mut todo, (ty, depth, false))?;
                }
                ExprKind::Projection(name, _, source) => {
                    if members.find(name, work.names, work.budget)?.is_some() {
                        return Err(Stop::Unsupported);
                    }
                    push(work, &mut todo, (source, depth, false))?;
                }
                _ => {}
            }
        }
        Ok(RawConstructor::Valid)
    })();
    let frames = todo.len();
    let bytes = todo.capacity() * 12;
    drop(todo);
    work.budget.release_frames(frames)?;
    work.budget.release(bytes as u64)?;
    completed.retire(work.budget)?;
    result
}
// Only terminal raw family spines enter this specialization after the explicit
// family-free Pi telescope. Nested or erased occurrences remain unsupported.
fn raw_family_template(
    work: &mut Working<'_>,
    family: RawFamily,
    members: &families::FamilySet,
    parameters: &[NameId],
    mut current: ExprId,
    depth: u32,
) -> Result<bool, Stop> {
    // The result must have the raw family head: reduction-equivalent wrappers
    // are not constructor result syntax. The occurrence caller already checked
    // that head; only raw_constructor can reach the completed head mismatch.
    let mut args = Vec::new();
    let result = (|| {
        loop {
            match work.expressions.get(current, work.budget)?.kind(
                work.expressions,
                work.levels,
                work.budget,
            )? {
                ExprKind::App(f, a) => {
                    scheme::push(work, &mut args, a)?;
                    current = f;
                }
                ExprKind::Constant(name, us) => {
                    if !same(work.names, name, family.name, work.budget)? {
                        return Ok(false);
                    }
                    if us.len() != parameters.len() {
                        return Ok(false);
                    }
                    work.budget.charge_work(us.len() as u64 + 1)?;
                    for (&level, &name) in us.iter().zip(parameters) {
                        let LevelKind::Param(actual) = work.levels.get(level, work.budget)?.kind()
                        else {
                            return Ok(false);
                        };
                        if !same(work.names, actual, name, work.budget)? {
                            return Ok(false);
                        }
                    }
                    break;
                }
                _ => return Ok(false),
            }
        }
        args.reverse();
        let p = family.num_params as usize;
        // A cross-family occurrence can precede common-parameter validation.
        // Untrusted target counts must never underflow the binder index.
        if args.len() < p || depth < family.num_params {
            return Ok(false);
        }
        for (index, &a) in args[..p].iter().enumerate() {
            if !matches!(raw_kind(work,a)?,ExprKind::Bound(n) if n==depth-1-index as u32) {
                return Ok(false);
            }
        }
        for &a in &args[p..] {
            if !no_block(work, a, members)? {
                return Ok(false);
            }
        }
        Ok(true)
    })();
    let bytes = args.capacity() * 4;
    drop(args);
    work.budget.release(bytes as u64)?;
    result
}
impl State {
    pub(super) fn check_fieldless(
        &mut self,
        request: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
    ) -> Result<Admission, FailureReport> {
        self.guard_byte_readers(decoder, budget)?;
        if request.types.iter().any(|family| family.num_nested != 0) {
            return self.check_original_nested(request, ordinal, decoder, budget);
        }
        if request.types.len() > 1 {
            return self.check_mutual(request, ordinal, decoder, budget);
        }
        let mut rules = Vec::new();
        let result = self.fieldless_inner(request, ordinal, decoder, budget, &mut rules);
        let bytes = rules.capacity() * crate::resource::charged::bytes::<NullaryRule>();
        drop(rules);
        if bytes != 0 {
            budget
                .release(bytes as u64)
                .map_err(ResourceError::failure_report)?;
        }
        result
    }
    fn fieldless_inner(
        &mut self,
        request: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        rules: &mut Vec<NullaryRule>,
    ) -> Result<Admission, FailureReport> {
        let resource = ResourceError::failure_report;
        budget.charge_work(32).map_err(resource)?;
        let next = self
            .checked
            .checked_add(1)
            .ok_or_else(|| resource(ResourceError::Counter))?;
        if ordinal != next {
            return Err(resource(ResourceError::Invariant));
        }
        let [family] = request.types else {
            return Err(unsupported());
        };
        if family.is_unsafe
            || request.constructors.iter().any(|c| c.is_unsafe)
            || request.recursors.iter().any(|r| r.is_unsafe)
        {
            #[cfg(feature = "introspection")]
            super::capture(
                request,
                decoder,
                budget,
                &[crate::report::failure_snapshot::Rule::DeclarationPolicy],
                &[crate::report::failure_snapshot::Identity::name(
                    crate::report::failure_snapshot::Role::Declaration,
                    family.name,
                )],
                None,
            );
            return Err(unsupported());
        }
        // Nested translation is outside this slice. Serialized metadata may
        // select decline, never authority: zero still requires full derivation.
        // In particular, several valid nested recursors are not extra-rec errors.
        if family.num_nested != 0 {
            return Err(unsupported());
        }
        let parameters = list(request.names, family.parameters).map_err(resource)?;
        let constructors = list(request.names, family.constructors).map_err(resource)?;
        let all = list(request.names, family.all).map_err(resource)?;
        let (names, _, expressions) = decoder.syntax();
        // The local record may contain only one part of a mutual block.
        if !singleton(names, all, family.name, budget).map_err(resource)? {
            // Replay may ignore this member's list when another member
            // initiates the block. Its own listed constructor must still
            // return this family under every possible regrouping.
            let (_, levels, _) = decoder.syntax();
            if let [prior, own] = all
                && let [ctor] = request.constructors
                && singleton(names, constructors, ctor.name, budget).map_err(resource)?
                && same(names, ctor.inductive, *own, budget).map_err(resource)?
                && let ExprKind::Constant(result, _) = expressions
                    .get(ctor.ty, budget)
                    .map_err(resource)?
                    .kind(expressions, levels, budget)
                    .map_err(resource)?
                && same(names, result, *prior, budget).map_err(resource)?
                && same(names, *own, family.name, budget).map_err(resource)?
                && !same(names, *prior, *own, budget).map_err(resource)?
                && let Some(entry) = self
                    .environment
                    .lookup(*prior, self.environment.len(), names, budget)
                    .map_err(resource)?
                && matches!(entry.kind, StoredKind::Signature(SignatureKind::Inductive))
            {
                return Ok(Admission::TypeMismatch);
            }
            return Err(unsupported());
        }
        // Replay resolves constructor names across blocks. The local
        // array must be complete to install, but its size proves no error.
        if constructors.len() != request.constructors.len() {
            // Even across blocks, a constructor cannot return this
            // constructorless family. Only inspect a literal result.
            if constructors.is_empty() {
                let (_, levels, _) = decoder.syntax();
                for c in request.constructors {
                    budget.charge_work(1).map_err(resource)?;
                    if let ExprKind::Constant(target, _) = expressions
                        .get(c.ty, budget)
                        .map_err(resource)?
                        .kind(expressions, levels, budget)
                        .map_err(resource)?
                        && same(names, target, family.name, budget).map_err(resource)?
                    {
                        return Ok(Admission::TypeMismatch);
                    }
                }
            }
            return Err(unsupported());
        }
        let [recursor] = request.recursors else {
            budget
                .charge_work(request.recursors.len() as u64)
                .map_err(resource)?;
            if request.recursors.iter().any(|r| r.num_motives == 0) {
                // A motive is mandatory even for a foreign recursor.
                return Ok(Admission::TypeMismatch);
            }
            if request.recursors.is_empty() {
                let renovation = family.renovation.is_some();
                let mismatch = if renovation {
                    Admission::RenovationMismatch
                } else {
                    Admission::TypeMismatch
                };
                {
                    use crate::decode::primitive_decode::declarations::Kind;
                    use crate::syntax::levels::ScopeError;
                    match decoder
                        .syntax()
                        .1
                        .check_scope(names, parameters, &[], budget)
                    {
                        Ok(()) => {}
                        Err(ScopeError::DuplicateParameter(_)) => {
                            return Ok(mismatch);
                        }
                        Err(ScopeError::Resource(e)) => return Err(resource(e)),
                        Err(_) => return Err(unsupported()),
                    }
                    // A bare axiom is neutral. A definition with an
                    // outer lambda stays a lambda at every universe.
                    // Neither can expose a Pi or Sort without arguments.
                    let (_, levels, _) = decoder.syntax();
                    if let ExprKind::Constant(name, _) = expressions
                        .get(family.ty, budget)
                        .map_err(resource)?
                        .kind(expressions, levels, budget)
                        .map_err(resource)?
                        && let Some(entry) = self
                            .environment
                            .lookup(name, self.environment.len(), names, budget)
                            .map_err(resource)?
                    {
                        match (entry.kind, entry.value) {
                            (StoredKind::Ordinary(Kind::Axiom), _) if !renovation => {
                                return Ok(mismatch);
                            }
                            (StoredKind::Ordinary(Kind::Definition), Some(value))
                                if matches!(
                                    expressions
                                        .get(value, budget)
                                        .map_err(resource)?
                                        .kind(expressions, levels, budget)
                                        .map_err(resource)?,
                                    ExprKind::Lambda(..)
                                ) =>
                            {
                                return Ok(mismatch);
                            }
                            _ => {}
                        }
                    }
                }
                // Each literal Pi opens a fresh local, never a let. A
                // variable bound here cannot reduce to a Pi or Sort,
                // even if its type is a Sort. Stop at any other head.
                let (_, levels, expressions) = decoder.syntax();
                let mut ty = family.ty;
                for depth in 0..u32::MAX {
                    if !renovation && depth == family.num_params {
                        break;
                    }
                    budget.charge_work(1).map_err(resource)?;
                    match expressions
                        .get(ty, budget)
                        .map_err(resource)?
                        .kind(expressions, levels, budget)
                        .map_err(resource)?
                    {
                        ExprKind::Pi(_, _, body, _) => ty = body,
                        ExprKind::Sort(_) if depth < family.num_params => return Ok(mismatch),
                        ExprKind::Bound(index) if renovation && index < depth => {
                            return Ok(mismatch);
                        }
                        _ => break,
                    }
                }
            }
            if let [a, b] = request.recursors
                && same(names, a.name, b.name, budget).map_err(resource)?
            {
                // Relocation cannot account for a duplicate canonical name.
                return Ok(Admission::TypeMismatch);
            }
            // Additional records may belong to another declaration.
            return Err(unsupported());
        };
        let rec_all = list(request.names, recursor.all).map_err(resource)?;
        let rec_parameters = list(request.names, recursor.parameters).map_err(resource)?;
        // These are exact block-name checks, independent of conversion.
        let bad_name = if family.renovation.is_some() {
            Admission::RenovationMismatch
        } else {
            Admission::TypeMismatch
        };
        if !suffix(names, recursor.name, family.name, "rec", budget).map_err(resource)? {
            // A generated name for a different family can occur here
            // when records are relocated, including nested auxiliaries.
            if !singleton(names, rec_all, family.name, budget).map_err(resource)?
                || matches!(
                    names.view(recursor.name, budget).map_err(resource)?,
                    Some((_, Component::String(s))) if s == "rec" || s.starts_with("rec_")
                )
            {
                return Err(unsupported());
            }
            return Ok(bad_name);
        }
        if !singleton(names, rec_all, family.name, budget).map_err(resource)? {
            return Admission::profile_dependent_mismatch(decoder);
        }
        for (index, &name) in constructors.iter().enumerate() {
            let mut found = None;
            for c in request.constructors {
                budget.charge_work(1).map_err(resource)?;
                if same(names, name, c.name, budget).map_err(resource)? {
                    if found.is_some() {
                        return Ok(bad_name);
                    }
                    found = Some(c);
                }
            }
            let Some(c) = found else {
                return Err(unsupported());
            };
            for &prior in &constructors[..index] {
                budget.charge_work(1).map_err(resource)?;
                if same(names, prior, name, budget).map_err(resource)? {
                    return Ok(bad_name);
                }
            }
            if same(names, name, family.name, budget).map_err(resource)?
                || same(names, name, recursor.name, budget).map_err(resource)?
            {
                return Ok(bad_name);
            }
            if !same(names, c.inductive, family.name, budget).map_err(resource)?
                || c.index != index as u32
                || c.num_params != family.num_params
                || !parameters_equal(
                    names,
                    list(request.names, c.parameters).map_err(resource)?,
                    parameters,
                    budget,
                )
                .map_err(resource)?
            {
                return Ok(Admission::TypeMismatch);
            }
        }
        let before = self.environment.len();
        for name in std::iter::once(family.name)
            .chain(constructors.iter().copied())
            .chain(std::iter::once(recursor.name))
        {
            if self
                .environment
                .lookup(name, before, names, budget)
                .map_err(resource)?
                .is_some()
            {
                return Ok(Admission::Duplicate);
            }
        }
        let expression_end = expressions.len();
        let level_end = decoder.syntax().1.len();
        let scope = |formation: Option<Formation>, parameters| Scope {
            parameters,
            before: formation.map_or(before, |p| p.before()),
            mode: Mode::Safe,
            expression_end,
            level_end,
            formation,
        };
        let mut raw = RawConstructor::Valid;
        let mut summary: Option<(usize, LevelPositive, LevelZero)> = None;
        let negative = decoder
            .declaration_session(budget, |work| {
                work.check_input_scope(parameters, &[family.ty])?;
                families::with_set(
                    work,
                    request.types.iter().map(|family| family.name),
                    |work, members| {
                        for constructor in request.constructors {
                            work.check_input_scope(parameters, &[constructor.ty])?;
                            raw = raw_constructor(
                                work,
                                family,
                                members,
                                request.types,
                                parameters,
                                constructor.ty,
                            )?;
                            if raw != RawConstructor::Valid {
                                #[cfg(feature = "introspection")]
                                capture_work(
                                    work,
                                    family.name,
                                    &[crate::report::failure_snapshot::Rule::ConstructorValidation],
                                    &[
                                        crate::report::failure_snapshot::Identity::name(
                                            crate::report::failure_snapshot::Role::Declaration,
                                            constructor.name,
                                        ),
                                        crate::report::failure_snapshot::Identity::expression(
                                            crate::report::failure_snapshot::Role::Type,
                                            constructor.ty,
                                        ),
                                    ],
                                );
                                return Ok(());
                            }
                        }
                        Ok(())
                    },
                )?;
                if raw != RawConstructor::Valid {
                    return Ok(());
                }
                with_scratch(work, |work, s| {
                    // Pre-staging authority: committed environment only;
                    // the staged pass below re-types the same family.
                    work.with_pre_staging_sorts(|work| {
                        s.single_family(work, request, scope(None, parameters), &self.environment)
                    })?;
                    let level = work
                        .levels
                        .get(s.result.ok_or(ResourceError::Invariant)?, work.budget)?;
                    summary = Some((s.indices, level.positive(), level.zero()));
                    Ok(())
                })
            })
            .map_err(|e| e.failure_report())?;
        if matches!(
            raw,
            RawConstructor::LambdaParameter
                | RawConstructor::ResultMismatch
                | RawConstructor::RecursiveIndexMismatch
                | RawConstructor::NonuniformParameter
        ) {
            // The exact syntactic contradiction is complete and all scratch has retired.
            return Ok(Admission::TypeMismatch);
        }
        if negative == Some(crate::decode::primitive_decode::ordinary_session::Negative::UnknownUniverseParameter) {
            return Ok(Admission::TypeMismatch);
        }
        // A lambda expecting Sort u cannot take Sort u itself, whose
        // inferred type is Sort (u+1). Inspect only the original family root.
        if family.renovation.is_some()
            && negative
                == Some(crate::decode::primitive_decode::ordinary_session::Negative::TypeMismatch)
        {
            let (_, levels, expressions) = decoder.syntax();
            let kind = |id, b: &mut Budget| expressions.get(id, b)?.kind(expressions, levels, b);
            if let ExprKind::App(function, argument) = kind(family.ty, budget).map_err(resource)?
                && let ExprKind::Lambda(_, domain, _, _) =
                    kind(function, budget).map_err(resource)?
                && domain == argument
                && matches!(kind(domain, budget).map_err(resource)?, ExprKind::Sort(_))
            {
                return Ok(Admission::RenovationMismatch);
            }
        }
        if negative.is_some() || raw == RawConstructor::FieldMismatch {
            return Admission::profile_dependent_mismatch(decoder);
        }
        let (indices, positive, zero) =
            summary.ok_or_else(|| resource(ResourceError::Invariant))?;
        let num_indices = u32::try_from(indices).map_err(|_| resource(ResourceError::Counter))?;
        let n = u32::try_from(constructors.len()).map_err(|_| resource(ResourceError::Counter))?;
        let has_equations = family.renovation.is_none_or(RenovationFlags::large);
        let expected_rules = if has_equations { n } else { 0 };
        if !has_equations && (recursor.rules.len != 0 || !request.rules.is_empty()) {
            return Ok(Admission::RenovationMismatch);
        }
        if (family.renovation.is_some() && family.num_indices != num_indices)
            || recursor.num_params != family.num_params
            || recursor.num_indices != num_indices
            || recursor.num_motives != 1
            || recursor.num_minors != n
            || recursor.rules.start != 0
            || recursor.rules.len != expected_rules
            || request.rules.len() != expected_rules as usize
        {
            if family.renovation.is_some() {
                return Ok(Admission::RenovationMismatch);
            }
            if recursor.num_motives == 0 {
                // Every recursor for an inductive block has a motive.
                return Ok(Admission::TypeMismatch);
            }
            return Admission::profile_dependent_mismatch(decoder);
        }
        // Lean 4.36 replay tolerates a stale family count. Never install
        // it, but keep independently contradictory recursor counts above.
        if family.num_indices != num_indices {
            return Err(unsupported());
        }
        let mut phase = self
            .environment
            .begin_stage(expression_end, level_end, budget)
            .map_err(resource)?;
        phase = self
            .environment
            .stage_signature(
                phase,
                SignatureInput {
                    kind: SignatureKind::Inductive,
                    name: family.name,
                    parameters,
                    ty: family.ty,
                    all,
                },
                decoder.syntax().0,
                budget,
            )
            .map_err(resource)?;
        let mut matched = true;
        let mut checking_generated = false;
        let mut k = false;
        let mut elimination = EliminationPermissions::default();
        let mut recursive = false;
        let mut explicit_permissions = None;
        let mut renovation_mismatch = false;
        let negative = decoder
            .declaration_session(budget, |work| {
                with_scratch(work, |work, s| {
                    s.single_family(
                        work,
                        request,
                        scope(Some(phase), parameters),
                        &self.environment,
                    )?;
                    s.explicit_impredicativity =
                        family.renovation.map(RenovationFlags::impredicative);
                    if !s.constructors(
                        work,
                        request,
                        scope(Some(phase), parameters),
                        &self.environment,
                    )? {
                        // The entire unreduced Pi domain is scanned for
                        // any member of the expanded block, even in erased arguments.
                        renovation_mismatch = s.renovation_field_mismatch
                            || (family.renovation.is_some() && s.negative_domain);
                        #[cfg(feature = "introspection")]
                        capture_work(
                            work,
                            family.name,
                            &[
                                crate::report::failure_snapshot::Rule::ConstructorValidation,
                                crate::report::failure_snapshot::Rule::Positivity,
                            ],
                            &[crate::report::failure_snapshot::Identity::expression(
                                crate::report::failure_snapshot::Role::Type,
                                family.ty,
                            )],
                        );
                        matched = false;
                        return Ok(());
                    }
                    recursive = s.recursive;
                    for (i, &name) in constructors.iter().enumerate() {
                        let fields = s.field_count(i)?;
                        let mut declaration = None;
                        for c in request.constructors {
                            work.budget.charge_work(1)?;
                            if same(work.names, name, c.name, work.budget)? {
                                declaration = Some(c);
                                break;
                            }
                        }
                        let declaration = declaration.ok_or(ResourceError::Invariant)?;
                        if declaration.num_fields != fields {
                            renovation_mismatch = family.renovation.is_some();
                            matched = false;
                            return Ok(());
                        }
                        let rhs = if has_equations {
                            let rule = &request.rules[i];
                            if rule.num_fields != fields {
                                renovation_mismatch = family.renovation.is_some()
                                    && same(work.names, rule.constructor, name, work.budget)?;
                                matched = false;
                                return Ok(());
                            }
                            if !same(work.names, rule.constructor, name, work.budget)? {
                                matched = false;
                                return Ok(());
                            }
                            rule.rhs
                        } else {
                            // The compact row also carries the constructor layout.
                            // NO_IOTA hides this placeholder from every recursor
                            // view, so it cannot supply a reduction equation.
                            family.ty
                        };
                        scheme::push(
                            work,
                            rules,
                            NullaryRule {
                                inputs: None,
                                constructor: name,
                                rhs,
                                num_fields: fields,
                            },
                        )?;
                    }
                    if family.renovation.is_none()
                        && (family.is_recursive != recursive || family.is_reflexive != s.reflexive)
                    {
                        return Err(Stop::Unsupported);
                    }
                    if family.is_recursive != recursive {
                        matched = false;
                        return Ok(());
                    }
                    if let Some(flags) = family.renovation {
                        let Some(permissions) = renovation_permissions(
                            flags,
                            s.result.ok_or(ResourceError::Invariant)?,
                            work,
                            indices,
                            recursive,
                            rules,
                        )?
                        else {
                            renovation_mismatch = true;
                            return Ok(());
                        };
                        explicit_permissions = Some(permissions);
                        elimination =
                            EliminationPermissions::new(flags.large(), flags.impredicative());
                        k = flags.k();
                    } else {
                        // A missing positivity proof does not grant large elimination.
                        // The legacy structural criterion can establish it independently.
                        elimination = EliminationPermissions::new(
                            positive == LevelPositive::Proven
                                || (constructors.len() <= 1 && s.large_fields),
                            zero == LevelZero::Zero,
                        );
                        k = elimination.is_impredicative()
                            && constructors.len() == 1
                            && rules[0].num_fields == 0;
                    }
                    if recursor.k != k {
                        renovation_mismatch = family.renovation.is_some();
                        matched = false;
                        return Ok(());
                    }
                    let names = &*work.names;
                    let universe = if elimination.has_large_elim() {
                        if rec_parameters.len() != parameters.len() + 1
                            || !parameters_equal(
                                names,
                                &rec_parameters[1..],
                                parameters,
                                work.budget,
                            )?
                            || !fresh_parameter(names, parameters, rec_parameters[0], work.budget)?
                        {
                            renovation_mismatch = family.renovation.is_some();
                            matched = false;
                            return Ok(());
                        }
                        Some(rec_parameters[0])
                    } else {
                        if !parameters_equal(names, rec_parameters, parameters, work.budget)? {
                            matched = false;
                            return Ok(());
                        }
                        None
                    };
                    for &name in constructors {
                        let mut ty = None;
                        for c in request.constructors {
                            work.budget.charge_work(1)?;
                            if same(work.names, name, c.name, work.budget)? {
                                ty = Some(c.ty);
                                break;
                            }
                        }
                        phase = self.environment.stage_signature(
                            phase,
                            SignatureInput {
                                kind: SignatureKind::Constructor,
                                name,
                                parameters,
                                ty: ty.ok_or(ResourceError::Invariant)?,
                                all,
                            },
                            work.names,
                            work.budget,
                        )?;
                    }
                    // Constructor locals use the family universes. The checked parameter
                    // relation above permits only a fresh elimination universe here.
                    checking_generated = true;
                    let recursor_scope = scope(Some(phase), rec_parameters);
                    s.add_motives(work, universe, recursor_scope, &self.environment)?;
                    s.with_rule_domains(work, |work, domains| {
                        let generated = domains.recursor(work, family.name)?;
                        work.check_root_scope(rec_parameters, &[generated])?;
                        if !s.formed_recursor_type(
                            work,
                            generated,
                            recursor_scope,
                            &self.environment,
                        )? {
                            work.check_type(
                                generated,
                                false,
                                ReductionPath::start(),
                                recursor_scope,
                                &self.environment,
                            )?;
                        }
                        matched = if family.renovation.is_some() {
                            crate::check::environment::validation::schema_match::recursor_signature(
                                work,
                                generated,
                                recursor.ty,
                            )?
                        } else {
                            scheme::matches(work, generated, recursor.ty)?
                        };
                        if !matched {
                            renovation_mismatch = family.renovation.is_some();
                            #[cfg(feature = "introspection")]
                            capture_work(
                                work,
                                family.name,
                                &[crate::report::failure_snapshot::Rule::ExportMatch],
                                &[
                                    crate::report::failure_snapshot::Identity::expression(
                                        crate::report::failure_snapshot::Role::Expected,
                                        generated,
                                    ),
                                    crate::report::failure_snapshot::Identity::expression(
                                        crate::report::failure_snapshot::Role::Actual,
                                        recursor.ty,
                                    ),
                                ],
                            );
                            return Ok(());
                        }
                        // The telescope's checked local types weaken along this fresh
                        // signature-only extension. No query cache crosses phases.
                        phase = self.environment.stage_signature(
                            phase,
                            SignatureInput {
                                kind: SignatureKind::Recursor,
                                name: recursor.name,
                                parameters: rec_parameters,
                                ty: recursor.ty,
                                all: rec_all,
                            },
                            work.names,
                            work.budget,
                        )?;
                        let scope = scope(Some(phase), rec_parameters);
                        for (i, rule) in rules.iter_mut().enumerate().take(expected_rules as usize)
                        {
                            let (rhs, inputs) = domains.planned_rhs(work, recursor.name, i)?;
                            work.check_root_scope(rec_parameters, &[rhs])?;
                            s.recheck_with(
                                work,
                                rhs,
                                i,
                                Some(domains.shared()),
                                scope,
                                &self.environment,
                            )?;
                            if !scheme::matches(work, rhs, rule.rhs)? {
                                renovation_mismatch = family.renovation.is_some();
                                #[cfg(feature = "introspection")]
                                capture_work(
                                    work,
                                    family.name,
                                    &[crate::report::failure_snapshot::Rule::ExportMatch],
                                    &[
                                        crate::report::failure_snapshot::Identity::expression(
                                            crate::report::failure_snapshot::Role::Expected,
                                            rhs,
                                        ),
                                        crate::report::failure_snapshot::Identity::expression(
                                            crate::report::failure_snapshot::Role::Actual,
                                            rule.rhs,
                                        ),
                                    ],
                                );
                                matched = false;
                                break;
                            }
                            rule.inputs = inputs;
                        }
                        Ok(())
                    })
                })
            })
            .map_err(|e| e.failure_report())?;
        if renovation_mismatch {
            return Ok(Admission::RenovationMismatch);
        }
        if checking_generated && negative.is_some() {
            return Err(resource(ResourceError::Invariant));
        }
        if negative.is_some() || !matched {
            return Admission::profile_dependent_mismatch(decoder);
        }
        let predicates = self
            .environment
            .prepare_predicate_group(
                request,
                decoder.syntax().0,
                decoder.syntax().1,
                decoder.syntax().2,
                budget,
            )
            .map_err(resource)?;
        let string = self
            .environment
            .prepare_string_group(
                self.environment.string,
                request,
                decoder.syntax().0,
                decoder.syntax().1,
                decoder.syntax().2,
                budget,
            )
            .map_err(resource)?;
        let native_natural = self
            .environment
            .prepare_native_natural_group(
                self.environment.native_natural,
                &string,
                request,
                decoder.syntax().0,
                decoder.syntax().1,
                decoder.syntax().2,
                budget,
            )
            .map_err(resource)?;
        let finite = self
            .environment
            .prepare_finite_group(
                self.environment.finite,
                request,
                decoder.syntax().0,
                decoder.syntax().1,
                decoder.syntax().2,
                budget,
            )
            .map_err(resource)?;
        let natural = self
            .environment
            .prepare_natural(
                request,
                decoder.syntax().0,
                decoder.syntax().1,
                decoder.syntax().2,
                budget,
            )
            .map_err(resource)?;
        {
            let (names, levels, exprs) = decoder.syntax();
            self.environment
                .mark_stage_raw_universe(names, exprs, levels, budget)
                .map_err(resource)?;
        }
        let token = self
            .environment
            .prepare_nullary_commit(
                phase,
                NullaryMetadata {
                    explicit_permissions,
                    nonrecursive: !recursive,
                    family: family.name,
                    recursor: recursor.name,
                    num_params: family.num_params,
                    num_indices,
                    k,
                    elimination,
                    rules,
                },
                decoder.syntax().0,
                budget,
            )
            .map_err(resource)?;
        let temporary = std::mem::take(rules);
        let bytes = temporary.capacity() * crate::resource::charged::bytes::<NullaryRule>();
        drop(temporary);
        budget.release(bytes as u64).map_err(resource)?;
        token.with_natural(natural).commit();
        self.environment.commit_predicates(predicates);
        self.environment.native_natural = native_natural;
        self.environment.string = string;
        self.environment.finite = finite;
        self.checked = next;
        budget.checked_declarations(next);
        budget.observe(Event::DeclarationsInstalled, u64::from(n) + 2);
        Ok(Admission::Installed)
    }
}
