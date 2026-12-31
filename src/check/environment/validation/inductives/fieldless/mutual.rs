//! Whole-block admission plan. This index owns no checkedness or computation authority.
use super::*;
use crate::decode::primitive_decode::ordinary_session::Negative;

#[derive(Clone, Copy)]
struct Entry {
    canonical: u32,
    kind: u32, // family=0, constructor=1, recursor=2
    position: u32,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Entry>() == 12);
#[derive(Default)]
struct Plan {
    entries: Vec<Entry>,
    constructors: Vec<u32>,
    recursors: Vec<u32>,
    indices: Vec<u32>,
}
// With separate singleton specifications there must be a first family
// whose constructors type-check before the second name exists. Only
// literal references in both directions disprove every ordering.
// Replay compares each supplied safe recursor against the generated
// recursor, including its family list. Thus a third initiator cannot
// regroup these singletons to remove the cycle. The constructor types
// alone supply the edges.
fn separate_cycle(
    request: &Request<'_>,
    decoder: &Decoder,
    budget: &mut Budget,
) -> Result<bool, ResourceError> {
    let ([a, b], [ca, cb], [ra, rb]) = (request.types, request.constructors, request.recursors)
    else {
        return Ok(false);
    };
    let (names, levels, expressions) = decoder.syntax();
    if same(names, a.name, b.name, budget)? || same(names, ca.name, cb.name, budget)? {
        return Ok(false);
    }
    for (family, ctor, rec, other) in [(a, ca, ra, b), (b, cb, rb, a)] {
        if !singleton(names, list(request.names, family.all)?, family.name, budget)?
            || !singleton(names, list(request.names, rec.all)?, family.name, budget)?
            || !suffix(names, rec.name, family.name, "rec", budget)?
            || !same(names, ctor.inductive, family.name, budget)?
            || !singleton(
                names,
                list(request.names, family.constructors)?,
                ctor.name,
                budget,
            )?
        {
            return Ok(false);
        }
        // Every Pi domain is checked even when its binder is unused.
        // The decoder guarantees strictly earlier subexpressions.
        let mut ty = ctor.ty;
        loop {
            budget.charge_work(1)?;
            match expressions
                .get(ty, budget)?
                .kind(expressions, levels, budget)?
            {
                ExprKind::Pi(_, domain, _, _) => ty = domain,
                ExprKind::Constant(name, _) if same(names, name, other.name, budget)? => break,
                _ => return Ok(false),
            }
        }
    }
    Ok(true)
}

fn mismatch() -> Stop {
    Stop::Judgment(Negative::TypeMismatch)
}
impl Plan {
    fn find(
        &self,
        name: NameId,
        names: &Names,
        budget: &mut Budget,
    ) -> Result<Option<Entry>, Stop> {
        budget.charge_work(u64::from(self.entries.len().checked_ilog2().unwrap_or(0)) + 1)?;
        let canonical = names.summary(name, budget)?.canonical;
        Ok(self
            .entries
            .binary_search_by_key(&canonical, |e| e.canonical)
            .ok()
            .map(|i| self.entries[i]))
    }
    fn fill(&mut self, work: &mut Working<'_>, request: &Request<'_>) -> Result<(), Stop> {
        let first = request.types.first().ok_or(Stop::Unsupported)?;
        // Only direct schema contradictions in the non-nested plan have
        // this authority. Other plan failures keep their original classification.
        let layout_mismatch = || {
            if first.renovation.is_some() {
                Stop::Judgment(Negative::RenovationInductiveMismatch)
            } else {
                mismatch()
            }
        };
        let has_equations = first.renovation.is_none_or(RenovationFlags::large);
        // Missing and surplus records are indistinguishable from
        // relocation until global name resolution. Never install a
        // partial plan or use foreign equation counts as evidence.
        if request.recursors.len() != request.types.len() {
            return Err(Stop::Unsupported);
        }
        let total = request
            .types
            .len()
            .checked_add(request.constructors.len())
            .and_then(|n| n.checked_add(request.recursors.len()))
            .ok_or(ResourceError::Counter)?;
        work.budget.grow_vec(&mut self.entries, total)?;
        for (kind, position, name) in request
            .types
            .iter()
            .enumerate()
            .map(|(i, f)| (0, i, f.name))
            .chain(
                request
                    .constructors
                    .iter()
                    .enumerate()
                    .map(|(i, c)| (1, i, c.name)),
            )
            .chain(
                request
                    .recursors
                    .iter()
                    .enumerate()
                    .map(|(i, r)| (2, i, r.name)),
            )
        {
            self.entries.push(Entry {
                canonical: work.names.summary(name, work.budget)?.canonical,
                kind,
                position: u32::try_from(position).map_err(|_| ResourceError::Counter)?,
            });
        }
        work.budget.charge_work(
            (total as u64)
                .checked_mul(u64::from(total.checked_ilog2().unwrap_or(0)) + 2)
                .ok_or(ResourceError::Counter)?,
        )?;
        self.entries.sort_unstable_by_key(|e| e.canonical);
        // Equal keys are adjacent, but their order is unspecified. An
        // unrelated duplicate must not hide a recursor collision.
        let mut duplicate = false;
        for pair in self.entries.windows(2) {
            if pair[0].canonical == pair[1].canonical {
                if pair[0].kind == 2 || pair[1].kind == 2 {
                    return Err(layout_mismatch());
                }
                duplicate = true;
            }
        }
        if duplicate {
            return Err(mismatch());
        }
        work.budget
            .grow_vec(&mut self.recursors, request.types.len())?;
        self.recursors.resize(request.types.len(), u32::MAX);
        work.budget
            .grow_vec(&mut self.indices, request.types.len())?;
        self.indices.resize(request.types.len(), 0);
        let parameters = list(request.names, first.parameters)?;
        let mut rule_end = 0usize;
        for (position, recursor) in request.recursors.iter().enumerate() {
            let Some((owner, component)) = work.names.view(recursor.name, work.budget)? else {
                return Err(layout_mismatch());
            };
            // Generated recursors end in rec or rec_N, regardless
            // of the block in which they are serialized.
            if !matches!(component, Component::String(s) if s == "rec" || s.starts_with("rec_")) {
                return Err(layout_mismatch());
            }
            let Some(entry) = self.find(owner, work.names, work.budget)? else {
                return Err(Stop::Unsupported);
            };
            // Even a local prefix can name a displaced nested recursor
            // when the exported nesting count is stale.
            if !matches!(component, Component::String("rec")) {
                return Err(Stop::Unsupported);
            }
            if entry.kind != 0 || self.recursors[entry.position as usize] != u32::MAX {
                return Err(layout_mismatch());
            }
            self.recursors[entry.position as usize] =
                u32::try_from(position).map_err(|_| ResourceError::Counter)?;
            if recursor.rules.start as usize != rule_end {
                return Err(mismatch());
            }
            rule_end = rule_end
                .checked_add(recursor.rules.len as usize)
                .ok_or(ResourceError::Counter)?;
        }
        if rule_end != request.rules.len() {
            return Err(mismatch());
        }
        // The specification lists, not serialized ownership fields, define the
        // partition. A sorted temporary membership list detects repeated owners.
        let mut used = Vec::new();
        let result = (|| {
            work.budget
                .grow_vec(&mut used, request.constructors.len())?;
            for family in request.types {
                if family.num_params != first.num_params
                    || !parameters_equal(
                        work.names,
                        parameters,
                        list(request.names, family.parameters)?,
                        work.budget,
                    )?
                {
                    return Err(mismatch());
                }
                let constructors = list(request.names, family.constructors)?;
                for (position, &name) in constructors.iter().enumerate() {
                    let Some(entry) = self.find(name, work.names, work.budget)? else {
                        // The specification names a constructor that is absent.
                        return Err(Stop::Unsupported);
                    };
                    if entry.kind != 1 {
                        return Err(mismatch());
                    }
                    let c = &request.constructors[entry.position as usize];
                    if !same(work.names, c.inductive, family.name, work.budget)?
                        || c.index as usize != position
                        || c.num_params != first.num_params
                        || !parameters_equal(
                            work.names,
                            parameters,
                            list(request.names, c.parameters)?,
                            work.budget,
                        )?
                    {
                        return Err(mismatch());
                    }
                    scheme::push(work, &mut self.constructors, entry.position)?;
                    scheme::push(work, &mut used, entry.position)?;
                }
            }
            work.budget.charge_work(
                (used.len() as u64)
                    .checked_mul(u64::from(used.len().checked_ilog2().unwrap_or(0)) + 2)
                    .ok_or(ResourceError::Counter)?,
            )?;
            used.sort_unstable();
            if used.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(mismatch());
            }
            // Only now is the partition injective. Any remaining
            // serialized constructor has no owner in the specification.
            if used.len() != request.constructors.len() {
                return Err(Stop::Unsupported);
            }
            for (member, family) in request.types.iter().enumerate() {
                let all = list(request.names, family.all)?;
                let recursor = &request.recursors[self.recursors[member] as usize];
                if !parameters_equal(
                    work.names,
                    all,
                    list(request.names, recursor.all)?,
                    work.budget,
                )? || recursor.num_params != first.num_params
                    // Small elimination drops equations, never minor premises.
                    || recursor.num_motives as usize != request.types.len()
                    || recursor.num_minors as usize != used.len()
                    || recursor.k
                {
                    return Err(layout_mismatch());
                }
                let constructors = list(request.names, family.constructors)?;
                let expected = if has_equations { constructors.len() } else { 0 };
                if recursor.rules.len as usize != expected {
                    return Err(layout_mismatch());
                }
            }
            Ok(())
        })();
        let bytes = used.capacity() * crate::resource::charged::bytes::<u32>();
        drop(used);
        work.budget.release(bytes as u64)?;
        result
    }
    fn retire(self, budget: &mut Budget) -> Result<(), ResourceError> {
        let bytes = self.entries.capacity() * crate::resource::charged::bytes::<Entry>()
            + (self.constructors.capacity() + self.recursors.capacity() + self.indices.capacity())
                * 4;
        drop(self);
        budget.release(bytes as u64)
    }
}

impl State {
    pub(super) fn check_mutual(
        &mut self,
        request: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
    ) -> Result<Admission, FailureReport> {
        let mut plan = Plan::default();
        let mut rules = Vec::new();
        let result = self.mutual_inner(request, ordinal, decoder, budget, &mut plan, &mut rules);
        let bytes = rules.capacity() * crate::resource::charged::bytes::<NullaryRule>();
        drop(rules);
        let release = budget.release(bytes as u64);
        plan.retire(budget).map_err(ResourceError::failure_report)?;
        release.map_err(ResourceError::failure_report)?;
        result
    }
    fn mutual_inner(
        &mut self,
        request: &Request<'_>,
        ordinal: u64,
        decoder: &mut Decoder,
        budget: &mut Budget,
        plan: &mut Plan,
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
        let first = request.types.first().ok_or_else(unsupported)?;
        // Unsafe and nested groups remain outside this admission slice, including
        // malformed metadata on such groups. Neither is a negative rule.
        if request
            .types
            .iter()
            .any(|f| f.is_unsafe || f.num_nested != 0)
            || request.constructors.iter().any(|c| c.is_unsafe)
            || request.recursors.iter().any(|r| r.is_unsafe)
        {
            return Err(unsupported());
        }
        // A split, merged or permuted block may be reconstructible by
        // name. Establish the local grouping before comparing joint flags.
        let names = decoder.syntax().0;
        for family in request.types {
            let all = list(request.names, family.all).map_err(resource)?;
            if all.len() != request.types.len() {
                if separate_cycle(request, decoder, budget).map_err(resource)? {
                    return Ok(Admission::TypeMismatch);
                }
                return Err(unsupported());
            }
            for (&name, expected) in all.iter().zip(request.types) {
                if !same(names, name, expected.name, budget).map_err(resource)? {
                    return Err(unsupported());
                }
            }
        }
        let flags = first.renovation;
        let has_equations = flags.is_none_or(RenovationFlags::large);
        if let Some(flags) = flags {
            budget
                .charge_work(request.types.len() as u64)
                .map_err(resource)?;
            for family in request.types {
                let member = family
                    .renovation
                    .ok_or_else(|| resource(ResourceError::Invariant))?;
                if member.impredicative() != flags.impredicative()
                    || member.large() != flags.large()
                    || member.k()
                    || (member.eta() && !member.projections())
                    || (member.projections() && flags.impredicative())
                {
                    return Ok(Admission::RenovationMismatch);
                }
            }
            if flags.impredicative() && flags.large() {
                return Ok(Admission::RenovationMismatch);
            }
        }
        match decoder
            .declaration_session(budget, |work| plan.fill(work, request))
            .map_err(|e| e.failure_report())?
        {
            Some(Negative::RenovationInductiveMismatch) => {
                return Ok(Admission::RenovationMismatch);
            }
            Some(_) => return Admission::profile_dependent_mismatch(decoder),
            None => {}
        }
        let parameters = list(request.names, first.parameters).map_err(resource)?;
        let rec_parameters = list(
            request.names,
            request.recursors[plan.recursors[0] as usize].parameters,
        )
        .map_err(resource)?;
        let before = self.environment.len();
        for name in request
            .types
            .iter()
            .map(|f| f.name)
            .chain(request.constructors.iter().map(|c| c.name))
            .chain(request.recursors.iter().map(|r| r.name))
        {
            if self
                .environment
                .lookup(name, before, decoder.syntax().0, budget)
                .map_err(resource)?
                .is_some()
            {
                return Ok(Admission::Duplicate);
            }
        }
        let expression_end = decoder.syntax().2.len();
        let level_end = decoder.syntax().1.len();
        let scope = |formation: Option<Formation>, parameters| Scope {
            parameters,
            before: formation.map_or(before, |p| p.before()),
            mode: Mode::Safe,
            expression_end,
            level_end,
            formation,
        };
        let mut legacy_index_gap = false;
        let mut valid = true;
        let mut elimination = EliminationPermissions::default();
        let mut data_major = false;
        let mut renovation_mismatch = false;
        let negative = decoder
            .declaration_session(budget, |work| {
                families::with_set(
                    work,
                    request.types.iter().map(|f| f.name),
                    |work, members| {
                        let mut offset = 0;
                        for family in request.types {
                            work.check_input_scope(parameters, &[family.ty])?;
                            for _ in list(request.names, family.constructors)? {
                                let constructor =
                                    &request.constructors[plan.constructors[offset] as usize];
                                offset += 1;
                                work.check_input_scope(parameters, &[constructor.ty])?;
                                if raw_constructor(
                                    work,
                                    family,
                                    members,
                                    request.types,
                                    parameters,
                                    constructor.ty,
                                )? != RawConstructor::Valid
                                {
                                    valid = false;
                                    return Ok(());
                                }
                            }
                        }
                        Ok(())
                    },
                )?;
                if !valid {
                    return Ok(());
                }
                with_scratch(work, |work, s| {
                    // Pre-staging authority: committed environment only;
                    // the staged pass below re-types the same family.
                    work.with_pre_staging_sorts(|work| {
                        s.family(work, request, scope(None, parameters), &self.environment)
                    })?;
                    let result_level = s.result.ok_or(ResourceError::Invariant)?;
                    let result = work.levels.get(result_level, work.budget)?;
                    if let Some(flags) = flags {
                        data_major = result.positive() == LevelPositive::Proven;
                        if flags.impredicative() && result.zero() != LevelZero::Zero {
                            renovation_mismatch = true;
                            return Ok(());
                        }
                        if flags.large() && result.positive() != LevelPositive::Proven {
                            let one = work.levels.append(
                                LevelKind::Succ(crate::syntax::levels::LevelId::ZERO),
                                work.names,
                                work.budget,
                            )?;
                            if !work.levels.with_helpers(work.names, work.budget, |h| {
                                h.renovation_dominates(result_level, one)
                            })? {
                                renovation_mismatch = true;
                                return Ok(());
                            }
                        }
                        elimination =
                            EliminationPermissions::new(flags.large(), flags.impredicative());
                    } else {
                        elimination = EliminationPermissions::new(
                            result.positive() == LevelPositive::Proven,
                            result.zero() == LevelZero::Zero,
                        );
                    }
                    for (member, family) in request.types.iter().enumerate() {
                        let count = s.family_indices(member)?;
                        plan.indices[member] = count;
                        // Complete every recursor comparison before declining
                        // an isolated legacy family count mismatch.
                        legacy_index_gap |= flags.is_none() && family.num_indices != count;
                        if (flags.is_some() && family.num_indices != count)
                            || request.recursors[plan.recursors[member] as usize].num_indices
                                != count
                        {
                            renovation_mismatch = flags.is_some();
                            valid = false;
                        }
                    }
                    Ok(())
                })
            })
            .map_err(|e| e.failure_report())?;
        if renovation_mismatch {
            return Ok(Admission::RenovationMismatch);
        }
        // No member is visible while forming the original signatures.
        if flags.is_some() && negative == Some(Negative::MissingConstant) {
            return Ok(Admission::RenovationMismatch);
        }
        if negative.is_some() || !valid {
            return Admission::profile_dependent_mismatch(decoder);
        }
        if legacy_index_gap {
            return Err(unsupported());
        }
        // Multi-member groups never gain singleton elimination or K authority.
        // Direction of use: Proven selects the recursor
        // universe shape; NotProven contributes nothing and selects the plain
        // shape below without a negative conclusion.
        let universe = if elimination.has_large_elim() {
            if rec_parameters.len() != parameters.len() + 1
                || !parameters_equal(decoder.syntax().0, &rec_parameters[1..], parameters, budget)
                    .map_err(resource)?
                || !fresh_parameter(decoder.syntax().0, parameters, rec_parameters[0], budget)
                    .map_err(resource)?
            {
                return Admission::profile_dependent_mismatch(decoder);
            }
            Some(rec_parameters[0])
        } else {
            if !parameters_equal(decoder.syntax().0, rec_parameters, parameters, budget)
                .map_err(resource)?
            {
                return Admission::profile_dependent_mismatch(decoder);
            }
            None
        };
        for recursor in request.recursors {
            if !parameters_equal(
                decoder.syntax().0,
                rec_parameters,
                list(request.names, recursor.parameters).map_err(resource)?,
                budget,
            )
            .map_err(resource)?
            {
                return Admission::profile_dependent_mismatch(decoder);
            }
        }
        let mut phase = self
            .environment
            .begin_stage(expression_end, level_end, budget)
            .map_err(resource)?;
        for family in request.types {
            phase = self
                .environment
                .stage_signature(
                    phase,
                    SignatureInput {
                        kind: SignatureKind::Inductive,
                        name: family.name,
                        parameters,
                        ty: family.ty,
                        all: list(request.names, family.all).map_err(resource)?,
                    },
                    decoder.syntax().0,
                    budget,
                )
                .map_err(resource)?;
        }
        let mut recursive = false;
        let negative = decoder
            .declaration_session(budget, |work| {
                with_scratch(work, |work, s| {
                    let scope = scope(Some(phase), parameters);
                    s.family(work, request, scope, &self.environment)?;
                    s.explicit_impredicativity = flags.map(RenovationFlags::impredicative);
                    if !s.constructors(work, request, scope, &self.environment)? {
                        renovation_mismatch =
                            s.renovation_field_mismatch || (flags.is_some() && s.negative_domain);
                        valid = false;
                        return Ok(());
                    }
                    recursive = s.recursive;
                    if request.types.iter().any(|f| {
                        f.is_recursive != s.recursive
                            || (f.renovation.is_none() && f.is_reflexive != s.reflexive)
                    }) {
                        if flags.is_none() {
                            return Err(Stop::Unsupported);
                        }
                        valid = false;
                        return Ok(());
                    }
                    let mut offset = 0;
                    for (member, family) in request.types.iter().enumerate() {
                        let recursor = &request.recursors[plan.recursors[member] as usize];
                        if let Some(flags) = family.renovation
                            && ((flags.eta() && recursive)
                                || (flags.projections()
                                    && (plan.indices[member] != 0 || family.constructors.len != 1)))
                        {
                            renovation_mismatch = true;
                            return Ok(());
                        }
                        for (local, &name) in
                            list(request.names, family.constructors)?.iter().enumerate()
                        {
                            let c = &request.constructors[plan.constructors[offset] as usize];
                            let fields = s.field_count(offset)?;
                            if c.num_fields != fields {
                                renovation_mismatch = flags.is_some();
                                valid = false;
                                return Ok(());
                            }
                            let rhs = if has_equations {
                                let rule = &request.rules[recursor.rules.start as usize + local];
                                if rule.num_fields != fields {
                                    renovation_mismatch = flags.is_some()
                                        && same(work.names, rule.constructor, name, work.budget)?;
                                    valid = false;
                                    return Ok(());
                                }
                                if !same(work.names, rule.constructor, name, work.budget)? {
                                    valid = false;
                                    return Ok(());
                                }
                                rule.rhs
                            } else {
                                // Constructor metadata only. NO_IOTA excludes the
                                // placeholder from the committed recursor view.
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
                            offset += 1;
                        }
                    }
                    Ok(())
                })
            })
            .map_err(|e| e.failure_report())?;
        if renovation_mismatch {
            return Ok(Admission::RenovationMismatch);
        }
        if negative.is_some() || !valid {
            return Admission::profile_dependent_mismatch(decoder);
        }
        let all = list(request.names, first.all).map_err(resource)?;
        for &index in &plan.constructors {
            let c = &request.constructors[index as usize];
            phase = self
                .environment
                .stage_signature(
                    phase,
                    SignatureInput {
                        kind: SignatureKind::Constructor,
                        name: c.name,
                        parameters,
                        ty: c.ty,
                        all,
                    },
                    decoder.syntax().0,
                    budget,
                )
                .map_err(resource)?;
        }
        let negative = decoder
            .declaration_session(budget, |work| {
                with_scratch(work, |work, s| {
                    let scope = scope(Some(phase), rec_parameters);
                    s.family(work, request, scope, &self.environment)?;
                    s.explicit_impredicativity = flags.map(RenovationFlags::impredicative);
                    if !s.constructors(work, request, scope, &self.environment)? {
                        return Err(ResourceError::Invariant.into());
                    }
                    s.add_motives(work, universe, scope, &self.environment)?;
                    for (member, family) in request.types.iter().enumerate() {
                        let generated = s.recursor(work, family.name)?;
                        work.check_root_scope(rec_parameters, &[generated])?;
                        work.check_type(
                            generated,
                            false,
                            ReductionPath::start(),
                            scope,
                            &self.environment,
                        )?;
                        let supplied = request.recursors[plan.recursors[member] as usize].ty;
                        let matched = if flags.is_some() {
                            crate::check::environment::validation::schema_match::recursor_signature(
                                work, generated, supplied,
                            )?
                        } else {
                            scheme::matches(work, generated, supplied)?
                        };
                        if !matched {
                            renovation_mismatch = flags.is_some();
                            valid = false;
                            break;
                        }
                    }
                    Ok(())
                })
            })
            .map_err(|e| e.failure_report())?;
        if negative.is_some() {
            return Err(resource(ResourceError::Invariant));
        }
        if renovation_mismatch {
            return Ok(Admission::RenovationMismatch);
        }
        if !valid {
            return Admission::profile_dependent_mismatch(decoder);
        }
        for &index in &plan.recursors {
            let r = &request.recursors[index as usize];
            phase = self
                .environment
                .stage_signature(
                    phase,
                    SignatureInput {
                        kind: SignatureKind::Recursor,
                        name: r.name,
                        parameters: rec_parameters,
                        ty: r.ty,
                        all,
                    },
                    decoder.syntax().0,
                    budget,
                )
                .map_err(resource)?;
        }
        if has_equations {
            let negative = decoder
                .declaration_session(budget, |work| {
                    with_scratch(work, |work, s| {
                        let scope = scope(Some(phase), rec_parameters);
                        s.family(work, request, scope, &self.environment)?;
                        s.explicit_impredicativity = flags.map(RenovationFlags::impredicative);
                        if !s.constructors(work, request, scope, &self.environment)? {
                            return Err(ResourceError::Invariant.into());
                        }
                        s.add_motives(work, universe, scope, &self.environment)?;
                        let mut offset = 0;
                        for (member, family) in request.types.iter().enumerate() {
                            let recursor = &request.recursors[plan.recursors[member] as usize];
                            for _ in list(request.names, family.constructors)? {
                                let (generated, inputs) = s.rhs(work, recursor.name, offset)?;
                                work.check_root_scope(rec_parameters, &[generated])?;
                                s.recheck(work, generated, offset, scope, &self.environment)?;
                                if !scheme::matches(work, generated, rules[offset].rhs)? {
                                    renovation_mismatch = flags.is_some();
                                    valid = false;
                                    return Ok(());
                                }
                                rules[offset].inputs = inputs;
                                offset += 1;
                            }
                        }
                        Ok(())
                    })
                })
                .map_err(|e| e.failure_report())?;
            if negative.is_some() {
                return Err(resource(ResourceError::Invariant));
            }
            if renovation_mismatch {
                return Ok(Admission::RenovationMismatch);
            }
            if !valid {
                return Admission::profile_dependent_mismatch(decoder);
            }
        }
        let mut metadata = Vec::new();
        // All slices refer only to original decoded rules; generated syntax has
        // already retired. Preflight reserves the whole block before any append.
        let result = (|| {
            budget
                .grow_vec(&mut metadata, request.types.len())
                .map_err(resource)?;
            let mut offset = 0;
            for (member, family) in request.types.iter().enumerate() {
                let count = family.constructors.len as usize;
                metadata.push(NullaryMetadata {
                    explicit_permissions: family.renovation.map(|p| {
                        InductivePermissions::renovation(
                            elimination,
                            false,
                            p.projections(),
                            p.eta(),
                        )
                        .with_data_major(data_major)
                    }),
                    family: family.name,
                    recursor: request.recursors[plan.recursors[member] as usize].name,
                    k: false,
                    elimination,
                    nonrecursive: !recursive,
                    num_params: first.num_params,
                    num_indices: plan.indices[member],
                    rules: &rules[offset..offset + count],
                });
                offset += count;
            }
            {
                let (names, levels, exprs) = decoder.syntax();
                self.environment
                    .mark_stage_raw_universe(names, exprs, levels, budget)
                    .map_err(resource)?;
            }
            self.environment
                .prepare_inductive_commit(phase, &metadata, decoder.syntax().0, budget)
                .map_err(resource)?
                .commit();
            Ok(())
        })();
        let bytes = metadata.capacity() * crate::resource::charged::bytes::<NullaryMetadata<'_>>();
        drop(metadata);
        budget.release(bytes as u64).map_err(resource)?;
        result?;
        self.checked = next;
        budget.checked_declarations(next);
        budget.observe(Event::DeclarationsInstalled, plan.entries.len() as u64);
        Ok(Admission::Installed)
    }
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    Entry => 12,
}
