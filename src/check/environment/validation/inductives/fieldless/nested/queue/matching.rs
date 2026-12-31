//! Exact public-export matching after independent restoration and rechecking.
//! This preparation yields request indices only, not permission to publish.
use super::*;
impl Queue {
    pub(super) fn match_export(
        &self,
        request: &Request<'_>,
        order: &Order,
        derived: &mut recursors::Derived,
        parameters: &[NameId],
        work: &mut Working<'_>,
    ) -> Result<(), Stop> {
        let first = request
            .types
            .get(*order.families.first().ok_or(ResourceError::Invariant)? as usize)
            .ok_or(ResourceError::Invariant)?;
        let all = list(request.names, first.all)?;
        let motives = u32::try_from(derived.types.len()).map_err(|_| ResourceError::Counter)?;
        let minors = u32::try_from(derived.rules.len()).map_err(|_| ResourceError::Counter)?;
        let nested = u32::try_from(self.families.len()).map_err(|_| ResourceError::Counter)?;
        if !derived.exported.is_empty() {
            return Err(Stop::Unsupported);
        }
        // Restoration and generated rechecking have finished. Erased
        // annotations cannot create distinct auxiliaries in exported syntax.
        if first.renovation.is_some()
            && request.types.len() == 1
            && first.num_params == 0
            && first.num_nested > nested
            && nested.checked_add(1) == Some(motives)
            && request.recursors.len().checked_sub(1) == Some(first.num_nested as usize)
        {
            return Err(Stop::Judgment(Negative::RenovationInductiveMismatch));
        }
        if request.recursors.len() != derived.types.len() {
            return Err(Stop::Unsupported);
        }
        for (member, &index) in order.families.iter().enumerate() {
            let family = &request.types[index as usize];
            let expected = derived.types.get(member).ok_or(ResourceError::Invariant)?;
            if family.num_params != first.num_params
                || family.num_nested != nested
                || family.num_indices != expected.indices
                || family.is_recursive != derived.recursive
                || (family.renovation.is_none() && family.is_reflexive != derived.reflexive)
            {
                return Err(Stop::Unsupported);
            }
        }
        for (offset, &index) in order.constructors.iter().enumerate() {
            let expected = derived.rules.get(offset).ok_or(ResourceError::Invariant)?;
            let constructor = &request.constructors[index as usize];
            if constructor.num_fields != expected.fields
                || !same(
                    work.names,
                    constructor.name,
                    expected.constructor,
                    work.budget,
                )?
            {
                return Err(Stop::Unsupported);
            }
        }
        let mut offset = 0usize;
        let mut equations = 0usize;
        for (member, expected) in derived.types.iter().enumerate() {
            let mut found = None;
            for (index, exported) in request.recursors.iter().enumerate() {
                if same(work.names, expected.name, exported.name, work.budget)?
                    && found.replace(index).is_some()
                {
                    return Err(Stop::Unsupported);
                }
            }
            let index = found.ok_or(Stop::Unsupported)?;
            let exported = &request.recursors[index];
            if exported.is_unsafe {
                return Err(Stop::Unsupported);
            }
            let legacy_or_original = first.renovation.is_none() || member < order.families.len();
            // The checked helper permission is validated against its prior
            // family again at capture, where that environment is available.
            if legacy_or_original && exported.k {
                return Err(Stop::Judgment(Negative::TypeMismatch));
            }
            let equation_count = if derived.without_iota {
                0
            } else {
                expected.rules
            };
            // The recursor is identified by its independently derived name, so
            // each field below is compared with the derived and rechecked
            // recursor itself: a difference is a completed contradiction, as
            // for non-nested blocks, not an inconclusive match.
            if exported.num_params != first.num_params
                || exported.num_indices != expected.indices
                || exported.num_motives != motives
                || exported.num_minors != minors
                || exported.rules.len != equation_count
            {
                return Err(Stop::Judgment(if first.renovation.is_some() {
                    Negative::RenovationInductiveMismatch
                } else {
                    Negative::TypeMismatch
                }));
            }
            if !parameters_equal(
                work.names,
                parameters,
                list(request.names, exported.parameters)?,
                work.budget,
            )? || !parameters_equal(
                work.names,
                all,
                list(request.names, exported.all)?,
                work.budget,
            )? {
                return Err(Stop::Judgment(Negative::TypeMismatch));
            }
            let matched = if first.renovation.is_some() {
                crate::check::environment::validation::schema_match::recursor_signature(
                    work,
                    expected.ty,
                    exported.ty,
                )?
            } else {
                scheme::matches(work, expected.ty, exported.ty)?
            };
            if !matched {
                return Err(Stop::Judgment(if first.renovation.is_some() {
                    Negative::RenovationInductiveMismatch
                } else {
                    Negative::TypeMismatch
                }));
            }
            let end = offset
                .checked_add(expected.rules as usize)
                .ok_or(ResourceError::Counter)?;
            let rules = derived
                .rules
                .get(offset..end)
                .ok_or(ResourceError::Invariant)?;
            let start = exported.rules.start as usize;
            let limit = start
                .checked_add(exported.rules.len as usize)
                .ok_or(ResourceError::Counter)?;
            let actual = request
                .rules
                .get(start..limit)
                .ok_or(ResourceError::Invariant)?;
            for (expected, actual) in rules.iter().zip(actual) {
                if !same(
                    work.names,
                    expected.constructor,
                    actual.constructor,
                    work.budget,
                )? {
                    return Err(Stop::Unsupported);
                }
                // The restored rule retains the checked expanded telescope's
                // field count and right-hand side. Only the same constructor
                // supplies a negative witness; a reordered/unmatched rule
                // remains inconclusive.
                if expected.fields != actual.num_fields {
                    derived.renovation_rule_mismatch = first.renovation.is_some();
                    return Err(Stop::Judgment(Negative::TypeMismatch));
                }
                // The exact structural relation of non-nested blocks. A rule
                // naming a constant other than the restored public ones (a
                // retired helper, a later declaration, an alias) differs here.
                if !scheme::matches(work, expected.rhs, actual.rhs)? {
                    derived.renovation_rule_mismatch = first.renovation.is_some();
                    return Err(Stop::Judgment(Negative::TypeMismatch));
                }
            }
            push(
                &mut derived.exported,
                u32::try_from(index).map_err(|_| ResourceError::Counter)?,
                work.budget,
            )?;
            offset = end;
            equations = equations
                .checked_add(actual.len())
                .ok_or(ResourceError::Counter)?;
        }
        if offset != derived.rules.len() || equations != request.rules.len() {
            return Err(Stop::Unsupported);
        }
        Ok(())
    }
}
