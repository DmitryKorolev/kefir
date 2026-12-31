//! Move only exactly matched imported associations beyond generated cleanup.
use super::*;
use crate::decode::primitive_decode::ordinary_session::Negative;
impl Queue {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn capture_publication(
        &self,
        request: &Request<'_>,
        order: &Order,
        derived: &mut recursors::Derived,
        output: &mut Publication,
        work: &mut Working<'_>,
        environment: &mut Environment,
    ) -> Result<(), Stop> {
        if output.ready
            || !output.families.is_empty()
            || !output.constructors.is_empty()
            || !output.recursors.is_empty()
            || derived.exported.len() != derived.types.len()
        {
            return Err(ResourceError::Invariant.into());
        }
        output.before = environment.len();
        output.recursive = derived.recursive;
        output.elimination = derived.elimination;
        for &index in &order.families {
            push(&mut output.families, index, work.budget)?;
        }
        for &index in &order.constructors {
            push(&mut output.constructors, index, work.budget)?;
        }
        let renovation = request
            .types
            .first()
            .is_some_and(|family| family.renovation.is_some());
        for (index, row) in derived.types.iter().enumerate() {
            let (family, constructor_params, permissions) =
                if let Some(&original) = order.families.get(index) {
                    let family = &request.types[original as usize];
                    let permissions = family.renovation.map(|flags| {
                        InductivePermissions::renovation(
                            derived.elimination,
                            false,
                            flags.projections(),
                            flags.eta(),
                        )
                        .with_data_major(derived.data_major)
                    });
                    (family.name, family.num_params, permissions)
                } else {
                    let helper = self
                        .families
                        .get(index - order.families.len())
                        .ok_or(ResourceError::Invariant)?;
                    let prior = environment
                        .inductive(helper.prior, environment.len(), work.names, work.budget)?
                        .ok_or(ResourceError::Invariant)?;
                    // The expanded block has an original family and at least
                    // this helper. In 3.2 the helper inherits its source's K
                    // flag, but no member of a mutual block may carry K.
                    if renovation && prior.permissions.k() {
                        return Err(Stop::Judgment(Negative::RenovationInductiveMismatch));
                    }
                    let permissions = renovation.then(|| {
                        InductivePermissions::renovation(
                            derived.elimination,
                            prior.permissions.k(),
                            prior.permissions.has_projections(),
                            false,
                        )
                        .with_data_major(prior.permissions.data_major())
                        .restrict_iota(prior.permissions)
                    });
                    (helper.prior, prior.num_params, permissions)
                };
            if let Some(permissions) = permissions
                && request.recursors[derived.exported[index] as usize].k != permissions.k()
            {
                return Err(Stop::Judgment(Negative::TypeMismatch));
            }
            push(
                &mut output.recursors,
                super::super::publication::Recursor {
                    exported: derived.exported[index],
                    family,
                    indices: row.indices,
                    constructor_params,
                    layout_len: row.rules,
                    permissions,
                },
                work.budget,
            )?;
        }
        if derived.without_iota {
            for row in &derived.rules {
                push(
                    &mut output.small_layouts,
                    [row.constructor.0, row.fields],
                    work.budget,
                )?;
            }
        }
        let phase = derived.phase.take().ok_or(ResourceError::Invariant)?;
        let checkpoint = derived.checkpoint.take().ok_or(ResourceError::Invariant)?;
        environment.retire_signature_stage(checkpoint, phase, work.names, work.budget)?;
        // Readiness follows retirement of all generated signatures. Callback
        // cleanup must still succeed before a public stage can be created.
        output.ready = true;
        Ok(())
    }
}
