//! Request-local checked associations. No generated syntax handle is retained.
use super::*;
use crate::check::environment::PreparedCommit;
use crate::check::environment::nullary::RestoredMetadata;

#[derive(Clone, Copy)]
pub(super) struct Recursor {
    pub exported: u32,
    pub family: NameId,
    pub indices: u32,
    pub constructor_params: u32,
    pub layout_len: u32,
    pub permissions: Option<InductivePermissions>,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Recursor>() == 24);
#[derive(Default)]
pub(super) struct Publication {
    pub families: Vec<u32>,
    pub constructors: Vec<u32>,
    pub recursors: Vec<Recursor>,
    // Constructor layout for small recursors. It contains public names
    // and checked field counts, with no generated expression handles.
    pub small_layouts: Vec<[u32; 2]>,
    pub renovation_mismatch: bool,
    // Never set by a generated or restored constructor.
    pub original_constructor_failure: bool,
    pub before: usize,
    pub recursive: bool,
    pub elimination: EliminationPermissions,
    pub ready: bool,
}
impl Publication {
    pub(super) fn prepare<'a>(
        &self,
        request: &Request<'_>,
        environment: &'a mut Environment<'static>,
        decoder: &Decoder,
        budget: &mut Budget,
    ) -> Result<PreparedCommit<'a, 'static>, ResourceError> {
        if !self.ready || environment.len() != self.before {
            return Err(ResourceError::Invariant);
        }
        let names = decoder.syntax().0;
        let expressions = decoder.syntax().2.len();
        let levels = decoder.syntax().1.len();
        let first = request
            .types
            .get(*self.families.first().ok_or(ResourceError::Invariant)? as usize)
            .ok_or(ResourceError::Invariant)?;
        let parameters = list(request.names, first.parameters)?;
        let all = list(request.names, first.all)?;
        let mut phase = environment.begin_stage(expressions, levels, budget)?;
        for &index in &self.families {
            let family = &request.types[index as usize];
            phase = environment.stage_signature(
                phase,
                SignatureInput {
                    kind: SignatureKind::Inductive,
                    name: family.name,
                    parameters,
                    ty: family.ty,
                    all,
                },
                names,
                budget,
            )?;
        }
        for &index in &self.constructors {
            let constructor = &request.constructors[index as usize];
            phase = environment.stage_signature(
                phase,
                SignatureInput {
                    kind: SignatureKind::Constructor,
                    name: constructor.name,
                    parameters,
                    ty: constructor.ty,
                    all,
                },
                names,
                budget,
            )?;
        }
        for row in &self.recursors {
            let recursor = &request.recursors[row.exported as usize];
            phase = environment.stage_signature(
                phase,
                SignatureInput {
                    kind: SignatureKind::Recursor,
                    name: recursor.name,
                    parameters: list(request.names, recursor.parameters)?,
                    ty: recursor.ty,
                    all,
                },
                names,
                budget,
            )?;
        }
        let mut rules = Vec::new();
        let mut metadata = Vec::new();
        let filled = (|| {
            let count = request
                .rules
                .len()
                .checked_add(self.small_layouts.len())
                .ok_or(ResourceError::Counter)?;
            budget.grow_vec(&mut rules, count)?;
            budget.charge_work(count as u64)?;
            let mut layout_offset = 0usize;
            for row in &self.recursors {
                let recursor = &request.recursors[row.exported as usize];
                if row.permissions.is_some() && !self.elimination.has_large_elim() {
                    let end = layout_offset
                        .checked_add(row.layout_len as usize)
                        .ok_or(ResourceError::Counter)?;
                    for &[constructor, num_fields] in self
                        .small_layouts
                        .get(layout_offset..end)
                        .ok_or(ResourceError::Invariant)?
                    {
                        // Stored as constructor layout only. The committed
                        // recursor view omits all such rows from reduction.
                        rules.push(NullaryRule {
                            inputs: None,
                            constructor: NameId(constructor),
                            rhs: recursor.ty,
                            num_fields,
                        });
                    }
                    layout_offset = end;
                } else {
                    let start = recursor.rules.start as usize;
                    let end = start
                        .checked_add(recursor.rules.len as usize)
                        .ok_or(ResourceError::Counter)?;
                    for rule in request
                        .rules
                        .get(start..end)
                        .ok_or(ResourceError::Invariant)?
                    {
                        rules.push(NullaryRule {
                            inputs: None,
                            constructor: rule.constructor,
                            rhs: rule.rhs,
                            num_fields: rule.num_fields,
                        });
                    }
                }
            }
            if layout_offset != self.small_layouts.len() {
                return Err(ResourceError::Invariant);
            }
            Ok::<(), ResourceError>(())
        })();
        let rule_slice = rules.as_slice();
        let filled = filled.and_then(|()| {
            budget.grow_vec(&mut metadata, self.recursors.len())?;
            let mut offset = 0usize;
            for row in &self.recursors {
                let recursor = &request.recursors[row.exported as usize];
                let end = offset
                    .checked_add(row.layout_len as usize)
                    .ok_or(ResourceError::Counter)?;
                metadata.push(RestoredMetadata {
                    family: row.family,
                    recursor: recursor.name,
                    num_indices: row.indices,
                    constructor_params: row.constructor_params,
                    nonrecursive: !self.recursive,
                    elimination: self.elimination,
                    explicit_permissions: row.permissions,
                    rules: rule_slice
                        .get(offset..end)
                        .ok_or(ResourceError::Invariant)?,
                });
                offset = end;
            }
            Ok::<(), ResourceError>(())
        });
        let prepared = match filled {
            Ok(()) => environment.prepare_nested_commit(
                phase,
                self.families.len(),
                &metadata,
                names,
                budget,
            ),
            Err(error) => Err(error),
        };
        // Before publishing, all temporary owners and every fallible cleanup
        // complete. A failed cleanup drops the still-private linear token.
        let metadata_bytes = metadata
            .capacity()
            .checked_mul(crate::resource::charged::bytes::<RestoredMetadata<'_>>())
            .ok_or(ResourceError::Counter)?;
        drop(metadata);
        let rules_bytes = rules
            .capacity()
            .checked_mul(crate::resource::charged::bytes::<NullaryRule>())
            .ok_or(ResourceError::Counter)?;
        drop(rules);
        budget.release(metadata_bytes as u64)?;
        budget.release(rules_bytes as u64)?;
        prepared
    }
    pub(super) fn retire(self, budget: &mut Budget) -> Result<(), ResourceError> {
        let bytes = (self.families.capacity() + self.constructors.capacity())
            .checked_mul(4)
            .and_then(|n| {
                n.checked_add(
                    self.small_layouts
                        .capacity()
                        .checked_mul(crate::resource::charged::bytes::<[u32; 2]>())?,
                )
            })
            .and_then(|n| {
                n.checked_add(
                    self.recursors
                        .capacity()
                        .checked_mul(crate::resource::charged::bytes::<Recursor>())?,
                )
            })
            .ok_or(ResourceError::Counter)?;
        drop(self);
        budget.release(bytes as u64)
    }
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    Recursor => 24,
}
