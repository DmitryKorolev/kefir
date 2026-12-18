//! Committed computation metadata, with explicit primary-family associations.
//! Exact formation/RHS matching and K eligibility remain validator obligations.
use super::*;
mod nested;
pub(super) use nested::RestoredMetadata;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct NullaryRule {
    pub constructor: NameId,
    pub rhs: ExprId,
    pub num_fields: u32,
}
pub(crate) struct NullaryMetadata<'a> {
    pub family: NameId,
    pub recursor: NameId,
    pub k: bool,
    pub elimination: EliminationPermissions,
    pub explicit_permissions: Option<InductivePermissions>,
    /// Derived by the checked constructor pass, never copied from export metadata.
    pub nonrecursive: bool,
    /// Derived term-telescope counts, supplied only after exact signature/RHS checks.
    pub num_params: u32,
    pub num_indices: u32,
    pub rules: &'a [NullaryRule],
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ConstructorView {
    pub name: NameId,
    pub family: NameId,
    pub index: u32,
}
pub(crate) struct RecursorView<'a> {
    pub family: NameId,
    pub k: bool,
    pub data_major: bool,
    pub eta: bool,
    /// Block parameters, all motives and all minors, excluding indices/major.
    pub common_prefix: u32,
    /// Parameters of the target constructor, which may differ for restored helpers.
    pub constructor_params: u32,
    pub num_indices: u32,
    pub rules: &'a [NullaryRule],
}
/// Borrowed committed family metadata; no additional retained field plan.
pub(crate) struct InductiveView<'a> {
    pub nonrecursive: bool,
    pub permissions: InductivePermissions,
    pub num_params: u32,
    pub num_indices: u32,
    pub constructors: &'a [NullaryRule],
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<RecursorView<'_>>() == 40);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<InductiveView<'_>>() == 32);

#[derive(Clone, Copy)]
pub(super) struct ConstructorRecord {
    slot: u32,
    family: NameId,
    index: u32,
}
#[derive(Clone, Copy)]
pub(super) struct FamilyRecord {
    slot: u32,
    primary: u32,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<FamilyRecord>() == 8);

#[derive(Clone, Copy)]
pub(super) struct RecursorRecord {
    slot: u32,
    family: NameId,
    rules: Span,
    nonrecursive: bool,
    permissions: InductivePermissions,
    num_params: u32,
    num_indices: u32,
    common_prefix: u32,
    constructor_params: u32,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<ConstructorRecord>() == 12);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<RecursorRecord>() == 36);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<NullaryRule>() == 12);

/// Collected while validating the family result and recursor motive.
/// Prop-only elimination still admits checked equations in format 3.1.0.
#[derive(Clone, Copy, Default)]
pub(crate) struct EliminationPermissions(u8);

impl EliminationPermissions {
    const LARGE: u8 = 1;
    const IMPREDICATIVE: u8 = 2;

    pub(crate) fn new(large: bool, impredicative: bool) -> Self {
        Self((u8::from(large) * Self::LARGE) | (u8::from(impredicative) * Self::IMPREDICATIVE))
    }

    pub(crate) fn has_large_elim(self) -> bool {
        self.0 & Self::LARGE != 0
    }

    pub(crate) fn is_impredicative(self) -> bool {
        self.0 & Self::IMPREDICATIVE != 0
    }
}

/// The publication boundary combines the checked elimination facts with the
/// singleton, index and recursion premises. All permissions fit in one byte.
#[derive(Clone, Copy)]
pub(crate) struct InductivePermissions(u8);
impl InductivePermissions {
    const K: u8 = 4;
    const ETA: u8 = 8;
    const PROJECTIONS: u8 = 16;
    // Format 3.2.0 keeps constructor layouts for small recursors, with
    // no associated reduction equations. Legacy recursors always have rules.
    const NO_IOTA: u8 = 32;
    const DATA_MAJOR: u8 = 64;

    pub(super) fn with_data_major(self, proven: bool) -> Self {
        Self(self.0 | (u8::from(proven) * Self::DATA_MAJOR))
    }

    pub(super) fn data_major(self) -> bool {
        self.0 & Self::DATA_MAJOR != 0
    }

    pub(super) fn renovation(
        elimination: EliminationPermissions,
        k: bool,
        projections: bool,
        eta: bool,
    ) -> Self {
        Self(
            elimination.0
                | (u8::from(k) * Self::K)
                | (u8::from(eta) * Self::ETA)
                | (u8::from(projections) * Self::PROJECTIONS)
                | (u8::from(!elimination.has_large_elim()) * Self::NO_IOTA),
        )
    }

    fn has_iota(self) -> bool {
        self.0 & Self::NO_IOTA == 0
    }

    pub(super) fn legacy(
        elimination: EliminationPermissions,
        k: bool,
        nonrecursive: bool,
        num_indices: u32,
        constructors: &[NullaryRule],
    ) -> Self {
        let has_projections = constructors.len() == 1;
        let has_eta = has_projections && nonrecursive && num_indices == 0;
        Self(
            elimination.0
                | (u8::from(k) * Self::K)
                | (u8::from(has_eta) * Self::ETA)
                | (u8::from(has_projections) * Self::PROJECTIONS),
        )
    }

    pub(super) fn k(self) -> bool {
        self.0 & Self::K != 0
    }

    pub(crate) fn has_eta(self) -> bool {
        self.0 & Self::ETA != 0
    }

    pub(crate) fn has_projections(self) -> bool {
        self.0 & Self::PROJECTIONS != 0
    }
}

impl<'a> InductiveView<'a> {
    pub(crate) fn projection_constructor(&self) -> Option<&'a NullaryRule> {
        self.permissions
            .has_projections()
            .then(|| &self.constructors[0])
    }
}

fn same_parameters(
    left: &[NameId],
    right: &[NameId],
    names: &Names,
    b: &mut Budget,
) -> Result<(), ResourceError> {
    if left.len() != right.len() {
        return Err(ResourceError::Invariant);
    }
    b.charge_work(left.len() as u64 + 1)?;
    for (&a, &z) in left.iter().zip(right) {
        if names.summary(a, b)?.canonical != names.summary(z, b)?.canonical {
            return Err(ResourceError::Invariant);
        }
    }
    Ok(())
}

impl<'source> Environment<'source> {
    fn staged_slot(
        &self,
        name: NameId,
        kind: SignatureKind,
        names: &Names,
        b: &mut Budget,
    ) -> Result<u32, ResourceError> {
        let key = names.summary(name, b)?.canonical as usize;
        let encoded = self
            .by_name
            .get(key)
            .copied()
            .ok_or(ResourceError::Invariant)?;
        let slot = encoded.checked_sub(1).ok_or(ResourceError::Invariant)?;
        let entry = self
            .entries
            .get(slot as usize)
            .ok_or(ResourceError::Invariant)?;
        if slot < self.committed
            || entry.kind != StoredKind::Signature(kind)
            || entry.value.is_some()
            || entry.safety != Safety::Safe
        {
            return Err(ResourceError::Invariant);
        }
        Ok(slot)
    }
    /// After all generated checking state has retired, prepare the exact original
    /// RHS roots and derived metadata for one family. Scope here is deliberately
    /// one nonrecursive family, not a general inductive transaction framework.
    /// Caller derives term parameter/index counts and K, checks all
    /// constructor/rule correspondence and type preservation. This method enforces storage association, not those semantics.
    pub(super) fn prepare_nullary_commit(
        &mut self,
        phase: Formation,
        metadata: NullaryMetadata<'_>,
        names: &Names,
        b: &mut Budget,
    ) -> Result<PreparedCommit<'_, 'source>, ResourceError> {
        self.prepare_inductive_commit(phase, std::slice::from_ref(&metadata), names, b)
    }

    /// Storage endpoint for an already derived safe non-nested block. The caller
    /// supplies one primary recursor per family, with family-local rules. Staging
    /// order is all families, all constructors in family order, then all recursors.
    /// This checks storage invariants only; it never derives semantic authority.
    pub(super) fn prepare_inductive_commit(
        &mut self,
        phase: Formation,
        metadata: &[NullaryMetadata<'_>],
        names: &Names,
        b: &mut Budget,
    ) -> Result<PreparedCommit<'_, 'source>, ResourceError> {
        self.check_visibility(phase.before(), Some(phase))?;
        self.require_public_stage()?;
        let old = self.stage.ok_or(ResourceError::Invariant)?;
        // Invalidate even a failed preparation's old token.
        let next = self.next_phase(self.entries.len())?;
        self.stage = Some(Stage { phase: next, ..old });
        let first = metadata.first().ok_or(ResourceError::Invariant)?;
        let families = metadata.len();
        b.charge_work(
            (families as u64)
                .checked_mul(8)
                .ok_or(ResourceError::Counter)?,
        )?;
        let count = metadata.iter().try_fold(0usize, |sum, m| {
            sum.checked_add(m.rules.len()).ok_or(ResourceError::Counter)
        })?;
        b.charge_work(
            (count as u64)
                .checked_mul(4)
                .ok_or(ResourceError::Counter)?,
        )?;
        let expected = families
            .checked_mul(2)
            .and_then(|n| n.checked_add(count))
            .ok_or(ResourceError::Counter)?;
        if self.entries.len().checked_sub(self.len()) != Some(expected) {
            return Err(ResourceError::Invariant);
        }
        let common_prefix =
            u32::try_from(count.checked_add(families).ok_or(ResourceError::Counter)?)
                .ok()
                .and_then(|n| n.checked_add(first.num_params))
                .ok_or(ResourceError::Counter)?;
        let family_start = self.len();
        let constructor_start = family_start
            .checked_add(families)
            .ok_or(ResourceError::Counter)?;
        let recursor_start = constructor_start
            .checked_add(count)
            .ok_or(ResourceError::Counter)?;
        u32::try_from(self.entries.len()).map_err(|_| ResourceError::Counter)?;
        if self
            .recursors
            .last()
            .is_some_and(|row| row.slot as usize >= recursor_start)
            || self
                .constructors
                .last()
                .is_some_and(|row| row.slot as usize >= constructor_start)
            || self
                .families
                .last()
                .is_some_and(|row| row.slot as usize >= family_start)
        {
            return Err(ResourceError::Invariant);
        }
        let shared_parameters = view(&self.names, self.entries[family_start].parameters)?;
        let shared_rec_parameters = view(&self.names, self.entries[recursor_start].parameters)?;
        let mut constructor_offset = 0;
        for (member, m) in metadata.iter().enumerate() {
            let family = self.staged_slot(m.family, SignatureKind::Inductive, names, b)?;
            let recursor = self.staged_slot(m.recursor, SignatureKind::Recursor, names, b)?;
            if family as usize != family_start + member
                || recursor as usize != recursor_start + member
                || m.num_params != first.num_params
                || (m.k && (families != 1 || m.rules.len() != 1))
                || m.explicit_permissions.is_some_and(|p| p.k() != m.k)
            {
                return Err(ResourceError::Invariant);
            }
            let parameters = view(&self.names, self.entries[family as usize].parameters)?;
            let rec_parameters = view(&self.names, self.entries[recursor as usize].parameters)?;
            if member != 0 {
                same_parameters(shared_parameters, parameters, names, b)?;
                same_parameters(shared_rec_parameters, rec_parameters, names, b)?;
            }
            // Fresh elimination universe may prefix the identical ordered scope.
            let extra = rec_parameters
                .len()
                .checked_sub(parameters.len())
                .ok_or(ResourceError::Invariant)?;
            if extra > 1 {
                return Err(ResourceError::Invariant);
            }
            same_parameters(parameters, &rec_parameters[extra..], names, b)?;
            if extra == 1 {
                b.charge_work(parameters.len() as u64 + 1)?;
                let fresh = names.summary(rec_parameters[0], b)?.canonical;
                for &parameter in parameters {
                    if names.summary(parameter, b)?.canonical == fresh {
                        return Err(ResourceError::Invariant);
                    }
                }
            }
            for (index, rule) in m.rules.iter().enumerate() {
                let slot =
                    self.staged_slot(rule.constructor, SignatureKind::Constructor, names, b)?;
                same_parameters(
                    parameters,
                    view(&self.names, self.entries[slot as usize].parameters)?,
                    names,
                    b,
                )?;
                if slot as usize != constructor_start + constructor_offset + index
                    || (m
                        .explicit_permissions
                        .is_none_or(InductivePermissions::has_iota)
                        && rule.rhs.slot() >= old.expression_end)
                    || (m.k && rule.num_fields != 0)
                {
                    return Err(ResourceError::Invariant);
                }
            }
            constructor_offset += m.rules.len(); // bounded by checked total count
        }
        let constructor_end = self
            .constructors
            .len()
            .checked_add(count)
            .ok_or(ResourceError::Counter)?;
        let recursor_end = self
            .recursors
            .len()
            .checked_add(families)
            .ok_or(ResourceError::Counter)?;
        let family_end = self
            .families
            .len()
            .checked_add(families)
            .ok_or(ResourceError::Counter)?;
        let rule_end = self
            .rules
            .len()
            .checked_add(count)
            .ok_or(ResourceError::Counter)?;
        // Every span and primary index below fits before any logical append.
        span(self.rules.len(), count)?;
        u32::try_from(recursor_end).map_err(|_| ResourceError::Counter)?;
        b.grow_vec(self.constructors.owned()?, constructor_end)?;
        b.grow_vec(self.recursors.owned()?, recursor_end)?;
        b.grow_vec(self.rules.owned()?, rule_end)?;
        b.grow_vec(self.families.owned()?, family_end)?;
        // No fallible operation follows the first append. These rows remain
        // invisible if PreparedCommit is abandoned instead of publishing once.
        constructor_offset = 0;
        for (member, m) in metadata.iter().enumerate() {
            for index in 0..m.rules.len() {
                self.constructors.owned()?.push(ConstructorRecord {
                    slot: (constructor_start + constructor_offset + index) as u32,
                    family: m.family,
                    index: index as u32,
                });
            }
            let rules = Span {
                offset: self.rules.len() as u32,
                len: m.rules.len() as u32,
            };
            self.rules.owned()?.extend_from_slice(m.rules);
            let primary = self.recursors.len() as u32;
            self.recursors.owned()?.push(RecursorRecord {
                slot: (recursor_start + member) as u32,
                family: m.family,
                rules,
                nonrecursive: m.nonrecursive,
                permissions: m.explicit_permissions.unwrap_or_else(|| {
                    InductivePermissions::legacy(
                        m.elimination,
                        m.k,
                        m.nonrecursive,
                        m.num_indices,
                        m.rules,
                    )
                }),
                num_params: m.num_params,
                num_indices: m.num_indices,
                common_prefix,
                constructor_params: m.num_params,
            });
            self.families.owned()?.push(FamilyRecord {
                slot: (family_start + member) as u32,
                primary,
            });
            constructor_offset += m.rules.len();
        }
        Ok(PreparedCommit {
            environment: self,
            natural: natural::Certificate::default(),
        })
    }
    fn computation_slot(
        &self,
        name: NameId,
        before: usize,
        names: &Names,
        b: &mut Budget,
    ) -> Result<Option<u32>, ResourceError> {
        b.observe(Event::EnvironmentLookups, 1);
        b.charge_work(1)?;
        if before > self.len() {
            return Err(ResourceError::Invariant);
        }
        let key = names.summary(name, b)?.canonical as usize;
        let encoded = self.by_name.get(key).copied().unwrap_or(0);
        if encoded == 0 || encoded as usize > before {
            return Ok(None);
        }
        Ok(Some(encoded - 1))
    }
    /// Primary association is fixed at the family's atomic commit. Later helper
    /// recursors cannot replace it. Both rows must be below the caller's frontier;
    /// an abandoned prepared suffix grants no observation authority.
    pub(crate) fn inductive(
        &self,
        name: NameId,
        before: usize,
        names: &Names,
        b: &mut Budget,
    ) -> Result<Option<InductiveView<'_>>, ResourceError> {
        let Some(slot) = self.computation_slot(name, before, names, b)? else {
            return Ok(None);
        };
        if self.entries[slot as usize].kind != StoredKind::Signature(SignatureKind::Inductive) {
            return Ok(None);
        }
        b.charge_work(u64::from(self.families.len().checked_ilog2().unwrap_or(0)) + 2)?;
        let index = self
            .families
            .binary_search_by_key(&slot, |row| row.slot)
            .map_err(|_| ResourceError::Invariant)?;
        let record = self
            .recursors
            .get(self.families[index].primary as usize)
            .ok_or(ResourceError::Invariant)?;
        if record.slot as usize >= before
            || names.summary(record.family, b)?.canonical != names.summary(name, b)?.canonical
        {
            return Err(ResourceError::Invariant);
        }
        Ok(Some(InductiveView {
            nonrecursive: record.nonrecursive,
            permissions: record.permissions,
            num_params: record.num_params,
            num_indices: record.num_indices,
            constructors: view(&self.rules, record.rules)?,
        }))
    }

    /// None supplies no computation permission and no evidence of rigidity.
    /// Recognized recursors without usable metadata remain unsupported when their
    /// reduction is demanded. Formation scopes cannot raise `before` past commit.
    pub(crate) fn recursor(
        &self,
        name: NameId,
        before: usize,
        names: &Names,
        b: &mut Budget,
    ) -> Result<Option<RecursorView<'_>>, ResourceError> {
        let Some(slot) = self.computation_slot(name, before, names, b)? else {
            return Ok(None);
        };
        b.charge_work(u64::from(self.recursors.len().checked_ilog2().unwrap_or(0)) + 2)?;
        let Ok(index) = self
            .recursors
            .binary_search_by_key(&slot, |record| record.slot)
        else {
            return Ok(None);
        };
        let record = &self.recursors[index];
        Ok(Some(RecursorView {
            family: record.family,
            k: record.permissions.k(),
            data_major: record.permissions.data_major(),
            eta: record.permissions.has_eta(),
            common_prefix: record.common_prefix,
            constructor_params: record.constructor_params,
            num_indices: record.num_indices,
            rules: if record.permissions.has_iota() {
                view(&self.rules, record.rules)?
            } else {
                &[]
            },
        }))
    }
    /// Constructor identity is exact structured-name lookup, not display text.
    pub(crate) fn constructor(
        &self,
        name: NameId,
        before: usize,
        names: &Names,
        b: &mut Budget,
    ) -> Result<Option<ConstructorView>, ResourceError> {
        let Some(slot) = self.computation_slot(name, before, names, b)? else {
            return Ok(None);
        };
        b.charge_work(u64::from(self.constructors.len().checked_ilog2().unwrap_or(0)) + 2)?;
        let Ok(index) = self
            .constructors
            .binary_search_by_key(&slot, |record| record.slot)
        else {
            return Ok(None);
        };
        let record = &self.constructors[index];
        let entry = self
            .entries
            .get(slot as usize)
            .ok_or(ResourceError::Invariant)?;
        Ok(Some(ConstructorView {
            name: entry.name,
            family: record.family,
            index: record.index,
        }))
    }
    /// Called by the State owner also after failed/abandoned staging. No metadata
    /// row must be visited to reclaim its flat capacities.
    pub(crate) fn retire(self, b: &mut Budget) -> Result<(), ResourceError> {
        let capacities = [
            (
                self.entries.capacity(),
                crate::resource::charged::bytes::<Template>(),
            ),
            (
                self.by_name.capacity(),
                crate::resource::charged::bytes::<u32>(),
            ),
            (
                self.names.capacity(),
                crate::resource::charged::bytes::<NameId>(),
            ),
            (self.hints.capacity(), 1),
            (
                self.constructors.capacity(),
                crate::resource::charged::bytes::<ConstructorRecord>(),
            ),
            (
                self.recursors.capacity(),
                crate::resource::charged::bytes::<RecursorRecord>(),
            ),
            (
                self.families.capacity(),
                crate::resource::charged::bytes::<FamilyRecord>(),
            ),
            (
                self.rules.capacity(),
                crate::resource::charged::bytes::<NullaryRule>(),
            ),
            (
                self.no_rule.capacity(),
                crate::resource::charged::bytes::<u64>(),
            ),
        ];
        let bytes = capacities
            .into_iter()
            .try_fold(0usize, |sum, (count, width)| {
                count
                    .checked_mul(width)
                    .and_then(|n| sum.checked_add(n))
                    .ok_or(ResourceError::Counter)
            })?;
        drop(self);
        b.release(bytes as u64)
    }
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    ConstructorRecord => 12,
    FamilyRecord => 8,
    RecursorRecord => 36,
    NullaryRule => 12,
    NullaryMetadata<'_> => 40,
}
