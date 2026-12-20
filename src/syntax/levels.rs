//! Immutable level syntax and elementary observations.
//!
//! These are construction primitives, not a universe judgment or a scope check.
//! Raw input construction never simplifies or interns a level. The eventual
//! decoder must publish its identifier mapping only after `append` succeeds.
use crate::resource::{Budget, ResourceError, STRUCTURE_DEPTH};

mod helpers;
pub(crate) use helpers::UniverseComparison;
pub(crate) use helpers::substitution::expressions::Instance;
pub(crate) use helpers::substitution::scope::{OriginalScopeSummary, ScopeError};
pub(crate) use helpers::{SharedMemo, SharedTable};

/// Valid only in the originating run's level table. A numeric bounds check
/// cannot distinguish foreign handles: callers must never mix run/table origins.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct LevelId(u32);

impl LevelId {
    pub(crate) const ZERO: Self = Self(0);

    pub(crate) fn slot(self) -> u32 {
        self.0
    }
}

/// Valid only in the originating run's name table, paired with its level table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct NameId(pub(crate) u32);

/// Supplied by the name table, never by serialized derived metadata.
pub(crate) struct NameSummary {
    pub canonical: u32,
    pub depth: u32,
}

/// Internal integration boundary with the validated name table.
/// Invariant: canonical ids are injective on exact structured names, including
/// component kinds and embedded NUL; name handles themselves need not be unique
/// representatives. Failure to resolve a handle is an invariant error, not an
/// unequal parameter. This interface confers no declaration-scope permission.
pub(crate) trait LevelNames {
    /// Raw implementation hook: semantic callers use summary, not this hook.
    fn raw_summary(&self, name: NameId) -> Result<NameSummary, ResourceError>;
    #[inline]
    fn summary(&self, name: NameId, budget: &mut Budget) -> Result<NameSummary, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        self.raw_summary(name)
    }
}

/// The exact structured-name order, implemented by the name table.
/// It must propagate failure, never substitute handle/canonical-id ordering.
#[allow(
    dead_code,
    reason = "Universe structural ordering is not yet used by semantic conversion"
)]
pub(crate) trait OrderedLevelNames: LevelNames {
    fn compare_names(
        &self,
        a: NameId,
        b: NameId,
        budget: &mut Budget,
    ) -> Result<std::cmp::Ordering, ResourceError>;
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u32)]
pub(crate) enum LevelKind {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
}

const HAS_PARAM: u32 = 1;
const POSITIVE: u32 = 2;
const ZERO: u32 = 4;
/// Raw universe reconstruction: this level is, or contains, a decoded
/// parameter-bearing `imax` whose right argument is provably positive or a raw
/// `max`. Set only on such decoded rows by `observe_input_imax`; every level
/// appended with such a child inherits it. Generated levels may inherit it
/// too; that only widens the set of declarations kept off the value kernel.
const RAW_IMAX: u32 = 8;

/// The total identically-zero decision, named in the type
/// : `Zero` means zero under every assignment, `NonZero` means not
/// identically zero. A `NonZero` outcome is a completed negative decision; it
/// never implies anything about positivity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LevelZero {
    Zero,
    NonZero,
}

/// The one-sided positivity probe, named in the type:
/// `Proven` means positive under every assignment; `NotProven` carries no
/// negative conclusion and never supports one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LevelPositive {
    Proven,
    NotProven,
}

#[derive(Clone, Copy)]
pub(crate) struct Level {
    kind: LevelKind,
    hash: u32,
    depth: u32,
    flags: u32,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<LevelKind>() == 12);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Level>() == 24);

impl Level {
    /// Collision-prone structural filter; never evidence of equality by itself.
    pub(crate) fn structural_hash(self) -> u32 {
        self.hash
    }

    pub(crate) fn kind(self) -> LevelKind {
        self.kind
    }

    pub(crate) fn depth(self) -> u32 {
        self.depth
    }

    pub(crate) fn has_param(self) -> bool {
        self.flags & HAS_PARAM != 0
    }

    /// See `RAW_IMAX`. A clear bit is meaningful only for levels whose
    /// children were all appended before this one (the store's invariant).
    pub(crate) fn has_raw_imax(self) -> bool {
        self.flags & RAW_IMAX != 0
    }

    /// The one-sided positivity probe: `Proven` means positive under
    /// every assignment; `NotProven` proves no converse.
    pub(crate) fn positive(self) -> LevelPositive {
        if self.flags & POSITIVE != 0 {
            LevelPositive::Proven
        } else {
            LevelPositive::NotProven
        }
    }

    /// The total identically-zero decision, not structural zero.
    pub(crate) fn zero(self) -> LevelZero {
        if self.flags & ZERO != 0 {
            LevelZero::Zero
        } else {
            LevelZero::NonZero
        }
    }
}

const DECODED_PARAM_CAPACITY: usize = 256;
// The binary-search work bound uses the exact base-two logarithm.
const _: () = assert!(DECODED_PARAM_CAPACITY.is_power_of_two());

/// Whole-input flat syntax storage. Child handles precede the node that owns
/// them, so traversal and drop never follow Rust ownership recursively. Keep
/// this store with its ledger; dropping it retires that ledger too. Declaration
/// watermark compaction remains a separate integration obligation.
pub(crate) struct Levels {
    decoded_params: [(u32, LevelId); DECODED_PARAM_CAPACITY],
    decoded_param_count: usize,
    raw_imax_rebuild: bool,
    profile: crate::check::rules::RuleProfile,
    nodes: Vec<Level>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct OriginalUniverseScope {
    decoded_params: [(u32, LevelId); DECODED_PARAM_CAPACITY],
    count: usize,
    raw: bool,
    profile: crate::check::rules::RuleProfile,
}

impl Levels {
    pub(crate) fn original_scope(&self) -> OriginalUniverseScope {
        OriginalUniverseScope {
            decoded_params: self.decoded_params,
            count: self.decoded_param_count,
            raw: self.raw_imax_rebuild,
            profile: self.profile,
        }
    }
    pub(crate) fn advance_original(
        &mut self,
        end: usize,
        source: &Self,
        scope: Option<&OriginalUniverseScope>,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        let next = source
            .nodes
            .get(self.nodes.len()..end)
            .ok_or(ResourceError::Invariant)?;
        b.grow_vec(&mut self.nodes, end)?;
        b.charge_work(next.len() as u64)?;
        self.nodes.extend_from_slice(next);
        if let Some(s) = scope {
            self.restore_original_scope(s);
        }
        Ok(())
    }
    pub(crate) fn restore_original_scope(&mut self, scope: &OriginalUniverseScope) {
        self.decoded_params = scope.decoded_params;
        self.decoded_param_count = scope.count;
        self.raw_imax_rebuild = scope.raw;
        self.profile = scope.profile;
    }

    /// Optional read-only inspection; unlike semantic accessors this is uncharged.
    #[cfg(feature = "introspection")]
    pub(crate) fn diagnostic_kind(&self, id: LevelId) -> Result<LevelKind, ResourceError> {
        self.raw_get(id).map(Level::kind)
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn diagnostic_resolve_slot(&self, slot: u32) -> Result<LevelId, ResourceError> {
        self.raw_resolve_slot(slot)
    }

    pub(crate) fn new(budget: &mut Budget) -> Result<Self, ResourceError> {
        budget.charge_work(1)?;
        let mut nodes = Vec::new();
        budget.grow_vec(&mut nodes, 1)?;
        nodes.push(Level {
            kind: LevelKind::Zero,
            hash: mix(0, 0, 0),
            depth: 0,
            flags: ZERO,
        });
        Ok(Self {
            decoded_params: [(0, LevelId::ZERO); DECODED_PARAM_CAPACITY],
            decoded_param_count: 0,
            raw_imax_rebuild: false,
            profile: crate::check::rules::RuleProfile::LeanExport310,
            nodes,
        })
    }

    /// Called once when the stream admits its header, before any user level
    /// or checked judgment has entered this store. All helper calls share it.
    pub(crate) fn set_profile(&mut self, profile: crate::check::rules::RuleProfile) {
        debug_assert_eq!(self.nodes.len(), 1);
        self.profile = profile;
    }

    pub(crate) fn profile(&self) -> crate::check::rules::RuleProfile {
        self.profile
    }

    /// Only decoded input levels set this monotone flag. A fresh substitution
    /// can rebuild imax as max on a positive right, or expose a raw right max
    /// through cheap I. An outer successor can distinguish the latter shapes.
    pub(crate) fn observe_input_imax(&mut self, id: LevelId) -> Result<(), ResourceError> {
        let row = self.raw_get(id)?;
        let LevelKind::IMax(_, right) = row.kind() else {
            return Err(ResourceError::Invariant);
        };
        if row.has_param()
            && (row.positive() == LevelPositive::Proven
                || matches!(self.raw_get(right)?.kind(), LevelKind::Max(_, _)))
        {
            self.raw_imax_rebuild = true;
            // The row was appended just now and has no parent yet, so every
            // later level built on it inherits the bit at construction.
            self.nodes[id.0 as usize].flags |= RAW_IMAX;
        }
        Ok(())
    }

    /// Only the decoder calls this after appending an input parameter. Slots
    /// are never evicted. Zero permanently marks a duplicate structured name.
    pub(crate) fn observe_decoded_param(
        &mut self,
        name: NameId,
        level: LevelId,
        names: &impl LevelNames,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        let canonical = names.summary(name, b)?.canonical;
        b.charge_work(Self::DECODED_PARAM_SEARCH_WORK)?;
        match self.decoded_param_position(canonical) {
            Ok(i) => self.decoded_params[i].1 = LevelId::ZERO,
            Err(i) if self.decoded_param_count < DECODED_PARAM_CAPACITY => {
                // Sorting changes physical order only. A full registry still
                // recognizes all earlier admissions and never replaces one.
                let len = self.decoded_param_count;
                b.charge_work((len - i) as u64)?;
                self.decoded_params.copy_within(i..len, i + 1);
                self.decoded_params[i] = (canonical, level);
                self.decoded_param_count += 1;
            }
            Err(_) => {}
        }
        Ok(())
    }

    // At most log2(capacity) decisions and one final key comparison.
    pub(crate) const DECODED_PARAM_SEARCH_WORK: u64 = DECODED_PARAM_CAPACITY.ilog2() as u64 + 1;

    fn decoded_param_position(&self, canonical: u32) -> Result<usize, usize> {
        self.decoded_params[..self.decoded_param_count].binary_search_by_key(&canonical, |r| r.0)
    }

    pub(crate) fn unique_decoded_param(&self, canonical: u32, effective: LevelId) -> bool {
        effective != LevelId::ZERO
            && self
                .decoded_param_position(canonical)
                .is_ok_and(|i| self.decoded_params[i].1 == effective)
    }

    pub(crate) fn has_raw_imax_rebuild(&self) -> bool {
        self.raw_imax_rebuild
    }

    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    /// No-retained-root rollback: `end` was captured from this store before
    /// generation. All generated references (including expression references)
    /// must already be retired. Decoded IDs and retained roots lie below `end`.
    /// Caller must enforce that invariant before any slot can be reused.
    /// Flat Copy nodes need no destructor work; capacity remains charged.
    pub(crate) fn discard_since(
        &mut self,
        end: usize,
        budget: &mut Budget,
    ) -> Result<(), ResourceError> {
        budget.charge_work(2)?;
        if end == 0 || end > self.nodes.len() {
            return Err(ResourceError::Invariant);
        }
        self.nodes.truncate(end);
        Ok(())
    }

    /// Only resolves an already completed slot. It does not resolve serialized
    /// ids or validate scope. In particular a future slot is never fabricated.
    pub(crate) fn resolve_slot(
        &self,
        slot: u32,
        budget: &mut Budget,
    ) -> Result<LevelId, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        self.raw_resolve_slot(slot)
    }
    #[cfg(debug_assertions)]
    pub(crate) fn debug_resolve_slot(&self, slot: u32) -> Result<LevelId, ResourceError> {
        self.raw_resolve_slot(slot)
    }
    fn raw_resolve_slot(&self, slot: u32) -> Result<LevelId, ResourceError> {
        self.nodes
            .get(slot as usize)
            .map(|_| LevelId(slot))
            .ok_or(ResourceError::Invariant)
    }

    pub(crate) fn get(&self, id: LevelId, budget: &mut Budget) -> Result<Level, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        self.raw_get(id)
    }

    /// Unobserved implementation hook; semantic callers must use get.
    // Internal snapshot. The caller coarsely charges copied rows and
    // charges the owned copy while both buffers coexist. These immutable rows
    // came from this store's completed append operations, never from input.
    pub(crate) fn retained_nodes_since(&self, base: usize) -> Result<&[Level], ResourceError> {
        if base == 0 {
            return Err(ResourceError::Invariant);
        }
        self.nodes.get(base..).ok_or(ResourceError::Invariant)
    }

    /// Internal bulk replay, never a constructor for input metadata.
    /// Construction invariant: rows were copied from this exact run/store's
    /// suffix at `base`, the original prefix and name origin are unchanged, and
    /// every row/child keeps its exact numeric slot. The retained owner must
    /// check its source frontier before calling. Thus all hash/depth/flag
    /// summaries remain the ones derived by append; no revalidation is needed.
    /// Caller charges row-copy work once, before this fallible mutation.
    pub(crate) fn restore_retained_nodes(
        &mut self,
        base: usize,
        rows: &[Level],
        budget: &mut Budget,
    ) -> Result<(), ResourceError> {
        budget.charge_work(1)?;
        if base == 0 || self.nodes.len() != base {
            return Err(ResourceError::Invariant);
        }
        let end = base.checked_add(rows.len()).ok_or(ResourceError::Counter)?;
        if end != 0 && u32::try_from(end - 1).is_err() {
            return Err(ResourceError::Storage);
        }
        budget.grow_vec(&mut self.nodes, end)?;
        self.nodes.extend_from_slice(rows);
        Ok(())
    }
    fn raw_get(&self, id: LevelId) -> Result<Level, ResourceError> {
        self.nodes
            .get(id.0 as usize)
            .copied()
            .ok_or(ResourceError::Invariant)
    }

    /// Fixed work per child, one coarse charge per construction. The caller
    /// resolves every name through the real name table; input data cannot supply
    /// a canonical id, hash, depth, or flag. Failure appends no node. Successful
    /// nonzero construction always allocates a new identity, even for equal data.
    /// Invariant: every call uses the same ledger and name-table origin as this
    /// run's previous construction. Existing names/summaries are immutable and
    /// canonical ids are stable. Existing child handles originate in this table.
    pub(crate) fn append(
        &mut self,
        kind: LevelKind,
        names: &impl LevelNames,
        budget: &mut Budget,
    ) -> Result<LevelId, ResourceError> {
        budget.charge_work(1)?;
        let (hash, child_depth, flags) = match kind {
            LevelKind::Zero => return Ok(LevelId::ZERO),
            LevelKind::Param(name) => {
                let name = names.summary(name, budget)?;
                (mix(4, name.canonical, 0), name.depth, HAS_PARAM)
            }
            LevelKind::Succ(a) => {
                let a = self.get(a, budget)?;
                (
                    mix(1, a.hash, 0),
                    a.depth,
                    (a.flags & (HAS_PARAM | RAW_IMAX)) | POSITIVE,
                )
            }
            LevelKind::Max(a, b) | LevelKind::IMax(a, b) => {
                let (a, b) = (self.get(a, budget)?, self.get(b, budget)?);
                let is_max = matches!(kind, LevelKind::Max(..));
                // Flag-bit construction is the sole bool boundary of the
                // The cached POSITIVE/ZERO bits are
                // exactly what positive()/zero() later report.
                let positive = if is_max {
                    a.positive() == LevelPositive::Proven || b.positive() == LevelPositive::Proven
                } else {
                    b.positive() == LevelPositive::Proven
                };
                let zero = if is_max {
                    a.zero() == LevelZero::Zero && b.zero() == LevelZero::Zero
                } else {
                    b.zero() == LevelZero::Zero
                };
                (
                    mix(if is_max { 2 } else { 3 }, a.hash, b.hash),
                    a.depth.max(b.depth),
                    ((a.flags | b.flags) & (HAS_PARAM | RAW_IMAX))
                        | if positive { POSITIVE } else { 0 }
                        | if zero { ZERO } else { 0 },
                )
            }
        };
        let depth = child_depth.checked_add(1).ok_or(ResourceError::Counter)?;
        if crate::resource::traced!("levels.limit", (depth, STRUCTURE_DEPTH), {
            depth > STRUCTURE_DEPTH
        }) {
            return Err(ResourceError::StructureDepth);
        }
        let slot = crate::resource::traced!("levels.slot_limit", self.nodes.len(), {
            u32::try_from(self.nodes.len()).map_err(|_| ResourceError::Storage)
        })?;
        let required = self
            .nodes
            .len()
            .checked_add(1)
            .ok_or(ResourceError::Counter)?;
        budget.grow_vec(&mut self.nodes, required)?;
        self.nodes.push(Level {
            kind,
            hash,
            depth,
            flags,
        });
        Ok(LevelId(slot))
    }
}

/// A structural hash is a rejection filter only. Its exact bits carry no
/// semantic authority; collisions must reach a full constructor/name comparison.
fn mix(tag: u32, a: u32, b: u32) -> u32 {
    let x = tag.wrapping_add(0x9e37_79b9) ^ a.rotate_left(7) ^ b.rotate_left(19);
    x.wrapping_mul(0x85eb_ca6b) ^ (x >> 13)
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    LevelId => 4,
    NameId => 4,
    Level => 24,
}
