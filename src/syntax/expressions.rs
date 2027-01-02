//! Raw expression storage. This is syntax, never a typing judgment.
//! Metadata payloads are preserved as bounded raw bytes; their interpretation
//! is a separate semantic decision and every semantic path declines.
use crate::resource::{Budget, EXPRESSION_DEPTH as STRUCTURE_DEPTH, ResourceError};
use crate::syntax::levels::{LevelId, LevelNames, Levels, NameId};

pub(crate) mod binding;
mod nodes;
mod renumber;
pub(crate) use renumber::Hint;

pub(crate) mod reduction;

/// A handle is meaningful only in its originating expression table and ledger.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ExprId(u32);
impl ExprId {
    /// Restore a slot previously captured from an original ExprId by private
    /// environment storage. The owner must preserve that table and frontier;
    /// this is never a decoder for an input integer or a checkedness witness.
    pub(crate) fn from_stored_original(slot: u32) -> Self {
        Self(slot)
    }
    pub(crate) fn slot(self) -> u32 {
        self.0
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn diagnostic_from_slot(slot: u32) -> Self {
        Self(slot)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(crate) enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstanceImplicit,
}

/// Construction input, not a serialized format. Borrowed payloads are copied
/// into owned stores before publication. An MData wrapper preserves its exact
/// borrowed payload bytes (a validated JSON object) and its wrapped
/// expression; no semantic path interprets the payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExprKind<'a> {
    Bound(u32),
    Free(u32),
    Sort(LevelId),
    App(ExprId, ExprId),
    Lambda(NameId, ExprId, ExprId, BinderInfo),
    Pi(NameId, ExprId, ExprId, BinderInfo),
    Constant(NameId, &'a [LevelId]),
    Let(NameId, ExprId, ExprId, ExprId, bool),
    Projection(NameId, u32, ExprId),
    Natural(&'a [u8]),
    String(&'a [u8]),
    ByteArray(&'a [u8]),
    MData(&'a [u8], ExprId),
}

const FREE: u32 = 1;
const PARAM: u32 = 2;
/// Marking a node as containing metadata. Like FREE/PARAM it propagates from
/// children; value 4 is reserved for the debug free-scope mark.
const META: u32 = 8;

#[derive(Clone, Copy)]
#[repr(C)]
struct Descriptor {
    // Construction invariant: tag < 16, binder < 4, flags < 16 and depth
    // fits the unchanged STRUCTURE_DEPTH limit. Every publication uses new;
    // only the debug-scope MARK bit may change in the logical view.
    header: u32,
    fields: [u32; 3],
}
// Logical tags use bits 0..3. The stored representation uses bits 4..7
// privately, so every view dispatch masks the logical tag.
const TAG_MASK: u32 = 15;
const BINDER_SHIFT: u32 = 8;
const FLAGS_SHIFT: u32 = 10;
const FLAGS_MASK: u32 = 15;
const DEPTH_SHIFT: u32 = 14;
const DEPTH_MASK: u32 = u32::MAX >> DEPTH_SHIFT;
const _: () = assert!(STRUCTURE_DEPTH <= DEPTH_MASK);
const _: () = assert!(FREE <= FLAGS_MASK && PARAM <= FLAGS_MASK && META <= FLAGS_MASK);
const _: () = assert!(4 <= FLAGS_MASK); // Existing debug-scope mark.

impl Descriptor {
    fn new(tag: u8, binder: BinderInfo, depth: u32, flags: u32, fields: [u32; 3]) -> Self {
        debug_assert!(u32::from(tag) <= TAG_MASK);
        debug_assert!(flags <= FLAGS_MASK);
        debug_assert!(depth <= STRUCTURE_DEPTH);
        Self {
            header: u32::from(tag)
                | ((binder as u32) << BINDER_SHIFT)
                | (flags << FLAGS_SHIFT)
                | (depth << DEPTH_SHIFT),
            fields,
        }
    }
}

#[derive(Clone, Copy)]
#[repr(C)]
struct RawExpression {
    descriptor: Descriptor,
}

// Transient constructor arguments only; never retained with a node or handle.
// Child summaries and the existing checked depth increment precede these facts.
struct AppendFacts {
    tag: u8,
    binder: BinderInfo,
    depth: u32,
    flags: u32,
    fields: [u32; 3],
    reads: BoundReads,
}

// A view borrows a completed row in its originating store. Its loan prevents
// append/reallocation and suffix retirement while it remains in use. Consumers
// extract scalar/decoded results before mutation. Summary reads neither copy
// the row nor reconstruct operands; kind/full descriptor exposes exact words.
#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct Expression<'a> {
    stored: &'a StoredExpression,
    id: ExprId,
}

// Private storage encoding, never an exposed descriptor. The unchanged depth
// bound leaves bit 31 free; bits 4..7 are also unused in the raw header. Tiny
// third operands live there (binder bodies use an exact short backward gap),
// otherwise they index a block-local escape array.
// raw_descriptor removes the packed operand bits and decodes the logical depth.
const STORED_ESCAPE: u32 = 1 << 31;
const STORED_ORDINAL_SHIFT: u32 = 4;
const STORED_ORDINAL_MASK: u32 = 15 << STORED_ORDINAL_SHIFT;
const STORED_BITS: u32 = STORED_ESCAPE | STORED_ORDINAL_MASK;
const OPERAND_BLOCK: usize = 16;
/// Below this frontier the source-based graph allowance cannot expand.
pub(crate) const CONSTRUCTION_FRONTIER: usize = (20 << 20) / 16;
/// Applications appended below this many rows carry no construction hint
/// and stay lazy on later use. The hint is scheduling only: the evaluator
/// still checks the live graph and reuse allowance on every candidate miss.
/// 256 KiB of rows keeps the smallest inputs lazy, where eager construction
/// cost more than it saved (screened 0, 64 KiB, 256 KiB, 1 MiB, 4 MiB, 20 MiB).
const CONSTRUCTION_HINT_FRONTIER: usize = (256 << 10) / 16;
const _: () = assert!(STRUCTURE_DEPTH < (1 << 17));

#[derive(Clone, Copy)]
struct StoredExpression {
    header: u32,
    fields: [u32; 2],
    loose: u32,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<StoredExpression>() == 16);

// Each depth up to the limit needs a code. Remaining codes encode
// a second (range) representation at shallow depths. At higher depths
// only ranges are used, with the full u32 binding index retained.
const WIDE_DEPTH_OFFSET: u32 = STRUCTURE_DEPTH + 1;
const RANGE_ONLY_DEPTH: u32 = (1 << 17) - WIDE_DEPTH_OFFSET;

// Applications have no binder annotation. When a range fits in u16,
// this bit lets the row keep both ends of the interval in `loose`.
// Otherwise the full u32 is still available for the upper bound.
const WIDE_APP_BIT: u32 = 1 << BINDER_SHIFT;

#[derive(Clone, Copy)]
enum BoundReads {
    Mask(u32),
    Range(u32),
}

impl BoundReads {
    fn range(self) -> u32 {
        match self {
            Self::Mask(bits) => u32::BITS - bits.leading_zeros(),
            Self::Range(range) => range,
        }
    }

    fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Mask(a), Self::Mask(b)) => Self::Mask(a | b),
            (a, b) => Self::Range(a.range().max(b.range())),
        }
    }

    fn under_binder(self) -> Self {
        match self {
            Self::Mask(bits) => Self::Mask(bits >> 1),
            Self::Range(range) => Self::Range(range.saturating_sub(1)),
        }
    }
}

fn binder_ordinal(slot: u32, body: u32) -> Option<u32> {
    slot.checked_sub(body)
        .filter(|gap| (1..=16).contains(gap))
        .map(|gap| gap - 1)
}

fn binder_summary(
    name_depth: u32,
    domain: StoredExpression,
    body: StoredExpression,
) -> (u32, BoundReads, u32) {
    (
        name_depth.max(domain.depth()).max(body.depth()),
        domain.reads().union(body.reads().under_binder()),
        domain.flags() | body.flags(),
    )
}

impl StoredExpression {
    #[inline]
    fn encode(descriptor: Descriptor, reads: BoundReads, ordinal: u32, escape: bool) -> Self {
        let depth = descriptor.header >> DEPTH_SHIFT;
        let (depth_code, loose) = match reads {
            BoundReads::Mask(bits) if depth < RANGE_ONLY_DEPTH => (depth, bits),
            _ if depth < RANGE_ONLY_DEPTH => (depth + WIDE_DEPTH_OFFSET, reads.range()),
            _ => (depth, reads.range()),
        };
        let header = (descriptor.header & ((1 << DEPTH_SHIFT) - 1))
            | (depth_code << DEPTH_SHIFT)
            | (ordinal << STORED_ORDINAL_SHIFT)
            | if escape { STORED_ESCAPE } else { 0 };
        Self {
            header,
            fields: [descriptor.fields[0], descriptor.fields[1]],
            loose,
        }
    }

    // The application tag has no third operand. A nonzero private
    // nibble bounds construction along both edges, counting shared uses
    // separately. It never certifies that a constant is well typed.
    fn application_bound(self) -> u32 {
        if self.header & TAG_MASK == 3 {
            (self.header & STORED_ORDINAL_MASK) >> STORED_ORDINAL_SHIFT
        } else {
            0
        }
    }

    fn construction_bound(self, argument: Self) -> u32 {
        // Rotate escape into bit zero, beside the four tag and four
        // ordinal bits. Cost 16 denotes a lazy head or an overflow.
        const FUNCTION: [u8; 512] = {
            let mut table = [16; 512];
            let mut n = 0;
            while n <= 15 {
                if n <= 4 {
                    table[(6 | (n << STORED_ORDINAL_SHIFT)) << 1] = 1;
                }
                if n != 0 {
                    let index = (3 | (n << STORED_ORDINAL_SHIFT)) << 1;
                    table[index] = n as u8 + 1;
                    table[index + 1] = n as u8 + 1;
                }
                n += 1;
            }
            table
        };
        let index = self.header.rotate_left(1) & 511;
        let cost = u32::from(FUNCTION[index as usize]) + argument.application_bound();
        if cost <= 15 { cost } else { 0 }
    }

    fn stored_depth(self) -> u32 {
        (self.header & !STORED_ESCAPE) >> DEPTH_SHIFT
    }

    fn depth(&self) -> u32 {
        let code = self.stored_depth();
        if code >= WIDE_DEPTH_OFFSET {
            code - WIDE_DEPTH_OFFSET
        } else {
            code
        }
    }

    // The stored summary must be independent of decoder buffer boundaries.
    #[inline]
    fn pack_interval(&mut self, x: Self, y: Self) {
        if self.stored_depth() >= RANGE_ONLY_DEPTH && self.loose <= u16::MAX as u32 {
            // Application introduces no binder, so both children use the
            // same coordinates. A mask already supplies its own lower end.
            let lo = x.first_possible_read().min(y.first_possible_read());
            if lo != 0 && lo < self.loose {
                self.header |= WIDE_APP_BIT;
                self.loose = self.loose << 16 | lo;
            }
        }
    }

    fn has_interval(self) -> bool {
        self.header & (TAG_MASK | WIDE_APP_BIT) == 3 | WIDE_APP_BIT
    }
    fn unpacked_loose(self) -> u32 {
        if self.has_interval() {
            self.loose >> 16
        } else {
            self.loose
        }
    }
    // No bound variables is the identity for min. For a range without
    // evidence about its lower end we must include position zero.
    fn first_possible_read(self) -> u32 {
        if self.loose == 0 {
            return u32::MAX;
        }
        if self.stored_depth() < RANGE_ONLY_DEPTH {
            self.loose.trailing_zeros()
        } else if self.has_interval() {
            self.loose & 0xffff
        } else if self.header & TAG_MASK == 0 {
            self.fields[0]
        } else {
            0
        }
    }
    fn reads(self) -> BoundReads {
        if self.stored_depth() >= RANGE_ONLY_DEPTH {
            BoundReads::Range(self.unpacked_loose())
        } else {
            BoundReads::Mask(self.loose)
        }
    }
    fn flags(&self) -> u32 {
        (self.header >> FLAGS_SHIFT) & FLAGS_MASK
    }
    // Shallow fingerprints derived from the row instead of a stored subtree
    // hash. Construction invariant: tag, the propagated
    // FREE/PARAM/META flags and the read summary are recomputed from the
    // children, so C1 alpha identity, which ignores binder and let
    // labels, implies equal alpha fingerprints. Depth also counts label depth,
    // so only exact syntactic identity, labels included, implies equal
    // syntax fingerprints. Neither a match nor a mismatch of either
    // establishes conversion equality or inequality.
    fn alpha_fingerprint(&self) -> u32 {
        let tag = self.header & TAG_MASK;
        let flags = self.flags() & (FREE | PARAM | META);
        mix(mix(tag, flags), self.unpacked_loose())
    }
    fn fingerprint(&self) -> u32 {
        mix(self.alpha_fingerprint(), self.depth())
    }
}

// A plan is minted before any fallible side-payload reservation. Its capacities
// and indices refer only to the current store/frontier. Until publish_node, no
// node, directory entry or escaped operand has been logically appended.
struct NodePlan {
    node: StoredExpression,
    slot: u32,
    block_base: Option<u32>,
    extra: Option<u32>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Descriptor>() == 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Expression<'_>>() == 16);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<LevelId>() == 4);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<[u32; 5]>() == 20);

impl Expression<'_> {
    // Release fusion is a code-generation hint, never a semantic mode. Forcing
    // the decoder into recursive clients without optimization inflates their
    // stack frames; assertion/debug builds retain the identical Rust body
    // under the compiler's ordinary inlining policy. Charges/limits do not vary.
    fn tag(self) -> u8 {
        (self.stored.header & TAG_MASK) as u8
    }
    fn binder(self) -> BinderInfo {
        match (self.stored.header >> BINDER_SHIFT) & 3 {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            _ => BinderInfo::InstanceImplicit,
        }
    }
    // Construction contract: expressions is the originating store. The loan
    // protects row lifetime, but does not prove identity of this separate
    // argument; callers must never exchange stores or origin identities.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn third(self, expressions: &Expressions) -> Result<u32, ResourceError> {
        if self.is_application() && self.stored.header & STORED_ESCAPE == 0 {
            return Ok(0);
        }
        if matches!(self.tag(), 4 | 5) {
            return self.body(expressions);
        }
        let ordinal = (self.stored.header & STORED_ORDINAL_MASK) >> STORED_ORDINAL_SHIFT;
        if self.stored.header & STORED_ESCAPE == 0 {
            return Ok(ordinal);
        }
        self.escaped_third(expressions)
    }
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn body(self, expressions: &Expressions) -> Result<u32, ResourceError> {
        if self.stored.header & STORED_ESCAPE != 0 {
            return self.escaped_third(expressions);
        }
        // Construction invariant: only Lambda/Pi readers call this method.
        // plan_node encodes a prior-slot gap 1..=16 as gap-1. Identity is the
        // immutable origin slot, so rollback/reappend cannot change this body.
        let gap = ((self.stored.header & STORED_ORDINAL_MASK) >> STORED_ORDINAL_SHIFT) + 1;
        // plan_node checked origin - body before publishing this encoding;
        // raw_get pairs the row with that same immutable origin. Retirement
        // cannot cross this loan, and reappend computes a new gap. Therefore
        // the subtraction cannot underflow for a completed inline binder.
        debug_assert!(self.id.0 >= gap);
        Ok(self.id.0.wrapping_sub(gap))
    }
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn escaped_third(self, expressions: &Expressions) -> Result<u32, ResourceError> {
        let ordinal = (self.stored.header & STORED_ORDINAL_MASK) >> STORED_ORDINAL_SHIFT;
        let base = *expressions
            .extra_bases
            .get(self.id.0 as usize / OPERAND_BLOCK)
            .ok_or(ResourceError::Invariant)?;
        let index = base.checked_add(ordinal).ok_or(ResourceError::Invariant)?;
        expressions
            .extra_operands
            .get(index as usize)
            .copied()
            .ok_or(ResourceError::Invariant)
    }
    fn raw_descriptor(self, expressions: &Expressions) -> Result<Descriptor, ResourceError> {
        let private = if self.is_application() {
            STORED_BITS | WIDE_APP_BIT
        } else {
            STORED_BITS
        };
        Ok(Descriptor {
            header: (self.stored.header & !private & ((1 << DEPTH_SHIFT) - 1))
                | (self.stored.depth() << DEPTH_SHIFT),
            fields: [
                self.stored.fields[0],
                self.stored.fields[1],
                self.third(expressions)?,
            ],
        })
    }

    #[allow(
        dead_code,
        reason = "Retained for component regressions and explicit internal inspection"
    )]
    pub(crate) fn depth(self) -> u32 {
        self.stored.depth()
    }
    fn flags(self) -> u32 {
        self.stored.flags()
    }
    #[inline]
    pub(crate) fn id(self) -> ExprId {
        self.id
    }
    #[inline]
    pub(crate) fn leaf_lookups(self) -> Option<u64> {
        match self.tag() {
            2 => Some(2),
            6 => Some(1),
            _ => None,
        }
    }
    pub(crate) fn neutral_application_reads(self) -> Option<u32> {
        if self.tag() != 3 || self.stored.header & STORED_ORDINAL_MASK == 0 {
            return None;
        }
        if self.stored.header & STORED_ESCAPE == 0 {
            return Some(0);
        }
        self.plain_binding_mask()
    }

    /// Necessary condition for exact syntactic identity including binder and
    /// let labels, never semantic evidence.
    pub(crate) fn syntax_fingerprint(self) -> u32 {
        self.stored.fingerprint()
    }
    /// Necessary condition for C1 alpha identity, never semantic evidence.
    pub(crate) fn alpha_fingerprint(self) -> u32 {
        self.stored.alpha_fingerprint()
    }
    /// A packed binding mask and a range both encode absence as zero.
    /// Neither needs decoding when we only ask whether to capture a scope.
    #[inline]
    pub(crate) fn has_loose_bvars(self) -> bool {
        self.stored.loose != 0
    }
    pub(crate) fn loose_range(self) -> u32 {
        self.stored.reads().range()
    }
    /// Conservative local binding positions for this immutable source row.
    /// Universe instances, free locals and graph provenance have separate scope.
    pub(crate) fn binding_mask(self) -> Option<u32> {
        match self.stored.reads() {
            BoundReads::Mask(bits) => Some(bits),
            BoundReads::Range(_) => None,
        }
    }
    /// For the support relation shared with inference, Free and metadata
    /// retain their existing conservative treatment. An exact short mask
    /// cannot have passed through an out-of-range child.
    pub(crate) fn plain_binding_mask(self) -> Option<u32> {
        if self.flags() & (FREE | META) == 0 {
            self.binding_mask()
        } else {
            None
        }
    }
    /// A nonempty interval [first, end) covering all loose variables of
    /// a wide application. Free locals and metadata still require the
    /// full environment.
    pub(crate) fn wide_interval(self) -> Option<(u32, u32)> {
        if self.stored.has_interval() && self.flags() & (FREE | META) == 0 {
            Some((self.stored.loose & 0xffff, self.stored.loose >> 16))
        } else {
            None
        }
    }
    /// Equivalent to raw_kind's tag-zero arm, for this exact borrowed row.
    /// Reads no derived scope fact and creates no cache/checkedness authority.
    #[inline(always)]
    pub(crate) fn bound_index(self) -> Option<u32> {
        (self.tag() == 0).then_some(self.stored.fields[0])
    }
    /// The same immutable row selects the Constant arm of raw_kind.
    #[inline(always)]
    pub(crate) fn is_constant(self) -> bool {
        self.tag() == 6
    }
    /// The raw application arm has no side payload to validate.
    #[inline(always)]
    pub(crate) fn is_application(self) -> bool {
        self.tag() == 3
    }
    pub(crate) fn bounded_constant_application(self) -> bool {
        self.stored.application_bound() != 0
    }
    // Dependency scans need both children in the same order as kind().
    // Binder metadata carries no levels. Preserve escaped body decoding.
    #[inline]
    pub(crate) fn dependency_pair(
        self,
        expressions: &Expressions,
        b: &mut Budget,
    ) -> Result<Option<[ExprId; 2]>, ResourceError> {
        let [x, y] = self.stored.fields;
        let pair = match self.tag() {
            3 => [ExprId(x), ExprId(y)],
            4 | 5 => [ExprId(y), ExprId(self.body(expressions)?)],
            _ => return Ok(None),
        };
        b.observe(crate::resource::Event::TableLookups, 1);
        Ok(Some(pair))
    }
    /// Read the two inline operands when walking an application spine.
    /// A non-application is decoded by kind() at the head of the spine.
    #[inline]
    pub(crate) fn application_operands(self, budget: &mut Budget) -> Option<(ExprId, ExprId)> {
        if !self.is_application() {
            return None;
        }
        budget.observe(crate::resource::Event::TableLookups, 1);
        let [function, argument] = self.stored.fields;
        Some((ExprId(function), ExprId(argument)))
    }
    /// Read only the domain and body from a stored Pi or lambda. Both
    /// variants use the original row's inline or escaped body encoding.
    #[inline]
    pub(crate) fn pi_operands(
        self,
        expressions: &Expressions,
        budget: &mut Budget,
    ) -> Result<Option<(ExprId, ExprId)>, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        if self.tag() != 5 {
            return Ok(None);
        }
        Ok(Some((
            ExprId(self.stored.fields[1]),
            ExprId(self.body(expressions)?),
        )))
    }
    #[inline]
    pub(crate) fn lambda_operands(
        self,
        expressions: &Expressions,
        budget: &mut Budget,
    ) -> Result<Option<(ExprId, ExprId)>, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        if self.tag() != 4 {
            return Ok(None);
        }
        Ok(Some((
            ExprId(self.stored.fields[1]),
            ExprId(self.body(expressions)?),
        )))
    }
    pub(crate) fn has_free(self) -> bool {
        self.flags() & FREE != 0
    }
    pub(crate) fn has_param(self) -> bool {
        self.flags() & PARAM != 0
    }

    /// `expressions` must be the originating store; the row loan enforces
    /// lifetime but does not prove identity of this separate argument.
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn kind<'a>(
        self,
        expressions: &'a Expressions,
        levels: &Levels,
        budget: &mut Budget,
    ) -> Result<ExprKind<'a>, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        self.raw_kind(expressions, |slot| levels.resolve_slot(slot, budget))
    }
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn raw_kind<'a>(
        self,
        expressions: &'a Expressions,
        resolve: impl FnOnce(u32) -> Result<LevelId, ResourceError>,
    ) -> Result<ExprKind<'a>, ResourceError> {
        let [a, b] = self.stored.fields;
        Ok(match self.tag() {
            0 => ExprKind::Bound(a),
            1 => ExprKind::Free(a),
            2 => ExprKind::Sort(resolve(a)?),
            3 => ExprKind::App(ExprId(a), ExprId(b)),
            4 => ExprKind::Lambda(
                NameId(a),
                ExprId(b),
                ExprId(self.body(expressions)?),
                self.binder(),
            ),
            5 => ExprKind::Pi(
                NameId(a),
                ExprId(b),
                ExprId(self.body(expressions)?),
                self.binder(),
            ),
            6 => ExprKind::Constant(
                NameId(a),
                span(&expressions.level_lists, b, self.third(expressions)?)?,
            ),
            7 => {
                let side = expressions
                    .lets
                    .get(a as usize)
                    .ok_or(ResourceError::Invariant)?;
                ExprKind::Let(
                    NameId(side[0]),
                    ExprId(side[1]),
                    ExprId(side[2]),
                    ExprId(side[3]),
                    side[4] != 0,
                )
            }
            8 => ExprKind::Projection(NameId(a), b, ExprId(self.third(expressions)?)),
            12 => ExprKind::ByteArray(span(&expressions.bytes, a, b)?),
            9 | 10 => {
                // Construction validates UTF-8/digits once. This borrowed byte
                // view needs no scan; consumers must charge any later traversal.
                let text = span(&expressions.bytes, a, b)?;
                if self.tag() == 9 {
                    ExprKind::Natural(text)
                } else {
                    ExprKind::String(text)
                }
            }
            // Descriptor layout for tag 11 is [wrapped, offset, count] —
            // the same order append and append_metadata_span write.
            11 => ExprKind::MData(
                span(&expressions.bytes, b, self.third(expressions)?)?,
                ExprId(a),
            ),
            _ => return Err(ResourceError::Invariant),
        })
    }
}

/// NumericRange is a support limit, not an invalid-proof verdict. Resource
/// errors retain their original category; reference errors are internal here.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExpressionError {
    NumericRange,
    InvalidNatural,
    InvalidString,
    Resource(ResourceError),
}
impl From<ResourceError> for ExpressionError {
    fn from(value: ResourceError) -> Self {
        Self::Resource(value)
    }
}

/// Invariant: all operations use the same immutable name/level origins and budget.
/// Completed child handles precede their parents. Free ids are merely stored here;
/// the caller must establish local-context membership before semantic use.
/// Retiring this store retires its ledger. Generated-node watermark retention is
/// a separate integration obligation, not permission to retain declaration junk.
#[derive(Default)]
pub(crate) struct Expressions {
    nodes: nodes::Nodes,
    // Structural index, not a judgment cache: scope is this originating store.
    // One base per 16 nodes; each escaped node stores its exact local ordinal.
    // Append publishes all three owners together, and suffix rollback retires
    // them together. No identity, binder/context/declaration authority is added.
    extra_bases: super::shared::Shared<u32>,
    extra_operands: super::shared::Shared<u32>,
    level_lists: super::shared::Shared<LevelId>,
    lets: super::shared::Shared<[u32; 5]>,
    bytes: super::shared::Shared<u8>,
    /// Renumbered mode; None in streaming mode.
    renumber: Option<Box<renumber::Plan>>,
    /// A renumbered decode contradicted the hint (see renumber.rs).
    contradicted: std::sync::atomic::AtomicBool,
    byte_literal_seen: bool,
}

/// O(1) declaration-entry snapshot of node/escape and side-payload frontiers.
/// Never exchange between stores or reuse after discarding below its frontier.
#[derive(Clone, Copy)]
pub(crate) struct Watermark {
    nodes: usize,
    extra_operands: usize,
    level_lists: usize,
    lets: usize,
    bytes: usize,
}

impl Expressions {
    pub(crate) fn detach(&mut self, budget: &mut Budget) -> Result<(), ResourceError> {
        #[cfg(not(target_family = "wasm"))]
        self.nodes.detach(budget)?;
        self.bytes.detach(budget)?;
        self.lets.detach(budget)?;
        self.level_lists.detach(budget)?;
        self.extra_operands.detach(budget)?;
        self.extra_bases.detach(budget)?;
        #[cfg(target_family = "wasm")]
        let _ = budget;
        Ok(())
    }
    pub(crate) fn can_freeze(&self) -> bool {
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", target_pointer_width = "64")
        ))]
        {
            self.nodes.can_freeze() && !self.is_renumbered()
        }
        #[cfg(not(any(
            target_os = "macos",
            all(target_os = "linux", target_pointer_width = "64")
        )))]
        {
            false
        }
    }
    #[cfg(not(any(
        target_os = "macos",
        all(target_os = "linux", target_pointer_width = "64")
    )))]
    pub(crate) fn copied(&mut self, _owner: &mut Budget) -> Option<(Self, Budget)> {
        None
    }

    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", target_pointer_width = "64")
    ))]
    pub(crate) fn copied(&mut self, owner: &mut Budget) -> Option<(Self, Budget)> {
        if !self.can_freeze() {
            return None;
        }
        // The writer owns the lease flag beyond the join. Split only after
        // that charge. All remaining snapshot allocations die with the child.
        let mut out = Self {
            nodes: self.nodes.freeze(owner)?,
            ..Self::default()
        };
        let mut b = owner.worker_budget(2)?;
        out.extra_bases = self.extra_bases.freeze(&mut b)?;
        out.extra_operands = self.extra_operands.freeze(&mut b)?;
        out.level_lists = self.level_lists.freeze(&mut b)?;
        out.lets = self.lets.freeze(&mut b)?;
        out.bytes = self.bytes.freeze(&mut b)?;
        out.byte_literal_seen = self.byte_literal_seen;
        Some((out, b))
    }
    /// Optional diagnostics inspect immutable validated storage without touching
    /// semantic lookup events or fuel. This grants no scope or checking fact.
    #[cfg(feature = "introspection")]
    pub(crate) fn diagnostic_kind<'a>(
        &'a self,
        id: ExprId,
        levels: &Levels,
    ) -> Result<ExprKind<'a>, ResourceError> {
        self.raw_get(id)?
            .raw_kind(self, |slot| levels.diagnostic_resolve_slot(slot))
    }

    /// Debug-only scope assertion scratch. Flag value 4 is otherwise zero by every node
    /// constructor. Exclusive access forbids semantic operations while marked.
    /// Children strictly precede parents, so a reverse scan visits each reachable
    /// node once and clears all marks even when membership fails. The lowest
    /// discovered free-bearing slot bounds pending marks; the prefix below it
    /// cannot contain an unvisited mark. No allocation,
    /// recursion, semantic charge or extra retained field is introduced. A panic
    /// in the caller-supplied membership check requires whole-run discard.
    #[cfg(debug_assertions)]
    pub(crate) fn debug_free_scope(
        &mut self,
        root: ExprId,
        levels: &Levels,
        active: impl Fn(u32) -> bool,
    ) -> Result<bool, ResourceError> {
        const MARK: u32 = 4;
        if !self.raw_get(root)?.has_free() {
            return Ok(true);
        }
        self.nodes[root.0 as usize].header |= MARK << FLAGS_SHIFT;
        let mut valid = true;
        let mut floor = root.0 as usize;
        for index in (0..=root.0 as usize).rev() {
            if index < floor {
                break;
            }
            if (self.nodes[index].header >> FLAGS_SHIFT) & MARK == 0 {
                continue;
            }
            self.nodes[index].header &= !(MARK << FLAGS_SHIFT);
            let children = match self
                .raw_get(ExprId(index as u32))?
                .raw_kind(self, |slot| levels.debug_resolve_slot(slot))?
            {
                ExprKind::Free(id) => {
                    valid &= active(id);
                    [None; 3]
                }
                ExprKind::App(a, b) | ExprKind::Lambda(_, a, b, _) | ExprKind::Pi(_, a, b, _) => {
                    [Some(a), Some(b), None]
                }
                ExprKind::Let(_, ty, value, body, _) => [Some(ty), Some(value), Some(body)],
                ExprKind::Projection(_, _, child) => [Some(child), None, None],
                ExprKind::MData(_, child) => [Some(child), None, None],
                _ => [None; 3],
            };
            for child in children.into_iter().flatten() {
                if child.0 as usize >= index {
                    return Err(ResourceError::Invariant);
                }
                if self.raw_get(child)?.has_free() {
                    self.nodes[child.0 as usize].header |= MARK << FLAGS_SHIFT;
                    floor = floor.min(child.0 as usize);
                }
            }
        }
        Ok(valid)
    }
    /// The physical end of the store, the frontier of every id below it. In
    /// renumbered mode it starts at the generated base: export rows decoded
    /// later take ids below it, which is sound because no frontier outlives
    /// the decoding of the next export row.
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }
    #[cfg(target_os = "linux")]
    pub(crate) fn forget_readback(&self, start: u32, end: u32) {
        if let Some(plan) = self.renumber.as_deref()
            && let Some(region) = self.nodes.region()
            && let (Some(lo), Some(hi)) = (plan.proof_end(start), plan.proof_end(end))
        {
            region.forget_readback(lo as usize, hi as usize);
        }
    }

    /// Scheduling only. A preassigned physical end does not measure
    /// progress through the input and must not determine worker cuts.
    /// This count is never used to authorize a syntax lookup.
    pub(crate) fn scheduling_rows(&self) -> usize {
        self.renumber
            .as_deref()
            .map_or_else(|| self.len(), |plan| plan.exports() as usize)
    }

    /// No row has been decoded or generated (in either mode).
    pub(crate) fn is_unused(&self) -> bool {
        self.nodes.len() == self.nodes.gap()
            && self
                .renumber
                .as_deref()
                .is_none_or(|plan| plan.exports() == 0)
    }
    /// Reserve the complete private String expansion before appending.
    /// Failure can retain charged capacity but never changes logical lengths.
    pub(crate) fn reserve_string_expansion(
        &mut self,
        scalars: usize,
        budget: &mut Budget,
    ) -> Result<(), ResourceError> {
        let added = scalars
            .checked_mul(4)
            .and_then(|n| n.checked_add(8))
            .ok_or(ResourceError::Counter)?;
        // Logical rows, as a streaming store counts them.
        let nodes = (self.nodes.len() - self.nodes.gap())
            .checked_add(added)
            .ok_or(ResourceError::Counter)?;
        let physical = self
            .nodes
            .len()
            .checked_add(added)
            .ok_or(ResourceError::Counter)?;
        let levels = self
            .level_lists
            .len()
            .checked_add(2)
            .ok_or(ResourceError::Counter)?;
        let bytes = scalars
            .checked_mul(7)
            .and_then(|n| self.bytes.len().checked_add(n))
            .ok_or(ResourceError::Counter)?;
        // Ensure the compact side spans and node handles can represent the plan.
        u32::try_from(physical).map_err(|_| ResourceError::Storage)?;
        // The node array converts the physical length to its logical one.
        u32::try_from(levels).map_err(|_| ResourceError::Storage)?;
        u32::try_from(bytes).map_err(|_| ResourceError::Storage)?;
        nodes::grow(budget, &mut self.nodes, physical)?;
        // The String expansion caller publishes only constants with 0/1
        // universe arguments, applications and natural literals: every third
        // descriptor word fits inline. Its complete reservation therefore needs
        // directory capacity, but no escaped-operand capacity.
        match self.renumber.as_deref_mut() {
            None => self
                .extra_bases
                .grow(budget, nodes.div_ceil(OPERAND_BLOCK))?,
            Some(plan) => {
                budget.grow_logical::<u32>(
                    &mut plan.bases_logical,
                    nodes.div_ceil(OPERAND_BLOCK),
                    |_| Ok(()),
                )?;
                let blocks = physical.div_ceil(OPERAND_BLOCK);
                self.extra_bases
                    .try_reserve(blocks.saturating_sub(self.extra_bases.len()))
                    .map_err(|_| ResourceError::Allocation)?;
            }
        }
        self.level_lists.grow(budget, levels)?;
        self.bytes.grow(budget, bytes)?;
        Ok(())
    }
    pub(crate) fn watermark(&self) -> Watermark {
        Watermark {
            nodes: self.nodes.len(),
            extra_operands: self.extra_operands.len(),
            level_lists: self.level_lists.len(),
            lets: self.lets.len(),
            bytes: self.bytes.len(),
        }
    }

    /// Discard only when NO generated root survives. The caller has retired
    /// locals, frames, caches, memos and candidate environment references first.
    /// `mark` belongs to this store and this generation interval. Private fields
    /// prevent fabricated combinations of node and side-store lengths, but
    /// origin/lifetime validity remains the caller's construction invariant.
    /// All retained nodes and decoded IDs predate `mark`, so truncation cannot
    /// invalidate their side spans or children. Nodes/lists/bytes have no Drop
    /// work; this is six constant-time truncations without freeing capacity.
    /// Failure changes no lengths and must propagate, never publish a verdict.
    pub(crate) fn discard_since(
        &mut self,
        mark: Watermark,
        budget: &mut Budget,
    ) -> Result<(), ResourceError> {
        budget.charge_work(7)?;
        if mark.nodes > self.nodes.len()
            || mark.extra_operands > self.extra_operands.len()
            || mark.level_lists > self.level_lists.len()
            || mark.lets > self.lets.len()
            || mark.bytes > self.bytes.len()
        {
            return Err(ResourceError::Invariant);
        }
        self.nodes.truncate(mark.nodes);
        self.extra_bases
            .truncate(mark.nodes.div_ceil(OPERAND_BLOCK));
        self.extra_operands.truncate(mark.extra_operands);
        self.level_lists.truncate(mark.level_lists);
        self.lets.truncate(mark.lets);
        self.bytes.truncate(mark.bytes);
        Ok(())
    }
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", target_pointer_width = "64")
    ))]
    pub(crate) fn retire_repair_suffix(&mut self, b: &mut Budget) -> Result<(), ResourceError> {
        self.nodes.retire_repair_suffix(b)
    }

    pub(crate) fn resolve_slot(
        &self,
        slot: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        self.raw_resolve_slot(slot)
    }
    /// The id of decoded export row `export`, as the decoder's id index
    /// holds it: a slot in streaming mode, the export number in renumbered
    /// mode, where it is translated once here.
    #[inline(always)]
    pub(crate) fn resolve_export(
        &self,
        export: u32,
        budget: &mut Budget,
    ) -> Result<ExprId, ResourceError> {
        match self.renumber.as_deref() {
            None => self.resolve_slot(export, budget),
            Some(plan) => {
                budget.observe(crate::resource::Event::TableLookups, 1);
                plan.internal(export)
                    .map(ExprId)
                    .ok_or(ResourceError::Invariant)
            }
        }
    }

    /// A declaration record's root. In renumbered mode only a theorem's value
    /// may name a proof row, and only one of the current block; any other
    /// proof-row root contradicts the hint.
    pub(crate) fn resolve_root(
        &self,
        export: u32,
        theorem_value: bool,
        budget: &mut Budget,
    ) -> Result<ExprId, ResourceError> {
        let id = self.resolve_export(export, budget)?;
        match self.renumber.as_deref() {
            Some(plan) if !plan.root_allowed(id.0, theorem_value) => Err(self.contradiction()),
            _ => Ok(id),
        }
    }

    /// The id index entry for the export row just appended: its slot in
    /// streaming mode, its export number in renumbered mode.
    #[inline(always)]
    pub(crate) fn index_slot(&self, appended: ExprId) -> u32 {
        match self.renumber.as_deref() {
            None => appended.0,
            Some(plan) => plan.exports() - 1,
        }
    }

    /// The captured role establishes declaration visibility.
    /// In renumbered mode physical length alone includes future exports,
    /// page padding, proof blocks and temporary generated syntax.
    pub(crate) fn descriptor_end(&self, frontier: usize) -> usize {
        self.renumber
            .as_deref()
            .map_or(frontier, |plan| frontier.min(plan.permanent_end() as usize))
    }

    /// Whether rows are numbered by a pre-scan hint.
    #[inline(always)]
    pub(crate) fn is_renumbered(&self) -> bool {
        self.renumber.is_some()
    }

    /// Whether every proof row read back from the backing file was exact: no
    /// writeback to it has failed. A run publishes no verdict
    /// otherwise. Always true without a backing file.
    pub(crate) fn backing_intact(&self) -> bool {
        #[cfg(target_os = "linux")]
        if let Some(region) = self.nodes.region() {
            return region.intact();
        }
        true
    }

    /// Whether a renumbered decode contradicted its hint. The run must then
    /// discard every result and restart in streaming mode.
    pub(crate) fn contradicted(&self) -> bool {
        self.contradicted.load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Switch an empty store to renumbered mode. False, with the
    /// store still in streaming mode, when the hint is malformed or the
    /// address-space reservation is refused. With `release`, proof rows are
    /// backed by a private file in that directory and released after their
    /// block; a memory-backed or unusable directory releases nothing. Ids and
    /// charges do not depend on release.
    #[cfg(target_os = "linux")]
    pub(crate) fn renumber(&mut self, hint: Hint, release: Option<&std::path::Path>) -> bool {
        if self.renumber.is_some()
            || self.nodes.len() != 0
            || !self.extra_bases.is_empty()
            || !self.extra_operands.is_empty()
        {
            return false;
        }
        // Regions start on host page boundaries, which are also operand-block
        // boundaries (pages hold a power-of-two number of rows, at least 256).
        let Some(page_rows) = nodes::region::page_bytes()
            .and_then(|page| u32::try_from(page / std::mem::size_of::<StoredExpression>()).ok())
        else {
            return false;
        };
        let Some(plan) = renumber::Plan::new(hint, page_rows) else {
            return false;
        };
        let base = plan.generated_base as usize;
        // Room for every generated row the storage limit admits: the budget
        // always declines before the reservation is full.
        let generated =
            (crate::resource::profile::MANAGED_LIVE_BYTES / 16) as usize + OPERAND_BLOCK;
        let Some(rows) = base.checked_add(generated) else {
            return false;
        };
        // With release, one private mapping of a private file; without it, or
        // when the file is unavailable, anonymous memory. Either way one
        // mapping holds every row (region.rs).
        let region = release
            .and_then(|directory| {
                nodes::region::Region::reserve_backed(
                    rows,
                    plan.proof_lo as usize,
                    plan.proof_hi as usize,
                    directory,
                )
            })
            .or_else(|| nodes::region::Region::reserve(rows));
        let Some(region) = region else {
            return false;
        };
        let Some(nodes) = nodes::Nodes::in_region(region, base) else {
            return false;
        };
        // The export blocks' directory entries and escaped operands (by
        // region, see renumber.rs), pre-sized. Zeroed pages are committed only
        // when written.
        let (Some(bases), Some(operands)) =
            (zeroed(base / OPERAND_BLOCK), zeroed(plan.proof_hi as usize))
        else {
            return false;
        };
        self.nodes = nodes;
        self.extra_bases = bases.into();
        self.extra_operands = operands.into();
        self.renumber = Some(Box::new(plan));
        true
    }
    #[cfg(not(target_os = "linux"))]
    pub(crate) fn renumber(&mut self, _: Hint, _: Option<&std::path::Path>) -> bool {
        false
    }

    /// A declaration record was decoded and every earlier declaration is
    /// checked: proof rows of earlier blocks may leave the process.
    pub(crate) fn declaration_decoded(&mut self) {
        let Some(plan) = self.renumber.as_deref_mut() else {
            return;
        };
        let below = plan.declaration();
        #[cfg(target_os = "linux")]
        if let Some(region) = self.nodes.region_mut() {
            region.release_below(below as usize);
        }
        #[cfg(not(target_os = "linux"))]
        let _ = below;
    }

    fn raw_resolve_slot(&self, slot: u32) -> Result<ExprId, ResourceError> {
        self.nodes
            .get(slot as usize)
            .map(|_| ExprId(slot))
            .ok_or(ResourceError::Invariant)
    }
    pub(crate) fn get(
        &self,
        id: ExprId,
        budget: &mut Budget,
    ) -> Result<Expression<'_>, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        self.raw_get(id)
    }
    fn raw_get(&self, id: ExprId) -> Result<Expression<'_>, ResourceError> {
        Ok(Expression {
            stored: self
                .nodes
                .get(id.0 as usize)
                .ok_or(ResourceError::Invariant)?,
            id,
        })
    }

    // Construction needs only child summaries. Do not fetch an escaped operand
    // just to read depth/flags/loose. This is the same one lookup event as
    // get, with no cache or changed semantic charge.
    fn summary(&self, id: ExprId, budget: &mut Budget) -> Result<StoredExpression, ResourceError> {
        budget.observe(crate::resource::Event::TableLookups, 1);
        self.raw_summary(id)
    }

    fn raw_summary(&self, id: ExprId) -> Result<StoredExpression, ResourceError> {
        self.nodes
            .get(id.0 as usize)
            .copied()
            .ok_or(ResourceError::Invariant)
    }

    /// Plan the row with id `slot`. Generated rows (and, in streaming mode,
    /// every row) are appended at the physical end; renumbered export rows
    /// (`EXPORT`, only ever with a plan) are written in their pre-sized
    /// region. Charges follow the logical length a streaming store would have
    /// in both cases.
    #[cfg_attr(not(debug_assertions), inline(always))]
    fn plan_node<const EXPORT: bool>(
        &mut self,
        expression: RawExpression,
        reads: BoundReads,
        slot: u32,
        budget: &mut Budget,
    ) -> Result<NodePlan, ResourceError> {
        let export = EXPORT;
        // Only completed raw descriptors enter here; their actual bounded
        // depth and reserved low bits cannot overlap the private encoding.
        debug_assert_eq!(expression.descriptor.header & STORED_BITS, 0);
        // Physical: the node array converts to its logical length.
        let required = self
            .nodes
            .len()
            .checked_add(1)
            .ok_or(ResourceError::Counter)?;
        let third = expression.descriptor.fields[2];
        let first = (slot as usize).is_multiple_of(OPERAND_BLOCK);
        let inline = if matches!(expression.descriptor.header & TAG_MASK, 4 | 5) {
            binder_ordinal(slot, third)
        } else {
            (third <= 15).then_some(third)
        };
        let escape = inline.is_none();
        let frontier = if first || escape {
            if export {
                self.renumber
                    .as_deref()
                    .ok_or(ResourceError::Invariant)?
                    .next_escape(slot)
            } else {
                u32::try_from(self.extra_operands.len()).map_err(|_| ResourceError::Storage)?
            }
        } else {
            0
        };
        let base = if first {
            frontier
        } else if escape {
            *self
                .extra_bases
                .get(slot as usize / OPERAND_BLOCK)
                .ok_or(ResourceError::Invariant)?
        } else {
            0
        };
        let ordinal = if escape {
            let ordinal = frontier.checked_sub(base).ok_or(ResourceError::Invariant)?;
            if ordinal > 15 {
                return Err(ResourceError::Invariant);
            }
            ordinal
        } else {
            inline.ok_or(ResourceError::Invariant)?
        };
        // The budget helper has no charges/events when capacity suffices.
        // Keep that predicate at the caller to avoid its growth-path frame on
        // ordinary appends; every actual growth still uses the same helper.
        if !nodes::has_room(&self.nodes, required) {
            nodes::grow(budget, &mut self.nodes, required)?;
        }
        if first {
            let logical = required - self.nodes.gap();
            // Renumbered export blocks need no physical growth: skip the call
            // while the charged directory already covers them.
            let charged = export
                && self
                    .renumber
                    .as_deref()
                    .is_some_and(|plan| logical.div_ceil(OPERAND_BLOCK) <= plan.bases_logical);
            if !charged {
                self.grow_bases(export, logical, budget)?;
            }
        }
        if escape {
            self.grow_operands(export, budget)?;
        }
        Ok(NodePlan {
            node: StoredExpression::encode(expression.descriptor, reads, ordinal, escape),
            slot,
            block_base: first.then_some(base),
            extra: escape.then_some(third),
        })
    }

    /// Directory capacity for a block starting at the next row. Streaming
    /// mode grows the directory itself; renumbered mode charges the streaming
    /// directory's growth for `required` logical rows and holds export blocks
    /// in a pre-sized directory.
    fn grow_bases(
        &mut self,
        export: bool,
        required: usize,
        budget: &mut Budget,
    ) -> Result<(), ResourceError> {
        let Some(plan) = self.renumber.as_deref_mut() else {
            return self
                .extra_bases
                .grow(budget, required.div_ceil(OPERAND_BLOCK));
        };
        budget.grow_logical::<u32>(
            &mut plan.bases_logical,
            required.div_ceil(OPERAND_BLOCK),
            |_| Ok(()),
        )?;
        if export {
            Ok(())
        } else {
            self.extra_bases
                .try_reserve(1)
                .map_err(|_| ResourceError::Allocation)
        }
    }

    /// Room for one more escaped operand, charged as the streaming store's
    /// single list would be. Export rows write into the pre-sized ranges.
    #[cold]
    fn grow_operands(&mut self, export: bool, budget: &mut Budget) -> Result<(), ResourceError> {
        let physical = self.extra_operands.len();
        let Some(plan) = self.renumber.as_deref_mut() else {
            let required = physical.checked_add(1).ok_or(ResourceError::Counter)?;
            return self.extra_operands.grow(budget, required);
        };
        let required = plan
            .operands(physical)
            .checked_add(1)
            .ok_or(ResourceError::Counter)?;
        budget.grow_logical::<u32>(&mut plan.operands_logical, required, |_| Ok(()))?;
        if export {
            Ok(())
        } else {
            self.extra_operands
                .try_reserve(1)
                .map_err(|_| ResourceError::Allocation)
        }
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn publish_node<const EXPORT: bool>(&mut self, plan: NodePlan) {
        // Construction invariant: plan_node reserved every owner, and only
        // unrelated side-payload publication can intervene. These pushes cannot
        // allocate or fail; no partially published node can be observed.
        debug_assert!(!EXPORT || self.renumber.is_some());
        if EXPORT && let Some(renumber) = self.renumber.as_deref_mut() {
            // A renumbered export row fills its pre-sized slot and directory
            // entry; ids below the generated base are never pushed.
            if let Some(base) = plan.block_base {
                self.extra_bases
                    .overwrite(plan.slot as usize / OPERAND_BLOCK, base);
            }
            if let Some(extra) = plan.extra {
                let index = renumber.next_escape(plan.slot);
                self.extra_operands.overwrite(index as usize, extra);
                renumber.escaped(plan.slot);
            }
            self.nodes[plan.slot as usize] = plan.node;
            renumber.advance();
            self.nodes.exported();
            return;
        }
        if let Some(base) = plan.block_base {
            self.extra_bases.push(base);
        }
        if let Some(extra) = plan.extra {
            self.extra_operands.push(extra);
        }
        self.nodes.push(plan.node);
    }

    /// No simplification or interning; every successful append has a fresh id.
    /// Derive summaries from actual completed children before publishing the node.
    /// Loose range is max(domain range, body range minus one) at a binder:
    /// the binder does not bind its own domain. Names affect depth, not scope.
    pub(crate) fn append(
        &mut self,
        kind: ExprKind<'_>,
        levels: &Levels,
        names: &impl LevelNames,
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        budget.charge_work(1)?;
        match kind {
            ExprKind::App(a, b) => self.append_app::<false>(a, b, budget),
            _ => self.append_general::<false>(kind, levels, names, budget),
        }
    }

    /// Same charged construction as append(App); handles carry no checkedness.
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn append_application(
        &mut self,
        function: ExprId,
        argument: ExprId,
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        budget.charge_work(1)?;
        self.append_app::<false>(function, argument, budget)
    }

    /// The decoder's append of export row `export`: `append` in streaming
    /// mode. In renumbered mode the row takes its region's next id, after its
    /// number and its children are checked against the hint.
    pub(crate) fn append_export(
        &mut self,
        export: u32,
        kind: ExprKind<'_>,
        levels: &Levels,
        names: &impl LevelNames,
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        budget.charge_work(1)?;
        if self.renumber.is_none() {
            return match kind {
                ExprKind::App(a, b) => self.append_app::<false>(a, b, budget),
                _ => self.append_general::<false>(kind, levels, names, budget),
            };
        }
        let children = match kind {
            ExprKind::Lambda(_, a, b, _) | ExprKind::Pi(_, a, b, _) => [Some(a), Some(b), None],
            ExprKind::Let(_, a, b, c, _) => [Some(a), Some(b), Some(c)],
            ExprKind::Projection(_, _, a) | ExprKind::MData(_, a) => [Some(a), None, None],
            ExprKind::App(a, b) => [Some(a), Some(b), None],
            _ => [None; 3],
        };
        self.verify_export(export, children)?;
        match kind {
            ExprKind::App(a, b) => self.append_app::<true>(a, b, budget),
            _ => self.append_general::<true>(kind, levels, names, budget),
        }
    }

    /// Monotone input fact, including literals in retired proof rows. This
    /// enables authority checks, never interpretation by itself.
    pub(crate) fn has_byte_literal(&self) -> bool {
        self.byte_literal_seen
    }

    /// The typed plan has validated canonical lowercase hex.
    /// Decode directly into the charged store. No temporary byte vector or
    /// additional expression identifiers, even for renumbered proof rows.
    pub(crate) fn append_hex_export(
        &mut self,
        export: u32,
        hex: &[u8],
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        budget.charge_work(1 + hex.len() as u64)?;
        let (offset, count) = new_span(self.bytes.len(), hex.len() / 2)?;
        let facts = AppendFacts {
            tag: 12,
            binder: BinderInfo::Default,
            depth: 0,
            flags: 0,
            fields: [offset, count, 0],
            reads: BoundReads::Mask(0),
        };
        let renumber = self.renumber.is_some();
        let (slot, plan) = if renumber {
            self.verify_export(export, [None; 3])?;
            self.prepare_append::<true>(facts, budget)?
        } else {
            self.prepare_append::<false>(facts, budget)?
        };
        self.bytes.grow(budget, offset as usize + count as usize)?;
        self.byte_literal_seen = true;
        let nibble = |x: u8| (x & 15) + 9 * (x >> 6);
        self.bytes.extend(
            hex.as_chunks::<2>()
                .0
                .iter()
                .map(|p| nibble(p[0]) << 4 | nibble(p[1])),
        );
        if renumber {
            self.publish_node::<true>(plan)
        } else {
            self.publish_node::<false>(plan)
        }
        Ok(ExprId(slot))
    }

    /// The decoder's append of application row `export`; see append_export.
    #[cfg_attr(not(debug_assertions), inline(always))]
    pub(crate) fn append_application_export(
        &mut self,
        export: u32,
        function: ExprId,
        argument: ExprId,
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        budget.charge_work(1)?;
        if self.renumber.is_none() {
            return self.append_app::<false>(function, argument, budget);
        }
        self.verify_export(export, [Some(function), Some(argument), None])?;
        self.append_app::<true>(function, argument, budget)
    }

    /// Check the next export row's number and children against the hint.
    #[inline(always)]
    fn verify_export(
        &self,
        export: u32,
        children: [Option<ExprId>; 3],
    ) -> Result<(), ResourceError> {
        let Some(plan) = self.renumber.as_deref() else {
            return Ok(());
        };
        if plan.expected(export)
            && children
                .into_iter()
                .flatten()
                .all(|child| plan.child_allowed(child.0))
        {
            Ok(())
        } else {
            Err(self.contradiction())
        }
    }

    #[cold]
    fn contradiction(&self) -> ResourceError {
        self.contradicted
            .store(true, std::sync::atomic::Ordering::Relaxed);
        ResourceError::Invariant
    }

    /// The resident route must not grow either allocation. On refusal
    /// the decoder releases its shared reservation and retries one row.
    #[inline]
    fn resident_room(&self, slot: u32, budget: &Budget) -> bool {
        let n = self.nodes.len();
        self.renumber.is_none()
            && slot != u32::MAX
            && slot as usize == n
            && nodes::has_room(&self.nodes, n + 1)
            && budget.has_work_headroom(1)
            && (!n.is_multiple_of(OPERAND_BLOCK)
                || (self.extra_bases.len() < self.extra_bases.capacity()
                    && self.extra_operands.len() <= u32::MAX as usize))
    }

    #[inline]
    fn push_resident(&mut self, node: StoredExpression, budget: &mut Budget) -> bool {
        // No fallible operation after charging. Inline operands leave
        // the side array unchanged even at a new block boundary.
        if budget.charge_work(1).is_err() {
            return false;
        }
        if self.nodes.len().is_multiple_of(OPERAND_BLOCK) {
            self.extra_bases.push(self.extra_operands.len() as u32);
        }
        self.nodes.push(node);
        true
    }

    #[inline]
    pub(crate) fn append_resident_app(
        &mut self,
        slot: u32,
        function: u32,
        argument: u32,
        budget: &mut Budget,
    ) -> bool {
        if function >= slot || argument >= slot || !self.resident_room(slot, budget) {
            return false;
        }
        let x = self.nodes[function as usize];
        let y = self.nodes[argument as usize];
        let depth = x.stored_depth().max(y.stored_depth()) + 1;
        let fields = [function, argument, 0];
        let flags = x.flags() | y.flags();
        let mut node = if depth < RANGE_ONLY_DEPTH {
            StoredExpression {
                header: Descriptor::new(3, BinderInfo::Default, depth, flags, fields).header,
                fields: [function, argument],
                loose: x.loose | y.loose,
            }
        } else {
            // A range code need not order like the actual depth. Decode
            // both depths and combine the logical reads as for scalar rows.
            let actual = x.depth().max(y.depth()) + 1;
            if actual > STRUCTURE_DEPTH {
                return false;
            }
            StoredExpression::encode(
                Descriptor::new(3, BinderInfo::Default, actual, flags, fields),
                x.reads().union(y.reads()),
                0,
                false,
            )
        };
        if self.nodes.len() >= CONSTRUCTION_HINT_FRONTIER {
            node.header |= x.construction_bound(y) << STORED_ORDINAL_SHIFT;
        }
        node.pack_interval(x, y);
        self.push_resident(node, budget)
    }

    #[inline]
    pub(crate) fn append_resident_constant(
        &mut self,
        slot: u32,
        name: NameId,
        names: &impl LevelNames,
        budget: &mut Budget,
    ) -> bool {
        if !self.resident_room(slot, budget) {
            return false;
        }
        let (Ok(summary), Ok(offset)) = (
            names.raw_summary(name),
            u32::try_from(self.level_lists.len()),
        ) else {
            return false;
        };
        if summary.depth >= STRUCTURE_DEPTH {
            return false;
        }
        // Zero universes means an inline count and an empty span at the
        // current frontier, even after a polymorphic constant.
        let descriptor = Descriptor::new(
            6,
            BinderInfo::Default,
            summary.depth + 1,
            0,
            [name.0, offset, 0],
        );
        self.push_resident(
            StoredExpression::encode(descriptor, BoundReads::Mask(0), 0, false),
            budget,
        )
    }

    #[inline]
    pub(crate) fn append_resident_binder(
        &mut self,
        slot: u32,
        name: NameId,
        [domain, body]: [u32; 2],
        (pi, info): (bool, BinderInfo),
        names: &impl LevelNames,
        budget: &mut Budget,
    ) -> bool {
        if domain >= slot || !self.resident_room(slot, budget) {
            return false;
        }
        let Some(ordinal) = binder_ordinal(slot, body) else {
            return false;
        };
        let Ok(summary) = names.raw_summary(name) else {
            return false;
        };
        let (depth, reads, flags) = binder_summary(
            summary.depth,
            self.nodes[domain as usize],
            self.nodes[body as usize],
        );
        if depth >= STRUCTURE_DEPTH {
            return false;
        }
        let descriptor = Descriptor::new(
            if pi { 5 } else { 4 },
            info,
            depth + 1,
            flags,
            [name.0, domain, body],
        );
        self.push_resident(
            StoredExpression::encode(descriptor, reads, ordinal, false),
            budget,
        )
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn append_app<const EXPORT: bool>(
        &mut self,
        a: ExprId,
        b: ExprId,
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        // append or append_application charged before either child lookup. Keep
        // their order and all common validation/planning in prepare_append.
        let (x, y) = (self.summary(a, budget)?, self.summary(b, budget)?);
        let depth = x
            .depth()
            .max(y.depth())
            .checked_add(1)
            .ok_or(ResourceError::Counter)?;
        let (slot, mut plan) = self.prepare_append::<EXPORT>(
            AppendFacts {
                tag: 3,
                binder: BinderInfo::Default,
                depth,
                flags: x.flags() | y.flags(),
                fields: [a.0, b.0, 0],
                reads: x.reads().union(y.reads()),
            },
            budget,
        )?;
        // App's logical third field is always zero, so this cannot
        // alias a block-local escape or change allocation planning.
        if self.nodes.len() >= CONSTRUCTION_HINT_FRONTIER {
            plan.node.header |= x.construction_bound(y) << STORED_ORDINAL_SHIFT;
        }
        plan.node.pack_interval(x, y);
        self.publish_node::<EXPORT>(plan);
        Ok(ExprId(slot))
    }

    // Keep the multi-kind payload frame out of the small application route.
    #[inline(never)]
    fn append_general<const EXPORT: bool>(
        &mut self,
        kind: ExprKind<'_>,
        levels: &Levels,
        names: &impl LevelNames,
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        let mut tag = 0;
        let mut binder = BinderInfo::Default;
        let mut fields = [0; 3];
        // Whole-span work is charged before scans, hashing or copying. All stores
        // keep their logical lengths until every required allocation succeeds.
        let mut literal: &[u8] = &[];
        let (depth, reads, flags) = match kind {
            ExprKind::Bound(index) => {
                fields[0] = index;
                (
                    0,
                    if index < 32 {
                        BoundReads::Mask(1 << index)
                    } else {
                        BoundReads::Range(
                            index.checked_add(1).ok_or(ExpressionError::NumericRange)?,
                        )
                    },
                    0,
                )
            }
            ExprKind::Free(id) => {
                tag = 1;
                fields[0] = id;
                (0, BoundReads::Mask(0), FREE)
            }
            ExprKind::Sort(id) => {
                let level = levels.get(id, budget)?;
                tag = 2;
                fields[0] = id.slot();
                (
                    level.depth(),
                    BoundReads::Mask(0),
                    if level.has_param() { PARAM } else { 0 },
                )
            }
            ExprKind::App(a, b) => {
                return self.append_app::<EXPORT>(a, b, budget);
            }
            ExprKind::Lambda(name, domain, body, annotation)
            | ExprKind::Pi(name, domain, body, annotation) => {
                let name_summary = names.summary(name, budget)?;
                let (domain_node, body_node) =
                    (self.summary(domain, budget)?, self.summary(body, budget)?);
                tag = if matches!(kind, ExprKind::Lambda(..)) {
                    4
                } else {
                    5
                };
                binder = annotation;
                fields = [name.0, domain.0, body.0];
                binder_summary(name_summary.depth, domain_node, body_node)
            }
            ExprKind::Constant(name, args) => {
                budget
                    .charge_work(u64::try_from(args.len()).map_err(|_| ResourceError::Counter)?)?;
                let n = names.summary(name, budget)?;
                let (offset, count) = new_span(self.level_lists.len(), args.len())?;
                tag = 6;
                fields = [name.0, offset, count];
                let mut depth = n.depth;
                let mut flags = 0;
                for arg in args {
                    let l = levels.get(*arg, budget)?;
                    depth = depth.max(l.depth());
                    flags |= if l.has_param() { PARAM } else { 0 };
                }
                (depth, BoundReads::Mask(0), flags)
            }
            ExprKind::Let(name, ty, value, body, _) => {
                let n = names.summary(name, budget)?;
                let (t, v, r) = (
                    self.summary(ty, budget)?,
                    self.summary(value, budget)?,
                    self.summary(body, budget)?,
                );
                tag = 7;
                fields[0] =
                    u32::try_from(self.lets.len()).map_err(|_| ExpressionError::NumericRange)?;
                (
                    n.depth.max(t.depth()).max(v.depth()).max(r.depth()),
                    t.reads().union(v.reads()).union(r.reads().under_binder()),
                    t.flags() | v.flags() | r.flags(),
                )
            }
            ExprKind::Projection(name, index, target) => {
                let n = names.summary(name, budget)?;
                let t = self.summary(target, budget)?;
                tag = 8;
                fields = [name.0, index, target.0];
                (n.depth.max(t.depth()), t.reads(), t.flags())
            }
            ExprKind::ByteArray(bytes) => {
                budget.charge_work(bytes.len() as u64)?;
                literal = bytes;
                let (offset, count) = new_span(self.bytes.len(), literal.len())?;
                tag = 12;
                fields = [offset, count, 0];
                (0, BoundReads::Mask(0), 0)
            }
            ExprKind::Natural(text) | ExprKind::String(text) => {
                budget
                    .charge_work(u64::try_from(text.len()).map_err(|_| ResourceError::Counter)?)?;
                literal = if matches!(kind, ExprKind::Natural(_)) {
                    if text.is_empty() || !text.iter().all(|b| b.is_ascii_digit()) {
                        return Err(ExpressionError::InvalidNatural);
                    }
                    let stripped =
                        &text[text.iter().position(|b| *b != b'0').unwrap_or(text.len())..];
                    if stripped.is_empty() { b"0" } else { stripped }
                } else {
                    std::str::from_utf8(text).map_err(|_| ExpressionError::InvalidString)?;
                    text
                };
                let (offset, count) = new_span(self.bytes.len(), literal.len())?;
                tag = if matches!(kind, ExprKind::Natural(_)) {
                    9
                } else {
                    10
                };
                fields = [offset, count, 0];
                (0, BoundReads::Mask(0), 0)
            }
            ExprKind::MData(payload, wrapped) => {
                // The payload is already a validated JSON object when it
                // reaches this store; copy it verbatim. Identity invariants and
                // the cache rules treat metadata nodes as ordinary composites:
                // byte-identical payloads rebuild to the same row, and any
                // payload difference changes the identity level.
                let child = self.summary(wrapped, budget)?;
                budget.charge_work(
                    u64::try_from(payload.len()).map_err(|_| ResourceError::Counter)? + 1,
                )?;
                literal = payload;
                let (offset, count) = new_span(self.bytes.len(), literal.len())?;
                tag = 11;
                fields = [wrapped.0, offset, count];
                (child.depth(), child.reads(), child.flags() | META)
            }
        };
        let depth = if matches!(
            kind,
            ExprKind::Bound(_)
                | ExprKind::Free(_)
                | ExprKind::Natural(_)
                | ExprKind::String(_)
                | ExprKind::ByteArray(_)
        ) {
            0
        } else {
            depth.checked_add(1).ok_or(ResourceError::Counter)?
        };
        let (slot, plan) = self.prepare_append::<EXPORT>(
            AppendFacts {
                tag,
                binder,
                depth,
                flags,
                fields,
                reads,
            },
            budget,
        )?;
        match kind {
            ExprKind::Constant(_, args) => {
                self.level_lists
                    .grow(budget, fields[1] as usize + fields[2] as usize)?;
                self.level_lists.extend_from_slice(args);
            }
            ExprKind::Let(name, ty, value, body, nondep) => {
                let required = self
                    .lets
                    .len()
                    .checked_add(1)
                    .ok_or(ResourceError::Counter)?;
                self.lets.grow(budget, required)?;
                self.lets
                    .push([name.0, ty.0, value.0, body.0, u32::from(nondep)]);
            }
            ExprKind::Natural(_)
            | ExprKind::String(_)
            | ExprKind::ByteArray(_)
            | ExprKind::MData(_, _) => {
                // Natural/String spans are [offset, count, 0]; tag 11 is
                // [wrapped, offset, count]. Both must reserve the payload end
                // (offset + count): reserving fields[0] + fields[1] for tag 11
                // would use the wrapped slot, and extend_from_slice could then
                // grow the vector outside the Budget::grow_vec ledger.
                let (offset, count) = if tag == 11 {
                    (fields[1], fields[2])
                } else {
                    (fields[0], fields[1])
                };
                self.bytes.grow(budget, offset as usize + count as usize)?;
                self.bytes.extend_from_slice(literal);
            }
            _ => {}
        }
        self.publish_node::<EXPORT>(plan);
        Ok(ExprId(slot))
    }

    #[cfg_attr(not(debug_assertions), inline(always))]
    fn prepare_append<const EXPORT: bool>(
        &mut self,
        facts: AppendFacts,
        budget: &mut Budget,
    ) -> Result<(u32, NodePlan), ExpressionError> {
        let AppendFacts {
            tag,
            binder,
            depth,
            flags,
            fields,
            reads,
        } = facts;
        if crate::resource::traced!("expressions.limit", (depth, STRUCTURE_DEPTH), {
            depth > STRUCTURE_DEPTH
        }) {
            return Err(ResourceError::StructureDepth.into());
        }
        let slot = if EXPORT {
            self.renumber
                .as_deref()
                .ok_or(ResourceError::Invariant)?
                .next_internal()
        } else {
            crate::resource::traced!("expressions.slot_limit", self.nodes.len(), {
                u32::try_from(self.nodes.len()).map_err(|_| ResourceError::Storage)
            })?
        };
        let plan = self.plan_node::<EXPORT>(
            RawExpression {
                descriptor: Descriptor::new(tag, binder, depth, flags, fields),
            },
            reads,
            slot,
            budget,
        )?;
        Ok((slot, plan))
    }

    /// Rebuild a metadata wrapper around a changed child, reusing the retained
    /// payload span instead of copying its bytes a second time. The span must
    /// lie inside this store's current bytes and below every later truncation;
    /// the span is charged once more as when it was first copied. A rebuilt wrapper whose
    /// payload and child equal the original is byte-identical to it, so the
    /// Identity and cache rules see no difference.
    pub(crate) fn append_metadata_span(
        &mut self,
        wrapped: ExprId,
        payload: (u32, u32),
        budget: &mut Budget,
    ) -> Result<ExprId, ExpressionError> {
        budget.charge_work(u64::from(payload.1) + 2)?;
        span(&self.bytes, payload.0, payload.1)?;
        let child = self.summary(wrapped, budget)?;
        let depth = child.depth().checked_add(1).ok_or(ResourceError::Counter)?;
        if crate::resource::traced!("expressions.limit", (depth, STRUCTURE_DEPTH), {
            depth > STRUCTURE_DEPTH
        }) {
            return Err(ResourceError::StructureDepth.into());
        }
        let slot = crate::resource::traced!("expressions.slot_limit", self.nodes.len(), {
            u32::try_from(self.nodes.len()).map_err(|_| ResourceError::Storage)
        })?;
        let plan = self.plan_node::<false>(
            RawExpression {
                descriptor: Descriptor::new(
                    11,
                    BinderInfo::Default,
                    depth,
                    child.flags() | META,
                    [wrapped.0, payload.0, payload.1],
                ),
            },
            child.reads(),
            slot,
            budget,
        )?;
        self.publish_node::<false>(plan);
        Ok(ExprId(slot))
    }
}

/// `n` zero words from the allocator's zeroed path: large requests are fresh
/// zero pages, committed only when written. None when the allocation fails.
#[cfg(target_os = "linux")]
fn zeroed(n: usize) -> Option<Vec<u32>> {
    if n == 0 {
        return Some(Vec::new());
    }
    let layout = std::alloc::Layout::array::<u32>(n).ok()?;
    // SAFETY: the layout has a nonzero size.
    let ptr = unsafe { std::alloc::alloc_zeroed(layout) }.cast::<u32>();
    if ptr.is_null() {
        return None;
    }
    // SAFETY: allocated by the global allocator with the layout of n u32s,
    // all initialized to zero; the Vec takes ownership of that allocation.
    Some(unsafe { Vec::from_raw_parts(ptr, n, n) })
}

fn mix(hash: u32, field: u32) -> u32 {
    hash.rotate_left(7)
        .wrapping_add(field)
        .wrapping_mul(0x85eb_ca6b)
}

fn new_span(start: usize, len: usize) -> Result<(u32, u32), ExpressionError> {
    let end = start
        .checked_add(len)
        .ok_or(ExpressionError::NumericRange)?;
    u32::try_from(end).map_err(|_| ExpressionError::NumericRange)?;
    Ok((
        u32::try_from(start).map_err(|_| ExpressionError::NumericRange)?,
        u32::try_from(len).map_err(|_| ExpressionError::NumericRange)?,
    ))
}

fn span<T>(values: &[T], start: u32, len: u32) -> Result<&[T], ResourceError> {
    let end = (start as usize)
        .checked_add(len as usize)
        .ok_or(ResourceError::Invariant)?;
    values
        .get(start as usize..end)
        .ok_or(ResourceError::Invariant)
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    ExprId => 4,
    StoredExpression => 16,
    Option<ExprId> => 8,
    (ExprId, ExprId) => 8,
    (NameId, ExprId, BinderInfo) => 12,
    (ExprId, bool) => 8,
    (ExprId, u32, bool) => 12,
}
