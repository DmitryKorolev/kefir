//! Always-on semantic accounting, independent of optional diagnostics.
#[cfg(target_pointer_width = "64")]
use std::mem::size_of;

// Test harness service is present in the separately compiled component tests too.

macro_rules! traced {
    ($label:literal, $inputs:expr, $body:block) => {{ { $body } }};
}
pub(crate) use traced;

pub(crate) mod failure;

pub(crate) mod charged;
#[allow(
    dead_code,
    reason = "Complete accepted profile is shared with build identity tooling"
)]
pub(crate) mod profile;
#[cfg(target_family = "wasm")]
#[allow(
    dead_code,
    reason = "Linker settings are read by build.rs; the library reads the stack size"
)]
pub(crate) mod wasm_layout;

pub(crate) const CONTEXT_DEPTH: usize = profile::CONTEXT_DEPTH;
pub(crate) const INPUT_BYTES: u64 = profile::INPUT_BYTES;
pub(crate) const JSON_DEPTH: u32 = profile::JSON_DEPTH;
pub(crate) const READER_BUFFER_BYTES: usize = profile::READER_BUFFER_BYTES;
pub(crate) const RECORD_BYTES: usize = profile::RECORD_BYTES;
pub(crate) const EXPRESSION_DEPTH: u32 = profile::EXPRESSION_DEPTH;
pub(crate) const STRUCTURE_DEPTH: u32 = profile::STRUCTURE_DEPTH;
const WORKLIST_FRAMES: usize = profile::WORKLIST_FRAMES;
const WORK: u64 = profile::WORK_CHARGED;
const STORAGE: u64 = profile::MANAGED_LIVE_BYTES;

#[derive(Clone, Copy)]
pub(crate) enum Bucket {
    Input,
    Report,
    #[allow(
        dead_code,
        reason = "Retained for component regressions and explicit internal inspection"
    )]
    Runtime,
    Declaration,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ResourceError {
    InputBytes,
    RecordBytes,
    StructureDepth,
    ContextDepth,
    ReductionPath,
    Work,
    Storage,
    Report,
    Counter,
    Allocation,
    Invariant,
}

/// Counter for a demanded reduction route, not total work fuel.
/// Only a new independent declaration request may start at zero. Every child
/// continuation inherits its parent's current counter; completed reductions
/// carry the advanced counter onward. Copying it cannot authorize a reset.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ReductionPath(u32);
impl ReductionPath {
    fn limit() -> u32 {
        profile::REDUCTION_PATH
    }
    /// Join of completed independent premises, never their sum.
    pub(crate) fn maximum(self, other: Self) -> Self {
        traced!("reduction.maximum", (self.0, other.0), {
            Self(self.0.max(other.0))
        })
    }

    pub(crate) fn start() -> Self {
        traced!("reduction.start", (), { Self(0) })
    }
    /// Completed route distance, used certificates. The caller must
    /// supply this route's incoming counter, never an unrelated/reset route.
    pub(crate) fn height_since(self, incoming: Self) -> Result<u32, ResourceError> {
        traced!("reduction.height_since", (self.0, incoming.0), {
            self.0
                .checked_sub(incoming.0)
                .ok_or(ResourceError::Invariant)
        })
    }
    /// Replay a completed height certificate without executing or
    /// counting reductions. The caller must have validated cache scope/key.
    pub(crate) fn after_height(self, height: u32) -> Result<Self, ResourceError> {
        traced!("reduction.after_height", (self.0, height), {
            let next = self
                .0
                .checked_add(height)
                .ok_or(ResourceError::ReductionPath)?;
            if next > Self::limit() {
                return Err(ResourceError::ReductionPath);
            }
            Ok(Self(next))
        })
    }
    /// Reserve a possible successful step before executing it. This value is
    /// published only with a completed reduction; failure returns no new route.
    /// Fixed arithmetic is covered by the evaluator's charged worklist step.
    pub(crate) fn after_reduction(self) -> Result<Self, ResourceError> {
        traced!("reduction.after_reduction", self.0, {
            if self.0 >= Self::limit() {
                return Err(ResourceError::ReductionPath);
            }
            Ok(Self(self.0 + 1))
        })
    }
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<ReductionPath>() == 4);

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Snapshot {
    pub work_charged: u64,
    pub live_capacity_bytes: u64,
    pub peak_live_capacity_bytes: u64,
}

/// Mandatory reporting mirrors for one run, retained outside the checking stack.
/// These counts confer no completion evidence and never feed semantic budgets.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Progress {
    pub input_bytes: u64,
    pub records: u64,
    pub checked_declarations: u64,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Progress>() == 24);

pub(crate) struct ConcurrentLimits {
    work: u64,
    storage: u64,
    peak: u64,
}

pub(crate) struct Budget {
    work_limit: u64,
    storage_limit: u64,
    pub(crate) fast: bool,
    pub(crate) ready_until: u32,
    pub(crate) early_prefix: bool,
    pub(crate) ordered_workers: bool,
    pub(crate) large_worker: bool,
    snapshot: Snapshot,
    progress: Progress,
    frames: usize,
    #[cfg(feature = "introspection")]
    diagnostics: Diagnostics,
    #[cfg(feature = "introspection")]
    rows: Option<crate::report::attribution::Rows>,
    #[cfg(feature = "introspection")]
    failure_snapshot: Option<crate::report::failure_snapshot::Snapshot>,
}

impl Budget {
    pub(crate) fn new() -> Self {
        let (work_limit, storage_limit) = (WORK, STORAGE);
        #[cfg(feature = "introspection")]
        let mut diagnostics = Diagnostics::default();
        #[cfg(feature = "introspection")]
        let rows = Some(crate::report::attribution::Rows::new(&mut diagnostics));
        Self {
            work_limit,
            storage_limit,
            fast: false,
            ready_until: 0,
            early_prefix: false,
            ordered_workers: false,
            large_worker: false,
            snapshot: Snapshot::default(),
            progress: Progress::default(),
            frames: 0,
            #[cfg(feature = "introspection")]
            diagnostics,
            #[cfg(feature = "introspection")]
            rows,
            #[cfg(feature = "introspection")]
            failure_snapshot: None,
        }
    }

    pub(crate) fn storage_limit(&self) -> u64 {
        self.storage_limit
    }

    pub(crate) fn set_storage_limit(&mut self, bytes: u64) {
        debug_assert!(self.snapshot.live_capacity_bytes <= bytes);
        self.storage_limit = bytes;
    }

    // Retention is optional. The baseline remains available near exhaustion.
    // No capacity is reserved here. Workers use their own remaining share.
    pub(crate) fn prefix_capture_limit(&self, baseline: u64) -> u64 {
        self.capture_limit(baseline.min(64 << 20)).min(192 << 20)
    }

    pub(crate) fn capture_limit(&self, baseline: u64) -> u64 {
        if !self.fast {
            return baseline;
        }
        let free = self
            .storage_limit
            .saturating_sub(self.snapshot.live_capacity_bytes);
        // This bounds retention after a job, never construction or spill
        // allocation. Occupancy may reduce it further in the evaluator.
        let ceiling = if self.large_worker {
            192 << 20
        } else {
            MAX_CAPTURE
        };
        baseline.max((free / 4).min(ceiling))
    }

    // The child receives half of the free work and storage. During overlap
    // the producer cannot borrow that allowance. Account the sum of both
    // interval highs independently of the order in which they occurred.
    pub(crate) fn begin_overlap(&mut self) -> ConcurrentLimits {
        let saved = ConcurrentLimits {
            work: self.work_limit,
            storage: self.storage_limit,
            peak: self.snapshot.peak_live_capacity_bytes,
        };
        self.work_limit -= (self.work_limit - self.snapshot.work_charged) / 2;
        self.storage_limit -= (self.storage_limit - self.snapshot.live_capacity_bytes) / 2;
        self.snapshot.peak_live_capacity_bytes = self.snapshot.live_capacity_bytes;
        saved
    }
    pub(crate) fn end_overlap(
        &mut self,
        saved: ConcurrentLimits,
        child: Option<Snapshot>,
    ) -> Option<()> {
        self.work_limit = saved.work;
        self.storage_limit = saved.storage;
        let own = self.snapshot.peak_live_capacity_bytes;
        self.snapshot.peak_live_capacity_bytes = own.max(saved.peak);
        let child = child?;
        let peak = own.checked_add(child.peak_live_capacity_bytes)?;
        if peak > self.storage_limit {
            return None;
        }
        self.snapshot.peak_live_capacity_bytes = self.snapshot.peak_live_capacity_bytes.max(peak);
        self.charge_work(child.work_charged).ok()
    }
    pub(crate) fn copy_prefix<T: charged::Charged + Copy>(&mut self, a: &[T]) -> Option<Vec<T>> {
        let mut out = Vec::new();
        self.charge_work(a.len() as u64).ok()?;
        self.grow_vec(&mut out, a.len()).ok()?;
        out.extend_from_slice(a);
        Some(out)
    }

    pub(crate) fn worker_budget(&self, n: u64) -> Option<Self> {
        let mut out = Self::new();
        out.fast = self.fast;
        out.work_limit = self.work_limit.checked_sub(self.snapshot.work_charged)? / n;
        out.storage_limit = self
            .storage_limit
            .checked_sub(self.snapshot.live_capacity_bytes)?
            / n;
        Some(out)
    }
    pub(crate) fn group_budget(&self, threads: usize, divisor: u64) -> Option<Self> {
        let mut out = self.worker_budget(threads as u64)?;
        // Use bytes admitted at this dispatch, including sealed prefixes.
        // Worker progress starts empty, so select once from the coordinator.
        out.large_worker = self.fast && self.progress.input_bytes >= 1 << 30;
        out.work_limit = out.work_limit.checked_div(divisor)?;
        Some(out)
    }
    pub(crate) fn progress(&self) -> Progress {
        self.progress
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn capture_failure(
        &mut self,
        mut snapshot: crate::report::failure_snapshot::Snapshot,
    ) {
        match &mut self.failure_snapshot {
            None => self.failure_snapshot = Some(snapshot),
            Some(current) if !current.has_rules() && snapshot.has_rules() => {
                snapshot.merge_context(current);
                *current = snapshot;
            }
            Some(current) if current.has_rules() && !snapshot.has_rules() => {
                current.merge_context(&snapshot);
            }
            Some(_) => {}
        }
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn clear_trial_failure(&mut self) {
        self.failure_snapshot = None;
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn replace_failure(&mut self, snapshot: crate::report::failure_snapshot::Snapshot) {
        self.failure_snapshot = Some(snapshot);
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn ensure_failure_invariant(
        &mut self,
        invariant: crate::report::failure_snapshot::Invariant,
    ) {
        if let Some(snapshot) = &mut self.failure_snapshot {
            snapshot.ensure_invariant(invariant);
        }
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn failure_snapshot(&self) -> Option<&crate::report::failure_snapshot::Snapshot> {
        self.failure_snapshot.as_ref()
    }
    // Called immediately after authoritative checked counter updates, before
    // fallible work or external callbacks. Never reset or reuse this run owner.
    pub(crate) fn admitted_input(&mut self, bytes: u64) {
        traced!("budget.admitted_input", (bytes, self.progress), {
            self.progress.input_bytes = bytes;
        })
    }
    pub(crate) fn decoded_records(&mut self, records: u64) {
        traced!("budget.decoded_records", (records, self.progress), {
            self.progress.records = records;
        })
    }
    pub(crate) fn checked_declarations(&mut self, count: u64) {
        traced!("budget.checked_declarations", (count, self.progress), {
            self.progress.checked_declarations = count;
        })
    }

    /// Diagnostic observation only. Never branch semantic execution on counters.
    /// Until the bucket owner exists this is an unsegmented run accumulator,
    /// not publishable declaration attribution. Production contains no state.
    #[inline]
    pub(crate) fn observe(&mut self, event: Event, count: u64) {
        #[cfg(feature = "introspection")]
        {
            self.diagnostics.event(event, count);
            if self.diagnostics.events().is_none()
                && let Some(rows) = &mut self.rows
            {
                rows.discard(&mut self.diagnostics);
            }
        }
        #[cfg(not(feature = "introspection"))]
        let _ = (event, count);
    }

    #[cfg(feature = "introspection")]
    #[allow(
        dead_code,
        reason = "Retained for component regressions and explicit internal inspection"
    )]
    pub(crate) fn events(&self) -> Option<&[u64; 11]> {
        self.diagnostics.events()
    }

    #[cfg(feature = "introspection")]
    fn point(&self) -> Option<crate::report::attribution::Point> {
        Some(crate::report::attribution::Point {
            additive: [
                self.progress.input_bytes,
                self.progress.records,
                self.snapshot.work_charged,
            ],
            events: *self.diagnostics.events()?,
            live: self.snapshot.live_capacity_bytes,
        })
    }

    #[inline]
    pub(crate) fn switch_bucket(&mut self, bucket: Bucket) {
        #[cfg(feature = "introspection")]
        {
            let point = self.point();
            if let Some(rows) = &mut self.rows {
                match point {
                    Some(point) => rows.switch(bucket, point, &mut self.diagnostics),
                    None => rows.discard(&mut self.diagnostics),
                }
            }
        }
        #[cfg(not(feature = "introspection"))]
        let _ = bucket;
    }

    #[inline]
    pub(crate) fn begin_declaration(
        &mut self,
        ordinal: u64,
        name: crate::syntax::levels::NameId,
        names: &crate::syntax::names::Names,
    ) {
        #[cfg(feature = "introspection")]
        {
            let point = self.point();
            if let Some(rows) = &mut self.rows {
                match point {
                    Some(point) => {
                        rows.declaration(ordinal, name, names, point, &mut self.diagnostics)
                    }
                    None => rows.discard(&mut self.diagnostics),
                }
            }
        }
        #[cfg(not(feature = "introspection"))]
        let _ = (ordinal, name, names);
    }

    #[cfg(feature = "introspection")]
    #[allow(
        dead_code,
        reason = "Retained for component regressions and explicit internal inspection"
    )]
    pub(crate) fn finish_detail(&mut self) -> Option<crate::report::attribution::Detail<'_>> {
        let point = self.point();
        let rows = self.rows.as_mut()?;
        match point {
            Some(point) => rows.finish(point, &mut self.diagnostics),
            None => {
                rows.discard(&mut self.diagnostics);
                None
            }
        }
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn discard_detail(&mut self) {
        if let Some(rows) = &mut self.rows {
            rows.discard(&mut self.diagnostics);
        }
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn encode_detail<'a>(&mut self, output: &'a mut [u8]) -> Option<&'a [u8]> {
        let point = self.point();
        let mut rows = self.rows.take()?;
        let result = if self.diagnostics.charge_work(64) {
            point
                .and_then(|point| rows.finish(point, &mut self.diagnostics))
                .and_then(|detail| detail.encode(output, &mut self.diagnostics))
        } else {
            None
        };
        rows.retire(&mut self.diagnostics);
        // Retirement itself can invalidate auxiliary accounting. A previously
        // encoded fragment is usable only while its originating ledger is valid.
        self.diagnostics.events().and(result)
    }

    #[cfg(feature = "introspection")]
    #[allow(
        dead_code,
        reason = "Retained for component regressions and explicit internal inspection"
    )]
    pub(crate) fn retire_detail(&mut self) {
        if let Some(rows) = self.rows.take() {
            rows.retire(&mut self.diagnostics);
        }
    }

    /// Charge an entire bounded operation before starting it; never refund work.
    pub(crate) fn charge_work(&mut self, units: u64) -> Result<(), ResourceError> {
        traced!(
            "budget.charge_work",
            (units, self.snapshot, self.work_limit),
            {
                let next = self
                    .snapshot
                    .work_charged
                    .checked_add(units)
                    .ok_or(ResourceError::Counter)?;
                if next > self.work_limit {
                    return Err(ResourceError::Work);
                }
                self.snapshot.work_charged = next;
                Ok(())
            }
        )
    }

    /// Reserve the entire new requested layout while the old layout remains live.
    pub(crate) fn reserve(&mut self, bytes: u64) -> Result<(), ResourceError> {
        traced!(
            "budget.reserve",
            (bytes, self.snapshot, self.storage_limit),
            {
                let next = self
                    .snapshot
                    .live_capacity_bytes
                    .checked_add(bytes)
                    .ok_or(ResourceError::Counter)?;
                if next > self.storage_limit {
                    return Err(ResourceError::Storage);
                }
                self.snapshot.live_capacity_bytes = next;
                self.snapshot.peak_live_capacity_bytes =
                    self.snapshot.peak_live_capacity_bytes.max(next);
                #[cfg(feature = "introspection")]
                if let Some(rows) = &mut self.rows {
                    rows.observe_live(next, &mut self.diagnostics);
                }
                Ok(())
            }
        )
    }

    /// Test whether a complete arithmetic plan fits before selecting its algorithm.
    pub(crate) fn has_work_headroom(&self, work: u64) -> bool {
        self.work_quote_fits(work).unwrap_or(false)
    }

    /// Before abandoning a speculative operation, preserve the same
    /// counter-overflow precedence as charge_work without spending work.
    pub(crate) fn work_quote_fits(&self, work: u64) -> Result<bool, ResourceError> {
        let end = self
            .snapshot
            .work_charged
            .checked_add(work)
            .ok_or(ResourceError::Counter)?;
        Ok(end <= self.work_limit)
    }

    /// Deterministic optional-cache admission check; this does not reserve any
    /// storage. The owner must reserve immediately before attempting allocation.
    pub(crate) fn has_storage_headroom(&self, bytes: u64) -> bool {
        traced!(
            "budget.has_storage_headroom",
            (bytes, self.snapshot, self.storage_limit),
            {
                self.snapshot
                    .live_capacity_bytes
                    .checked_add(bytes)
                    .is_some_and(|next| next <= self.storage_limit)
            }
        )
    }
    /// Call only after the corresponding requested allocation is no longer owned.
    pub(crate) fn release(&mut self, bytes: u64) -> Result<(), ResourceError> {
        traced!("budget.release", (bytes, self.snapshot), {
            self.snapshot.live_capacity_bytes = self
                .snapshot
                .live_capacity_bytes
                .checked_sub(bytes)
                .ok_or(ResourceError::Invariant)?;
            Ok(())
        })
    }

    pub(crate) fn snapshot(&self) -> Snapshot {
        self.snapshot
    }

    /// All simultaneously owned semantic worklists share this count. Reserve
    /// before pushing, undo a failed push, and release only after removing frames.
    pub(crate) fn reserve_frames(&mut self, count: usize) -> Result<(), ResourceError> {
        traced!("budget.reserve_frames", (count, self.frames), {
            let next = self
                .frames
                .checked_add(count)
                .ok_or(ResourceError::Counter)?;
            if next > WORKLIST_FRAMES {
                return Err(ResourceError::Storage);
            }
            self.frames = next;
            Ok(())
        })
    }

    pub(crate) fn release_frames(&mut self, count: usize) -> Result<(), ResourceError> {
        traced!("budget.release_frames", (count, self.frames), {
            self.frames = self
                .frames
                .checked_sub(count)
                .ok_or(ResourceError::Invariant)?;
            Ok(())
        })
    }

    /// The vector's existing capacity must already be charged to this ledger.
    /// T must have constant-time drop without recursively following child links.
    /// Charges use T's 64-bit size on every target.
    pub(crate) fn grow_vec<T: charged::Charged>(
        &mut self,
        values: &mut Vec<T>,
        required: usize,
    ) -> Result<(), ResourceError> {
        if required <= values.capacity() {
            return Ok(());
        }
        let old = values.capacity();
        let capacity = old
            .checked_mul(2)
            .ok_or(ResourceError::Counter)?
            .max(required)
            .max(8);
        // Byte counts are u64 on every target: a 32-bit usize must not turn a
        // charge that native makes into a counter overflow.
        let item = charged::bytes::<T>() as u64;
        let new_bytes = (capacity as u64)
            .checked_mul(item)
            .ok_or(ResourceError::Counter)?;
        let old_bytes = (old as u64)
            .checked_mul(item)
            .ok_or(ResourceError::Counter)?;
        // Reallocation can copy the entire old requested layout. Charge once
        // before entering the allocator; the loop is bounded by this byte span.
        self.charge_work(old_bytes.checked_add(1).ok_or(ResourceError::Counter)?)?;
        self.reserve(new_bytes)?;
        if values.try_reserve_exact(capacity - values.len()).is_err() {
            self.release(new_bytes)?;
            return Err(ResourceError::Allocation);
        }
        // One physically successful semantic allocator request.
        // A later invariant failure does not undo that observed allocation.
        self.observe(Event::Allocations, 1);
        // Rust may expose allocator excess capacity. Such an allocator requires a
        // separate layout argument; do not continue with undercharged storage.
        if values.capacity() != capacity {
            return Err(ResourceError::Invariant);
        }
        self.release(old_bytes)
    }

    /// Charge growth of a logical vector of `T` whose charged capacity is
    /// `*capacity`, exactly as `grow_vec` would for a `Vec<T>` of that capacity:
    /// the same doubling, copy charge, reserve, release and allocation event.
    /// `allocate` provides the new capacity physically (or nothing, for storage
    /// that is already reserved); on its failure the new bytes are released and
    /// the old capacity kept. Uses this where physical layout differs
    /// from the streaming vector whose charges it follows.
    pub(crate) fn grow_logical<T: charged::Charged>(
        &mut self,
        capacity: &mut usize,
        required: usize,
        allocate: impl FnOnce(usize) -> Result<(), ResourceError>,
    ) -> Result<(), ResourceError> {
        if required <= *capacity {
            return Ok(());
        }
        let old = *capacity;
        let next = old
            .checked_mul(2)
            .ok_or(ResourceError::Counter)?
            .max(required)
            .max(8);
        let item = charged::bytes::<T>() as u64;
        let new_bytes = (next as u64)
            .checked_mul(item)
            .ok_or(ResourceError::Counter)?;
        let old_bytes = (old as u64)
            .checked_mul(item)
            .ok_or(ResourceError::Counter)?;
        self.charge_work(old_bytes.checked_add(1).ok_or(ResourceError::Counter)?)?;
        self.reserve(new_bytes)?;
        if let Err(error) = allocate(next) {
            self.release(new_bytes)?;
            return Err(error);
        }
        self.observe(Event::Allocations, 1);
        *capacity = next;
        self.release(old_bytes)
    }
}

/// One ledger shared by ALL optional cache tables of one ordinary declaration.
/// This tracks requested capacity, including simultaneous old/new arrays, not
/// occupied entries or retained expression graphs. Semantic storage remains in
/// Budget. Never give each table a fresh ledger to multiply the session limit.
#[derive(Default)]
pub(crate) struct SessionCacheBudget {
    live: u64,
}
#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<SessionCacheBudget>() == 8);
impl SessionCacheBudget {
    pub(crate) fn reserve(&mut self, bytes: u64) -> Result<bool, ResourceError> {
        traced!("cache.reserve", (bytes, self.live), {
            let next = self.live.checked_add(bytes).ok_or(ResourceError::Counter)?;
            if next > profile::CACHE_BYTES_PER_SESSION {
                return Ok(false);
            }
            self.live = next;
            Ok(true)
        })
    }
    pub(crate) fn release(&mut self, bytes: u64) -> Result<(), ResourceError> {
        traced!("cache.release", (bytes, self.live), {
            self.live = self
                .live
                .checked_sub(bytes)
                .ok_or(ResourceError::Invariant)?;
            Ok(())
        })
    }
}

/// Closed event slots. These observations never authorize semantic work.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub(crate) enum Event {
    DeclarationsInstalled,
    Inferences,
    ConversionSteps,
    Reductions,
    Allocations,
    TableLookups,
    EnvironmentLookups,
    MachineSteps,
    NormalizationCacheProbes,
    NormalizationCacheHits,
    NormalizationCacheInsertions,
}
#[cfg(feature = "introspection")]
impl Event {
    pub(crate) const ALL: [Self; 11] = [
        Self::DeclarationsInstalled,
        Self::Inferences,
        Self::ConversionSteps,
        Self::Reductions,
        Self::Allocations,
        Self::TableLookups,
        Self::EnvironmentLookups,
        Self::MachineSteps,
        Self::NormalizationCacheProbes,
        Self::NormalizationCacheHits,
        Self::NormalizationCacheInsertions,
    ];
    pub(crate) fn wire_name(self) -> &'static str {
        match self {
            Self::DeclarationsInstalled => "declarations_installed",
            Self::Inferences => "inferences",
            Self::ConversionSteps => "conversion_steps",
            Self::Reductions => "reductions",
            Self::Allocations => "allocations",
            Self::TableLookups => "table_lookups",
            Self::EnvironmentLookups => "environment_lookups",
            Self::MachineSteps => "machine_steps",
            Self::NormalizationCacheProbes => "normalization_cache_probes",
            Self::NormalizationCacheHits => "normalization_cache_hits",
            Self::NormalizationCacheInsertions => "normalization_cache_insertions",
        }
    }
}

/// Auxiliary accounting has no reference to the semantic ledger. No caller may
/// branch a semantic operation on auxiliary availability. It only selects detail.
#[derive(Default)]
#[cfg_attr(
    not(feature = "introspection"),
    allow(
        dead_code,
        reason = "No production instrumentation; component tests retain the empty diagnostics type"
    )
)]
pub(crate) struct Diagnostics {
    #[cfg(feature = "introspection")]
    state: Auxiliary,
}

#[cfg(feature = "introspection")]
#[derive(Default)]
struct Auxiliary {
    live: u64,
    work: u64,
    events: [u64; 11],
    unavailable: bool,
}

impl Diagnostics {
    /// Optional copying/rendering work is never charged to semantic fuel.
    /// Exhaustion is sticky for the whole input, including later bucket changes.
    #[cfg(feature = "introspection")]
    pub(crate) fn charge_work(&mut self, units: u64) -> bool {
        if self.state.unavailable {
            return false;
        }
        match self.state.work.checked_add(units) {
            Some(next) if next <= profile::DETAIL_WORK => {
                self.state.work = next;
                true
            }
            _ => {
                self.state.unavailable = true;
                false
            }
        }
    }

    /// Diagnostic vectors have flat destruction and already-charged capacity.
    /// The caller must discard retained detail after false, never stop checking.
    /// No semantic allocation helper, syntax store or event is touched here.
    #[cfg(feature = "introspection")]
    pub(crate) fn grow_vec<T>(&mut self, values: &mut Vec<T>, required: usize) -> bool {
        if self.state.unavailable {
            return false;
        }
        if required <= values.capacity() {
            return true;
        }
        let old = values.capacity();
        let sizes = old
            .checked_mul(2)
            .map(|n| n.max(required).max(8))
            .and_then(|capacity| {
                Some((
                    capacity,
                    u64::try_from(old.checked_mul(size_of::<T>())?).ok()?,
                    u64::try_from(capacity.checked_mul(size_of::<T>())?).ok()?,
                ))
            });
        let Some((capacity, old_bytes, new_bytes)) = sizes else {
            self.allocation_failed();
            return false;
        };
        let Some(work) = old_bytes.checked_add(1) else {
            self.allocation_failed();
            return false;
        };
        if !self.charge_work(work) || !self.reserve(new_bytes) {
            return false;
        }
        let allocation = { values.try_reserve_exact(capacity - values.len()) };
        if allocation.is_err() {
            self.release(new_bytes);
            self.allocation_failed();
            return false;
        }
        if values.capacity() != capacity {
            // An unsupported allocator layout disables detail; its owner drops
            // the vector. Never publish a snapshot with undercharged storage.
            self.allocation_failed();
            return false;
        }
        self.release(old_bytes);
        !self.state.unavailable
    }

    #[inline]
    #[cfg_attr(
        not(feature = "introspection"),
        allow(
            dead_code,
            reason = "No production instrumentation; component tests retain the empty diagnostics type"
        )
    )]
    pub(crate) fn event(&mut self, event: Event, count: u64) {
        #[cfg(feature = "introspection")]
        if !self.state.unavailable {
            if let Some(next) = self.state.events[event as usize].checked_add(count) {
                self.state.events[event as usize] = next;
            } else {
                self.state.unavailable = true;
            }
        }
        #[cfg(not(feature = "introspection"))]
        let _ = (event, count);
    }

    /// No partial counter snapshot may be emitted after any auxiliary failure.
    /// This owner represents one active bucket; the future row owner must carry
    /// availability across the whole input and account for every retained row.
    #[cfg(feature = "introspection")]
    pub(crate) fn events(&self) -> Option<&[u64; 11]> {
        (!self.state.unavailable).then_some(&self.state.events)
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn reserve(&mut self, bytes: u64) -> bool {
        if self.state.unavailable {
            return false;
        }
        match self.state.live.checked_add(bytes) {
            Some(next) if next <= profile::DIAGNOSTIC_LIVE_BYTES => {
                self.state.live = next;
                true
            }
            _ => {
                self.state.unavailable = true;
                false
            }
        }
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn release(&mut self, bytes: u64) {
        match self.state.live.checked_sub(bytes) {
            Some(next) => self.state.live = next,
            None => self.state.unavailable = true,
        }
    }

    #[cfg(feature = "introspection")]
    pub(crate) fn allocation_failed(&mut self) {
        self.state.unavailable = true;
    }
}

// Charged sizes (64-bit layout) of this module's stored types.
crate::resource::charged::charged! {
    (u32, u32, ReductionPath) => 12,
}

// Upper bound on the adaptive worker graph retention allowance.
pub(crate) const MAX_CAPTURE: u64 = 256 << 20;
