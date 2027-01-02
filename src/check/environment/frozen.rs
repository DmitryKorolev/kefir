//! Proof workers read monotone prefixes of the immutable original export.
//! Submission is provisional. All jobs must either check at their captured
//! frontiers or be replayed through the ordinary declaration checker.
use super::*;
use crate::check::environment::normalization::{Mode, Scope};
use crate::decode::primitive_decode::Decoder;
use crate::decode::primitive_decode::declarations::{Hint, Kind, Request};
use crate::resource::charged::{bytes, charged};
use crate::syntax::expressions::Expressions;
use crate::syntax::levels::{Levels, OriginalUniverseScope};

#[derive(Clone, Copy, PartialEq, Eq)]
struct Authorities {
    natural: natural::Certificate,
    native: native_natural::Certificate,
    predicates: predicates::Certificate,
    string: string::Certificate,
    finite: finite::Certificate,
    quotient: Option<quotient::Package>,
    annotation: [u32; 4],
    metadata: [usize; 2],
    epoch: u32,
}
impl Authorities {
    fn from(env: &Environment) -> Self {
        Self {
            natural: env.natural,
            native: env.native_natural,
            predicates: env.predicates,
            string: env.string,
            finite: env.finite,
            quotient: env.quotient,
            annotation: env.annotation_identity,
            epoch: env.epoch,
            metadata: [env.recursors.len(), env.rules.len()],
        }
    }
}
#[derive(Clone, Copy)]
struct Job {
    reflection: Option<std::num::NonZeroU32>,
    formed_by: Option<std::num::NonZeroU32>,
    ordinal: u64,
    mark: crate::syntax::expressions::Watermark,
    before: u32,
    expr_end: u32,
    scheduling_rows: u32,
    level_end: u32,
    name_end: u32,
    index_end: u32,
    labels: u32,
    hints: u32,
    authority: u32,
    universes: u32,
    name: NameId,
    ty: ExprId,
    body: ExprId,
}
type WorkerResult = (crate::resource::Snapshot, Vec<u32>, u64);
type WorkerHandle<'scope> = std::thread::ScopedJoinHandle<'scope, Option<()>>;
charged! {
    Job => 112,
    Authorities => 920,
    OriginalUniverseScope => 2064,
    WorkerResult => 56,
    WorkerHandle<'_> => 24,
}
impl Job {
    fn request<'a>(&self, source: &'a Environment) -> Option<Request<'a>> {
        let e = *source.entries.get(self.before as usize)?;
        let StoredKind::Ordinary(kind @ (Kind::Theorem | Kind::Definition)) = e.kind else {
            return None;
        };
        // The mark was computed before this exact declaration was installed.
        // Never substitute a result from a later visibility frontier.
        if e.raw_universe()
            || e.name != self.name
            || e.type_slot != self.ty.slot()
            || e.value != Some(self.body)
        {
            return None;
        }
        Some(Request {
            kind,
            name: e.name,
            parameters: view(&source.names, e.parameters).ok()?,
            ty: self.ty,
            value: e.value,
            all: view(&source.names, e.all).ok()?,
            safety: e.safety,
            hint: match e.payload {
                Payload::Constructor { .. }
                | Payload::Inductive { .. }
                | Payload::Recursor { .. } => return None,
                Payload::None => None,
                Payload::Opaque => Some(Hint::Opaque),
                Payload::Abbrev => Some(Hint::Abbrev),
                Payload::Regular(span) => Some(Hint::Regular(view(&source.hints, span).ok()?)),
            },
        })
    }
}
#[derive(Default)]
pub(crate) struct Pending {
    pub(super) prepare: bool,

    pub(super) scope_summary: crate::syntax::levels::OriginalScopeSummary,
    // Buckets select an earlier job. Reuse requires the full original type,
    // declaration kind and ordered universe parameters to match.
    statements: Vec<u32>,
    jobs: Vec<Job>,
    reflections: Vec<u32>,
    authorities: Vec<Authorities>,
    universes: Vec<OriginalUniverseScope>,
}
fn append<T: crate::resource::charged::Charged>(
    vec: &mut Vec<T>,
    value: T,
    b: &mut Budget,
) -> Result<(), ResourceError> {
    let len = vec.len().checked_add(1).ok_or(ResourceError::Counter)?;
    b.grow_vec(vec, len)?;
    vec.push(value);
    Ok(())
}
fn snapshot<T: crate::resource::charged::Charged + PartialEq>(
    vec: &mut Vec<T>,
    value: T,
    b: &mut Budget,
) -> Result<u32, ResourceError> {
    if vec.last() != Some(&value) {
        append(vec, value, b)?;
    }
    u32::try_from(vec.len() - 1).map_err(|_| ResourceError::Storage)
}
fn u32len(n: usize) -> Result<u32, ResourceError> {
    u32::try_from(n).map_err(|_| ResourceError::Storage)
}
// A very small body can ask the kernel to compute the answer to a
// decision procedure. Its input may live in much earlier definitions.
// A head name is only a scheduling hint. Every job still checks in full.
fn reflection(
    request: &Request<'_>,
    names: &Names,
    levels: &Levels,
    expressions: &Expressions,
    b: &mut Budget,
) -> Result<bool, ResourceError> {
    if request.kind != Kind::Theorem || !request.parameters.is_empty() {
        return Ok(false);
    }
    b.charge_work(4)?;
    let mut id = request.value.ok_or(ResourceError::Invariant)?;
    for _ in 0..3 {
        let Some((head, _)) = expressions.get(id, b)?.application_operands(b) else {
            return Ok(false);
        };
        id = head;
    }
    let crate::syntax::expressions::ExprKind::Constant(name, _) =
        expressions.get(id, b)?.kind(expressions, levels, b)?
    else {
        return Ok(false);
    };
    Ok(
        names.prefix_with_string(name, "of_decide_eq_true", b)? == Some(NameId::ANONYMOUS)
            || names.prefix_with_string(name, "of_decide_eq_false", b)? == Some(NameId::ANONYMOUS),
    )
}

// These tags exist only between the first join and reverse repair.
// Strict inequality keeps the last tagged slot distinct from DONE.
const RETRY: u32 = 1 << 31;
const DONE: u32 = u32::MAX;
fn retry_enabled(fast: bool, n: usize, count: usize) -> bool {
    fast && n >= 4 && count < RETRY as usize
}

fn retry_pairs(
    workers: &mut [WorkerResult],
    b: &mut Budget,
    run: impl Fn(usize, Budget) -> Option<WorkerResult> + Sync,
) -> Option<()> {
    let mut todo = workers
        .iter_mut()
        .flat_map(|(_, v, _)| v)
        .filter(|i| **i & RETRY != 0);
    while let Some(first) = todo.next() {
        let second = todo.next();
        let left = b.group_budget(2, 1)?;
        let index = (*first & !RETRY) as usize;
        let (a, other) = if let Some(slot) = second {
            let right = b.group_budget(2, 1)?;
            let j = (*slot & !RETRY) as usize;
            let task = &run;
            std::thread::scope(|scope| {
                let handle = std::thread::Builder::new()
                    .stack_size(kernel::CHECK_STACK)
                    .spawn_scoped(scope, move || {
                        super::jobs::worker_thread();
                        super::jobs::route("pair", None, None);
                        task(j, right)
                    })
                    .ok()?;
                super::jobs::route("pair", None, None);
                let a = run(index, left);
                let mark = super::jobs::begin();
                let c = handle.join().ok()??;
                super::jobs::wait(mark, "join");
                Some((a?, Some((slot, c))))
            })?
        } else {
            (run(index, left)?, None)
        };
        let mut peak = 0u64;
        for (slot, (snapshot, misses, visited)) in std::iter::once((first, a)).chain(other) {
            if visited != 1 {
                return None;
            }
            peak = peak.checked_add(snapshot.peak_live_capacity_bytes)?;
            b.charge_work(snapshot.work_charged).ok()?;
            let original = *slot & !RETRY;
            *slot = match misses.as_slice() {
                [] => DONE,
                [i] if *i == original => original,
                _ => return None,
            };
        }
        b.reserve(peak).ok()?;
        b.release(peak).ok()?;
    }
    for (_, v, _) in workers {
        v.retain(|i| *i != DONE);
    }
    Some(())
}

fn groups_per_thread(n: usize, passes: usize) -> usize {
    if n > 1 && passes >= 32 { 8 } else { 1 }
}

// At most n groups are live. Finished miss buffers are accounted for
// separately. Keep the n largest peaks independent of dispatch order.
// The thread handles have been dropped, so their reservation covers
// the heap (one u64 per handle). Never reorder source-indexed misses.
fn concurrent_peak(peaks: impl Iterator<Item = u64>, n: usize) -> Option<u64> {
    use std::cmp::Reverse;
    use std::collections::BinaryHeap;

    let mut largest = BinaryHeap::new();
    largest.try_reserve_exact(n).ok()?;
    for peak in peaks {
        if largest.len() < n {
            largest.push(Reverse(peak));
        } else if peak > largest.peek()?.0 {
            *largest.peek_mut()? = Reverse(peak);
        }
    }
    largest
        .into_iter()
        .try_fold(0u64, |sum, x| sum.checked_add(x.0))
}

fn passes_for(n: usize, rows: usize) -> usize {
    let mut passes = 2;
    while n > 1 && passes < 64 && rows / n / (2 * passes) >= 1 << 20 {
        passes *= 2;
    }
    passes
}

// Use paired forward and reverse passes. Reflecting a lane twice
// restores it, so the same mapping identifies the owner during repair.
fn reflect(pass: usize, lane: usize, n: usize) -> usize {
    if pass & 1 == 0 { lane } else { n - 1 - lane }
}

fn ranges(cuts: &[usize], lane: usize, n: usize) -> impl Iterator<Item = std::ops::Range<usize>> {
    (0..(cuts.len() - 1) / n).map(move |pass| {
        let part = pass * n + reflect(pass, lane, n);
        cuts[part]..cuts[part + 1]
    })
}

// Merge the lane's contiguous ranges with a sparse, strided list in
// source order. This keeps every worker's declaration frontier monotone.
fn assigned(
    ranges: impl IntoIterator<Item = std::ops::Range<usize>>,
    reflections: &[u32],
    lane: usize,
    workers: usize,
    is_reflection: impl Fn(usize) -> bool,
) -> impl Iterator<Item = usize> {
    let mut regular = ranges
        .into_iter()
        .flatten()
        .filter(move |&i| !is_reflection(i))
        .peekable();
    let mut extra = reflections
        .iter()
        .skip(lane)
        .step_by(workers)
        .map(|&i| i as usize)
        .peekable();
    std::iter::from_fn(move || {
        if extra
            .peek()
            .is_some_and(|&i| regular.peek().is_none_or(|&j| i < j))
        {
            extra.next()
        } else {
            regular.next()
        }
    })
}

impl Pending {
    // Physical expression ends increase with the source only in
    // streaming mode. A job ending earlier cannot see both roots.
    // This selects a candidate, never an authority for a proof.
    fn first_owner(
        &self,
        newest: u32,
        parameters: usize,
        b: &mut Budget,
    ) -> Result<Option<&Job>, ResourceError> {
        if self.jobs.last().is_none_or(|j| newest >= j.expr_end) {
            return Ok(None);
        }
        let search = u64::from(usize::BITS - self.jobs.len().leading_zeros()) + 2;
        if !b.work_quote_fits(search + 1 + parameters as u64)? {
            return Ok(None);
        }
        b.charge_work(search)?;
        let start = self.jobs.partition_point(|j| j.expr_end <= newest);
        self.jobs
            .get(start)
            .map(Some)
            .ok_or(ResourceError::Invariant)
    }

    pub(super) fn submit(
        &mut self,
        env: &Environment,
        work: &mut crate::decode::primitive_decode::ordinary_session::Working<'_>,
        expr_end: usize,
        ordinal: u64,
        request: &Request<'_>,
    ) -> Result<(), ResourceError> {
        let names = &*work.names;
        let levels = &*work.levels;
        let mark = work.expressions.watermark();
        let b = &mut *work.budget;
        if env.stage.is_some() || env.len() != env.entries.len() {
            return Err(ResourceError::Invariant);
        }
        if self.jobs.len() == 128 && self.statements.is_empty() {
            b.grow_vec(&mut self.statements, 65536)?;
            b.charge_work(65536)?;
            self.statements.resize(65536, 0);
        }
        let slot = (request.ty.slot().wrapping_mul(0x9e37_79b9) >> 16) as usize;
        // A dependency always points backwards. A later body may assume its
        // earlier formation only if the complete batch eventually checks.
        let body = request.value.ok_or(ResourceError::Invariant)?;
        let mut formed_by = None;
        let direct = self
            .statements
            .get(slot)
            .copied()
            .and_then(std::num::NonZeroU32::new);
        // Submission only queues safe singleton declarations. A matching
        // body shares the earlier mandatory job, never its verdict. Only
        // the direct statement bucket can supply a type-only dependency.
        for fallback in [false, true] {
            let older = if fallback {
                if work.expressions.is_renumbered() {
                    break;
                }
                let root = request.ty.slot().max(body.slot());
                let Some(first) = self.first_owner(root, request.parameters.len(), b)? else {
                    break;
                };
                if first.body != body {
                    break;
                }
                first
            } else {
                let Some(id) = direct else { continue };
                self.jobs
                    .get(id.get() as usize - 1)
                    .ok_or(ResourceError::Invariant)?
            };
            if older.ty != request.ty {
                continue;
            }
            let previous = older.request(env).ok_or(ResourceError::Invariant)?;
            b.charge_work(1 + request.parameters.len() as u64)?;
            if previous.kind == request.kind
                && previous.safety == Safety::Safe
                && previous.all == [previous.name]
                && previous.parameters == request.parameters
            {
                if older.body == body {
                    super::jobs::outcome("reused");
                    return Ok(());
                }
                formed_by = direct;
            }
        }
        b.charge_work(bytes::<Authorities>() as u64)?;
        let reflection = if reflection(request, names, levels, work.expressions, b)? {
            append(&mut self.reflections, u32len(self.jobs.len())?, b)?;
            std::num::NonZeroU32::new(u32len(self.reflections.len())?)
        } else {
            None
        };
        let authority = snapshot(&mut self.authorities, Authorities::from(env), b)?;
        let universes = if let Some(last) = self.jobs.last()
            && last.level_end as usize == levels.len()
        {
            // No new input level can have changed the scope. Pay for
            // testing the frontier, without charging the skipped copy.
            b.charge_work(1)?;
            last.universes
        } else {
            b.charge_work(bytes::<OriginalUniverseScope>() as u64)?;
            snapshot(&mut self.universes, levels.original_scope(), b)?
        };
        append(
            &mut self.jobs,
            Job {
                reflection,
                formed_by,
                mark,
                ordinal,
                before: u32len(env.len())?,
                expr_end: u32len(expr_end)?,
                scheduling_rows: u32len(work.expressions.scheduling_rows())?,
                level_end: u32len(levels.len())?,
                name_end: u32len(names.len())?,
                index_end: u32len(env.by_name.len())?,
                labels: u32len(env.names.len())?,
                hints: u32len(env.hints.len())?,
                authority,
                universes,
                name: request.name,
                ty: request.ty,
                body,
            },
            b,
        )?;
        if let Some(cell) = self.statements.get_mut(slot) {
            *cell = u32len(self.jobs.len())?;
        }
        super::jobs::outcome("deferred");
        super::jobs::event("enqueue", ordinal, self.jobs.len() as u64);
        Ok(())
    }
    fn allocation(&self) -> u64 {
        self.statements.capacity() as u64 * bytes::<u32>() as u64
            + self.reflections.capacity() as u64 * bytes::<u32>() as u64
            + self.jobs.capacity() as u64 * bytes::<Job>() as u64
            + self.authorities.capacity() as u64 * bytes::<Authorities>() as u64
            + self.universes.capacity() as u64 * bytes::<OriginalUniverseScope>() as u64
    }
    pub(super) fn ready(&self, team: usize, refill: bool) -> bool {
        self.jobs.len() / 2048 >= team && (!refill || self.jobs.len() >= 32768)
    }

    pub(super) fn launch(
        &mut self,
        source: &Environment,
        decoder: &mut Decoder,
        policy: crate::AxiomPolicy,
        n: usize,
        b: &mut Budget,
    ) -> Option<Early> {
        use crate::syntax::column::Column::Owned;
        #[cfg(feature = "introspection")]
        if !self.jobs.is_empty() {
            b.discard_detail();
        }
        let handle_bytes = bytes::<WorkerHandle<'_>>() as u64;
        b.reserve(handle_bytes).ok()?;
        let (mut frozen, mut local) = decoder.proof_copy(b)?;
        local.admitted_input(b.progress().input_bytes);
        let env = Environment {
            entries: Owned(local.copy_prefix(&source.entries)?),
            by_name: Owned(local.copy_prefix(&source.by_name)?),
            names: Owned(local.copy_prefix(&source.names)?),
            hints: Owned(local.copy_prefix(&source.hints)?),
            recursors: Owned(local.copy_prefix(&source.recursors)?),
            rules: Owned(local.copy_prefix(&source.rules)?),
            ..Environment::default()
        };
        let mut jobs = std::mem::take(self);
        self.scope_summary = std::mem::take(&mut jobs.scope_summary);

        let allocation = jobs.allocation().checked_add(handle_bytes)?;
        let handle = std::thread::Builder::new()
            .stack_size(kernel::CHECK_STACK)
            .spawn(move || {
                super::jobs::worker_thread();
                let anchor = 0u8;
                frozen.set_stack_base(&anchor);
                let verdict = jobs.verify_all(&env, &mut frozen, policy, n - 1, &mut local)?;
                verdict.then_some(local.snapshot())
            })
            .ok()?;
        Some(Early {
            handle: Some(handle),
            limits: Some(b.begin_overlap()),
            allocation,
        })
    }
    pub(super) fn verify(
        mut self,
        env: &Environment,
        decoder: &mut Decoder,
        policy: crate::AxiomPolicy,
        threads: usize,
        b: &mut Budget,
    ) -> bool {
        let summary = std::mem::take(&mut self.scope_summary);
        let bytes_held = summary.bytes();
        drop(summary);
        if b.release(bytes_held).is_err() {
            return false;
        }
        let allocation = self.allocation();
        let checked = self.verify_all(env, decoder, policy, threads, b);
        drop(self);
        b.release(allocation).is_ok() && checked == Some(true)
    }
    fn verify_all(
        &self,
        env: &Environment,
        decoder: &mut Decoder,
        policy: crate::AxiomPolicy,
        threads: usize,
        b: &mut Budget,
    ) -> Option<bool> {
        if self.jobs.is_empty() {
            return Some(true);
        }
        // Worker costs arrive as totals. Coordinator rows alone would
        // attribute the entire worker phase to the wrong bucket.
        #[cfg(feature = "introspection")]
        b.discard_detail();
        let n = if self.jobs.len() < 2048 {
            1
        } else {
            threads.min(self.jobs.len())
        };
        super::jobs::event("batch", self.jobs.len() as u64, n as u64);
        // Additional cuts are useful only on long histories. Keep
        // coarse ranges so one lane can reuse adjacent proof graphs.
        let rows = self.jobs.last()?.scheduling_rows as usize;
        let passes = passes_for(n, rows);
        let parts = n.checked_mul(passes)?;
        let cuts = parts.checked_add(1)?;
        // Budget all boundaries and the extra partition searches.
        if passes > 2 {
            let work = (passes - 2) * n * (1 + self.jobs.len().ilog2() as usize);
            b.charge_work(work as u64).ok()?;
        }
        // Reserve the control tables before splitting the remaining worker budgets.
        let factor = groups_per_thread(n, passes);
        let groups = n.checked_mul(factor)?;
        // Completed groups retain only their missed indices. grow_vec starts
        // at 8 and doubles; all groups together have at most jobs.len() misses.
        let held = if factor == 1 {
            0
        } else {
            self.jobs
                .len()
                .checked_mul(2)?
                .checked_add(groups.checked_mul(8)?)?
                .checked_mul(bytes::<u32>())?
        };
        let control = cuts
            .checked_mul(bytes::<usize>())?
            .checked_add(groups.checked_mul(bytes::<WorkerResult>())?)?
            .checked_add(n.checked_mul(bytes::<WorkerHandle<'_>>())?)?
            .checked_add(held)?;
        let control = u64::try_from(control).ok()?;
        b.reserve(control).ok()?;
        let result = self.verify_partition(env, decoder, policy, n, parts, b);
        b.release(control).ok()?;
        result
    }

    fn verify_partition(
        &self,
        env: &Environment,
        decoder: &mut Decoder,
        policy: crate::AxiomPolicy,
        n: usize,
        parts: usize,
        b: &mut Budget,
    ) -> Option<bool> {
        // Adjacent declarations share source subterms and often access the
        // same library entries. Partition contiguous ranges using both the
        // original expression frontier and the declaration ordinal.
        // Give each lane an early range and a late range. Each lane still
        // advances its declaration frontier monotonically in source order.
        let mut boundaries = Vec::new();
        boundaries.try_reserve_exact(parts + 1).ok()?;
        boundaries.resize(parts + 1, 0);
        let last = self.jobs.last()?;
        let cost = |j: &Job| u128::from(j.scheduling_rows) + u128::from(j.ordinal) * 32;
        let start = cost(self.jobs.first()?);
        let total = cost(last) - start;
        for (id, boundary) in boundaries[1..parts].iter_mut().enumerate() {
            let target = start + total * (id + 1) as u128 / parts as u128;
            *boundary = self.jobs.partition_point(|j| cost(j) < target);
        }
        boundaries[parts] = self.jobs.len();
        let factor = groups_per_thread(n, parts / n);
        let groups = n.checked_mul(factor)?;
        let mut workers = Vec::<WorkerResult>::new();
        workers.try_reserve_exact(groups).ok()?;
        workers.resize_with(groups, Default::default);
        let syntax = decoder.syntax();
        let boundaries = boundaries.as_slice();
        let retry = retry_enabled(b.fast, n, self.jobs.len());
        let slots = std::sync::Mutex::new(workers);
        let cursor = std::sync::atomic::AtomicUsize::new(0);
        let budget = &*b;
        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            handles.try_reserve_exact(n).ok()?;
            let mut complete = true;
            for _ in 0..n {
                let handle = std::thread::Builder::new()
                    .stack_size(kernel::CHECK_STACK)
                    .spawn_scoped(scope, || {
                        super::jobs::worker_thread();
                        loop {
                            let id = cursor.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if id >= groups {
                                break;
                            }
                            super::jobs::route("partition", None, Some(id));
                            let divisor = if factor == 1 {
                                1
                            } else if id < n {
                                2
                            } else {
                                2 * (factor as u64 - 1)
                            };
                            let local = budget.group_budget(n, divisor)?;
                            let refs: &[u32] = if id < n { &self.reflections } else { &[] };
                            let result = self.worker(
                                assigned(ranges(boundaries, id, groups), refs, id, n, |i| {
                                    self.jobs[i].reflection.is_some()
                                }),
                                env,
                                syntax,
                                local,
                                retry,
                                None,
                            )?;
                            *slots.lock().ok()?.get_mut(id)? = result;
                        }
                        Some(())
                    })
                    .ok();
                if let Some(handle) = handle {
                    handles.push(handle);
                } else {
                    complete = false;
                    break;
                }
            }
            for handle in handles {
                let mark = super::jobs::begin();
                complete &= handle.join().ok().flatten().is_some();
                super::jobs::wait(mark, "join");
            }
            complete.then_some(())
        })?;
        let mut workers = slots.into_inner().ok()?;
        let mut peaks = workers.iter().map(|(b, _, _)| b.peak_live_capacity_bytes);
        let peak = if factor == 1 {
            peaks.try_fold(0u64, u64::checked_add)?
        } else {
            concurrent_peak(peaks, n)?
        };
        let (mut work, mut missed) = (0u64, 0usize);
        if workers.iter().try_fold(0u64, |s, w| s.checked_add(w.2))? != self.jobs.len() as u64 {
            return None;
        }
        for (budget, indices, _) in workers.iter() {
            work = work.checked_add(budget.work_charged)?;
            missed += indices.len();
        }
        b.charge_work(work).ok()?;
        b.reserve(peak).ok()?;
        b.release(peak).ok()?;
        if missed == 0 {
            return Some(true);
        }
        let capacity = workers.iter().try_fold(0u64, |sum, (_, v, _)| {
            sum.checked_add(v.capacity() as u64 * bytes::<u32>() as u64)
        })?;
        b.reserve(capacity).ok()?;
        if retry {
            self.retry_storage(&mut workers, env, syntax, b)?;
        }
        let checked = b.progress().checked_declarations;
        let completed = self.repair(&mut workers, boundaries, n, env, decoder, policy, b);
        b.checked_declarations(checked);
        b.release(capacity).ok()?;
        completed
    }
    #[allow(clippy::too_many_arguments)]
    fn repair(
        &self,
        workers: &mut [WorkerResult],
        boundaries: &[usize],
        threads: usize,
        source: &Environment,
        decoder: &mut Decoder,
        policy: crate::AxiomPolicy,
        b: &mut Budget,
    ) -> Option<bool> {
        let mut env = Environment::default();
        let last_part = boundaries.len().saturating_sub(2);
        let mut part = last_part;
        let n = workers.len();
        let mut lane = reflect(part / n, part % n, n);
        for (index, job) in self.jobs.iter().enumerate().rev() {
            while part > 0 && index < boundaries[part] {
                part -= 1;
                lane = reflect(part / n, part % n, n);
            }
            // Published packets bypass reflection routing. Each list is
            // increasing and the reverse replay consumes the largest
            // remaining miss first. The final emptiness check remains
            // mandatory even if a job could not be located.
            let owner = if boundaries.is_empty() {
                let Some(id) = workers
                    .iter()
                    .position(|(_, v, _)| v.last().is_some_and(|&x| x as usize == index))
                else {
                    continue;
                };
                id
            } else {
                job.reflection
                    .map_or_else(|| lane, |slot| (slot.get() as usize - 1) % threads)
            };
            let last = &mut workers[owner].1;
            if last.last().copied() != Some(u32::try_from(index).ok()?) {
                continue;
            }
            last.pop();
            let authority = self.authorities.get(job.authority as usize)?;
            let universes = self.universes.get(job.universes as usize)?;
            // All workers have joined. Visit frontiers in reverse order.
            // The decoder rewinds, but no declaration table is modified.
            env.borrow_prefix(source, job, Some(authority), b).ok()?;
            decoder
                .restore_original_prefix(
                    job.mark,
                    job.name_end as usize,
                    job.level_end as usize,
                    universes,
                    b,
                )
                .ok()?;
            let request = job.request(source)?;
            let mark = super::jobs::begin();
            let verified = super::validation::State::verify_original_declaration(
                &env,
                &request,
                job.ordinal,
                decoder,
                b,
                policy,
            );
            super::jobs::attempt(
                mark,
                job.ordinal,
                "repair",
                match verified {
                    Some(true) => "checked",
                    Some(false) => "stopped",
                    None => "abandoned",
                },
            );
            if !verified? {
                return Some(false);
            }
        }
        env.retire(b).ok()?;
        Some(workers.iter().all(|(_, v, _)| v.is_empty()))
    }
    // A singleton worker owns the same immutable job and captures as
    // its first attempt. It borrows no graph or authority from its peer.
    fn retry_storage(
        &self,
        workers: &mut [WorkerResult],
        env: &Environment,
        syntax: (&Names, &Levels, &Expressions),
        b: &mut Budget,
    ) -> Option<()> {
        retry_pairs(workers, b, |index, local| {
            self.worker(std::iter::once(index), env, syntax, local, false, None)
        })
    }

    // The readback release peeks at the next index only on Linux.
    #[cfg_attr(not(target_os = "linux"), allow(clippy::while_let_on_iterator))]
    fn worker(
        &self,
        indices: impl Iterator<Item = usize>,
        source: &Environment,
        syntax: (&Names, &Levels, &Expressions),
        mut b: Budget,
        tag_storage: bool,
        parked: Option<(&mut Parked, u64)>,
    ) -> Option<(crate::resource::Snapshot, Vec<u32>, u64)> {
        let anchor = 0u8;
        let mut env = Environment::default();
        let mut levels = Levels::new(&mut b).ok()?;
        let mut last_universes = None;
        let mut last_authority = None;
        let mut retention = kernel::Retention::default();
        if let Some((state, _)) = parked.as_ref() {
            b.reserve(state.1).ok()?;
        }
        let mut parked = parked;
        let mut base = syntax.1.len();
        // Only a numeric gap. No padding rows. Stored graph IDs must
        // keep the exact same split across all subsequent input views.
        if let Some((state, _)) = parked.as_mut() {
            base = base.checked_next_power_of_two()?;
            if !b.fast {
                return None;
            }
            if base != state.2 {
                state.0.retire(&mut b).ok()?;
                state.2 = base;
            }
        }
        if let Some((state, _)) = parked.as_mut() {
            retention = std::mem::take(&mut state.0);
        }
        let mut lane = kernel::Lane::default();
        lane.set_stack_base(&anchor);
        let mut missed = Vec::new();
        let mut visited = 0u64;

        let mut indices = indices.peekable();
        #[cfg(target_os = "linux")]
        let mut first: Option<usize> = None;
        while let Some(index) = indices.next() {
            #[cfg(target_os = "linux")]
            let run_start = *first.get_or_insert(index);
            let job = &self.jobs[index];
            let authority = self.authorities.get(job.authority as usize)?;
            let universes = self.universes.get(job.universes as usize)?;
            let names = Names::try_from((syntax.0, job.name_end as usize)).ok()?;
            let change = (last_universes != Some(job.universes)).then_some(universes);
            // The private no-rule memo can still grow with the name index.
            // Retire the optional graph before retrying the same frontier.
            let mut previous_graph = retention.has_published_graph();
            loop {
                let advance = levels
                    .advance_with_base(job.level_end as usize, syntax.1, change, &mut b, base)
                    .and_then(|()| {
                        env.borrow_prefix(
                            source,
                            job,
                            (last_authority != Some(job.authority)).then_some(authority),
                            &mut b,
                        )
                    });
                match advance {
                    Ok(()) => break,
                    Err(ResourceError::Storage) if previous_graph => {
                        retention.retire(&mut b).ok()?;
                        previous_graph = false;
                    }
                    Err(_) => return None,
                }
            }
            last_universes = Some(job.universes);
            last_authority = Some(job.authority);
            let request = job.request(source)?;
            let scope = Scope {
                formation: None,
                parameters: request.parameters,
                before: env.len(),
                mode: Mode::Safe,
                expression_end: job.expr_end as usize,
                level_end: job.level_end as usize,
            };
            if job.formed_by.is_some_and(|v| v.get() as usize > index) {
                return None;
            }
            // Optional results from earlier jobs can exhaust this worker's
            // private allowance. Retry this exact declaration once with the
            // graph retired. The source, scope and remaining work are identical.
            let mut retry_cold = retention.has_published_graph();
            let mut tag = 0;
            let checked = loop {
                let mark = super::jobs::begin();
                let result = kernel::frozen_declaration(
                    &env,
                    &request,
                    &scope,
                    &names,
                    syntax.2,
                    &mut levels,
                    &mut b,
                    &mut retention,
                    &mut lane,
                    job.formed_by.is_some(),
                );
                // Upstream keeps generated levels until attempt rollback,
                // including on storage failure before a cold retry.
                finish_levels(&mut levels, job.level_end as usize, &mut b).ok()?;
                let storage = matches!(&result, Err(e) if *e == ResourceError::Storage.into());
                super::jobs::attempt(
                    mark,
                    job.ordinal,
                    "",
                    match &result {
                        Ok(true) => "checked",
                        Ok(false) => "deferred",
                        Err(_) if storage && retry_cold => "retry",
                        Err(_) if storage => "deferred",
                        Err(_) => "abandoned",
                    },
                );
                match result {
                    Ok(checked) => break checked,
                    Err(e) if e == ResourceError::Storage.into() && retry_cold => {
                        retention.retire(&mut b).ok()?;
                        retry_cold = false;
                    }
                    Err(e) if e == ResourceError::Storage.into() => {
                        if tag_storage {
                            tag = RETRY;
                        }
                        break false;
                    }
                    Err(_) => return None,
                }
            };
            visited += 1;
            if checked {
                retention.take_checked_judgment();
                retention.publish();
            } else {
                retention.retire(&mut b).ok()?;
                append(&mut missed, u32::try_from(index).ok()? | tag, &mut b).ok()?;
            }
            // Release at the end of each contiguous run: reflection jobs
            // owned by other workers break this worker's index sequence.
            #[cfg(target_os = "linux")]
            {
                if indices.peek() != Some(&(index + 1)) || index + 1 - run_start == 256 {
                    let start = if run_start == 0 {
                        0
                    } else {
                        self.jobs[run_start - 1].scheduling_rows
                    };
                    syntax.2.forget_readback(start, job.scheduling_rows);
                    first = None;
                }
            }
        }
        if let Some((state, allowance)) = parked {
            state.1 = retention.park(&mut b, allowance)?;
            state.0 = retention;
        } else {
            retention.retire(&mut b).ok()?;
        }
        Some((b.snapshot(), missed, visited))
    }
}
// The upstream evaluator owns generated levels until session rollback.
// The retained graph owns a separate snapshot. Restore the original
// frontier after both completion and miss before publishing either.
fn finish_levels(
    levels: &mut Levels,
    end: usize,
    budget: &mut Budget,
) -> Result<(), ResourceError> {
    levels.discard_since(end, budget)
}

impl<'source> Environment<'source> {
    // The scope joins all workers before the decoder can rewind any
    // table. A canonical slot may have been filled by a later job, so
    // readers must also check the encoded declaration against before.
    fn borrow_prefix(
        &mut self,
        source: &'source Self,
        job: &Job,
        changed: Option<&Authorities>,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        let words = (job.index_end as usize).div_ceil(64);
        b.grow_vec(&mut self.no_rule, words)?;
        self.no_rule.resize_with(words, Default::default);
        self.entries = source.entries.prefix(job.before as usize)?;
        self.by_name = source.by_name.prefix(job.index_end as usize)?;
        self.names = source.names.prefix(job.labels as usize)?;
        self.hints = source.hints.prefix(job.hints as usize)?;
        // Reuse the worker's scalar certificates while the captured
        // authority version (including both metadata ends) is unchanged.
        if let Some(a) = changed {
            let [recursors, rules] = a.metadata;
            self.recursors = source.recursors.prefix(recursors)?;
            self.rules = source.rules.prefix(rules)?;
            self.install_authorities(job, a);
        } else {
            self.committed = job.before;
        }
        Ok(())
    }
    fn install_authorities(&mut self, job: &Job, a: &Authorities) {
        self.natural = a.natural;
        self.native_natural = a.native;
        self.string = a.string;
        self.predicates = a.predicates;
        self.finite = a.finite;
        self.quotient = a.quotient;
        self.annotation_identity = a.annotation;
        self.epoch = a.epoch;
        self.committed = job.before;
    }
}

pub(super) struct Early {
    handle: Option<std::thread::JoinHandle<Option<crate::resource::Snapshot>>>,
    limits: Option<crate::resource::ConcurrentLimits>,
    allocation: u64,
}
impl Early {
    pub(super) fn finish(mut self, b: &mut Budget) -> Option<()> {
        let mark = super::jobs::begin();
        let snapshot = self.handle.take()?.join().ok().flatten();
        super::jobs::wait(mark, "join");
        b.end_overlap(self.limits.take()?, snapshot)?;
        b.release(self.allocation).ok()
    }
}
impl Drop for Early {
    fn drop(&mut self) {
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}

// Every transfer owns a separate metadata snapshot.
// The decoder shares only sealed expression rows with the producer.
struct Published {
    jobs: Pending,
    env: Environment<'static>,
    frozen: Decoder,
    budget: Budget,
    held: u64,
}

pub(super) struct Pipeline {
    team: Team,
    packets: std::collections::VecDeque<Packet>,
    policy: crate::AxiomPolicy,
    limits: Option<crate::resource::ConcurrentLimits>,
    account: Budget,
    pending: usize,
    previous: u64,
    peaks: Vec<u64>,
    controls: u64,
}

impl Pending {
    pub(super) fn packet_ready(&self, active: bool) -> bool {
        self.jobs.len() >= if active { 16384 } else { 1024 }
    }
}

impl Environment<'static> {
    // The view belongs to this export alone. Only committed rows
    // survive between views. Staged signatures may be rolled back and
    // must never enter the reusable prefix. No worker mutates these rows.
    fn extend_view(&mut self, source: &Environment, names: &Names, b: &mut Budget) -> Option<()> {
        fn extend<T: Copy + crate::resource::charged::Charged>(
            out: &mut Vec<T>,
            src: &[T],
            b: &mut Budget,
        ) -> Option<()> {
            let suffix = src.get(out.len()..)?;
            b.charge_work(suffix.len() as u64).ok()?;
            b.grow_vec(out, src.len()).ok()?;
            out.extend_from_slice(suffix);
            Some(())
        }
        if source.entries.len() != source.len() {
            return None;
        }
        b.reserve(self.capacity()).ok()?;
        let prior = self.entries.len();
        let index = self.by_name.owned().ok()?;
        if prior == 0 {
            extend(index, &source.by_name, b)?;
        } else {
            // Unlike the columns, existing name slots can change from
            // absent to present. Replay inserts at the canonical key,
            // checking both the source owner and the old empty slot.
            let len = source.by_name.len();
            b.charge_work(len.checked_sub(index.len())? as u64).ok()?;
            b.grow_vec(index, len).ok()?;
            index.resize(len, 0);
            for (offset, entry) in source.entries.get(prior..)?.iter().enumerate() {
                let key = names.summary(entry.name, b).ok()?.canonical as usize;
                let value = u32::try_from(prior + offset + 1).ok()?;
                if *source.by_name.get(key)? != value || *index.get(key)? != 0 {
                    return None;
                }
                index[key] = value;
            }
        }
        extend(self.entries.owned().ok()?, &source.entries, b)?;
        extend(self.names.owned().ok()?, &source.names, b)?;
        extend(self.hints.owned().ok()?, &source.hints, b)?;
        extend(self.recursors.owned().ok()?, &source.recursors, b)?;
        extend(self.rules.owned().ok()?, &source.rules, b)?;
        Some(())
    }
}

impl Pipeline {
    pub(super) fn start(b: &mut Budget, policy: crate::AxiomPolicy, n: usize) -> Option<Self> {
        let lanes = n.checked_sub(1)?;
        let help = n == 4;
        let groups = lanes + usize::from(help);
        // Two packet headers plus their result tables, the peak vector
        // and heap, parked group headers, handles and channel controls.
        // Fixed logical overhead covers both one-slot channels per lane.
        // Logical charges must stay identical with introspection enabled.
        const VIEW: usize = 64 << 10;
        const LANE: usize = 8 << 10;
        const _: () = assert!(size_of::<(Published, Ready)>() + 256 <= VIEW);
        const _: () = assert!(size_of::<Group>() + 2 * size_of::<WorkerResult>() + 4096 <= LANE);
        let controls = u64::try_from((2 * VIEW).checked_add(groups.checked_mul(LANE)?)?).ok()?;
        b.reserve(controls).ok()?;
        let mut peaks = Vec::new();
        peaks.try_reserve_exact(groups).ok()?;
        let mut packets = std::collections::VecDeque::new();
        packets.try_reserve_exact(2).ok()?;
        let team = Team::new(lanes, help)?;
        let account = b.worker_budget(2)?;
        #[cfg(feature = "introspection")]
        b.discard_detail();
        Some(Self {
            team,
            policy,
            packets,
            peaks,
            controls,
            limits: Some(b.begin_overlap()),
            account,
            pending: 0,
            previous: 0,
        })
    }

    fn collect(&mut self, b: &mut Budget) -> Option<Environment<'static>> {
        let policy = self.policy;
        let packet = self.packets.pop_front()?;
        if self.team.help {
            packet.1.drain(&packet.0)?;
        }
        let (mut view, mut results) = self.team.collect(packet)?;
        let lanes = results.len();
        if lanes != self.team.groups.len() {
            return None;
        }
        let anchor = 0u8;
        view.frozen.set_stack_base(&anchor);
        let mut count = 0;
        let mut cap = 0u64;
        for (snapshot, misses, visited) in &results {
            view.budget.charge_work(snapshot.work_charged).ok()?;
            count += visited;
            cap += misses.capacity() as u64 * 4;
        }
        if count != view.jobs.jobs.len() as u64 {
            return None;
        }
        // A group owns exactly one graph, including while parked.
        // Adjacent packets may run at once, but their visits to a
        // particular group are exclusive. Keep the largest lanes peaks
        // across both. Miss buffers survive the workers and are separately
        // reserved in the metadata budget through any ordinary repair.
        let peaks = results.iter().map(|r| r.0.peak_live_capacity_bytes);
        let concurrent = concurrent_peak(peaks.clone().chain(self.peaks.iter().copied()), lanes)?;
        self.peaks.clear();
        self.peaks.extend(peaks);
        if results.iter().any(|r| !r.1.is_empty()) {
            view.budget.reserve(cap).ok()?;
            if !view.jobs.repair(
                &mut results,
                // Published slices keep reflections in place. Resolve misses
                // by recorded owner, never by the static reflection schedule.
                &[],
                lanes,
                &view.env,
                &mut view.frozen,
                policy,
                &mut view.budget,
            )? {
                return None;
            }
            view.budget.release(cap).ok()?;
        }
        drop(results);
        let done = (view.budget.snapshot(), view.held);
        // The producer can replace this lease only after receipt.
        let recycled = std::mem::take(&mut view.env);
        drop(view);
        let (snapshot, held) = done;
        self.pending = self.pending.checked_sub(1)?;
        b.release(held).ok()?;
        self.account.charge_work(snapshot.work_charged).ok()?;
        // Only consecutive publications can coexist. Count both peaks,
        // including queued metadata even when the first completed early.
        let peak = snapshot
            .peak_live_capacity_bytes
            .checked_add(self.previous)?
            .checked_add(concurrent)?;
        self.account.reserve(peak).ok()?;
        self.account.release(peak).ok()?;
        self.previous = snapshot.peak_live_capacity_bytes;
        Some(recycled)
    }

    pub(super) fn publish(
        &mut self,
        pending: &mut Pending,
        source: &Environment,
        decoder: &mut Decoder,
        b: &mut Budget,
        tail: bool,
    ) -> Option<()> {
        if pending.jobs.is_empty() {
            return Some(());
        }
        let mut env = if self.pending == 2 {
            self.collect(b)?
        } else {
            Environment::default()
        };
        let (frozen, mut budget) =
            decoder.copy_for_workers(&mut self.account, self.team.cursor.is_some())?;
        budget.admitted_input(b.progress().input_bytes);
        env.extend_view(source, decoder.syntax().0, &mut budget)?;
        let mut jobs = std::mem::take(pending);
        pending.scope_summary = std::mem::take(&mut jobs.scope_summary);

        pending.prepare = self.team.cursor.is_some();
        if pending.prepare {
            let summary = std::mem::take(&mut pending.scope_summary);
            let bytes = summary.bytes();
            drop(summary);
            b.release(bytes).ok()?;
        }
        let held = jobs.allocation();
        let packet = self.team.issue(Published {
            jobs,
            env,
            frozen,
            budget,
            held,
        })?;
        if tail && self.team.cursor.is_none() {
            packet.1.drain(&packet.0)?;
        }
        self.packets.push_back(packet);
        self.pending += 1;
        Some(())
    }

    pub(super) fn finish(mut self, b: &mut Budget) -> Option<()> {
        while self.pending != 0 {
            self.collect(b)?;
        }
        self.team.close()?;
        b.end_overlap(self.limits.take()?, Some(self.account.snapshot()))?;
        let controls = self.controls;
        drop(self);
        b.release(controls).ok()
    }
}

type Parked = (kernel::Retention, u64, usize);
type Packet = std::sync::Arc<(Published, Ready)>;

type Groups = std::sync::Arc<[Group]>;
#[derive(Default)]
struct Group {
    generation: std::sync::atomic::AtomicUsize,
    parked: std::sync::Mutex<Parked>,
}
impl Group {
    // A future visitor cannot temporarily own a previous generation's
    // lock and make its last eligible worker skip the group. The lane
    // completing g also receives g+1 in FIFO order. A failed claimant
    // leaves the group unavailable and cannot send a success receipt.
    fn claim(&self, generation: usize) -> bool {
        use std::sync::atomic::Ordering;
        generation != usize::MAX
            && self
                .generation
                .compare_exchange(generation, usize::MAX, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
    }
    fn advance(&self, generation: usize) {
        self.generation
            .store(generation + 1, std::sync::atomic::Ordering::Release);
    }
}
struct Ready {
    results: std::sync::Mutex<Vec<WorkerResult>>,
    groups: Groups,
    generation: usize,
    guided: bool,
    prepared: std::sync::Mutex<Option<crate::resource::Snapshot>>,
}

impl Ready {
    fn range(&self, group: usize, count: usize) -> impl Iterator<Item = usize> {
        let width = self.groups.len();
        let initial = count.div_ceil(width.saturating_mul(2)).max(1);
        let minimum = initial.div_ceil(8);
        let stripes = (count / width / 256).max(1) * width;
        let edge = move |i: usize| (i as u128 * count as u128 / stripes as u128) as usize;
        let mut offset = 0;
        let mut part = 0;
        let start_group = if self.guided {
            (group + width - self.generation % width) % width
        } else {
            group
        };
        std::iter::from_fn(move || {
            if self.guided {
                if offset == count {
                    return None;
                }
                let start = offset;
                let remaining = count - start;
                offset += remaining
                    .div_ceil(width)
                    .clamp(minimum, initial)
                    .min(remaining);
                Some(start..offset)
            } else if part < stripes {
                let start = edge(part);
                part += 1;
                Some(start..edge(part))
            } else {
                None
            }
        })
        .skip(start_group)
        .step_by(width)
        .flatten()
    }

    // Only the lock holder may use a group's history. A later view
    // can take it only after the preceding view has committed the
    // complete range. Failed workers make collection fail closed.
    fn drain(&self, view: &Published) -> Option<()> {
        for (id, group) in self.groups.iter().enumerate() {
            if !group.claim(self.generation) {
                continue;
            }
            self.run_group(view, id)?;
        }
        Some(())
    }
    fn run_group(&self, view: &Published, id: usize) -> Option<()> {
        let group = self.groups.get(id)?;
        super::jobs::event("claim", self.generation as u64, id as u64);
        super::jobs::route("published", Some(self.generation), Some(id));
        let mark = super::jobs::begin();
        let mut slot = group.parked.lock().ok()?;
        super::jobs::wait(mark, "group");
        let local = view.budget.group_budget(self.groups.len(), 1)?;
        let result = view.jobs.worker(
            self.range(id, view.jobs.jobs.len()),
            &view.env,
            view.frozen.syntax(),
            local,
            false,
            Some((
                &mut slot,
                if self.guided {
                    crate::resource::profile::CACHE_BYTES_PER_SESSION / self.groups.len() as u64
                } else {
                    u64::MAX
                },
            )),
        )?;
        drop(slot);
        self.results.lock().ok()?.push(result);
        group.advance(self.generation);
        super::jobs::event("release", self.generation as u64, id as u64);
        Some(())
    }
}
mod cursor;
fn prepare(
    packet: &Packet,
    summary: &mut crate::syntax::levels::OriginalScopeSummary,
) -> Option<()> {
    let view = &packet.0;
    let mut local = view.budget.group_budget(packet.1.groups.len(), 1)?;
    local.reserve(summary.bytes()).ok()?;
    let (names, levels, exprs) = view.frozen.syntax();
    for job in &view.jobs.jobs {
        let request = job.request(&view.env)?;
        exprs
            .check_original_coverage(
                levels,
                names,
                request.parameters,
                &[job.ty, job.body],
                &mut local,
                Some(&mut *summary),
            )
            .ok()?;
    }
    *packet.1.prepared.lock().ok()? = Some(local.snapshot());
    Some(())
}
struct Team {
    cursor: Option<std::sync::Arc<cursor::Cursor>>,
    help: bool,
    groups: Groups,
    generation: usize,
    lanes: Vec<(
        std::sync::mpsc::SyncSender<Packet>,
        std::sync::mpsc::Receiver<()>,
    )>,
    joins: Vec<std::thread::JoinHandle<Option<()>>>,
}
impl Drop for Team {
    fn drop(&mut self) {
        if let Some(c) = &self.cursor {
            c.close();
        }
        self.lanes.clear();
        for join in self.joins.drain(..) {
            let _ = join.join();
        }
    }
}
impl Team {
    fn new(n: usize, help: bool) -> Option<Self> {
        use std::sync::mpsc::sync_channel;
        let mut team = Team {
            cursor: (n == 7).then(Default::default),
            help,
            groups: (0..n + usize::from(help))
                .map(|_| Group::default())
                .collect(),
            generation: 0,
            lanes: vec![],
            joins: vec![],
        };

        team.lanes.try_reserve_exact(n).ok()?;
        team.joins.try_reserve_exact(n).ok()?;
        for _ in 0..n {
            if let Some(c) = team.cursor.clone() {
                team.joins.push(
                    std::thread::Builder::new()
                        .stack_size(kernel::CHECK_STACK)
                        .spawn(move || {
                            super::jobs::worker_thread();
                            c.run()
                        })
                        .ok()?,
                );
                continue;
            }
            let (send, input) = sync_channel::<Packet>(1);
            let (reply, out) = sync_channel(1);
            team.joins.push(
                std::thread::Builder::new()
                    .stack_size(kernel::CHECK_STACK)
                    .spawn(move || {
                        super::jobs::worker_thread();

                        loop {
                            let mark = super::jobs::begin();
                            let Ok(packet) = input.recv() else { break };
                            super::jobs::wait(mark, "packet");

                            packet.1.drain(&packet.0)?;
                            drop(packet);
                            let mark = super::jobs::begin();
                            reply.send(()).ok()?;
                            super::jobs::wait(mark, "reply");
                        }
                        Some(())
                    })
                    .ok()?,
            );
            team.lanes.push((send, out));
        }
        Some(team)
    }
    fn close(&mut self) -> Option<()> {
        if let Some(c) = &self.cursor {
            c.close();
        }
        self.lanes.clear();
        while let Some(h) = self.joins.pop() {
            h.join().ok()??;
        }
        Some(())
    }
    fn issue(&mut self, view: Published) -> Option<Packet> {
        let mut results = Vec::new();
        results.try_reserve_exact(self.groups.len()).ok()?;
        let ready = Ready {
            results: std::sync::Mutex::new(results),
            groups: self.groups.clone(),
            generation: self.generation,
            guided: self.help,
            prepared: Default::default(),
        };
        self.generation = self.generation.checked_add(1)?;
        let packet = std::sync::Arc::new((view, ready));
        super::jobs::event(
            "dispatch",
            packet.1.generation as u64,
            packet.0.jobs.jobs.len() as u64,
        );
        if let Some(c) = &self.cursor {
            c.extend(packet.clone())?;
        }
        for (tx, _) in &self.lanes {
            let mark = super::jobs::begin();
            tx.send(packet.clone()).ok()?;
            super::jobs::wait(mark, "send");
        }
        Some(packet)
    }
    fn collect(&self, packet: Packet) -> Option<(Published, Vec<WorkerResult>)> {
        if let Some(c) = &self.cursor {
            let mark = super::jobs::begin();
            c.collect(packet.1.generation)?;
            super::jobs::wait(mark, "result");
        }
        for (_, rx) in &self.lanes {
            let mark = super::jobs::begin();
            rx.recv().ok()?;
            super::jobs::wait(mark, "result");
        }
        let (mut view, ready) = std::sync::Arc::try_unwrap(packet).ok()?;
        if view.jobs.prepare {
            let cost = ready.prepared.into_inner().ok()??;
            view.budget.charge_work(cost.work_charged).ok()?;
            view.budget.reserve(cost.peak_live_capacity_bytes).ok()?;
        }
        Some((view, ready.results.into_inner().ok()?))
    }
}
