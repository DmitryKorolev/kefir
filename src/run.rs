//! Single-use public reader/report owner. Unwinding is caught only by the CLI.
#[cfg(windows)]
mod windows;

use crate::{
    Outcome, candidate_identity,
    check::environment::validation::stream,
    decode::primitive_decode::Decoder,
    report::failure_envelope::{Detail, Envelope, Frozen, Identities, Location},
    report::report_storage::{self, Storage},
    resource::{
        Budget,
        failure::{FailureOutcome, FailureReport},
    },
};
use std::io::{Read, Write};

/// Smallest input that `check_file` pre-scans.
#[cfg(target_os = "linux")]
const PRESCAN_MIN_BYTES: u64 = 640 << 20;

/// Whether production pre-scans a regular file of `bytes` bytes.
#[cfg(target_os = "linux")]
fn prescan_selected(bytes: u64) -> bool {
    bytes >= PRESCAN_MIN_BYTES
}

/// Where release puts its private backing file: the temporary directory.
fn release_directory() -> std::path::PathBuf {
    std::env::temp_dir()
}

/// A renumbered decode contradicted its pre-scan hint: nothing was
/// published, and the input must be checked again in streaming mode.
struct Restart;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Ready,
    Checking,
    Finished,
}
/// Input configuration errors identified by the thin CLI or in-process caller.
#[derive(Clone, Copy)]
pub enum InputError {
    Arguments,
    Io,
}
/// Which declared assumptions a single-use run may attempt to admit.
/// This never authorizes native execution or bypasses declaration validation.
/// Record the selected policy alongside the run; reports contain the complete
/// admitted assumption set, but do not attest the configuration.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AxiomPolicy {
    /// Decline exact `_native` string components. This is a name convention,
    /// not a provenance guarantee or a restriction on `sorryAx`.
    #[default]
    ExcludeNativeMarked,
    /// Check every declared axiom ordinarily and report it as an assumption.
    AllowAllDeclaredAxioms,
}
/// One input, one immutable resource profile and at most one report attempt.
/// A panic propagates to the caller; discard semantic state and call report_panic
/// only from the caller's unwind boundary. Never resume checking after a panic.
pub struct Run {
    budget: Budget,
    buffers: Result<Storage, report_storage::Failure>,
    phase: Phase,
    requested: bool,
    axiom_policy: AxiomPolicy,
    release: bool,
    malformed_literal: bool,
}
impl Run {
    fn identities() -> Identities {
        let identities = candidate_identity::CANDIDATE_IDENTITIES;
        Identities(identities)
    }
    fn selected_identities(&self) -> Identities {
        let mut ids = Self::identities();
        let limit = self.budget.storage_limit();
        let base = crate::resource::profile::MANAGED_LIVE_BYTES;
        if self.budget.fast || limit != base {
            use crate::identity::sha256::{Sha256, hex};
            let mut h = Sha256::new();
            // Fixed length, well below SHA-256's message length bound.
            h.update(b"kefir-memory-v1").unwrap();
            h.update(&hex(&ids.0[2])).unwrap();
            h.update(&[u8::from(self.budget.fast)]).unwrap();
            h.update(&limit.to_le_bytes()).unwrap();
            ids.0[2] = h.finish().unwrap();
        }
        ids
    }
    /// Select the original retention policy and enable Linux file pre-scanning.
    pub fn with_low_memory(mut self) -> Self {
        self.budget.fast = false;
        self
    }
    /// Limit charged storage including worker state and report buffers.
    /// This is a capacity limit, not an RSS limit. Configure before checking.
    pub fn with_max_checker_memory(mut self, bytes: u64) -> Result<Self, InputError> {
        if self.phase != Phase::Ready || !(2 << 20..=Self::max_memory()).contains(&bytes) {
            return Err(InputError::Arguments);
        }
        self.budget.set_storage_limit(bytes);
        Ok(self)
    }
    const fn max_memory() -> u64 {
        if cfg!(target_family = "wasm") {
            4u64 << 30
        } else {
            crate::resource::profile::MANAGED_LIVE_BYTES
        }
    }
    /// Reserve report buffers before opening/reading input. A failed bootstrap is
    /// retained for reporting; bootstrap_error must be checked before CLI file IO.
    pub fn new(declarations: bool) -> Self {
        Self::new_with_axiom_policy(declarations, AxiomPolicy::ExcludeNativeMarked)
    }
    /// Construct a run with an explicit, immutable assumption-admission policy.
    /// Validation and complete assumption reporting are mandatory in both modes.
    pub fn new_with_axiom_policy(declarations: bool, axiom_policy: AxiomPolicy) -> Self {
        let mut budget = Budget::new();
        budget.fast = !cfg!(target_family = "wasm");
        budget.set_storage_limit(budget.storage_limit().min(Self::max_memory()));
        let buffers = Storage::bootstrap(&mut budget);
        Self {
            budget,
            buffers,
            phase: Phase::Ready,
            requested: declarations,
            axiom_policy,
            release: false,
            malformed_literal: false,
        }
    }
    /// Opt in to releasing checked proof rows in `check_file`.
    ///
    /// Release keeps each checked theorem's proof rows in a private file in
    /// the temporary directory instead of in memory, which lowers peak memory
    /// on large inputs; ids, charges and results are the same with and
    /// without it. The cost is how storage failures end the run. A failed
    /// write to the file is found before publishing and reported as an
    /// internal failure. A proof row that cannot be read back raises SIGBUS,
    /// whose default action terminates the whole process before `check_file`
    /// returns an outcome or publishes a report; kefir installs no handler. An
    /// embedding that cannot accept that should not opt in. The CLI opts in.
    pub fn with_proof_row_release(mut self) -> Self {
        self.release = true;
        self
    }
    /// Whether `check_file` may release checked proof rows.
    pub fn releases_proof_rows(&self) -> bool {
        self.release
    }
    /// Binary bridge for the optional exit policy. Only a successfully
    /// reported terminal input error can set this bit.
    #[doc(hidden)]
    pub fn malformed_literal(&self) -> bool {
        self.malformed_literal
    }
    fn detail(&self) -> Detail {
        if cfg!(feature = "introspection") && self.requested {
            Detail::Unavailable
        } else {
            Detail::NotRequested
        }
    }
    fn frozen(&self) -> Frozen {
        let p = self.budget.progress();
        let b = self.budget.snapshot();
        Frozen {
            checked_declarations: p.checked_declarations,
            input_bytes: p.input_bytes,
            records: p.records,
            work_charged: b.work_charged,
            peak_live_capacity_bytes: b.peak_live_capacity_bytes,
        }
    }
    fn emit(
        &mut self,
        failure: FailureReport,
        location: Option<Location>,
        kind: Option<&str>,
        output: &mut impl Write,
    ) -> Outcome {
        self.phase = Phase::Finished;
        let envelope = Envelope {
            failure,
            identities: Some(self.selected_identities()),
            frozen: self.frozen(),
            detail: self.detail(),
            declaration_kind: kind,
            location,
        };
        let result = match &mut self.buffers {
            Ok(storage) => storage.publish_failure(&envelope, Some(&mut self.budget), output),
            Err(bootstrap) => {
                report_storage::attempt(bootstrap.emergency.as_mut(), &envelope, output)
                    .map(|_| failure.outcome)
            }
        };
        match result {
            Ok(FailureOutcome::Decline) => Outcome::Decline,
            Ok(FailureOutcome::InputError) => Outcome::InputError,
            _ => Outcome::InternalError,
        }
    }
    /// Report a retained bootstrap failure without touching input.
    pub fn bootstrap_error(&mut self, output: &mut impl Write) -> Option<Outcome> {
        if self.phase != Phase::Ready {
            return Some(Outcome::InternalError);
        }
        let error = self.buffers.as_ref().err()?.cause;
        Some(self.emit(error.failure_report(), None, None, output))
    }
    /// Terminal configuration error; an observed internal bootstrap failure wins.
    pub fn input_error(&mut self, error: InputError, output: &mut impl Write) -> Outcome {
        if self.phase != Phase::Ready {
            return Outcome::InternalError;
        }
        let mut failure = FailureReport {
            outcome: FailureOutcome::InputError,
            code: match error {
                InputError::Arguments => "input.arguments",
                InputError::Io => "input.io",
            },
        };
        if let Err(bootstrap) = &self.buffers {
            let report = bootstrap.cause.failure_report();
            if report.outcome == FailureOutcome::InternalError {
                failure = report;
            }
        }
        self.emit(failure, None, None, output)
    }
    /// Read and check the supplied lean4export stream, then publish one report.
    /// Missing support declines. Duplicate-name rejection requires supported EOF.
    ///
    /// Checking runs on one scoped thread with a large reserved stack (pages
    /// are committed only on use): the value kernel recurses
    /// natively and declines before it reaches that thread's stack limit. A
    /// panic on the checking thread resumes on the caller's; a thread that
    /// cannot be created is an internal allocation failure.
    pub fn check(
        &mut self,
        reader: &mut (impl Read + Send),
        output: &mut (impl Write + Send),
    ) -> Outcome {
        // Unit tests check inline: they drive the run through thread-local
        // switches and counters, and their harness threads already have large
        // stacks. Integration tests and production take the thread.
        // wasm32-wasip1 has no threads: check on the calling thread,
        // whose linear-memory stack is sized at link time to CHECK_STACK.
        #[cfg(target_family = "wasm")]
        {
            return self.check_streaming(reader, output);
        }
        #[cfg(not(target_family = "wasm"))]
        self.on_check_thread(output, move |this, output| {
            this.check_streaming(reader, output)
        })
    }

    /// Read and check a lean4export file, then publish one report.
    ///
    /// On Linux, a regular file of at least 640 MiB is first pre-scanned and
    /// then checked with renumbered expression ids. Proof rows stay
    /// in memory unless the run opted in with `with_proof_row_release`; then
    /// each checked theorem's proof rows are released when the temporary
    /// directory (`std::env::temp_dir`) is disk-backed. Native regular files of at least 8 MiB
    /// can use proof workers with or without renumbering. The CPU
    /// allowance limits the team and can affect resource charges. If the renumbered
    /// decode contradicts its pre-scan (for example, the file changed), every
    /// result is discarded and the file is checked again from its start in
    /// streaming mode; nothing is published before. Verdicts agree in both
    /// modes with sufficient resources; budget charges may differ slightly.
    /// Release never changes a charge or a result of a run that completes.
    pub fn check_file(
        &mut self,
        file: &mut std::fs::File,
        output: &mut (impl Write + Send),
    ) -> Outcome {
        self.check_file_parallel(file, output, Self::MAX_PROOF_THREADS)
    }

    /// Largest representable request for two partitions per worker.
    pub const MAX_PROOF_THREADS: usize = usize::MAX / 2;

    /// Like `check_file`, with a positive upper limit on proof workers.
    /// One limits proof work to one lane. CPU and input eligibility still apply.
    pub fn check_file_parallel(
        &mut self,
        file: &mut std::fs::File,
        output: &mut (impl Write + Send),
        threads: usize,
    ) -> Outcome {
        if !(1..=Self::MAX_PROOF_THREADS).contains(&threads) {
            return self.input_error(InputError::Arguments, output);
        }
        #[cfg(target_family = "wasm")]
        {
            return self.check_file_here(file, output, threads);
        }
        #[cfg(not(target_family = "wasm"))]
        self.on_check_thread(output, move |this, output| {
            this.check_file_here(file, output, threads)
        })
    }

    /// Run `check` on one scoped thread with the checking stack.
    #[cfg(not(target_family = "wasm"))]
    fn on_check_thread<W: Write + Send>(
        &mut self,
        output: &mut W,
        check: impl FnOnce(&mut Self, &mut W) -> Outcome + Send,
    ) -> Outcome {
        let checked = std::thread::scope(|scope| {
            let this = &mut *self;
            let output = &mut *output;
            let thread = std::thread::Builder::new()
                .stack_size(crate::check::environment::kernel::CHECK_STACK)
                .spawn_scoped(scope, move || check(this, output));
            thread
                .ok()
                .map(|t| t.join().unwrap_or_else(|p| std::panic::resume_unwind(p)))
        });
        match checked {
            Some(outcome) => outcome,
            None => self.emit(
                FailureReport {
                    outcome: FailureOutcome::InternalError,
                    code: "internal.allocation",
                },
                None,
                None,
                output,
            ),
        }
    }
    fn check_streaming(&mut self, reader: &mut impl Read, output: &mut impl Write) -> Outcome {
        match self.check_here(reader, None, output, None) {
            Ok(outcome) => outcome,
            Err(Restart) => Outcome::InternalError, // no hint, no contradiction
        }
    }

    fn prefix_schedule(&self, bytes: u64, team: usize) -> (bool, u32) {
        if !self.budget.fast
            || team < 4
            || self.budget.storage_limit() != crate::resource::profile::MANAGED_LIVE_BYTES
        {
            return (false, 0);
        }
        if bytes >= 640 << 20 {
            let until = if team >= 8 && bytes < 1 << 30 {
                (bytes * 3 / 4) as u32
            } else {
                0
            };
            (true, until)
        } else if bytes >= 256 << 20 {
            (false, (bytes / 2) as u32)
        } else {
            (false, 0)
        }
    }

    fn check_file_here(
        &mut self,
        file: &mut std::fs::File,
        output: &mut impl Write,
        limit: usize,
    ) -> Outcome {
        let threads = if (self.budget.fast || limit > 1)
            && !cfg!(target_family = "wasm")
            && let Ok(meta) = file.metadata()
            && meta.is_file()
            && meta.len() >= 8 << 20
        {
            let system = || std::thread::available_parallelism().map_or(1, usize::from);
            #[cfg(windows)]
            let available = windows::process_cpus().unwrap_or_else(system);
            #[cfg(not(windows))]
            let available = system();
            let team = Self::proof_team(self.budget.fast, limit, available);
            (self.budget.early_prefix, self.budget.ready_until) =
                self.prefix_schedule(meta.len(), team.unwrap_or(0));
            self.budget.ordered_workers = self.budget.early_prefix && meta.len() >= 2 << 30;
            team
        } else {
            None
        };
        if self.budget.fast {
            self.check_file_with(file, output, |_| None, threads)
        } else {
            self.check_file_with(file, output, Self::prescan, threads)
        }
    }

    // None checks inline. Even one deferred worker must replay failures
    // before publishing a verdict, and replay itself always checks inline.
    fn proof_team(fast: bool, limit: usize, available: usize) -> Option<usize> {
        let n = Self::team_size(limit, available);
        (fast || n > 1).then_some(n)
    }

    fn team_size(limit: usize, available: usize) -> usize {
        limit.min(available).max(1)
    }

    /// `check_file` with the pre-scan supplied, so tests can give any hint.
    fn check_file_with(
        &mut self,
        file: &mut std::fs::File,
        output: &mut impl Write,
        prescan: impl FnOnce(&std::fs::File) -> Option<crate::syntax::expressions::Hint>,
        proof_threads: Option<usize>,
    ) -> Outcome {
        use std::io::{Seek, SeekFrom};
        if self.phase != Phase::Ready {
            return Outcome::InternalError;
        }
        if let Some(outcome) = self.bootstrap_error(output) {
            return outcome;
        }
        // A regular file is checked from byte zero in either mode (the
        // pre-scan reads at explicit offsets and never moves the position);
        // any other file is read from where it stands, as `check` reads.
        let regular = file.metadata().is_ok_and(|m| m.is_file());
        if regular && file.seek(SeekFrom::Start(0)).is_err() {
            return self.input_error(InputError::Io, output);
        }
        let hint = if regular { prescan(file) } else { None };
        match self.check_here(file, hint, output, proof_threads) {
            Ok(outcome) => outcome,
            Err(Restart) => {
                // Nothing was published. Discard the attempt whole, including
                // its budget, and stream the file from its start.
                let release = self.release;
                let fast = self.budget.fast;
                let limit = self.budget.storage_limit();
                *self = Self::new_with_axiom_policy(self.requested, self.axiom_policy);
                self.release = release;
                self.budget.fast = fast;
                self.budget.set_storage_limit(limit);
                if file.seek(SeekFrom::Start(0)).is_err() {
                    return self.input_error(InputError::Io, output);
                }
                self.check_streaming(file, output)
            }
        }
    }

    /// Pre-scan of a regular file; None selects streaming mode.
    /// The production file-size heuristic skips scan overhead on smaller inputs.
    /// Test builds (unit tests and the six-mode differential's trace test)
    /// pre-scan every regular file, so renumbered mode is exercised on the
    /// whole corpus.
    #[cfg(target_os = "linux")]
    fn prescan(file: &std::fs::File) -> Option<crate::syntax::expressions::Hint> {
        const PRESCAN_EVERY_FILE: bool = false;
        if !PRESCAN_EVERY_FILE && !prescan_selected(file.metadata().ok()?.len()) {
            return None;
        }
        crate::decode::prescan::scan(file)
    }
    #[cfg(not(target_os = "linux"))]
    fn prescan(_: &std::fs::File) -> Option<crate::syntax::expressions::Hint> {
        None
    }

    fn check_here(
        &mut self,
        reader: &mut impl Read,
        hint: Option<crate::syntax::expressions::Hint>,
        output: &mut impl Write,
        proof_threads: Option<usize>,
    ) -> Result<Outcome, Restart> {
        let stack_anchor = 0u8;
        if self.phase != Phase::Ready {
            return Ok(Outcome::InternalError);
        }
        if let Some(outcome) = self.bootstrap_error(output) {
            return Ok(outcome);
        }
        if self.requested && !cfg!(feature = "introspection") {
            return Ok(self.input_error(InputError::Arguments, output));
        }
        self.phase = Phase::Checking;
        let mut decoder = match Decoder::new(&mut self.budget) {
            Ok(decoder) => decoder,
            Err(error) => return Ok(self.emit(error.failure_report(), None, None, output)),
        };
        decoder.set_stack_base(&stack_anchor);
        if let Some(hint) = hint {
            // A refused reservation leaves the decoder streaming; release
            // needs the opt-in and a disk-backed temporary directory
            let directory = self.release.then(release_directory);
            let _renumbered = decoder.renumber(hint, directory.as_deref());
        }
        let result = stream::check_with_axiom_policy(
            reader,
            &mut decoder,
            &mut self.budget,
            self.axiom_policy,
            proof_threads,
        );
        let restart = decoder.contradicted()
            || (proof_threads.is_some() && !matches!(&result, Ok(c) if c.rejection().is_none()));
        // A failed writeback could have let a released proof row read back
        // stale: publish an internal failure, never the result.
        let malformed_literal = decoder.malformed_literal;
        let intact = decoder.backing_intact();
        drop(decoder); // remaining completion owns only report bytes and flat retirement
        if !intact {
            return Ok(self.emit(
                FailureReport {
                    outcome: FailureOutcome::InternalError,
                    code: "internal.invariant",
                },
                None,
                None,
                output,
            ));
        }
        if restart {
            return Err(Restart);
        }
        Ok(match result {
            Ok(complete) => {
                self.phase = Phase::Finished;
                let identities = self.selected_identities();
                let detail = self.detail();
                let Ok(storage) = &mut self.buffers else {
                    return Ok(Outcome::InternalError);
                };
                match storage.publish_acceptance(
                    complete,
                    Some(identities),
                    detail,
                    &mut self.budget,
                    output,
                ) {
                    Ok(0) => Outcome::Accept,
                    Ok(1) => Outcome::Reject,
                    Ok(2) => Outcome::Decline,
                    _ => Outcome::InternalError,
                }
            }
            Err(stopped) => {
                let location = stopped.record.map(|record| Location {
                    record,
                    declaration: stopped.declaration,
                });
                let failure = stopped.selected();
                let outcome = self.emit(
                    failure,
                    location,
                    stopped.kind.map(|kind| kind.wire()),
                    output,
                );
                self.malformed_literal = malformed_literal
                    && outcome == Outcome::InputError
                    && matches!(failure.code, "input.framing" | "input.field");
                outcome
            }
        })
    }
    /// CLI unwind boundary only. A begun report attempt can never be retried.
    pub fn report_panic(&mut self, output: &mut impl Write) -> Outcome {
        if self.phase == Phase::Finished {
            return Outcome::InternalError;
        }
        self.emit(
            FailureReport {
                outcome: FailureOutcome::InternalError,
                code: "internal.panic",
            },
            None,
            None,
            output,
        )
    }
}
