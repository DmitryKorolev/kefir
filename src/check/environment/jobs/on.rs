//! Markers on. Line formats, one per line, fields separated by one space,
//! times in CLOCK_MONOTONIC nanoseconds (the clock of `perf record
//! --clockid mono`), `-` for an absent field:
//!
//! ```text
//! JOBS 1 <pid>
//! ATTEMPT <tid> <seq> <start> <end> <ordinal> <role> <phase> <disposition> <generation> <group>
//! WAIT <tid> <seq> <start> <end> <reason>
//! EVENT <tid> <seq> <time> <kind> <a> <b>
//! END <tid> <seq> <attempts> <waits> <events> <dropped>
//! ```
//!
//! `seq` numbers every line a thread produces, written or dropped, from 0.
//! A thread buffers at most `BUFFER` bytes and appends whole buffers under
//! one lock, so lines never interleave. After a failed write the thread
//! stops writing and counts further lines as dropped; END is still
//! attempted. A reader treats a missing END, a sequence gap or a malformed
//! line as invalidating only that thread's analysis.
use std::cell::{Cell, RefCell};
use std::io::Write;
use std::sync::{LazyLock, Mutex};

const BUFFER: usize = 64 * 1024;

static FILE: LazyLock<Option<Mutex<std::fs::File>>> = LazyLock::new(|| {
    let path = std::env::var_os("KEFIR_PROOF_JOBS")?;
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .ok()?;
    writeln!(file, "JOBS 1 {}", std::process::id()).ok()?;
    Some(Mutex::new(file))
});

fn enabled() -> bool {
    FILE.is_some()
}

fn now() -> Option<u64> {
    super::super::kernel::proofiler::now()
}

fn thread_id() -> Option<u32> {
    std::fs::read_link("/proc/thread-self")
        .ok()?
        .file_name()?
        .to_str()?
        .parse()
        .ok()
}

#[derive(Default)]
struct Counts {
    attempts: u64,
    waits: u64,
    events: u64,
}

struct Thread {
    tid: Option<u32>,
    seq: u64,
    buf: Vec<u8>,
    pending: u64,
    dropped: u64,
    failed: bool,
    counts: Counts,
}

impl Thread {
    fn new() -> Self {
        Thread {
            tid: thread_id(),
            seq: 0,
            buf: Vec::with_capacity(BUFFER),
            pending: 0,
            dropped: 0,
            failed: false,
            counts: Counts::default(),
        }
    }
    fn flush(&mut self) {
        if self.buf.is_empty() {
            return;
        }
        let written = !self.failed
            && FILE
                .as_ref()
                .and_then(|f| f.lock().ok())
                .is_some_and(|mut f| f.write_all(&self.buf).is_ok());
        if !written {
            self.failed = true;
            self.dropped += self.pending;
        }
        self.buf.clear();
        self.pending = 0;
    }
    /// Format one line after the tid and sequence fields.
    fn line(&mut self, tag: &str, body: std::fmt::Arguments<'_>) {
        let seq = self.seq;
        self.seq += 1;
        let Some(tid) = self.tid.filter(|_| !self.failed) else {
            self.dropped += 1;
            return;
        };
        let mut line = [0u8; 192];
        let mut dst = line.as_mut_slice();
        if writeln!(dst, "{tag} {tid} {seq} {body}").is_err() {
            self.dropped += 1;
            return;
        }
        let len = 192 - dst.len();
        if self.buf.len() + len > BUFFER {
            self.flush();
        }
        self.buf.extend_from_slice(&line[..len]);
        self.pending += 1;
    }
}

impl Drop for Thread {
    fn drop(&mut self) {
        let Counts {
            attempts,
            waits,
            events,
        } = self.counts;
        self.flush();
        // END reports every line numbered before it, written or not.
        let dropped = self.dropped;
        self.line("END", format_args!("{attempts} {waits} {events} {dropped}"));
        self.flush();
    }
}

thread_local! {
    static THREAD: RefCell<Option<Thread>> = const { RefCell::new(None) };
    static ROLE: Cell<&'static str> = const { Cell::new("coordinator") };
    static ROUTE: Cell<(&'static str, Option<usize>, Option<usize>)> =
        const { Cell::new(("-", None, None)) };
    static OUTCOME: Cell<Option<&'static str>> = const { Cell::new(None) };
}

fn with(f: impl FnOnce(&mut Thread)) {
    let _ = THREAD.try_with(|t| {
        if let Ok(mut t) = t.try_borrow_mut() {
            f(t.get_or_insert_with(Thread::new));
        }
    });
}

struct Field(Option<usize>);
impl std::fmt::Display for Field {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.0 {
            Some(x) => write!(f, "{x}"),
            None => f.write_str("-"),
        }
    }
}

pub(in crate::check::environment) struct Mark(Option<u64>);

pub(in crate::check::environment) fn begin() -> Mark {
    Mark(if enabled() { now() } else { None })
}

/// One checking attempt of declaration `ordinal` (one-based) on this thread.
/// `phase` names the route; a worker attempt reports the route set by
/// `route` instead.
pub(in crate::check::environment) fn attempt(
    mark: Mark,
    ordinal: u64,
    phase: &'static str,
    disposition: &'static str,
) {
    let (Some(start), Some(end)) = (mark.0, mark.0.and_then(|_| now())) else {
        return;
    };
    let role = ROLE.get();
    let (route, generation, group) = ROUTE.get();
    let phase = if phase.is_empty() { route } else { phase };
    with(|t| {
        t.counts.attempts += 1;
        t.line(
            "ATTEMPT",
            format_args!(
                "{start} {end} {ordinal} {role} {phase} {disposition} {} {}",
                Field(generation),
                Field(group)
            ),
        );
    });
}

/// A blocking channel, lock or join wait that began at `mark`.
pub(in crate::check::environment) fn wait(mark: Mark, reason: &'static str) {
    let (Some(start), Some(end)) = (mark.0, mark.0.and_then(|_| now())) else {
        return;
    };
    with(|t| {
        t.counts.waits += 1;
        t.line("WAIT", format_args!("{start} {end} {reason}"));
    });
}

/// An instant: job enqueue, packet dispatch, group claim or release.
pub(in crate::check::environment) fn event(kind: &'static str, a: u64, b: u64) {
    if !enabled() {
        return;
    }
    let Some(time) = now() else { return };
    with(|t| {
        t.counts.events += 1;
        t.line("EVENT", format_args!("{time} {kind} {a} {b}"));
    });
}

/// The coordinator's disposition of the declaration it is admitting, when
/// it is not an ordinary check: `deferred` to a worker or `reused`.
pub(in crate::check::environment) fn outcome(disposition: &'static str) {
    if enabled() {
        OUTCOME.set(Some(disposition));
    }
}

pub(in crate::check::environment) fn take_outcome() -> Option<&'static str> {
    if enabled() { OUTCOME.take() } else { None }
}

pub(in crate::check::environment) fn worker_thread() {
    if enabled() {
        ROLE.set("worker");
    }
}

/// The route of the following worker attempts on this thread, with the
/// packet generation and group when the work came from a published packet.
pub(in crate::check::environment) fn route(
    phase: &'static str,
    generation: Option<usize>,
    group: Option<usize>,
) {
    if enabled() {
        ROUTE.set((phase, generation, group));
    }
}
