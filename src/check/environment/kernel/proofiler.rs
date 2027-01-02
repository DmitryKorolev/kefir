//! Optional native Proofiler observations. No field from here
//! flows into checking, counters, budget decisions or the mandatory report.
use super::{NameId, Names};
use crate::syntax::names::DiagnosticComponent;
use std::io::Write;
use std::sync::LazyLock;

static ENABLED: LazyLock<bool> = LazyLock::new(|| std::env::var_os("KEFIR_PROOF_SPANS").is_some());

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
const MIN_NS: u64 = 10_000_000;
const LIMIT: usize = 192;

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
pub(in crate::check::environment) fn now() -> Option<u64> {
    unsafe extern "C" {
        fn clock_gettime(clock: i32, value: *mut [i64; 2]) -> i32;
    }
    // SAFETY: on 64-bit Linux timespec is two consecutive signed 64-bit
    // fields. The writable array outlives the call. 1 is CLOCK_MONOTONIC,
    // the clock used by perf record --clockid mono.
    let mut ts = [0; 2];
    if unsafe { clock_gettime(1, &mut ts) } != 0 {
        return None;
    }
    u64::try_from(ts[0])
        .ok()?
        .checked_mul(1_000_000_000)?
        .checked_add(ts[1].try_into().ok()?)
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
pub(super) struct Start {
    time: u64,
    mode: &'static str,
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
pub(super) fn start(frozen: bool) -> Option<Start> {
    if !*ENABLED {
        return None;
    }
    Some(Start {
        time: now()?,
        mode: if frozen { "Frozen" } else { "Serial" },
    })
}

// Build from the suffix. Even a single enormous component costs at most
// LIMIT bytes of decoding. Empty components still consume a separator.
fn label<'a>(names: &Names, mut id: NameId, buf: &'a mut [u8; LIMIT]) -> Option<&'a str> {
    let mut pos = LIMIT;
    while pos != 0 && id != NameId::ANONYMOUS {
        let (prefix, part) = names.diagnostic_component(id).ok()??;
        let bytes = match part {
            DiagnosticComponent::String(x) | DiagnosticComponent::Number(x) => x,
        };
        let cut = bytes.len().saturating_sub(pos);
        let mut tail = &bytes[cut..];
        // Name components are validated UTF-8 or ASCII digits. Never
        // begin the label with a continuation byte after trimming.
        while tail.first().is_some_and(|x| x & 0xc0 == 0x80) {
            tail = &tail[1..];
        }
        for ch in std::str::from_utf8(tail).ok()?.chars().rev() {
            let c = if ch.is_ascii_control() || matches!(ch, '\u{85}' | '\u{2028}' | '\u{2029}') {
                '?'
            } else {
                ch
            };
            pos -= c.len_utf8();
            c.encode_utf8(&mut buf[pos..]);
        }
        if cut != 0 || pos == 0 || prefix == NameId::ANONYMOUS {
            break;
        }
        pos -= 1;
        buf[pos] = b'.';
        id = prefix;
    }
    std::str::from_utf8(&buf[pos..])
        .ok()
        .filter(|s| !s.is_empty())
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
impl Start {
    pub(super) fn finish(
        self,
        names: &Names,
        id: NameId,
        before: usize,
        steps: u64,
        checked: bool,
    ) {
        let Some(end) = now() else { return };
        if end.saturating_sub(self.time) < MIN_NS {
            return;
        }
        let Ok(path) = std::fs::read_link("/proc/thread-self") else {
            return;
        };
        let Some(tid) = path
            .file_name()
            .and_then(|x| x.to_str())
            .and_then(|x| x.parse::<u32>().ok())
        else {
            return;
        };
        let mut buf = [0; LIMIT];
        let text = label(names, id, &mut buf).unwrap_or("?");
        // Assemble before locking stderr so workers cannot interleave fields.
        let mut line = [0u8; 384];
        let mut dst = line.as_mut_slice();
        if writeln!(
            dst,
            "PROOF_SPAN {tid} {} {end} {} {} {before} {steps} {checked} {text}",
            self.time, self.mode, id.0
        )
        .is_ok()
        {
            let len = 384 - dst.len();
            let _ = std::io::stderr().lock().write_all(&line[..len]);
        }
    }
}

// The live monitor keys the currently active repair by process. Do not
// retain a name table reference while the decoder is mutably borrowed.
pub(in crate::check::environment) struct LiveRepair;

impl Drop for LiveRepair {
    fn drop(&mut self) {
        let _ = writeln!(
            std::io::stderr().lock(),
            "PROOF_REPAIR {} end",
            std::process::id()
        );
    }
}

pub(in crate::check::environment) fn repairing(
    names: &Names,
    id: NameId,
    ordinal: u64,
) -> Option<LiveRepair> {
    if !*ENABLED {
        return None;
    }
    let elapsed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .ok()?;
    let mut buf = [0; LIMIT];
    let text = label(names, id, &mut buf).unwrap_or("?");
    writeln!(
        std::io::stderr().lock(),
        "PROOF_REPAIR {} {} {ordinal} {text}",
        std::process::id(),
        elapsed.as_millis()
    )
    .ok()?;
    Some(LiveRepair)
}
