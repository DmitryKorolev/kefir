use kefir::{AxiomPolicy, InputError, Outcome, Run};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn exit_code(outcome: Outcome) -> i32 {
    match outcome {
        Outcome::Accept => 0,
        Outcome::Reject => 1,
        Outcome::Decline => 2,
        Outcome::InputError | Outcome::InternalError => 3,
    }
}
#[derive(Default)]
struct Arguments {
    declarations: bool,
    reject_malformed_literals: bool,
    policy: AxiomPolicy,
    proof_threads: Option<usize>,
    low_memory: bool,
    memory: Option<u64>,
    files: Vec<std::ffi::OsString>,
}

fn memory_size(value: &str) -> Option<u64> {
    let (digits, unit) = match value.as_bytes().last()? {
        b'K' => (&value[..value.len() - 1], 1 << 10),
        b'M' => (&value[..value.len() - 1], 1 << 20),
        b'G' => (&value[..value.len() - 1], 1 << 30),
        b'T' => (&value[..value.len() - 1], 1u64 << 40),
        _ => (value, 1),
    };
    if !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let bytes = digits.parse::<u64>().ok()?.checked_mul(unit)?;
    let max = if cfg!(target_family = "wasm") {
        4u64 << 30
    } else {
        16u64 << 30
    };
    (2 << 20..=max).contains(&bytes).then_some(bytes)
}

fn arguments_from(
    args: impl IntoIterator<Item = std::ffi::OsString>,
) -> Result<Arguments, InputError> {
    let mut declarations = false;
    let mut reject_malformed_literals = false;
    let mut policy = None;
    let mut proof_threads = None;
    let mut low_memory = false;
    let mut memory = None;
    let mut files = Vec::new();
    let mut delimiter = None;
    let mut args = args.into_iter().peekable();
    let check = args.next_if(|arg| arg == "check").is_some();
    for arg in args {
        if delimiter.is_none() && arg == "--" {
            if !check && !files.is_empty() {
                return Err(InputError::Arguments);
            }
            delimiter = Some(files.len());
            continue;
        }
        if delimiter.is_some() || !arg.as_encoded_bytes().starts_with(b"-") {
            if arg.is_empty() || (!check && !files.is_empty()) {
                return Err(InputError::Arguments);
            }
            files.push(arg);
            continue;
        }
        if arg == "--low-memory" && !low_memory {
            low_memory = true;
        } else if let Some(s) = arg
            .to_str()
            .and_then(|s| s.strip_prefix("--max-checker-memory="))
        {
            if memory
                .replace(memory_size(s).ok_or(InputError::Arguments)?)
                .is_some()
            {
                return Err(InputError::Arguments);
            }
        } else if arg == "--reject-malformed-literals" && !reject_malformed_literals {
            reject_malformed_literals = true;
        } else if cfg!(feature = "introspection") && arg == "--declarations" && !declarations {
            declarations = true;
        } else if let Some(value) = arg
            .to_str()
            .and_then(|s| s.strip_prefix("--proof-threads="))
        {
            if !value.bytes().all(|b| b.is_ascii_digit()) {
                return Err(InputError::Arguments);
            }
            let threads = value.parse::<usize>().map_err(|_| InputError::Arguments)?;
            if !(1..=Run::MAX_PROOF_THREADS).contains(&threads)
                || proof_threads.replace(threads).is_some()
            {
                return Err(InputError::Arguments);
            }
        } else if arg == "--axiom-policy=exclude-native-marked" && policy.is_none() {
            policy = Some(AxiomPolicy::ExcludeNativeMarked);
        } else if arg == "--axiom-policy=allow-all-declared-axioms" && policy.is_none() {
            policy = Some(AxiomPolicy::AllowAllDeclaredAxioms);
        } else {
            return Err(InputError::Arguments);
        }
    }
    if (check && files.is_empty()) || delimiter == Some(files.len()) {
        return Err(InputError::Arguments);
    }
    Ok(Arguments {
        memory,
        low_memory,
        reject_malformed_literals,
        declarations,
        policy: policy.unwrap_or_default(),
        proof_threads,
        files,
    })
}
fn arguments() -> Result<Arguments, InputError> {
    arguments_from(std::env::args_os().skip(1))
}
fn main() {
    std::process::exit(run_main());
}

/// Pin glibc's mmap threshold and disable
/// its dynamic adjustment, so peak RSS does not depend on which large blocks
/// were freed earlier. Memory layout only: no verdict, charge or report
/// field depends on it, so a failed call (return 0) is ignored.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn pin_glibc_mmap_threshold(bytes: i32) {
    use std::os::raw::c_int;
    // glibc `malloc.h`: M_MMAP_THRESHOLD.
    const M_MMAP_THRESHOLD: c_int = -3;
    unsafe extern "C" {
        fn mallopt(param: c_int, value: c_int) -> c_int;
    }
    // SAFETY: `mallopt` is the platform C library's documented tuning call;
    // it takes two integers, retains no pointer and is called before
    // any checker thread exists.
    let _ = unsafe { mallopt(M_MMAP_THRESHOLD, bytes) };
}
#[cfg(not(all(target_os = "linux", target_env = "gnu")))]
fn pin_glibc_mmap_threshold(_: i32) {}

// File size is only a hint for allocator policy. Never infer support or
// available storage from it. Failure to read metadata keeps the startup pin.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn large_fast_input(low_memory: bool, metadata: impl FnOnce() -> Option<(bool, u64)>) -> bool {
    !low_memory && metadata().is_some_and(|(regular, len)| regular && len >= 1 << 30)
}

/// The CLI's run: it opts in to proof-row release, so a storage
/// fault reading a released row can end the process with SIGBUS before any
/// report.
fn new_run(declarations: bool, policy: AxiomPolicy) -> Run {
    Run::new_with_axiom_policy(declarations, policy).with_proof_row_release()
}

fn run_main() -> i32 {
    pin_glibc_mmap_threshold(128 * 1024);
    // No raw panic payload or attacker-controlled string reaches stderr.
    std::panic::set_hook(Box::new(|_| {}));
    catch_unwind(|| match arguments() {
        Err(error) => check_one(Err(error), None, Admission::Standalone, std::io::stdout()),
        Ok(args) if args.files.len() < 2 => check_one(
            Ok(&args),
            args.files.first().cloned(),
            Admission::Standalone,
            std::io::stdout(),
        ),
        Ok(args) => batch(&args),
    })
    .unwrap_or(3)
}

#[derive(Clone, Copy, PartialEq)]
enum Admission {
    Standalone,
    Serial,
    #[cfg(not(target_family = "wasm"))]
    Small,
}

#[cfg(not(target_family = "wasm"))]
fn lanes(args: &Arguments, available: usize) -> usize {
    if args.low_memory || args.memory.is_some() {
        return 1;
    }
    available
        .min(args.proof_threads.unwrap_or(usize::MAX))
        .clamp(1, 4)
}

#[cfg(not(target_family = "wasm"))]
fn small_file(meta: std::fs::Metadata) -> bool {
    // Keep in step with Run::check_file_here. These inputs use streaming
    // without pre-scan or a proof team when checked independently.
    meta.is_file() && meta.len() < 8 << 20
}

fn batch(args: &Arguments) -> i32 {
    let mut status = 0;
    let mut paths = args.files.as_slice();
    #[cfg(not(target_family = "wasm"))]
    let width = lanes(
        args,
        std::thread::available_parallelism().map_or(1, usize::from),
    );
    while !paths.is_empty() {
        // All drivers and proof teams from the last window have joined.
        pin_glibc_mmap_threshold(128 * 1024);
        #[cfg(not(target_family = "wasm"))]
        if width > 1 {
            let count = paths
                .iter()
                .take_while(|path| std::fs::metadata(path).is_ok_and(small_file))
                .count();
            if count > 1 {
                let prefix = &paths[..count];
                let result = if count > 8 * width {
                    rolling_window(args, prefix, width)
                } else {
                    window(args, prefix, width)
                };
                let Some(code) = result else {
                    return 3;
                };
                status = status.max(code);
                paths = &paths[count..];
                continue;
            }
        }
        status = status.max(check_one(
            Ok(args),
            Some(paths[0].clone()),
            Admission::Serial,
            std::io::stdout(),
        ));
        paths = &paths[1..];
    }
    status
}

#[cfg(not(target_family = "wasm"))]
fn window(args: &Arguments, paths: &[std::ffi::OsString], width: usize) -> Option<i32> {
    use std::io::Write;
    // Each claim transfers one disjoint report slot. No checker, budget
    // or semantic state is carried from one claim to the next.
    let mut slots = vec![(3, Vec::new()); paths.len()];
    let pending = std::sync::Mutex::new(paths.iter().zip(&mut slots));
    let drive = || loop {
        let job = pending.lock().unwrap().next();
        let Some((path, (code, bytes))) = job else {
            break;
        };
        *code = check_one(Ok(args), Some(path.clone()), Admission::Small, bytes);
    };
    std::thread::scope(|scope| {
        for _ in 1..width.min(paths.len()) {
            if std::thread::Builder::new()
                .spawn_scoped(scope, drive)
                .is_err()
            {
                break;
            }
        }
        drive();
    });
    let mut writer = std::io::stdout().lock();
    let mut status = 0;
    for (code, bytes) in slots {
        if bytes.is_empty() {
            return None;
        }
        writer.write_all(&bytes).ok()?;
        status = status.max(code);
    }
    writer.flush().ok()?;
    Some(status)
}

#[cfg(not(target_family = "wasm"))]
fn rolling_window(args: &Arguments, paths: &[std::ffi::OsString], width: usize) -> Option<i32> {
    use std::io::Write;
    use std::sync::{Mutex, mpsc::channel};

    let (issue, pending) = channel::<usize>();
    let pending = Mutex::new(pending);
    std::thread::scope(|scope| {
        // Own the sender inside the scope so any early return wakes
        // every waiting driver before joining.
        let issue = issue;
        let (finish, completed) = channel();
        let mut drivers = 0;
        for _ in 0..width {
            let pending = &pending;
            let finish = finish.clone();
            if std::thread::Builder::new()
                .spawn_scoped(scope, move || {
                    let drive = || {
                        loop {
                            let next = pending.lock().unwrap().recv();
                            let Ok(index) = next else { break };
                            let mut bytes = Vec::new();
                            let code = check_one(
                                Ok(args),
                                Some(paths[index].clone()),
                                Admission::Small,
                                &mut bytes,
                            );
                            if finish.send(Some((index, code, bytes))).is_err() {
                                break;
                            }
                        }
                    };
                    if catch_unwind(AssertUnwindSafe(drive)).is_err() {
                        let _ = finish.send(None);
                    }
                })
                .is_err()
            {
                break;
            }
            drivers += 1;
        }
        drop(finish);
        if drivers == 0 {
            return paths
                .chunks(8 * width)
                .try_fold(0, |status, chunk| Some(status.max(window(args, chunk, 1)?)));
        }

        let bound = 8 * width;
        let mut slots = vec![None; bound];
        let mut issued = 0;
        let mut written = 0;
        let mut status = 0;
        let mut writer = std::io::stdout().lock();
        while written < paths.len() {
            // Channels cannot hold more than this single shared window
            // of outstanding jobs, even when the first file runs slowly.
            let end = paths.len().min(written.saturating_add(bound));
            for index in issued..end {
                issue.send(index).ok()?;
            }
            issued = end;
            let (index, code, bytes) = completed.recv().ok()??;
            if bytes.is_empty() {
                return None;
            }
            slots[index % bound] = Some((code, bytes));
            while let Some((code, bytes)) = slots[written % bound].take() {
                writer.write_all(&bytes).ok()?;
                written += 1;
                status = status.max(code);
            }
        }
        writer.flush().ok()?;
        Some(status)
    })
}

fn check_one(
    arguments: Result<&Arguments, InputError>,
    path: Option<std::ffi::OsString>,
    admission: Admission,
    mut output: impl std::io::Write + Send,
) -> i32 {
    let setup = catch_unwind(|| {
        let (declarations, policy) = arguments
            .as_ref()
            .map(|a| (a.declarations, a.policy))
            .unwrap_or_default();
        let mut run = new_run(declarations, policy);
        if let Ok(args) = &arguments {
            if args.low_memory {
                run = run.with_low_memory();
            }
            if let Some(limit) = args.memory {
                run = match run.with_max_checker_memory(limit) {
                    Ok(run) => run,
                    Err(error) => return (new_run(declarations, policy), Err(error)),
                };
            }
        }
        (run, arguments)
    });
    let (mut run, arguments) = match setup {
        Ok(setup) => setup,
        // No returned run/buffer exists from which to fabricate a report.
        Err(_) => std::process::exit(3),
    };
    // `Run::check` checks on its own thread, so the writer must be `Send`;
    // the unlocked handle is.
    let reject_literals = arguments
        .as_ref()
        .is_ok_and(|a| a.reject_malformed_literals);
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        let arguments = match arguments {
            Ok(args) => args,
            Err(error) => return run.input_error(error, &mut output),
        };
        if let Some(outcome) = run.bootstrap_error(&mut output) {
            return outcome;
        }
        let Some(path) = path.or_else(|| std::env::var_os("IN").filter(|path| !path.is_empty()))
        else {
            return run.input_error(InputError::Io, &mut output);
        };
        let mut input = match std::fs::File::open(path) {
            Ok(input) => input,
            Err(_) => return run.input_error(InputError::Io, &mut output),
        };
        #[cfg(not(target_family = "wasm"))]
        if admission == Admission::Small {
            use std::io::Seek;
            if !input.metadata().is_ok_and(small_file) || input.rewind().is_err() {
                return run.input_error(InputError::Io, &mut output);
            }
            // A concurrent run cannot retune glibc or start a nested team,
            // even if a file grows after its handle was checked.
            return run.check(&mut input, &mut output);
        }
        #[cfg(all(target_os = "linux", target_env = "gnu"))]
        if large_fast_input(arguments.low_memory, || {
            input.metadata().ok().map(|m| (m.is_file(), m.len()))
        }) {
            pin_glibc_mmap_threshold(2 << 20);
        }
        if let Some(threads) = arguments.proof_threads {
            run.check_file_parallel(&mut input, &mut output, threads)
        } else {
            run.check_file(&mut input, &mut output)
        }
    }))
    .unwrap_or_else(|_| {
        catch_unwind(AssertUnwindSafe(|| run.report_panic(&mut output)))
            .unwrap_or(Outcome::InternalError)
    });
    let code = if reject_literals && outcome == Outcome::InputError && run.malformed_literal() {
        1
    } else {
        exit_code(outcome)
    };
    if admission == Admission::Standalone {
        // Preserve the single-input exit after publication. Batches must
        // release this session before admitting the next export.
        std::process::exit(code);
    }
    code
}
