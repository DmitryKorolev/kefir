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
    file: Option<std::ffi::OsString>,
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
    let mut file = None;
    let mut positional_only = false;
    let mut args = args.into_iter().peekable();
    let check = args.next_if(|arg| arg == "check").is_some();
    for arg in args {
        if !positional_only && arg == "--" {
            if file.is_some() {
                return Err(InputError::Arguments);
            }
            positional_only = true;
            continue;
        }
        if positional_only || !arg.as_encoded_bytes().starts_with(b"-") {
            if arg.is_empty() || file.replace(arg).is_some() {
                return Err(InputError::Arguments);
            }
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
    if (check || positional_only) && file.is_none() {
        return Err(InputError::Arguments);
    }
    Ok(Arguments {
        memory,
        low_memory,
        reject_malformed_literals,
        declarations,
        policy: policy.unwrap_or_default(),
        proof_threads,
        file,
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
    let setup = catch_unwind(|| {
        let arguments = arguments();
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
    let mut output = std::io::stdout();
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        let arguments = match arguments {
            Ok(args) => args,
            Err(error) => return run.input_error(error, &mut output),
        };
        if let Some(outcome) = run.bootstrap_error(&mut output) {
            return outcome;
        }
        let Some(path) = arguments
            .file
            .or_else(|| std::env::var_os("IN").filter(|path| !path.is_empty()))
        else {
            return run.input_error(InputError::Io, &mut output);
        };
        let mut input = match std::fs::File::open(path) {
            Ok(input) => input,
            Err(_) => return run.input_error(InputError::Io, &mut output),
        };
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
    // Reports have been flushed. Do not run session destructors after publication.
    if reject_literals && outcome == Outcome::InputError && run.malformed_literal() {
        std::process::exit(1);
    }
    std::process::exit(exit_code(outcome));
}
