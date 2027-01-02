//! Optional job and wait timing markers.
//!
//! With `KEFIR_PROOF_JOBS=<path>` in an introspection build on 64-bit Linux,
//! each thread that checks a declaration, waits on a channel or lock, or
//! dispatches work writes timestamped lines to a fresh file. Nothing here
//! flows into checking, budgets, counters or the mandatory report. In every
//! other build the functions below are empty and their strings absent.
//!
//! Invariant (by construction): every function takes only copies of values
//! the caller already holds and returns nothing the caller branches on,
//! except `take_outcome`, whose result is passed straight back to `attempt`.
#[cfg(all(
    feature = "introspection",
    target_os = "linux",
    target_pointer_width = "64"
))]
mod on;
#[cfg(all(
    feature = "introspection",
    target_os = "linux",
    target_pointer_width = "64"
))]
pub(in crate::check::environment) use on::*;

#[cfg(not(all(
    feature = "introspection",
    target_os = "linux",
    target_pointer_width = "64"
)))]
mod off;
#[cfg(not(all(
    feature = "introspection",
    target_os = "linux",
    target_pointer_width = "64"
)))]
pub(in crate::check::environment) use off::*;
