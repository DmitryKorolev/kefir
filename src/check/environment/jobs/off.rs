//! Markers compiled out: every call is empty.
pub(in crate::check::environment) struct Mark;

#[inline(always)]
pub(in crate::check::environment) fn begin() -> Mark {
    Mark
}
#[inline(always)]
pub(in crate::check::environment) fn attempt(_: Mark, _: u64, _: &'static str, _: &'static str) {}
#[inline(always)]
pub(in crate::check::environment) fn wait(_: Mark, _: &'static str) {}
#[inline(always)]
pub(in crate::check::environment) fn event(_: &'static str, _: u64, _: u64) {}
#[inline(always)]
pub(in crate::check::environment) fn outcome(_: &'static str) {}
#[inline(always)]
pub(in crate::check::environment) fn take_outcome() -> Option<&'static str> {
    None
}
#[inline(always)]
pub(in crate::check::environment) fn worker_thread() {}
#[inline(always)]
pub(in crate::check::environment) fn route(_: &'static str, _: Option<usize>, _: Option<usize>) {}
