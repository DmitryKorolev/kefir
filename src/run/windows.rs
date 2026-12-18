//! Process allowance for file workers.
use windows_sys::Win32::System::Threading::{
    GetActiveProcessorCount, GetActiveProcessorGroupCount, GetCurrentProcess,
    GetProcessAffinityMask, GetProcessGroupAffinity,
};

pub(super) fn process_cpus() -> Option<usize> {
    // SAFETY: the pseudo-handle needs no cleanup. Neither query takes pointers.
    let process = unsafe { GetCurrentProcess() };
    let count = unsafe { GetActiveProcessorGroupCount() };
    if count > 1 {
        let mut groups = Vec::new();
        groups.try_reserve_exact(usize::from(count)).ok()?;
        groups.resize(usize::from(count), 0u16);
        let mut used = count;
        // SAFETY: used is the supplied number of writable group IDs.
        if unsafe { GetProcessGroupAffinity(process, &mut used, groups.as_mut_ptr()) } == 0 {
            return None;
        }
        let assigned = groups.get(..usize::from(used))?;
        if assigned.len() > 1 {
            return assigned.iter().try_fold(0usize, |sum, &id| {
                // SAFETY: id came from the successful membership query.
                let n = unsafe { GetActiveProcessorCount(id) };
                if n == 0 {
                    None
                } else {
                    sum.checked_add(n as usize)
                }
            });
        }
    }
    let mut mask = 0;
    let mut machine = 0;
    // SAFETY: the API receives distinct writable pointer-sized outputs.
    let ok = unsafe { GetProcessAffinityMask(process, &mut mask, &mut machine) };
    (ok != 0 && mask != 0).then_some(mask.count_ones() as usize)
}
