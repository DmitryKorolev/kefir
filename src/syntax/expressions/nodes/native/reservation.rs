//! Private, non-file-backed streaming rows on macOS and 64-bit Linux.
use super::{Nodes, StoredExpression, layout};
use std::ffi::c_void;
use std::ptr::NonNull;

// The supported 64-bit ABIs use a signed 64-bit off_t.
unsafe extern "C" {
    fn mmap(addr: *mut c_void, len: usize, prot: i32, flags: i32, fd: i32, off: i64)
    -> *mut c_void;
    fn madvise(addr: *mut c_void, len: usize, advice: i32) -> i32;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
}

#[cfg(target_os = "macos")]
const DISCARD: i32 = 5; // MADV_FREE
#[cfg(target_os = "linux")]
const DISCARD: i32 = 4; // MADV_DONTNEED
pub(super) const INCREMENT: usize = (64 << 20) / size_of::<StoredExpression>();
const READ_WRITE: i32 = 1 | 2;
#[cfg(target_os = "macos")]
const PRIVATE_ANONYMOUS: i32 = 0x0002 | 0x1000;
#[cfg(target_os = "linux")]
const PRIVATE_ANONYMOUS: i32 = 0x0002 | 0x20;
const BYTES: usize = crate::resource::profile::MANAGED_LIVE_BYTES as usize;
const ROWS: usize = BYTES / size_of::<StoredExpression>();
const THRESHOLD: usize = (1 << 20) / size_of::<StoredExpression>();
const _: () = assert!(BYTES <= isize::MAX as usize && size_of::<StoredExpression>() == 16);

/// Owns the entire mapping. Only Nodes may access rows through its base.
pub(super) struct Reservation(NonNull<StoredExpression>);

impl Reservation {
    fn new() -> Option<Self> {
        // SAFETY: request a new read/write mapping, with no fixed address,
        // file or offset. The mapping is page aligned and fits in isize.
        let p = unsafe {
            mmap(
                std::ptr::null_mut(),
                BYTES,
                READ_WRITE,
                PRIVATE_ANONYMOUS,
                -1,
                0,
            )
        };
        if p.addr() == usize::MAX {
            return None;
        }
        if let Some(base) = NonNull::new(p.cast()) {
            Some(Self(base))
        } else {
            // SAFETY: a successful mapping at zero cannot back Rust references.
            unsafe { munmap(p, BYTES) };
            None
        }
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        // SAFETY: sole owner of this live mapping. Nodes has finished using it.
        unsafe { munmap(self.0.as_ptr().cast(), BYTES) };
    }
}

impl Nodes {
    /// Only the reverse repair coordinator calls this after a complete
    /// rewind. Ordinary generated-row rollback preserves capacity.
    pub(in crate::syntax::expressions) fn retire_repair_suffix(
        &mut self,
        budget: &mut super::Budget,
    ) -> Result<(), super::ResourceError> {
        let Some(region) = &self.reservation else {
            return Ok(());
        };
        // The first half follows the heap growth policy. Above it,
        // growth admits only whole increments. len <= logical <= ROWS.
        let keep = self.len.next_multiple_of(INCREMENT).max(ROWS / 2);
        if keep >= self.logical {
            return Ok(());
        }
        let bytes = (self.logical - keep) * size_of::<StoredExpression>();
        budget.charge_work(1)?;
        // SAFETY: exclusive access to the private mapping, with no
        // surviving references at or above len. The range is page-aligned
        // and wholly within the reservation. Both OS calls keep addresses
        // mapped but makes contents disposable. Every future push must
        // first regain admission and initialize the row before reading it.
        let status = unsafe { madvise(region.0.as_ptr().add(keep).cast(), bytes, DISCARD) };
        if status == 0 {
            budget.release(bytes as u64)?;
            self.logical = keep;
            self.limit = keep;
        }
        Ok(())
    }

    /// Called after logical admission, before growing a heap buffer. Only
    /// the first crossing can try. Refusal leaves heap ownership unchanged.
    pub(super) fn try_reserve_rows(&mut self, rows: usize) -> bool {
        if rows <= THRESHOLD || self.cap > THRESHOLD || rows > ROWS {
            return false;
        }
        let Ok(old) = layout(self.cap) else {
            return false;
        };
        let Some(region) = Reservation::new() else {
            return false;
        };
        if self.cap != 0 {
            // SAFETY: the old heap buffer and fresh mapping are disjoint.
            // Only the initialized prefix is copied. Its length fits in
            // both buffers, rows are Copy, and we have exclusive access.
            unsafe {
                std::ptr::copy_nonoverlapping(self.ptr.as_ptr(), region.0.as_ptr(), self.len);
                std::alloc::dealloc(self.ptr.as_ptr().cast(), old);
            }
        }
        self.ptr = region.0;
        self.cap = ROWS;
        self.reservation = Some(region);
        true
    }
}
