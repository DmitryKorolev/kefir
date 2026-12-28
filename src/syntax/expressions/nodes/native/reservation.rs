//! Private, non-file-backed streaming rows on macOS and 64-bit Linux.
use super::{Nodes, StoredExpression, layout};
use std::ffi::c_void;
use std::ptr::NonNull;
use std::sync::atomic::{AtomicBool, Ordering};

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

/// At most one writer and one immutable prefix reader. The optional
/// flag lives in a separate fallible allocation and is true exactly while
/// the two owners share this mapping. Never duplicate a handle by copying.
pub(super) struct Reservation(NonNull<StoredExpression>, Option<NonNull<AtomicBool>>);

impl Reservation {
    pub(super) fn exclusive(&self) -> bool {
        // SAFETY: each live handle keeps the flag and mapping allocated.
        self.1
            .is_none_or(|flag| !unsafe { flag.as_ref() }.load(Ordering::Acquire))
    }
    pub(super) fn lease(&mut self, b: &mut super::Budget) -> Option<Self> {
        let flag = match self.1 {
            Some(flag) => flag,
            None => {
                let layout = std::alloc::Layout::new::<AtomicBool>();
                b.reserve(layout.size() as u64).ok()?;
                // SAFETY: nonzero layout, initialized before either handle escapes.
                let Some(flag) =
                    NonNull::new(unsafe { std::alloc::alloc(layout) }.cast::<AtomicBool>())
                else {
                    b.release(layout.size() as u64).ok()?;
                    return None;
                };
                unsafe { flag.as_ptr().write(AtomicBool::new(false)) };
                self.1 = Some(flag);
                flag
            }
        };
        // SAFETY: &mut self is the sole issuer. No third owner is permitted.
        unsafe { flag.as_ref() }
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .ok()?;
        Some(Self(self.0, Some(flag)))
    }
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
            Some(Self(base, None))
        } else {
            // SAFETY: a successful mapping at zero cannot back Rust references.
            unsafe { munmap(p, BYTES) };
            None
        }
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        if let Some(flag) = self.1 {
            // SAFETY: both owners release their row accesses before swapping.
            // The first drop leaves exactly one owner, which may reissue
            // a reader or free both allocations. No flag access after release.
            if unsafe { flag.as_ref() }.swap(false, Ordering::AcqRel) {
                return;
            }
            unsafe {
                std::alloc::dealloc(
                    flag.as_ptr().cast(),
                    std::alloc::Layout::new::<AtomicBool>(),
                )
            };
        }
        // SAFETY: sole remaining owner of this live mapping.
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
        if self.reader {
            return Err(super::ResourceError::Invariant);
        }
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
