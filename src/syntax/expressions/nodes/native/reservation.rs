//! Private, non-file-backed streaming rows on 64-bit macOS.
use super::{Nodes, StoredExpression, layout};
use std::ffi::c_void;
use std::ptr::NonNull;

// Darwin sys/mman.h. The signed offset is off_t on both macOS targets.
unsafe extern "C" {
    fn mmap(addr: *mut c_void, len: usize, prot: i32, flags: i32, fd: i32, off: i64)
    -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
}

const READ_WRITE: i32 = 1 | 2;
const PRIVATE_ANONYMOUS: i32 = 0x0002 | 0x1000;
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
