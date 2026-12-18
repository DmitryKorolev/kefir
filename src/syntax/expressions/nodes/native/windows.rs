//! Streaming storage on Win64. Nodes.cap counts committed rows,
//! never the inaccessible tail of the reservation.
use super::{Nodes, StoredExpression, layout};
use crate::resource::{ResourceError, profile::MANAGED_LIVE_BYTES};
use std::ptr::NonNull;
use windows_sys::Win32::System::Memory::{
    MEM_COMMIT, MEM_RELEASE, MEM_RESERVE, PAGE_READWRITE, VirtualAlloc, VirtualFree,
};

const MAX_BYTES: usize = MANAGED_LIVE_BYTES as usize;
const START: usize = 16 << 20;
const _: () = assert!(MAX_BYTES <= isize::MAX as usize);

pub(super) struct Reservation(NonNull<StoredExpression>);

impl Reservation {
    fn new() -> Option<Self> {
        // SAFETY: let Windows choose a new page-aligned address. No bytes
        // may be accessed until commit succeeds.
        let base =
            unsafe { VirtualAlloc(std::ptr::null(), MAX_BYTES, MEM_RESERVE, PAGE_READWRITE) };
        NonNull::new(base.cast()).map(Self)
    }

    fn commit(&self, old: usize, end: usize) -> Result<(), ResourceError> {
        if end > MAX_BYTES || old >= end {
            return Err(ResourceError::Storage);
        }
        // SAFETY: offsets are bytes within this live reservation. Committing
        // a partially shared page again preserves already initialized bytes.
        let start = self.0.as_ptr().cast::<u8>().wrapping_add(old);
        let result = unsafe { VirtualAlloc(start.cast(), end - old, MEM_COMMIT, PAGE_READWRITE) };
        if result.is_null() {
            return Err(ResourceError::Allocation);
        }
        Ok(())
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        // SAFETY: this owner alone releases the original base and all pages.
        unsafe { VirtualFree(self.0.as_ptr().cast(), 0, MEM_RELEASE) };
    }
}

impl Nodes {
    pub(super) fn try_windows_reservation(&mut self, rows: usize) -> Result<bool, ResourceError> {
        let old = layout(self.cap)?;
        let end = layout(rows)?.size();
        if let Some(mapping) = &self.reservation {
            mapping.commit(old.size(), end)?;
        } else {
            if end < START || old.size() >= START {
                return Ok(false);
            }
            let Some(mapping) = Reservation::new() else {
                return Ok(false);
            };
            if mapping.commit(0, end).is_err() {
                return Ok(false);
            }
            if self.cap != 0 {
                // SAFETY: the heap and committed prefix are disjoint, rows
                // are Copy and len <= cap < rows. No borrow survives growth.
                unsafe {
                    self.ptr
                        .as_ptr()
                        .copy_to_nonoverlapping(mapping.0.as_ptr(), self.len);
                    std::alloc::dealloc(self.ptr.as_ptr().cast(), old);
                }
            }
            self.ptr = mapping.0;
            self.reservation = Some(mapping);
        }
        self.cap = rows;
        Ok(true)
    }
}
