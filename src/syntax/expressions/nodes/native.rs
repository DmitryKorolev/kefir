//! Native node array.
//!
//! One contiguous array addressed through a raw pointer, so a read is a bounds
//! check and an index whichever memory holds it:
//! - streaming mode allocates from the global allocator and grows like a `Vec`:
//!   on macOS and 64-bit Linux a private reservation can take over after 1 MiB;
//!   on 64-bit Windows reserve at 16 MiB and commit on demand.
//!   Streaming reservations can grow in place beyond 8 GiB;
//! - renumbered mode uses one reservation of address space ([`Region`]) that
//!   never moves. Its rows below `len` include export rows not yet decoded and
//!   alignment gaps; they read as zero rows and no valid id names them.
//!
//! Charges follow the logical capacity a streaming vector would have, which in
//! heap mode is also the physical capacity. The logical length is the
//! physical length minus `gap`: in renumbered mode, the rows below the
//! generated base that are not yet decoded. `has_room` compares the physical
//! length against `limit` (logical capacity plus gap), so an append costs the
//! same comparison in both modes.
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", target_pointer_width = "64")
))]
mod reservation;
#[cfg(all(windows, target_pointer_width = "64"))]
mod windows;
use super::super::StoredExpression;
#[cfg(target_os = "linux")]
use super::region::Region;
use crate::resource::{Budget, ResourceError};
use std::alloc::{Layout, alloc, dealloc, realloc};
use std::ptr::NonNull;

pub(in crate::syntax::expressions) struct Nodes {
    // Invariant: `ptr` addresses `cap` rows owned by this value (allocated from
    // the global allocator with `layout(cap)` when unmapped, or inside
    // an owned reservation otherwise); rows `0..len` are initialized and
    // `len <= cap`. A dangling `ptr` has `cap == 0`.
    ptr: NonNull<StoredExpression>,
    len: usize,
    cap: usize,
    /// Charged capacity: a streaming vector's capacity after the same requests.
    logical: usize,
    /// Physical length minus logical length (zero in streaming mode).
    gap: usize,
    /// `logical + gap`: the physical length admitted without growing.
    limit: usize,
    #[cfg(target_os = "linux")]
    region: Option<Region>,
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", target_pointer_width = "64")
    ))]
    reservation: Option<reservation::Reservation>,
    sealed: usize,
    reader: bool,
    #[cfg(all(windows, target_pointer_width = "64"))]
    reservation: Option<windows::Reservation>,
}

// SAFETY: the sole writer only appends above the immutable sealed prefix.
// Readers have cap == len, refuse growth, truncation and mutable indexing,
// and hold the mapping alive. The writer can only shrink below the seal or
// mutate the prefix after observing sole ownership via the lease flag.
unsafe impl Send for Nodes {}
// SAFETY: shared access only reads initialized rows.
unsafe impl Sync for Nodes {}

impl Default for Nodes {
    fn default() -> Self {
        Self {
            ptr: NonNull::dangling(),
            len: 0,
            cap: 0,
            logical: 0,
            sealed: 0,
            reader: false,
            gap: 0,
            limit: 0,
            #[cfg(target_os = "linux")]
            region: None,
            #[cfg(any(
                target_os = "macos",
                all(any(target_os = "linux", windows), target_pointer_width = "64")
            ))]
            reservation: None,
        }
    }
}

fn layout(rows: usize) -> Result<Layout, ResourceError> {
    Layout::array::<StoredExpression>(rows).map_err(|_| ResourceError::Allocation)
}

impl Nodes {
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", target_pointer_width = "64")
    ))]
    pub(in crate::syntax::expressions) fn freeze(&mut self, b: &mut Budget) -> Option<Self> {
        if self.reader || self.gap != 0 {
            return None;
        }
        let lease = self.reservation.as_mut()?.lease(b)?;
        self.sealed = self.len;
        Some(Self {
            ptr: self.ptr,
            len: self.len,
            cap: self.len,
            logical: self.len,
            limit: self.len,
            reader: true,
            sealed: self.len,
            reservation: Some(lease),
            gap: 0,
            #[cfg(target_os = "linux")]
            region: None,
        })
    }

    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", target_pointer_width = "64")
    ))]
    pub(in crate::syntax::expressions) fn can_freeze(&self) -> bool {
        !self.reader && self.reservation.is_some()
    }

    pub(in crate::syntax::expressions) fn detach(
        &mut self,
        b: &mut Budget,
    ) -> Result<(), ResourceError> {
        if !self.reader {
            return Ok(());
        }
        let mut out = Self::default();
        b.charge_work(self.len as u64)?;
        grow(b, &mut out, self.len)?;
        for i in 0..self.len {
            out.push(self[i]);
        }
        *self = out;
        Ok(())
    }
    fn require_exclusive(&mut self, index: usize) {
        assert!(!self.reader);
        if index < self.sealed {
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", target_pointer_width = "64")
            ))]
            assert!(self.reservation.as_mut().is_some_and(|r| r.exclusive()));
            self.sealed = 0;
        }
    }

    /// Renumbered mode: rows `0..len` of `region` are readable (zero until
    /// written), and generated rows are pushed from `len`. None of them is
    /// decoded yet, so the logical length is zero.
    #[cfg(target_os = "linux")]
    pub(in crate::syntax::expressions) fn in_region(region: Region, len: usize) -> Option<Self> {
        let cap = region.rows();
        if len > cap {
            return None;
        }
        Some(Self {
            ptr: region.base(),
            len,
            cap,
            logical: 0,
            sealed: 0,
            reader: false,
            gap: len,
            limit: len,
            region: Some(region),
            #[cfg(target_pointer_width = "64")]
            reservation: None,
        })
    }
    #[cfg(target_os = "linux")]
    pub(in crate::syntax::expressions) fn region_mut(&mut self) -> Option<&mut Region> {
        self.region.as_mut()
    }
    #[cfg(target_os = "linux")]
    pub(in crate::syntax::expressions) fn region(&self) -> Option<&Region> {
        self.region.as_ref()
    }
    #[cfg(target_os = "linux")]
    fn mapped(&self) -> bool {
        #[cfg(target_pointer_width = "64")]
        if self.reservation.is_some() {
            return true;
        }
        self.region.is_some()
    }
    #[cfg(any(target_os = "macos", all(windows, target_pointer_width = "64")))]
    fn mapped(&self) -> bool {
        self.reservation.is_some()
    }
    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        all(windows, target_pointer_width = "64")
    )))]
    fn mapped(&self) -> bool {
        false
    }
    #[inline(always)]
    pub(in crate::syntax::expressions) fn len(&self) -> usize {
        self.len
    }
    /// Physical length minus the logical length a streaming store would have.
    #[inline(always)]
    pub(in crate::syntax::expressions) fn gap(&self) -> usize {
        self.gap
    }
    /// A renumbered export row below the physical length was written: the
    /// logical length grows by one and the physical length does not.
    #[inline(always)]
    pub(in crate::syntax::expressions) fn exported(&mut self) {
        self.gap -= 1;
        self.limit -= 1;
    }
    #[inline(always)]
    pub(in crate::syntax::expressions) fn get(&self, index: usize) -> Option<&StoredExpression> {
        if index < self.len {
            // SAFETY: index < len <= cap, and rows below len are initialized.
            Some(unsafe { &*self.ptr.as_ptr().add(index) })
        } else {
            None
        }
    }
    /// Append after `has_room`/`grow` admitted the logical length. Physical
    /// room is checked here: a renumbered reservation is sized so that the
    /// storage limit is reached first, and the heap array equals its logical
    /// capacity, so this never fails in a correct caller.
    #[inline(always)]
    pub(in crate::syntax::expressions) fn push(&mut self, node: StoredExpression) {
        assert!(self.len < self.cap, "node capacity reserved before push");
        // SAFETY: len < cap; the row is within the owned allocation.
        unsafe { self.ptr.as_ptr().add(self.len).write(node) };
        self.len += 1;
    }
    pub(in crate::syntax::expressions) fn truncate(&mut self, len: usize) {
        if len < self.len {
            self.require_exclusive(len);
            self.len = len;
        }
    }
    /// Physical growth for the heap array: exactly `rows` rows.
    fn reallocate(&mut self, rows: usize) -> Result<(), ResourceError> {
        if rows <= self.cap {
            return Ok(());
        }
        #[cfg(all(windows, target_pointer_width = "64"))]
        if self.try_windows_reservation(rows)? {
            return Ok(());
        }
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", target_pointer_width = "64")
        ))]
        if self.try_reserve_rows(rows) {
            return Ok(());
        }
        let new = layout(rows)?;
        if new.size() == 0 {
            return Ok(());
        }
        let ptr = if self.cap == 0 {
            // SAFETY: the layout has a nonzero size.
            unsafe { alloc(new) }
        } else {
            // SAFETY: ptr was allocated with layout(cap) by this allocator and
            // the new size is nonzero and fits isize (Layout::array checked it).
            unsafe { realloc(self.ptr.as_ptr().cast(), layout(self.cap)?, new.size()) }
        };
        self.ptr = NonNull::new(ptr.cast()).ok_or(ResourceError::Allocation)?;
        self.cap = rows;
        Ok(())
    }
}

impl Drop for Nodes {
    fn drop(&mut self) {
        if self.mapped() || self.cap == 0 {
            return; // The reservation unmaps itself.
        }
        if let Ok(layout) = layout(self.cap) {
            // SAFETY: ptr was allocated with this layout and is freed once.
            unsafe { dealloc(self.ptr.as_ptr().cast(), layout) };
        }
    }
}

impl std::ops::Index<usize> for Nodes {
    type Output = StoredExpression;
    #[inline(always)]
    fn index(&self, index: usize) -> &StoredExpression {
        self.get(index).expect("node index in range")
    }
}

impl std::ops::IndexMut<usize> for Nodes {
    #[inline(always)]
    fn index_mut(&mut self, index: usize) -> &mut StoredExpression {
        self.require_exclusive(index);
        assert!(index < self.len, "node index in range");
        // SAFETY: index < len <= cap; `&mut self` makes the borrow exclusive.
        unsafe { &mut *self.ptr.as_ptr().add(index) }
    }
}

/// Whether a physical length of `required` rows fits without growing.
#[inline(always)]
pub(in crate::syntax::expressions) fn has_room(nodes: &Nodes, required: usize) -> bool {
    required <= nodes.limit
}

/// Charge growth to a physical length of `required` rows as `Budget::grow_vec`
/// would for a streaming vector of the corresponding logical length; the heap
/// array reallocates to the new capacity, and a renumbered reservation needs
/// no allocation.
#[inline(never)]
pub(in crate::syntax::expressions) fn grow(
    budget: &mut Budget,
    nodes: &mut Nodes,
    required: usize,
) -> Result<(), ResourceError> {
    if nodes.reader {
        return Err(ResourceError::Invariant);
    }
    let mapped = nodes.mapped();
    let logical_required = required
        .checked_sub(nodes.gap)
        .ok_or(ResourceError::Invariant)?;
    // An explicit expansion plan can request less than a previous
    // allocation, especially after rolling back generated syntax.
    if logical_required <= nodes.logical {
        return Ok(());
    }
    // Once the streaming reservation owns the entire
    // address range, advancing its committed prefix allocates no replacement
    // array. Round up to 64 MiB and charge the full increment before use.
    // Enter only when the previous growth rule must fail: old + 2*old
    // exceeds the entire limit for old >= half the reservation. Until
    // then even the reservation follows heap charges. This path never
    // copies a row and charges one work unit per prefix extension.
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", target_pointer_width = "64")
    ))]
    if nodes.reservation.is_some() && nodes.logical >= nodes.cap / 2 {
        use reservation::INCREMENT;
        let next = logical_required
            .checked_next_multiple_of(INCREMENT)
            .ok_or(ResourceError::Counter)?;
        if next > nodes.cap {
            return Err(ResourceError::Storage);
        }
        budget.charge_work(1)?;
        budget.reserve(((next - nodes.logical) * size_of::<StoredExpression>()) as u64)?;
        nodes.logical = next;
        nodes.limit = next;
        return Ok(());
    }
    let mut logical = nodes.logical;
    budget.grow_logical::<StoredExpression>(&mut logical, logical_required, |capacity| {
        // Windows reserves addresses only. Commit each admitted increment.
        if mapped && !cfg!(windows) {
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", target_pointer_width = "64")
            ))]
            if nodes.reservation.is_some() && capacity > nodes.cap {
                return Err(ResourceError::Storage);
            }
            Ok(())
        } else {
            nodes.reallocate(capacity)
        }
    })?;
    nodes.logical = logical;
    nodes.limit = logical + nodes.gap;
    Ok(())
}
