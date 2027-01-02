//! Private screen. Each generation has one append-only writer. A lease
//! owns the lifetime token, never the Vec header. Growth transfers the
//! old Vec to that token before replacing the writer's allocation.
use crate::resource::{
    Budget, ResourceError,
    charged::{Charged, bytes},
};
use std::{
    ptr::NonNull,
    sync::{Arc, OnceLock},
};

type Hold<T> = Arc<OnceLock<Vec<T>>>;
pub(super) struct Shared<T: Copy> {
    buf: Vec<T>,
    hold: Option<Hold<T>>,
    ptr: NonNull<T>,
    len: usize,
    reader: bool,
    sealed: usize,
}
// SAFETY: T is shared only through immutable prefix slices. The single
// writer cannot write to any published element until all readers drop.
unsafe impl<T: Copy + Send + Sync> Send for Shared<T> {}
unsafe impl<T: Copy + Send + Sync> Sync for Shared<T> {}
impl<T: Copy> Default for Shared<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}
impl<T: Copy> From<Vec<T>> for Shared<T> {
    fn from(mut buf: Vec<T>) -> Self {
        let ptr = NonNull::new(buf.as_mut_ptr()).unwrap();
        let len = buf.len();
        Self {
            ptr,
            len,
            buf,
            hold: None,
            reader: false,
            sealed: 0,
        }
    }
}
impl<T: Copy> Drop for Shared<T> {
    fn drop(&mut self) {
        if !self.reader
            && let Some(hold) = self.hold.take()
        {
            // Moving the Vec header preserves all leased pointers.
            assert!(hold.set(std::mem::take(&mut self.buf)).is_ok());
        }
    }
}
impl<T: Copy> std::ops::Deref for Shared<T> {
    type Target = [T];
    #[inline(always)]
    fn deref(&self) -> &[T] {
        // SAFETY: only a writer can extend the initialized prefix. Each
        // resize refreshes ptr before the next read. Readers never grow.
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
    }
}
impl<T: Copy> Shared<T> {
    pub(super) fn as_slice(&self) -> &[T] {
        self
    }
    pub(super) fn capacity(&self) -> usize {
        self.buf.capacity()
    }
    fn exclusive(&mut self) -> bool {
        if self.reader {
            return false;
        }
        if let Some(h) = &mut self.hold {
            if Arc::get_mut(h).is_none() {
                return false;
            }
            self.hold = None;
        }
        self.sealed = 0;
        true
    }
    pub(super) fn freeze(&mut self, b: &mut Budget) -> Option<Self>
    where
        T: Charged,
    {
        if self.reader {
            return None;
        }
        if self.is_empty() {
            return Some(Self::default());
        }
        // Conservatively charge the full backing allocation in both ledgers.
        b.reserve(self.buf.capacity() as u64 * bytes::<T>() as u64 + 64)
            .ok()?;
        let h = self.hold.get_or_insert_with(|| Arc::new(OnceLock::new()));
        self.sealed = self.buf.len();

        Some(Self {
            buf: Vec::new(),
            hold: Some(h.clone()),
            reader: true,
            ptr: self.ptr,
            len: self.len,
            sealed: 0,
        })
    }
    pub(super) fn detach(&mut self, b: &mut Budget) -> Result<(), ResourceError>
    where
        T: Charged,
    {
        if self.reader {
            let copy = b.copy_prefix(self).ok_or(ResourceError::Storage)?;
            *self = copy.into();
        }
        Ok(())
    }
    #[inline]
    pub(super) fn grow(&mut self, b: &mut Budget, n: usize) -> Result<(), ResourceError>
    where
        T: Charged,
    {
        if n <= self.buf.capacity() {
            return Ok(());
        }
        if self.exclusive() {
            let result = b.grow_vec(&mut self.buf, n);
            self.ptr = NonNull::new(self.buf.as_mut_ptr()).unwrap();
            return result;
        }
        if self.reader {
            return Err(ResourceError::Invariant);
        }
        let mut cap = self.buf.capacity();
        let mut out = Vec::new();
        b.grow_logical::<T>(&mut cap, n, |wanted| {
            out.try_reserve_exact(wanted)
                .map_err(|_| ResourceError::Allocation)?;
            if out.capacity() != wanted {
                return Err(ResourceError::Invariant);
            }
            out.extend_from_slice(&self.buf);
            Ok(())
        })?;
        *self = out.into();
        Ok(())
    }
    pub(super) fn try_reserve(
        &mut self,
        n: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        assert!(self.exclusive());
        let result = self.buf.try_reserve(n);
        self.ptr = NonNull::new(self.buf.as_mut_ptr()).unwrap();
        result
    }
    pub(super) fn truncate(&mut self, n: usize) {
        assert!(!self.reader && (n >= self.sealed || self.exclusive()));
        self.buf.truncate(n);
        self.len = self.buf.len();
    }
    pub(super) fn pop(&mut self) {
        let end = self.buf.len() - 1;
        self.truncate(end)
    }
    #[inline(always)]
    pub(super) fn push(&mut self, x: T) {
        let n = self.len;
        assert!(
            !self.reader && n == self.buf.len() && n < self.buf.capacity(),
            "invalid writer"
        );
        // SAFETY: only the owning writer can enter. The writer never
        // truncates below sealed with readers alive. Raw suffix writes
        // create no mutable references covering any shared prefix.
        unsafe {
            self.buf.as_mut_ptr().add(n).write(x);
            self.buf.set_len(n + 1);
            self.len = n + 1;
        }
    }
    pub(super) fn extend_from_slice(&mut self, s: &[T]) {
        let n = self.len;
        assert!(
            !self.reader && n == self.buf.len() && s.len() <= self.buf.capacity() - n,
            "invalid writer"
        );
        // SAFETY: same disjoint suffix rule as push. An input slice
        // sharing this allocation cannot extend beyond the sealed cut.
        unsafe {
            std::ptr::copy_nonoverlapping(s.as_ptr(), self.buf.as_mut_ptr().add(n), s.len());
            self.buf.set_len(n + s.len());
            self.len = n + s.len();
        }
    }
    pub(super) fn extend(&mut self, it: impl Iterator<Item = T>) {
        for x in it {
            self.push(x)
        }
    }
    pub(super) fn overwrite(&mut self, i: usize, x: T) {
        assert!(self.exclusive());
        self.buf[i] = x;
        self.ptr = NonNull::new(self.buf.as_mut_ptr()).unwrap();
    }
}
