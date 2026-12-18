//! Address-space reservation for renumbered node storage (Linux).
//!
//! One mapping, created by one `mmap` call, holds every row: permanent
//! export rows, proof rows and generated rows. It is never replaced or split,
//! so every row pointer is an offset from the pointer that call returned,
//! inside the one allocation that call created, until Drop unmaps it.
//!
//! Without release the mapping is anonymous. With release it is a private
//! (copy-on-write) mapping of a sparse file that only this process can reach:
//! an unnamed `O_TMPFILE` in a disk-backed temporary directory, or, where
//! that is unsupported, a file created with owner-only permissions and
//! unlinked at once. Its length is the whole reservation, and only the proof
//! rows' range is allocated on disk, up front. A write to any row makes a
//! private copy of its page, as anonymous memory would: no row reaches the
//! file by being written.
//!
//! Releasing proof pages writes their bytes to the same offsets of the file
//! with `pwrite`, then drops the private copies (`MADV_DONTNEED`). Linux then
//! serves the next access to those pages from the file, which holds the
//! bytes just written, so a load still returns the last value stored and the
//! mapping behaves as normal memory (`core::ptr`, "Allocation"). The mapping
//! itself is unchanged: only which pages back it changes, as with swap. If a
//! write or a drop fails, release stops for the region: the rows not yet
//! released stay resident, and a persistent I/O error costs one failed write
//! rather than one per declaration. Release never changes a row, an id or a
//! charge.
//!
//! A storage fault breaks the memory, as a hardware memory fault would, and
//! is never a Rust operation. A read that cannot be served raises SIGBUS,
//! whose default action ends the process: never a verdict. kefir installs no
//! handler, since a process-wide handler cannot be scoped to one run; only a
//! run that opted in to release maps a file. A failed writeback can let a
//! later read return stale bytes: Linux records it on the file and reports it
//! to the next `fsync` of any descriptor opened before it, and `intact` runs
//! that check so the run publishes no verdict when it fails.
//!
//! The constants and signatures below are Linux's generic ABI on x86_64 and
//! aarch64, except `O_TMPFILE`, which differs between them.
use super::super::StoredExpression;
use std::ffi::c_void;
use std::fs::File;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{FileExt, OpenOptionsExt};
use std::ptr::NonNull;

const PROT_READ_WRITE: i32 = 1 | 2;
const MAP_PRIVATE: i32 = 0x02;
const MAP_ANONYMOUS: i32 = 0x20;
const MAP_NORESERVE: i32 = 0x4000;
const MADV_DONTNEED: i32 = 4;
const SC_PAGESIZE: i32 = 30;
#[cfg(target_arch = "x86_64")]
const O_TMPFILE: i32 = 0o2020_0000;
#[cfg(target_arch = "aarch64")]
const O_TMPFILE: i32 = 0o2004_0000;
#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
const O_TMPFILE: i32 = 0;
/// File systems whose pages are memory: a private file there saves nothing.
const TMPFS_MAGIC: i64 = 0x0102_1994;
const RAMFS_MAGIC: i64 = 0x8584_58f6;
const ROW: usize = std::mem::size_of::<StoredExpression>();

unsafe extern "C" {
    fn mmap(addr: *mut c_void, len: usize, prot: i32, flags: i32, fd: i32, off: i64)
    -> *mut c_void;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
    fn madvise(addr: *mut c_void, len: usize, advice: i32) -> i32;
    fn posix_fallocate(fd: i32, offset: i64, len: i64) -> i32;
    fn fstatfs(fd: i32, buf: *mut c_void) -> i32;
    fn sysconf(name: i32) -> i64;
    fn getrlimit(resource: i32, limit: *mut [u64; 2]) -> i32;
}
const RLIMIT_FSIZE: i32 = 1;

/// Whether the process may grow a file to `bytes` without SIGXFSZ, whose
/// default action would end the process during setup.
fn file_size_allowed(bytes: usize) -> bool {
    let mut limit = [0u64; 2];
    // SAFETY: getrlimit writes one struct rlimit (two u64 on 64-bit Linux).
    if unsafe { getrlimit(RLIMIT_FSIZE, &mut limit) } != 0 {
        return false;
    }
    within_limit(limit[0], bytes)
}
/// RLIM_INFINITY is all ones.
fn within_limit(soft: u64, bytes: usize) -> bool {
    soft == u64::MAX || (bytes as u64) <= soft
}

/// The host page size in bytes, when this design supports it: a power of
/// two holding whole rows and whole operand blocks, at most 1 MiB.
pub(in crate::syntax::expressions) fn page_bytes() -> Option<usize> {
    // SAFETY: sysconf takes an integer and touches no memory of ours.
    let page = usize::try_from(unsafe { sysconf(SC_PAGESIZE) }).ok()?;
    (page.is_power_of_two() && (4096..=1 << 20).contains(&page)).then_some(page)
}

/// A lazily committed, readable and writable mapping of `bytes` bytes at a
/// kernel-chosen address, anonymous when `fd` is -1.
fn map(bytes: usize, flags: i32, fd: i32) -> Option<NonNull<u8>> {
    // SAFETY: a new mapping at a kernel-chosen address touches no existing
    // memory.
    let base = unsafe {
        mmap(
            std::ptr::null_mut(),
            bytes,
            PROT_READ_WRITE,
            flags | MAP_NORESERVE,
            fd,
            0,
        )
    };
    if base as isize == -1 {
        return None;
    }
    NonNull::new(base.cast())
}

pub(in crate::syntax::expressions) struct Region {
    // Invariant: `base` is the pointer returned by the one `mmap` call that
    // created this readable and writable mapping of `bytes` bytes, which only
    // Drop unmaps. With `file`, the mapping is a private mapping of it and the
    // file is at least `bytes` long.
    base: NonNull<u8>,
    bytes: usize,
    page: usize,
    /// The proof rows allocated in the file, as a page-aligned byte range.
    proof: Option<(usize, usize)>,
    /// Proof bytes from the start of `proof` already released.
    released: usize,
    /// A release failed: no further release is attempted, so a persistent
    /// I/O error costs one failed write, never a rewrite per declaration.
    /// The file stays open for released pages and the writeback check.
    stopped: bool,
    file: Option<File>,
}

impl Region {
    /// Reserve `rows` rows of anonymous address space; nothing is committed
    /// until written. None when the page size is unsupported or the
    /// reservation is refused.
    pub(in crate::syntax::expressions) fn reserve(rows: usize) -> Option<Self> {
        let page = page_bytes()?;
        let bytes = rows.checked_mul(ROW)?.checked_next_multiple_of(page)?;
        Some(Self {
            base: map(bytes, MAP_PRIVATE | MAP_ANONYMOUS, -1)?,
            bytes,
            page,
            proof: None,
            released: 0,
            stopped: false,
            file: None,
        })
    }

    /// Reserve `rows` rows as a private mapping of a private file in
    /// `directory`, so that proof rows `first..end` (`first` on a page
    /// boundary; `end` is rounded up) can be released. None, with nothing
    /// left behind, when the directory is memory-backed or unusable, or the
    /// file cannot be sized, allocated or mapped.
    pub(in crate::syntax::expressions) fn reserve_backed(
        rows: usize,
        first: usize,
        end: usize,
        directory: &std::path::Path,
    ) -> Option<Self> {
        let page = page_bytes()?;
        let bytes = rows.checked_mul(ROW)?.checked_next_multiple_of(page)?;
        let start = first.checked_mul(ROW)?;
        let stop = end.checked_mul(ROW)?.checked_next_multiple_of(page)?;
        if !start.is_multiple_of(page) || stop <= start || stop > bytes {
            return None;
        }
        if !file_size_allowed(bytes) {
            return None;
        }
        let file = private_file(directory)?;
        if !disk_backed(&file) {
            return None;
        }
        // The file spans the mapping, so no access lies past its end; only
        // the proof range is allocated, so a full disk is found here, never
        // as a fault while checking.
        file.set_len(bytes as u64).ok()?;
        // SAFETY: plain integer arguments on an open descriptor.
        if unsafe { posix_fallocate(file.as_raw_fd(), start as i64, (stop - start) as i64) } != 0 {
            return None;
        }
        Some(Self {
            base: map(bytes, MAP_PRIVATE, file.as_raw_fd())?,
            bytes,
            page,
            proof: Some((start, stop)),
            released: 0,
            stopped: false,
            file: Some(file),
        })
    }

    pub(super) fn base(&self) -> NonNull<StoredExpression> {
        self.base.cast()
    }
    pub(super) fn rows(&self) -> usize {
        self.bytes / ROW
    }

    /// Release the whole pages of proof rows below row `end`: write them to
    /// the file, then drop the process's copies. Must not run while any row
    /// is borrowed. Returns the bytes released by this call. If the write or
    /// the drop fails, nothing more is released for the region's lifetime;
    /// the rows stay resident.
    pub(in crate::syntax::expressions) fn release_below(&mut self, end: usize) -> usize {
        let (Some((start, stop)), Some(file), false) =
            (self.proof, self.file.as_ref(), self.stopped)
        else {
            return 0;
        };
        let Some(limit) = end.checked_mul(ROW) else {
            return 0;
        };
        let to = (limit.min(stop) / self.page) * self.page;
        let from = start + self.released;
        if to <= from {
            return 0;
        }
        // SAFETY: `from..to` lies inside this mapping, whose bytes are all
        // initialized (written or zero), and `&mut self` excludes any row
        // borrow while the slice lives.
        let bytes = unsafe { std::slice::from_raw_parts(self.base.as_ptr().add(from), to - from) };
        if write_pages(file, bytes, from).is_err() {
            self.stopped = true;
            return 0;
        }
        // SAFETY: a page-aligned range of this private file mapping. Dropping
        // its private copies makes the next access read the file at the same
        // offsets, which now hold the same bytes.
        let result = unsafe {
            madvise(
                self.base.as_ptr().add(from).cast(),
                to - from,
                MADV_DONTNEED,
            )
        };
        if result != 0 {
            // Pages already dropped read the file, which holds their bytes.
            self.stopped = true;
            return 0;
        }
        self.released = to - start;
        to - from
    }

    /// Forget clean pages populated again by frozen readers. Only the
    /// already released prefix has an immutable backing copy. In contrast
    /// to release_below, this never writes or changes the release frontier.
    pub(in crate::syntax::expressions) fn forget_readback(&self, first: usize, end: usize) {
        let Some((start, _)) = self.proof else { return };
        let (Some(lo), Some(hi)) = (first.checked_mul(ROW), end.checked_mul(ROW)) else {
            return;
        };
        let from = lo.max(start) / self.page * self.page;
        let to = hi.min(start + self.released) / self.page * self.page;
        if from < start || to <= from {
            return;
        }
        // SAFETY: the bounds restrict this advice to aligned pages whose
        // private copies were already dropped successfully. No row in
        // this prefix is mutable during frozen checking. Losing a clean
        // translation leaves every byte and address unchanged, including
        // for concurrent readers. Failed advice just retains residency.
        unsafe {
            madvise(
                self.base.as_ptr().add(from).cast(),
                to - from,
                MADV_DONTNEED,
            );
        }
    }

    /// Whether every write to the backing file has reached it intact: no
    /// writeback has failed since the file was created. Without a file,
    /// nothing was ever read back and the answer is yes.
    pub(in crate::syntax::expressions) fn intact(&self) -> bool {
        self.file
            .as_ref()
            .is_none_or(|file| file.sync_data().is_ok())
    }
}

/// Write released pages to the same offsets of the backing file.
fn write_pages(file: &File, bytes: &[u8], offset: usize) -> std::io::Result<()> {
    file.write_all_at(bytes, offset as u64)
}

impl Drop for Region {
    fn drop(&mut self) {
        // SAFETY: unmaps this value's own mapping, once; no row borrow can
        // outlive the owning Nodes.
        unsafe { munmap(self.base.as_ptr().cast(), self.bytes) };
    }
}

/// A file no other process can open: unnamed where the file system supports
/// it, otherwise created exclusively with owner-only permissions and unlinked
/// at once.
fn private_file(directory: &std::path::Path) -> Option<File> {
    if O_TMPFILE != 0
        && let Ok(file) = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .custom_flags(O_TMPFILE)
            .mode(0o600)
            .open(directory)
    {
        return Some(file);
    }
    for attempt in 0..16u32 {
        let path = directory.join(format!("kefir-proof-rows-{}-{attempt}", std::process::id()));
        match std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)
        {
            Ok(file) => {
                let removed = std::fs::remove_file(&path).is_ok();
                return removed.then_some(file);
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(_) => return None,
        }
    }
    None
}

fn disk_backed(file: &File) -> bool {
    // struct statfs begins with the file system type on 64-bit Linux; the
    // buffer is larger than the whole structure on both supported targets.
    let mut buffer = [0i64; 32];
    // SAFETY: fstatfs writes at most sizeof(struct statfs) (120 bytes) here.
    if unsafe { fstatfs(file.as_raw_fd(), buffer.as_mut_ptr().cast()) } != 0 {
        return false;
    }
    !matches!(buffer[0], TMPFS_MAGIC | RAMFS_MAGIC)
}
