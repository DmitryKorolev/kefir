//! Persistent application spines. Each ID names an immutable prefix.
//!
//! Compact arguments grow up from zero. Full cells grow down from u32::MAX.
//! The two ranges never overlap, including after restoring a retained graph.
//! A wide cell needs no forwarding record. No arithmetic on IDs is required
//! outside this module.
use super::*;

// An argument needs one value ID and one link. Use 26 bits for the
// predecessor and six for lengths through 63. A longer spine, larger
// predecessor or projection uses a full cell without truncation.
const SHIFT: u32 = 26;
const MASK: u32 = (1 << SHIFT) - 1;

#[derive(Clone, Copy)]
struct Argument {
    link: u32,
    item: u32,
}
crate::resource::charged::charged! {
    Argument => 8,
}

impl Argument {
    #[inline]
    fn fits(prev: u32, len: u32) -> bool {
        prev <= MASK && len <= u32::MAX >> SHIFT
    }

    #[inline]
    fn new(prev: u32, item: u32, len: u32) -> Self {
        debug_assert!(Self::fits(prev, len));
        Self {
            link: prev | (len << SHIFT),
            item,
        }
    }
}

#[derive(Default)]
pub(super) struct Spines {
    args: Vec<Argument>,
    full: Vec<Cell>,
}

impl Spines {
    pub(super) fn clear(&mut self) {
        self.args.clear();
        self.full.clear();
    }

    pub(super) fn init(&mut self, b: &mut Budget, reserved: &mut u64) -> R<()> {
        room(b, reserved, &mut self.args, 1)?;
        self.args.push(Argument::new(0, 0, 0));
        Ok(())
    }

    pub(super) fn retire(&mut self) -> Self {
        let Self { args, .. } = std::mem::take(self);
        if args.capacity() * crate::resource::charged::bytes::<Argument>() <= RETAIN {
            Self {
                args,
                full: Vec::new(),
            }
        } else {
            Self::default()
        }
    }

    #[inline(always)]
    pub(super) fn get(&self, id: u32) -> Cell {
        match self.args.get(id as usize) {
            Some(&Argument { link, item }) => Cell {
                prev: link & MASK,
                len: link >> SHIFT,
                item,
                tag: 0,
            },
            None => self.full[(!id) as usize],
        }
    }

    // The largest new ordinal must fit in u32 to keep the two ID ranges
    // disjoint. The sum fits in usize because both arrays use at least
    // eight bytes per entry and a run adds at most eight entries.
    #[inline]
    fn check_ids(compact: usize, full: usize, count: usize) -> R<()> {
        u32::try_from(compact + full + count - 1).map_err(|_| ResourceError::Storage)?;
        Ok(())
    }

    #[inline]
    pub(super) fn append(
        &mut self,
        b: &mut Budget,
        reserved: &mut u64,
        prev: u32,
        item: u32,
        tag: u32,
    ) -> R<u32> {
        Self::check_ids(self.args.len(), self.full.len(), 1)?;
        let len = self
            .get(prev)
            .len
            .checked_add(1)
            .ok_or(ResourceError::Counter)?;
        if tag == 0 && Argument::fits(prev, len) {
            room(b, reserved, &mut self.args, 1)?;
            let id = self.args.len() as u32;
            self.args.push(Argument::new(prev, item, len));
            Ok(id)
        } else {
            room(b, reserved, &mut self.full, 1)?;
            let id = !(self.full.len() as u32);
            self.full.push(Cell {
                prev,
                item,
                tag,
                len,
            });
            Ok(id)
        }
    }

    /// Collect the arguments after `base`, in application order. Follow
    /// the links even for packed arguments. A suffix can span several
    /// allocations and may start just after a projection.
    #[inline]
    pub(super) fn short_arguments<'a>(
        &self,
        mut tip: u32,
        base: u32,
        slots: &'a mut [u32; SMALL_SPINE],
    ) -> Option<&'a [u32]> {
        let mut start = slots.len();
        while tip != base {
            start = start.checked_sub(1)?;
            let c = self.get(tip);
            if c.tag != 0 || tip == 0 {
                return None;
            }
            slots[start] = c.item;
            tip = c.prev;
        }
        Some(&slots[start..])
    }

    /// Only extend publishes these runs. The fingerprint fixes their
    /// extent. Verify the actual prefix and each argument on every hit.
    #[inline]
    pub(super) fn matches(&self, tail: u32, prev: u32, args: &[u32]) -> bool {
        if (tail as usize) < self.args.len() {
            let end = tail as usize + 1;
            let suffix = &self.args[end - args.len()..end];
            suffix[0].link & MASK == prev && suffix.iter().zip(args).all(|(r, &arg)| r.item == arg)
        } else {
            let end = (!tail) as usize + 1;
            let suffix = &self.full[end - args.len()..end];
            suffix[0].prev == prev && suffix.iter().zip(args).all(|(r, &arg)| r.item == arg)
        }
    }

    /// Keep a run in one array, including runs crossing a packing boundary.
    #[inline]
    pub(super) fn extend(
        &mut self,
        b: &mut Budget,
        reserved: &mut u64,
        prev: u32,
        args: &[u32],
    ) -> R<u32> {
        debug_assert!((2..=8).contains(&args.len()));
        Self::check_ids(self.args.len(), self.full.len(), args.len())?;
        let len = self.get(prev).len;
        let total = len
            .checked_add(args.len() as u32)
            .ok_or(ResourceError::Counter)?;
        let offset = self.args.len();
        let end = offset + args.len();
        let tail = (end - 1) as u32;
        // The prefix can be a full cell. Later links point into this
        // run, and its last argument needs the largest internal link.
        if !Argument::fits(prev.max(tail - 1), total) {
            return self.extend_full(b, reserved, prev, args, len);
        }
        if end > logical(offset) || end > self.args.capacity() {
            room(b, reserved, &mut self.args, args.len())?;
        }
        self.args.push(Argument::new(prev, args[0], len + 1));
        // Both fields increase by one. The fit check above rules out
        // carry between them, including on the last increment.
        let first = Argument::new(offset as u32, 0, len + 2).link;
        self.args
            .extend(args[1..].iter().enumerate().map(|(i, &item)| Argument {
                link: first.wrapping_add((i as u32).wrapping_mul((1 << SHIFT) + 1)),
                item,
            }));
        Ok(tail)
    }

    #[cold]
    fn extend_full(
        &mut self,
        b: &mut Budget,
        reserved: &mut u64,
        mut prev: u32,
        args: &[u32],
        len: u32,
    ) -> R<u32> {
        room(b, reserved, &mut self.full, args.len())?;
        for (i, &item) in args.iter().enumerate() {
            let next = !(self.full.len() as u32);
            self.full.push(Cell {
                prev,
                item,
                tag: 0,
                len: len + 1 + i as u32,
            });
            prev = next;
        }
        Ok(prev)
    }
}
