//! Attempt-local ownership of replayable arithmetic results.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Recipe {
    pub(super) op: Operation,
    pub(super) left: u32,
    pub(super) right: u32,
}

#[derive(Clone, Copy)]
struct Resident {
    prev: u32,
    next: u32,
    recipe: Recipe,
    id: u32,
    bytes: u64,
}

crate::resource::charged::charged! { Resident => 32 }

#[derive(Default)]
pub(super) struct Store {
    pub(super) completions: u64,
    // Live records form a circular LRU list. Natural literals refer to
    // their slot directly. Vacant records reuse the next link for a free list.
    entries: Vec<Resident>,
    newest: u32,
    free: u32,
    len: u32,
    bytes: u64,
    power_bytes: u64,
    powers: u32,
}

// Keep the preference for expensive powers. The slot limit applies only
// to the preferred set, so a victim search passes at most 16 powers and
// one pinned operand. The number of ordinary results depends on their size.
const BYTES: u64 = 16 << 20;
const PREFERRED_POWER_BYTES: u64 = BYTES / 4;
const PREFERRED_POWER_SLOTS: u32 = 16;

fn index_bytes(len: usize) -> u64 {
    (logical(len) * crate::resource::charged::bytes::<Resident>()) as u64
}

impl Store {
    fn size_after_insert(&self, bytes: u64) -> u64 {
        self.bytes + bytes + index_bytes(self.entries.len().max(self.len as usize + 1))
    }

    fn unlink(&mut self, at: u32) {
        let Resident { prev, next, .. } = self.entries[at as usize];
        self.entries[prev as usize].next = next;
        self.entries[next as usize].prev = prev;
        if self.newest == at {
            self.newest = prev;
        }
    }

    fn append(&mut self, at: u32) {
        let last = self.newest;
        let first = self.entries[last as usize].next;
        self.entries[last as usize].next = at;
        self.entries[first as usize].prev = at;
        self.entries[at as usize].prev = last;
        self.entries[at as usize].next = first;
        self.newest = at;
    }

    fn touch(&mut self, at: u32) {
        if at == self.newest {
            return;
        }
        if self.entries[self.newest as usize].next == at {
            self.newest = at;
        } else {
            self.unlink(at);
            self.append(at);
        }
    }

    fn push(&mut self, entry: Resident, b: &mut Budget, reserved: &mut u64) -> R<u32> {
        let at = if self.len as usize == self.entries.len() {
            room(b, reserved, &mut self.entries, 1)?;
            self.entries.push(entry);
            self.len
        } else {
            let index = self.free;
            self.free = self.entries[index as usize].next;
            self.entries[index as usize] = entry;
            index
        };
        if self.len == 0 {
            self.entries[at as usize].prev = at;
            self.entries[at as usize].next = at;
            self.newest = at;
        } else {
            self.append(at);
        }
        self.len += 1;
        self.bytes += entry.bytes;
        if entry.recipe.op == Operation::Pow {
            self.power_bytes += entry.bytes;
            self.powers += 1;
        }

        Ok(at)
    }

    fn victim(&mut self, pin: u32, incoming_power: u64, b: &mut Budget) -> R<Option<Resident>> {
        if self.len == 0 {
            return Ok(None);
        }
        let protect = self.powers + u32::from(incoming_power != 0) <= PREFERRED_POWER_SLOTS
            && self.power_bytes + incoming_power <= PREFERRED_POWER_BYTES;
        let mut oldest_power = None;
        let mut i = self.newest;
        let at = loop {
            b.charge_work(1)?;
            i = self.entries[i as usize].next;
            let e = &self.entries[i as usize];
            if e.id != pin {
                if !protect || e.recipe.op != Operation::Pow {
                    break i;
                }
                oldest_power.get_or_insert(i);
            }
            if i == self.newest {
                let Some(power) = oldest_power else {
                    return Ok(None);
                };
                break power;
            }
        };
        let e = self.entries[at as usize];
        self.unlink(at);
        self.entries[at as usize].next = self.free;
        self.free = at;
        self.len -= 1;
        self.bytes -= e.bytes;
        if e.recipe.op == Operation::Pow {
            self.power_bytes -= e.bytes;
            self.powers -= 1;
        }
        Ok(Some(e))
    }
}

impl Kernel<'_, '_> {
    /// Input IDs name earlier completed naturals in this graph (NONE denotes zero).
    /// Only the payload reservation is evictable. Table growth stays with the graph.
    pub(super) fn store_product(&mut self, recipe: Recipe) -> R<u32> {
        let before = self.reserved;
        let r = computed_nat_in(
            recipe.op,
            nat_literal(&self.nats, recipe.left),
            nat_literal(&self.nats, recipe.right),
            self.b,
            &mut self.reserved,
            self.bounds.arguments != u64::MAX,
        )?;
        if !matches!(r, NatLit::Computed(..)) {
            return self.nat(r);
        }
        let bytes = self.reserved - before;
        let id = self.nats.len() as u32;
        let v = self.nat(r)?;
        self.remember_natural(id, recipe, bytes, NONE)?;
        self.natural_store.completions += 1;
        Ok(v)
    }
    pub(super) fn adjacent_computed(&mut self, id: u32, op: Operation) -> R<u32> {
        let one = self.nat(NatLit::Small(1))?;
        let Val::Nat(right) = self.vals[one as usize] else {
            return Err(ResourceError::Invariant.into());
        };
        self.store_product(Recipe {
            op,
            left: id,
            right,
        })
    }
    pub(super) fn predecessor_value(&mut self, id: u32) -> R<u32> {
        self.observe_natural(id, NONE)?;
        if matches!(self.nats[id as usize], NatLit::Computed(..)) {
            return self.adjacent_computed(id, Operation::Sub);
        }
        let n = nat_pred(&self.nats[id as usize], self.b, &mut self.reserved)?;
        self.nat(n)
    }

    fn remember_natural(&mut self, id: u32, recipe: Recipe, bytes: u64, pin: u32) -> R<()> {
        let store = &mut self.natural_store;
        let power = if recipe.op == Operation::Pow {
            bytes
        } else {
            0
        };
        while store.size_after_insert(bytes) > BYTES {
            let Some(entry) = store.victim(pin, power, self.b)? else {
                break;
            };

            self.nats[entry.id as usize] = NatLit::Evicted(entry.recipe);
            self.b.release(entry.bytes)?;
            self.reserved = self
                .reserved
                .checked_sub(entry.bytes)
                .ok_or(ResourceError::Invariant)?;
        }
        let NatLit::Computed(_, slot) = &mut self.nats[id as usize] else {
            return Err(ResourceError::Invariant.into());
        };
        *slot = store.push(
            Resident {
                id,
                recipe,
                bytes,
                prev: 0,
                next: 0,
            },
            self.b,
            &mut self.reserved,
        )?;
        Ok(())
    }

    pub(super) fn observe_natural(&mut self, id: u32, pin: u32) -> R<()> {
        if id == NONE {
            return Ok(());
        }
        if let NatLit::Evicted(recipe) = self.nats[id as usize] {
            let old = self.reserved;
            let value = replay(
                &self.nats,
                recipe,
                self.b,
                &mut self.reserved,
                0,
                self.stack_range,
            )?;
            if !matches!(value, NatLit::Computed(..)) {
                return Err(ResourceError::Invariant.into());
            }
            self.nats[id as usize] = value;
            self.remember_natural(id, recipe, self.reserved - old, pin)?;
        } else if let NatLit::Computed(_, slot) = self.nats[id as usize]
            && slot != NONE
        {
            // Witness values have no recipe and never enter this store.

            self.natural_store.touch(slot);
        }
        Ok(())
    }

    pub(super) fn observe_pair(&mut self, a: u32, b: u32) -> R<()> {
        self.observe_natural(a, b)?;
        self.observe_natural(b, a)
    }
}

const MAX_REPLAY_DEPTH: u32 = 1 << 16;
const SLOTS: usize = 256;
type ReplaySlot = Option<(u32, NatLit, u64)>;
crate::resource::charged::charged! { ReplaySlot => 40 }

// One replay, one immutable natural graph. Slots hold only complete
// results, moved out on exact ID matches. Collisions discard work only.
#[derive(Default)]
struct ReplayScratch {
    slots: Vec<ReplaySlot>,
    bytes: u64,
    storage: u64,
}
impl ReplayScratch {
    fn save(&mut self, id: u32, val: Option<NatLit>, bytes: u64, b: &mut Budget) -> R<()> {
        let Some(value) = val else { return Ok(()) };
        if bytes > BYTES / 4 {
            drop(value);
            b.release(bytes)?;
            return Ok(());
        }
        if self.slots.is_empty() {
            charge_bytes(
                b,
                &mut self.storage,
                SLOTS * crate::resource::charged::bytes::<ReplaySlot>(),
            )?;
            self.slots
                .try_reserve_exact(SLOTS)
                .map_err(|_| alloc_failed())?;
            self.slots.resize_with(SLOTS, || None);
        }
        let slot = &mut self.slots[id as usize % SLOTS];
        if let Some((_, old, n)) = slot.take() {
            drop(old);
            b.release(n)?;
            self.bytes -= n;
        }
        if self.bytes + bytes <= BYTES / 4 {
            *slot = Some((id, value, bytes));
            self.bytes += bytes;
        } else {
            drop(value);
            b.release(bytes)?;
        }
        Ok(())
    }
}
// A replay owns all temporary allocations until it returns. No other
// operation can install a payload in the immutable input during this call.
// Only the successful root's retained bytes escape, including on late aborts
// where one operand was already computed before the sibling failed.
fn replay(
    nats: &[NatLit],
    recipe: Recipe,
    b: &mut Budget,
    retained: &mut u64,
    depth: u32,
    stack_range: StackRange,
) -> R<NatLit> {
    let start = b.snapshot().live_capacity_bytes;
    let mut memo = ReplayScratch::default();
    let mut output = 0;
    let value = replay_inner(&mut memo, nats, recipe, b, &mut output, depth, stack_range);
    drop(memo);
    let kept = if value.is_ok() { output } else { 0 };
    let temporary = b
        .snapshot()
        .live_capacity_bytes
        .checked_sub(start)
        .and_then(|x| x.checked_sub(kept))
        .ok_or(ResourceError::Invariant)?;
    b.release(temporary)?;
    *retained += kept;
    value
}
fn replay_inner(
    memo: &mut ReplayScratch,
    nats: &[NatLit],
    recipe: Recipe,
    b: &mut Budget,
    retained: &mut u64,
    depth: u32,
    stack_range: StackRange,
) -> R<NatLit> {
    let probe = 0u8;

    if depth >= MAX_REPLAY_DEPTH || !stack_range.contains(std::ptr::addr_of!(probe) as usize) {
        return Err(KErr::Abort);
    }
    b.charge_work(1)?;
    let mut operand = |id| -> R<(Option<NatLit>, u64)> {
        let NatLit::Evicted(r) = nat_literal(nats, id) else {
            return Ok((None, 0));
        };
        if let Some(slot) = memo.slots.get_mut(id as usize % SLOTS)
            && slot.as_ref().is_some_and(|(key, _, _)| *key == id)
            && let Some((_, v, n)) = slot.take()
        {
            memo.bytes -= n;
            return Ok((Some(v), n));
        }
        let mut used = 0;
        let v = replay_inner(memo, nats, *r, b, &mut used, depth + 1, stack_range)?;
        Ok((Some(v), used))
    };
    let (left, l) = operand(recipe.left)?;
    let (right, r) = if recipe.left == recipe.right {
        (None, 0)
    } else {
        operand(recipe.right)?
    };
    let x = left
        .as_ref()
        .unwrap_or_else(|| nat_literal(nats, recipe.left));
    let y = if recipe.left == recipe.right {
        x
    } else {
        right
            .as_ref()
            .unwrap_or_else(|| nat_literal(nats, recipe.right))
    };
    let result = computed_nat(recipe.op, x, y, b, retained)?;
    memo.save(recipe.left, left, l, b)?;
    memo.save(recipe.right, right, r, b)?;
    Ok(result)
}
impl Store {
    pub(super) fn is_empty(&self) -> bool {
        self.len == 0
    }
}
