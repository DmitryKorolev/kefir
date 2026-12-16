//! Attempt-local ownership of replayable arithmetic results.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Recipe {
    pub(super) op: Operation,
    pub(super) left: u32,
    pub(super) right: u32,
}

struct Resident {
    recipe: Recipe,
    id: u32,
    bytes: u64,
}

crate::resource::charged::charged! { Resident => 24 }

#[derive(Default)]
pub(super) struct Store {
    entries: Vec<Resident>,
    clock: u64,
    batch: bool,
    pub(super) completions: u64,
    bytes: u64,
    power_bytes: u64,
    power_slots: usize,
}

// Memory threshold uses portable charged bytes, including the retained backend
// envelope. An oversize operand (and its pinned partner) may be live while used.
const BYTES: u64 = 16 << 20;
const SLOTS: usize = 256;
const BATCH_SLOTS: usize = 4096;
const PREFERRED_POWER_BYTES: u64 = BYTES / 4;
const PREFERRED_POWER_SLOTS: usize = SLOTS / 16;
/// Replay recursion bound. An evicted result is rebuilt from its operands'
/// recipes, so a chain of N shifts evicted by LRU needs depth N. Every level
/// charges work, and the kernel's stack guard also applies; exceeding either
/// abandons the kernel attempt, which grants no verdict.
const MAX_REPLAY_DEPTH: u32 = 1 << 16;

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
        // Two high bits saturate at two successful operand uses. The
        // attempt's step and work limits keep the recency clock below 2^62.
        for child in [recipe.left, recipe.right] {
            if let NatLit::Computed(_, t) = nat_literal(&self.nats, child) {
                let stamp = t.get();
                if stamp >> 62 < 2 {
                    t.set(stamp + (1 << 62));
                }
            }
        }
        let bytes = self.reserved - before;
        let id = self.nats.len() as u32;
        let v = self.nat(r)?;
        self.remember_natural(id, recipe, bytes, NONE)?;
        self.observe_natural(id, NONE)?;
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

    pub(super) fn remember_natural(
        &mut self,
        id: u32,
        recipe: Recipe,
        bytes: u64,
        pin: u32,
    ) -> R<()> {
        let store = &mut self.natural_store;
        let power = recipe.op == Operation::Pow;

        if !store.batch {
            while !store.entries.is_empty()
                && (store.entries.len() >= SLOTS || store.bytes + bytes > BYTES)
            {
                self.b.charge_work(store.entries.len() as u64)?;
                let prefer_powers = store.power_slots != 0
                    && store.power_slots + usize::from(power) <= PREFERRED_POWER_SLOTS
                    && store.power_bytes + if power { bytes } else { 0 } <= PREFERRED_POWER_BYTES;
                let mut oldest = None;
                for (index, entry) in store.entries.iter().enumerate() {
                    if entry.id == pin {
                        continue;
                    }
                    let NatLit::Computed(_, touched) = &self.nats[entry.id as usize] else {
                        return Err(ResourceError::Invariant.into());
                    };
                    let order = (
                        prefer_powers && entry.recipe.op == Operation::Pow,
                        touched.get() & ((1 << 62) - 1),
                    );
                    if oldest.is_none_or(|(_, current)| order < current) {
                        oldest = Some((index, order));
                    }
                }
                let Some((index, _)) = oldest else { break };
                let entry = store.entries.swap_remove(index);
                self.nats[entry.id as usize] = NatLit::Evicted(entry.recipe);
                self.b.release(entry.bytes)?;
                self.reserved = self
                    .reserved
                    .checked_sub(entry.bytes)
                    .ok_or(ResourceError::Invariant)?;
                store.bytes -= entry.bytes;
                if entry.recipe.op == Operation::Pow {
                    store.power_bytes -= entry.bytes;
                    store.power_slots -= 1;
                }
            }
        } else {
            const SLOTS: usize = BATCH_SLOTS;
            if !store.entries.is_empty()
                && (store.entries.len() >= SLOTS || store.bytes + bytes > BYTES)
            {
                let prefer_powers = store.power_slots != 0
                    && store.power_slots + usize::from(power) <= PREFERRED_POWER_SLOTS
                    && store.power_bytes + if power { bytes } else { 0 } <= PREFERRED_POWER_BYTES;
                for phase in 0..3 {
                    self.b.charge_work(store.entries.len() as u64)?;
                    let mut retired = 0u64;
                    let mut count = store.entries.len();
                    let mut bad = false;
                    store.entries.retain(|entry| {
                        if entry.id == pin
                            || (count <= SLOTS * 3 / 4 && store.bytes + bytes <= BYTES * 3 / 4)
                        {
                            return true;
                        }
                        let NatLit::Computed(_, touched) = &self.nats[entry.id as usize] else {
                            bad = true;
                            return true;
                        };
                        if phase < 2
                            && (entry.recipe.op == Operation::Div
                                || (prefer_powers && entry.recipe.op == Operation::Pow))
                        {
                            return true;
                        }
                        if phase == 0 && touched.get() >> 62 != 1 {
                            return true;
                        }
                        self.nats[entry.id as usize] = NatLit::Evicted(entry.recipe);
                        retired += entry.bytes;
                        count -= 1;
                        store.bytes -= entry.bytes;
                        if entry.recipe.op == Operation::Pow {
                            store.power_slots -= 1;
                            store.power_bytes -= entry.bytes;
                        }
                        false
                    });
                    self.b.release(retired)?;
                    self.reserved = self
                        .reserved
                        .checked_sub(retired)
                        .ok_or(ResourceError::Invariant)?;
                    if bad {
                        return Err(ResourceError::Invariant.into());
                    }
                    if store.entries.len() < SLOTS && store.bytes + bytes <= BYTES {
                        break;
                    }
                }
            }
        }
        room(self.b, &mut self.reserved, &mut store.entries, 1)?;
        store.entries.push(Resident { id, recipe, bytes });
        store.bytes += bytes;
        if power {
            store.power_bytes += bytes;
            store.power_slots += 1;
        }
        Ok(())
    }

    pub(super) fn observe_natural(&mut self, id: u32, pin: u32) -> R<()> {
        if id == NONE {
            return Ok(());
        }
        if let NatLit::Evicted(recipe) = self.nats[id as usize] {
            let old = self.reserved;
            let stack_base = self.stack_base;
            let value = replay(
                &self.nats,
                recipe,
                self.b,
                &mut self.reserved,
                0,
                stack_base,
            )?;
            if !matches!(value, NatLit::Computed(..)) {
                return Err(ResourceError::Invariant.into());
            }
            // Slot exhaustion changes policy only when an evicted result is requested.
            self.natural_store.batch |= self.natural_store.entries.len() >= SLOTS
                && self.natural_store.bytes + (self.reserved - old) <= BYTES;
            self.nats[id as usize] = value;
            self.remember_natural(id, recipe, self.reserved - old, pin)?;
        }
        if let NatLit::Computed(_, touched) = &self.nats[id as usize] {
            self.natural_store.clock = self
                .natural_store
                .clock
                .checked_add(1)
                .ok_or(ResourceError::Counter)?;
            touched.set((touched.get() & (3 << 62)) | self.natural_store.clock);
        }
        Ok(())
    }

    pub(super) fn observe_pair(&mut self, a: u32, b: u32) -> R<()> {
        self.observe_natural(a, b)?;
        self.observe_natural(b, a)
    }
}

type ReplaySlot = Option<(u32, NatLit, u64)>;
crate::resource::charged::charged! { ReplaySlot => 40 }

// One replay, one immutable natural graph. Slots hold only complete
// results, moved out on exact ID matches. Collisions discard work only.
#[derive(Default)]
struct Scratch {
    slots: Vec<ReplaySlot>,
    bytes: u64,
    storage: u64,
}
impl Scratch {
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
    stack_base: usize,
) -> R<NatLit> {
    let start = b.snapshot().live_capacity_bytes;
    let mut memo = Scratch::default();
    let mut output = 0;
    let value = replay_inner(&mut memo, nats, recipe, b, &mut output, depth, stack_base);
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
    memo: &mut Scratch,
    nats: &[NatLit],
    recipe: Recipe,
    b: &mut Budget,
    retained: &mut u64,
    depth: u32,
    stack_base: usize,
) -> R<NatLit> {
    let probe = 0u8;
    let used = stack_base.abs_diff(std::ptr::addr_of!(probe) as usize);
    if depth >= MAX_REPLAY_DEPTH || (stack_base != 0 && used > STACK_BUDGET) {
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
        let v = replay_inner(memo, nats, *r, b, &mut used, depth + 1, stack_base)?;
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
        self.entries.is_empty()
    }
}
