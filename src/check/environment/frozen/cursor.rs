//! Private two-prefix work cursor. A claim is one warm graph range,
//! never a lease on every group in a packet.
use super::{Packet, jobs};
use crate::syntax::levels::OriginalScopeSummary;
use std::sync::{Condvar, Mutex};
#[derive(Default)]
struct State {
    closed: bool,

    preparing: bool,
    summary: OriginalScopeSummary,
    live: std::collections::VecDeque<(Packet, usize)>,
}
#[derive(Default)]
pub(super) struct Cursor {
    inner: Mutex<State>,
    changed: Condvar,
}
struct Exit<'a>(&'a Cursor);
impl Drop for Exit<'_> {
    fn drop(&mut self) {
        self.0.close();
    }
}
impl Cursor {
    pub(super) fn close(&self) {
        self.inner.lock().unwrap_or_else(|e| e.into_inner()).closed = true;
        self.changed.notify_all();
    }
    pub(super) fn extend(&self, packet: Packet) -> Option<()> {
        let mut state = self.inner.lock().ok()?;
        if state.closed || state.live.len() == 2 {
            return None;
        }
        state.live.try_reserve(1).ok()?;
        state.live.push_back((packet, 0));
        drop(state);
        self.changed.notify_all();
        Some(())
    }
    pub(super) fn collect(&self, generation: usize) -> Option<()> {
        let mut state = self.inner.lock().ok()?;
        loop {
            if state.closed {
                return None;
            }
            let (packet, count) = state.live.front()?;
            if generation != packet.1.generation {
                return None;
            }
            if *count == packet.1.groups.len() + usize::from(packet.0.jobs.prepare) {
                state.live.pop_front()?;
                return Some(());
            }
            state = self.changed.wait(state).ok()?;
        }
    }
    pub(super) fn run(&self) -> Option<()> {
        let _exit = Exit(self);
        'work: loop {
            let mark = jobs::begin();
            let mut state = self.inner.lock().ok()?;
            let (packet, id) = loop {
                if state.closed {
                    return Some(());
                }
                if !state.preparing {
                    let mut task = None;
                    for (packet, _) in &state.live {
                        if packet.0.jobs.prepare && packet.1.prepared.lock().ok()?.is_none() {
                            task = Some(packet.clone());
                            break;
                        }
                    }
                    if let Some(packet) = task {
                        state.preparing = true;
                        let mut summary = std::mem::take(&mut state.summary);
                        drop(state);
                        jobs::wait(mark, "packet");
                        let id = packet.1.generation;
                        super::prepare(&packet, &mut summary)?;
                        drop(packet);
                        let mut state = self.inner.lock().ok()?;
                        state.summary = summary;
                        state.preparing = false;
                        state.live.iter_mut().find(|(p, _)| p.1.generation == id)?.1 += 1;
                        drop(state);
                        self.changed.notify_all();
                        continue 'work;
                    }
                }
                if let Some(found) = state.live.iter().find_map(|(packet, _)| {
                    let ready = &packet.1;
                    // Frozen graph entry requires scoped roots. The receipt
                    // covers every job in this generation, in source order.
                    if packet.0.jobs.prepare && ready.prepared.lock().ok()?.is_none() {
                        return None;
                    }
                    ready
                        .groups
                        .iter()
                        .position(|g| g.claim(ready.generation))
                        .map(|id| (packet.clone(), id))
                }) {
                    break found;
                }
                state = self.changed.wait(state).ok()?;
            };
            drop(state);
            jobs::wait(mark, "packet");
            let gen_id = packet.1.generation;
            packet.1.run_group(&packet.0, id)?;
            // A receipt certifies that even the last reader has released
            // the immutable prefix before it is recycled by the producer.
            drop(packet);
            let mut state = self.inner.lock().ok()?;
            let entry = state
                .live
                .iter_mut()
                .find(|(p, _)| p.1.generation == gen_id)?;
            entry.1 += 1;
            drop(state);
            self.changed.notify_all();
        }
    }
}
