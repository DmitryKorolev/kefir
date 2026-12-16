//! Introspection-only value rendering for kernel probes (`KEFIR_KERNEL_TRACE`).
//!
//! Everything here reads tables the kernel has already built, through `&self`:
//! it loads no constant view, forces no value, charges nothing and allocates
//! only diagnostic strings outside the kernel's budget, so it cannot change a
//! step count, charge or outcome.

use super::*;
use crate::syntax::names::DiagnosticComponent;

/// Innermost evaluation frames rendered when the depth guard trips.
const INNER_FRAMES: usize = 4;
/// Head constants listed in the depth-guard histogram.
const HEADS: usize = 6;
/// Nesting rendered per value.
const RENDER_DEPTH: u32 = 4;

impl Kernel<'_, '_> {
    fn describe_name(&self, mut id: NameId) -> String {
        let mut parts = Vec::new();
        while let Ok(Some((prefix, c))) = self.names.diagnostic_component(id) {
            let (DiagnosticComponent::Number(b) | DiagnosticComponent::String(b)) = c;
            parts.push(String::from_utf8_lossy(b).into_owned());
            id = prefix;
            if parts.len() > 16 {
                parts.push("…".into());
                break;
            }
        }
        parts.reverse();
        parts.join(".")
    }
    /// The name of a constant whose view this attempt already holds.
    fn describe_const(&self, ci: u32) -> String {
        let name = self
            .constant_slots
            .get(ci as usize)
            .map(|s| s.name)
            .or_else(|| self.consts.get(ci as usize).map(|c| c.name));
        name.map_or_else(|| format!("const#{ci}"), |n| self.describe_name(n))
    }
    fn describe_spine(&self, mut spine: u32, depth: u32) -> String {
        let mut items = Vec::new();
        while spine != 0 && items.len() < 12 {
            let cell = self.cells[spine as usize];
            items.push((cell.tag(), cell.item));
            spine = cell.prev();
        }
        items.reverse();
        items
            .into_iter()
            .map(|(tag, item)| {
                if tag == 0 {
                    format!(" {}", self.describe(item, depth))
                } else {
                    format!(" .{tag}")
                }
            })
            .collect()
    }
    pub(super) fn describe(&self, v: u32, depth: u32) -> String {
        if depth == 0 {
            return "…".into();
        }
        match self.vals[v as usize] {
            Val::Ind(t) => self.describe(t, depth),
            Val::Nat(n) => match nat_literal(&self.nats, n) {
                NatLit::Small(x) => x.to_string(),
                NatLit::Big(digits) => format!("<{}-digit literal>", digits.len()),
                _ => "<computed literal>".into(),
            },
            Val::Str(_) => "<string>".into(),
            Val::Sort(_) => "Sort".into(),
            Val::Lam(_) => "λ…".into(),
            Val::Pi(_) | Val::LamTy(_) | Val::Arrow { .. } => "Π…".into(),
            Val::Proj { x, idx, .. } => format!("({}).{idx}", self.describe(x, depth - 1)),
            Val::Delayed { .. } => "<thunk>".into(),
            Val::Local { id, spine } => {
                format!("(x{id}{})", self.describe_spine(spine, depth - 1))
            }
            Val::Const { ci, spine, .. } => {
                let head = self.describe_const(ci);
                let args = self.describe_spine(spine, depth - 1);
                if args.is_empty() {
                    head
                } else {
                    format!("({head}{args})")
                }
            }
        }
    }
    fn head_of(&self, mut v: u32) -> String {
        loop {
            match self.vals[v as usize] {
                Val::Ind(t) => v = t,
                Val::Const { ci, .. } => return self.describe_const(ci),
                Val::Proj { idx, .. } => return format!("<projection .{idx}>"),
                Val::Local { .. } => return "<local>".into(),
                Val::Delayed { .. } => return "<thunk>".into(),
                Val::Nat(_) => return "<literal>".into(),
                _ => return "<other>".into(),
            }
        }
    }
    /// Render the first depth-guard trip of this attempt: the most common heads
    /// among the innermost kept evaluation frames, and the innermost frames.
    pub(super) fn probe_depth_guard(&self, used_stack: usize) {
        if super::probe::DEPTH.with(|d| d.borrow().is_some()) {
            return;
        }
        let (total, stack) = super::probe::whnf_frames();
        let mut heads: HashMap<String, usize> = HashMap::new();
        for &v in &stack {
            *heads.entry(self.head_of(v)).or_default() += 1;
        }
        let mut heads: Vec<_> = heads.into_iter().collect();
        heads.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut text = format!(
            "depth={} used_stack_bytes={used_stack} evaluation_frames={total} innermost_kept={}\n",
            self.depth,
            stack.len()
        );
        for (head, count) in heads.into_iter().take(HEADS) {
            text.push_str(&format!("head {count} {head}\n"));
        }
        let start = stack.len().saturating_sub(INNER_FRAMES);
        let base = total - stack.len();
        for (i, &v) in stack.iter().enumerate().skip(start) {
            let i = base + i;
            let mut d = self.describe(v, RENDER_DEPTH);
            if d.len() > 400 {
                let cut = (0..=400)
                    .rev()
                    .find(|&i| d.is_char_boundary(i))
                    .unwrap_or(0);
                d.truncate(cut);
                d.push('…');
            }
            text.push_str(&format!("frame {i} {d}\n"));
        }
        super::probe::DEPTH.with(|d| *d.borrow_mut() = Some(text));
    }
}
