//! Compile small substitutions within a worker's graph.
//!
//! A named definition has already passed formation. Its program supplies the
//! literal lambda prefix from the call's arguments. A Pi program instead
//! checks each argument against the instantiated domain before using it.
//! Neither program can satisfy a request to read original syntax.
//!
//! A closed operand is an ordinary value ID under the exact owner's universe
//! instance. An open operand indexes this invocation's arguments. Programs
//! never refer to the compiler's stack, a particular caller or another graph.
//! Pausing a graph preserves its code and IDs together.
use super::*;

// The WHNF slot can hold a value, NONE, or a tag with the high bit set.
// Use one-based offsets. A real WHNF always replaces a program.
const UNSUPPORTED: u32 = TYPED_BIT;
const SEEN_ONCE: u32 = NONE - 1;
fn address(tag: u32) -> Option<usize> {
    if tag > UNSUPPORTED && tag < SEEN_ONCE {
        Some(((tag ^ TYPED_BIT) - 1) as usize)
    } else {
        None
    }
}

// One flat postfix expression per domain and result. Values below CALL
// are literals or argument indices. CALL | n consumes a head and n > 0
// arguments. A signature bitmap delimits its domain programs. PROJECT has
// two immediate words. A binder stores body, instance and capture mask.
// Bound visits independently of emission so a deep
// left spine cannot consume an unbounded stack before its first output.
const WORDS: usize = u32::BITS as usize;
const CALL: u32 = 3 << 30;
const BIND_PI: u32 = u32::MAX - 2;
const BIND_LAMBDA: u32 = u32::MAX - 1;
const PROJECT: u32 = u32::MAX;
struct Program {
    words: [u32; WORDS],
    len: usize,
    left: usize,
    inputs: u32,
    li: u32,
}
impl Program {
    fn new(inputs: u32, li: u32) -> Self {
        Self {
            words: [0; WORDS],
            len: 0,
            left: WORDS,
            inputs,
            li,
        }
    }

    fn emit(&mut self, word: u32) -> bool {
        if self.len == WORDS {
            return false;
        }
        self.words[self.len] = word;
        self.len += 1;
        true
    }
}

impl Dag<'_, '_, '_> {
    // Only delta on a validated definition may enter with unchecked domains.
    pub(super) fn named_beta(&mut self, h: Id, s: Scope, args: Args) -> R<Id> {
        debug_assert_eq!(s.env, 0);
        debug_assert_ne!(s.li, NONE);
        let mut tag = self.info(h).whnf;
        if tag == NONE {
            tag = self.compile_delta(s, args.len)?;
            // A shorter call or an unfinished compilation cannot publish.
            if tag != NONE && self.info(h).whnf == NONE {
                self.info_mut(h).whnf = tag;
            }
        }
        let Some(start) = address(tag) else {
            return self.beta(s, args);
        };
        let header = self.h.code[start];
        let inputs = header >> 8;
        if args.len < inputs {
            return self.beta(s, args);
        }
        // Preserve the beta span. Charge all additional instruction reads.
        self.k.application_span(u64::from(inputs) + 1)?;
        let len = header & 255;
        self.k.steps_by(u64::from(len))?;
        let pc = start + 1;
        let value = self.run_piece(pc, pc + len as usize, args, inputs)?;
        self.apps_from(value, args.after(inputs))
    }

    // A signature omits the already evaluated first domain. One bit
    // marks the last word of each later domain and of the result, so
    // the bitmap alone gives both the arity and the program length.
    #[inline]
    fn run_signature(&mut self, start: usize, mut ends: u32, args: Args, first: Id) -> R<Id> {
        let len = u32::BITS - ends.leading_zeros();
        // Charge each operand word and each domain boundary as before.
        self.k.steps_by(u64::from(len) + u64::from(args.len - 1))?;
        self.check(self.arg(args, 0), first)?;
        let mut pc = start;
        let mut checked = 1;
        loop {
            let end = start + ends.trailing_zeros() as usize + 1;
            ends &= ends - 1;
            if ends != 0 && end >= pc + 3 && self.h.code[end - 1] == CALL | ((end - pc - 2) as u32)
            {
                let arg = self.arg(args, checked);
                // Only an application ignores the expected type until
                // conversion. Finish every argument judgment before
                // inspecting the verified result. No borrowed code
                // survives recursive inference.
                if self.info(arg).ty() == NONE && matches!(self.node(arg), Node::App(..)) {
                    self.infer(arg)?;
                }
                if self.matches_domain(pc, end, args, checked) {
                    checked += 1;
                    pc = end;
                    continue;
                }
            }
            // Only literals and argument indices can stand alone.
            let value = if end == pc + 1 {
                self.operand(self.h.code[pc], args)
            } else {
                self.run_piece(pc, end, args, checked)?
            };
            if ends == 0 {
                debug_assert_eq!(checked, args.len);
                return Ok(value);
            }
            self.check(self.arg(args, checked), value)?;
            checked += 1;
            pc = end;
        }
    }

    // Compare this compiled domain with a completed intrinsic type,
    // never a provisional known type. A single constant-headed call
    // has no prefix, reduction, projection, binder or hidden immediate.
    // All indexed operands precede the argument being checked. Exact
    // graph IDs include the universe instance and all captured values.
    fn matches_domain(&self, pc: usize, end: usize, args: Args, checked: u32) -> bool {
        let code = &self.h.code[pc..end];
        let n = code.len() - 2;
        if code[n + 1] != (CALL | n as u32) {
            return false;
        }
        let ty = self.info(self.arg(args, checked)).ty();
        if ty == NONE {
            return false;
        }
        let Node::App(head, actual, _) = self.node(ty) else {
            return false;
        };
        if actual.len as usize != n
            || code[0] != head
            || !matches!(self.node(head), Node::Const(..))
        {
            return false;
        }
        for (i, &op) in code[1..=n].iter().enumerate() {
            if op >= CALL || self.operand(op, args) != self.arg(actual, i as u32) {
                return false;
            }
        }
        true
    }

    #[inline]
    fn operand(&self, op: u32, args: Args) -> Id {
        debug_assert!(op < CALL);
        if op < TYPED_BIT {
            op
        } else {
            self.arg(args, op ^ TYPED_BIT)
        }
    }

    // Read by offset. A nested call can grow the code vector and
    // invalidate a slice. Compilation emits only complete expressions,
    // each leaving exactly one value, and every push costs a word.
    fn run_piece(&mut self, mut pc: usize, end: usize, args: Args, inputs: u32) -> R<Id> {
        let mut stack = [0; WORDS];
        let mut top = 0;
        while pc < end {
            let op = self.h.code[pc];
            pc += 1;
            if op < CALL {
                stack[top] = self.operand(op, args);
                top += 1;
            } else if op >= BIND_PI {
                if op == PROJECT {
                    let ci = self.h.code[pc];
                    let field = self.h.code[pc + 1];
                    pc += 2;
                    stack[top - 1] = self.mk(Node::Proj(ci, field, stack[top - 1]))?;
                } else {
                    // A domain can refer only to arguments checked before it.
                    let d = stack[top - 1];
                    stack[top - 1] = self.build_binder(op, pc, d, args, inputs)?;
                    pc += 3;
                }
            } else {
                let n = (op ^ CALL) as usize;
                let base = top - n - 1;
                let f = stack[base];
                let actual = &stack[base + 1..top];
                // Exactly the typed application constructor in build(false).
                let out = if let Node::Lam(_, scope) = self.node(f) {
                    self.k.enter()?;
                    let v = self.template_call(scope, actual);
                    self.k.leave();
                    v?
                } else {
                    self.apps(f, actual)?
                };
                stack[base] = out;
                top = base + 1;
            }
        }
        debug_assert_eq!(top, 1);
        Ok(stack[0])
    }

    // Conversion already has a typing premise. Only complete Pi programs
    // of this exact arity can supply their final piece independently.
    // A delta program also uses a tagged offset, but lives on the definition's constant.
    // This produces a value, never a checked application judgment.
    #[inline]
    pub(super) fn signature_result(&mut self, ty: Id, args: Args) -> R<Option<Id>> {
        let Some(at) = address(self.info(ty).whnf) else {
            return Ok(None);
        };
        if args.len == 0 || !matches!(self.node(ty), Node::Pi(..)) {
            return Ok(None);
        }
        let ends = self.h.code[at];
        if ends.count_ones() != args.len {
            return Ok(None);
        }
        // Each set bit terminates one complete postfix expression. Removing
        // the last leaves zero for a unary signature (no earlier pieces).
        let len = u32::BITS - ends.leading_zeros();
        let domains = ends ^ (1 << (len - 1));
        let start = at + 1 + (u32::BITS - domains.leading_zeros()) as usize;
        let end = at + 1 + len as usize;
        self.k.steps_by((end - start) as u64)?;
        if start + 1 == end {
            return Ok(Some(self.operand(self.h.code[start], args)));
        }
        self.run_piece(start, end, args, args.len).map(Some)
    }

    // A Pi may share an instantiated signature with several heads.
    // Compile its literal domains, never an actual argument judgment.
    // Every invocation still checks all actual operands, in original order.
    #[inline]
    pub(super) fn signature_plan(&mut self, ty: Id, args: Args) -> R<Option<Id>> {
        let Node::Pi(first, s) = self.node(ty) else {
            return Ok(None);
        };
        if s.li == NONE || s.env != 0 || args.len > u32::BITS || args.len == 0 {
            return Ok(None);
        }
        let mut tag = self.info(ty).whnf;
        if tag == NONE {
            self.info_mut(ty).whnf = SEEN_ONCE;
            return Ok(None);
        }
        if tag == SEEN_ONCE {
            tag = self.compile_signature(s, args.len)?;
            if tag == NONE {
                return Ok(None);
            }
            // If resolving closed constants populated the actual WHNF, leave
            // that result in place. No unfinished program is visible.
            if self.info(ty).whnf == SEEN_ONCE {
                self.info_mut(ty).whnf = tag;
            }
        }
        let Some(at) = address(tag) else {
            return Ok(None);
        };
        let ends = self.h.code[at];
        if ends.count_ones() != args.len {
            return Ok(None);
        }
        self.run_signature(at + 1, ends, args, first).map(Some)
    }

    #[inline(never)]
    fn compile_signature(&mut self, s: Scope, len: u32) -> R<u32> {
        let mut p = Program::new(1, s.li);
        let mut ends = 0;
        let mut body = s.body;
        while p.inputs < len {
            self.k.step()?;
            let row = self.k.exprs.get(body, self.k.b)?;
            let Some((dom, cod)) = row.pi_operands(self.k.exprs, self.k.b)? else {
                return Ok(NONE);
            };
            if !self.compile_piece(&mut p, dom)? {
                return Ok(UNSUPPORTED);
            }
            // Every successful piece emits at least one word. Even a
            // projection or binder ends after all its immediate words.
            ends |= 1u32 << (p.len - 1);
            p.inputs += 1;
            body = cod;
        }
        // A partial use may precede a complete use. Don't disable the
        // signature merely because this particular call stopped too soon.
        if self
            .k
            .exprs
            .get(body, self.k.b)?
            .pi_operands(self.k.exprs, self.k.b)?
            .is_some()
        {
            return Ok(NONE);
        }
        if !self.compile_piece(&mut p, body)? {
            return Ok(UNSUPPORTED);
        }
        ends |= 1u32 << (p.len - 1);
        self.save_program(&p, ends)
    }

    // Only the checked prefix may supply captured variables.
    #[inline(never)]
    fn build_binder(&mut self, op: u32, pc: usize, domain: Id, args: Args, inputs: u32) -> R<Id> {
        let body = ExprId::from_stored_original(self.h.code[pc]);
        let li = self.h.code[pc + 1];
        let mask = self.h.code[pc + 2];
        self.captured_binder(
            op == BIND_LAMBDA,
            domain,
            Scope { body, env: 0, li },
            mask,
            Some(args.take(inputs)),
        )
    }

    #[inline(never)]
    fn compile_delta(&mut self, s: Scope, supplied: u32) -> R<u32> {
        let mut e = s.body;
        let mut inputs = 1;
        loop {
            self.k.step()?;
            let n = self.k.exprs.get(e, self.k.b)?;
            let Some((_, next)) = n.lambda_operands(self.k.exprs, self.k.b)? else {
                break;
            };
            if inputs == supplied {
                return Ok(NONE);
            }
            if inputs == u32::BITS {
                return Ok(UNSUPPORTED);
            }
            inputs += 1;
            e = next;
        }
        let mut p = Program::new(inputs, s.li);
        let ok = self.compile_piece(&mut p, e)?;
        if !ok {
            return Ok(UNSUPPORTED);
        }
        // A definition has a single body and no domain checks.
        self.save_program(&p, (p.inputs << 8) | p.len as u32)
    }

    fn save_program(&mut self, p: &Program, header: u32) -> R<u32> {
        let code = &mut self.h.code;
        let at = code.len();
        if at >= (SEEN_ONCE - TYPED_BIT - 1) as usize {
            return Ok(UNSUPPORTED);
        }
        room(self.k.b, &mut self.reserved, code, p.len + 1)?;
        code.push(header);
        code.extend_from_slice(&p.words[..p.len]);
        Ok(TYPED_BIT | (at as u32 + 1))
    }

    fn compile_piece(&mut self, p: &mut Program, e: ExprId) -> R<bool> {
        if p.len == WORDS || p.left == 0 {
            return Ok(false);
        }
        p.left -= 1;
        self.k.enter()?;
        let result = self.compile_node(p, e);
        self.k.leave();
        result
    }

    fn compile_node(&mut self, p: &mut Program, e: ExprId) -> R<bool> {
        let n = self.k.exprs.get(e, self.k.b)?;
        if n.has_free() {
            return Ok(false);
        }
        if let Some(i) = n.bound_index() {
            return Ok(i < p.inputs && p.emit(TYPED_BIT | (p.inputs - 1 - i)));
        }
        if !n.has_loose_bvars() {
            return Ok(p.emit(self.eval(e, 0, p.li)?));
        }
        if n.is_application() {
            // Match the inline application width. Wider source spines
            // follow their usual constructor, including its beta policy.
            let mut operands = [e; 16];
            let mut base = operands.len();
            let mut node = n;
            while let Some((f, x)) = node.application_operands(self.k.b) {
                self.k.step()?;
                if base == 1 {
                    return Ok(false);
                }
                base -= 1;
                operands[base] = x;
                node = self.k.exprs.get(f, self.k.b)?;
            }
            if !self.compile_piece(p, node.id())? {
                return Ok(false);
            }
            for &x in &operands[base..] {
                if !self.compile_piece(p, x)? {
                    return Ok(false);
                }
            }
            return Ok(p.emit(CALL | (operands.len() - base) as u32));
        }
        let (op, domain, body) = match n.kind(self.k.exprs, self.k.levels, self.k.b)? {
            ExprKind::Projection(name, field, x) => {
                let ci = self.k.const_info(name)?;
                return Ok(self.compile_piece(p, x)?
                    && p.emit(PROJECT)
                    && p.emit(ci)
                    && p.emit(field));
            }
            ExprKind::Lambda(_, d, b, _) => (BIND_LAMBDA, d, b),
            ExprKind::Pi(_, d, b, _) => (BIND_PI, d, b),
            _ => return Ok(false),
        };
        // Only compile the domain at this depth. A nested body can have
        // a very different context, so retain its original syntax.
        let row = self.k.exprs.get(body, self.k.b)?;
        let Some(mask) = row.plain_binding_mask() else {
            return Ok(false);
        };
        let parents = mask >> 1;
        if u32::BITS - parents.leading_zeros() > p.inputs {
            return Ok(false);
        }
        let li = if row.has_param() { p.li } else { 0 };
        Ok(self.compile_piece(p, domain)?
            && p.emit(op)
            && p.emit(body.slot())
            && p.emit(li)
            && p.emit(parents))
    }
}
