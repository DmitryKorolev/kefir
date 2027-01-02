//! Check closed generated telescopes under injective renaming in signature-only staging.
use super::*;

/// Facts fixed for one `with_rule_domains` session: the closed prefix domains
/// shared by every generated rule, the session binders they were closed over
/// (outermost first), and whether each binder's generated type is the same
/// handle as its checked context type. They are syntactic and local-context
/// facts: the binders stay entered and the handles stay live for the whole
/// session, so they hold across the session's signature staging and per-recursor
/// universe scopes. Borrowed from session-local storage; never stored beyond it.
/// Tests may opt in to re-verifying each skip; charges are otherwise unchanged.
#[derive(Clone, Copy)]
pub(in super::super) struct Shared<'a> {
    pub(in super::super) domains: &'a [ExprId],
    pub(in super::super) ids: &'a [u32],
    pub(in super::super) trusted: &'a [bool],
}

#[derive(Clone, Copy)]
enum Query {
    Rule(ExprId),
    RecursorType,
}

// These IDs are innermost first, matching Binding::Instantiate. The bound
// limits only this query; ordinary formation and applied checking stay available.
// 256 covers every generated rule on the standing inputs (the largest nested
// block, Cutsat.EqCnstr, needs about 100); wider rules take the ordinary route.
const ARITY: usize = 256;
struct Assumptions {
    args: [ExprId; ARITY],
    ids: [u32; ARITY],
    len: usize,
}

impl Assumptions {
    fn new(root: ExprId) -> Self {
        Self {
            args: [root; ARITY],
            ids: [0; ARITY],
            len: 0,
        }
    }

    fn push(&mut self, work: &mut Working<'_>, arg: ExprId) -> Result<bool, Stop> {
        let ExprKind::Free(id) = kind(work, arg)? else {
            return Ok(false);
        };
        if self.len == self.args.len() {
            return Ok(false);
        }
        work.budget.charge_work(self.len as u64 + 1)?;
        if self.ids[..self.len].contains(&id)
            || work.context.get(id, work.budget)?.value().is_some()
        {
            return Ok(false);
        }
        self.args[self.len] = arg;
        self.ids[self.len] = id;
        self.len += 1;
        Ok(true)
    }
}

/// All callers independently check universe scope on the closed source root.
/// The active locals and the signature-only stage remain fixed through cleanup.
fn query(
    work: &mut Working<'_>,
    mut head: ExprId,
    bindings: &Assumptions,
    query: Query,
    shared: Option<Shared<'_>>,
    scope: Scope<'_>,
    environment: &Environment,
) -> Result<bool, Stop> {
    let args = &bindings.args[..bindings.len];
    let ids = &bindings.ids[..bindings.len];
    // The outermost arguments are exactly the session binders, so a shared
    // domain instantiated here is the binder's generated type (close_domain
    // abstracted precisely these identities, innermost first).
    let shared = shared.filter(|s| {
        let m = s.ids.len().min(ids.len());
        (0..m).all(|j| ids[ids.len() - 1 - j] == s.ids[j])
    });
    let expressions = work.expressions.watermark();
    let levels = work.levels.len();
    // Binding and schema matching keep their scratch local; formation_check
    // retires its value arena before returning. Neither operation enters a
    // caller local or installs a signature. Every root retained by the caller
    // therefore predates these marks on both success and refusal.
    let result = (|| {
        if let Query::Rule(expected) = query
            && work.expressions.get(expected, work.budget)?.has_free()
        {
            let abstracted = work.expressions.bind(
                expected,
                0,
                Binding::Abstract(ids),
                work.levels,
                work.names,
                work.budget,
            )?;
            if work.expressions.get(abstracted, work.budget)?.has_free() {
                return Ok(false);
            }
        }
        for i in (0..args.len()).rev() {
            let (dom, body) = match (query, kind(work, head)?) {
                (Query::Rule(_), ExprKind::Lambda(_, dom, body, _))
                | (Query::RecursorType, ExprKind::Pi(_, dom, body, _)) => (dom, body),
                _ => return Ok(false),
            };
            let outer = args.len() - 1 - i;
            if let Some(s) = shared
                && outer < s.ids.len()
                && s.domains.get(outer) == Some(&dom)
                && s.trusted.get(outer) == Some(&true)
            {
                // Invariant: `with_rule_domains` produced this
                // handle by abstracting the binder's generated type over exactly
                // the session identities `s.ids[..outer]`, innermost first, and
                // the filter above established that `args[i + 1..]` are those
                // identities. Instantiation inverts abstraction, so the opened
                // domain is the generated type, which `trusted` records to be the
                // checked context type of `ids[i]` itself. Tests that opt in
                // recompute the skipped comparison and require it to hold.
                head = body;
                continue;
            }
            let opened = if work.expressions.get(dom, work.budget)?.loose_range() == 0 {
                dom
            } else {
                work.expressions.bind(
                    dom,
                    0,
                    Binding::Instantiate(&args[i + 1..]),
                    work.levels,
                    work.names,
                    work.budget,
                )?
            };
            let ty = work.context.get(ids[i], work.budget)?.ty();
            if opened != ty && !matches(work, opened, ty)? {
                return Ok(false);
            }
            head = body;
        }
        let opened = work.expressions.bind(
            head,
            0,
            Binding::Instantiate(args),
            work.levels,
            work.names,
            work.budget,
        )?;
        // All opened domains match the checked assumption types. Distinct
        // variables and support of the original expected type permit the
        // inverse renaming of this independently established body judgment.
        match query {
            Query::Rule(expected) => {
                work.check_formation_rule(opened, expected, scope, environment)
            }
            // Each matched Pi domain already has a sort. This consumer only
            // asks for existence of the iterated imax of those sorts and the
            // checked suffix sort; neither a level nor a path escapes.
            Query::RecursorType => Ok(work
                .try_formation_sort(opened, scope, environment)?
                .is_some()),
        }
    })()?;
    work.retire_rule_probe(expressions, levels)?;
    Ok(result)
}

/// Check the actual closed lambda applied to the actual arguments.
pub(super) fn check(
    work: &mut Working<'_>,
    rhs: ExprId,
    applied: ExprId,
    expected: ExprId,
    shared: Option<Shared<'_>>,
    scope: Scope<'_>,
    environment: &Environment,
) -> Result<bool, Stop> {
    if scope.formation.is_none() || scope.mode != Mode::Safe || rhs == applied {
        return Ok(false);
    }
    let root = work.expressions.get(rhs, work.budget)?;
    if root.has_free()
        || root.loose_range() != 0
        || work.expressions.get(expected, work.budget)?.loose_range() != 0
    {
        return Ok(false);
    }
    let mut bindings = Assumptions::new(rhs);
    let mut head = applied;
    while head != rhs {
        let ExprKind::App(f, a) = kind(work, head)? else {
            return Ok(false);
        };
        if !bindings.push(work, a)? {
            return Ok(false);
        }
        head = f;
    }
    let result = query(
        work,
        rhs,
        &bindings,
        Query::Rule(expected),
        shared,
        scope,
        environment,
    )?;
    Ok(result)
}

impl Scratch {
    /// The caller requests formation only. Its original ordinary check ignores
    /// the returned path. The recursor itself has not entered the staged signature.
    pub(in super::super) fn formed_recursor_type(
        &self,
        work: &mut Working<'_>,
        root: ExprId,
        scope: Scope<'_>,
        environment: &Environment,
    ) -> Result<bool, Stop> {
        if scope.formation.is_none() || scope.mode != Mode::Safe {
            return Ok(false);
        }
        let node = work.expressions.get(root, work.budget)?;
        if node.has_free() || node.loose_range() != 0 {
            return Ok(false);
        }
        let base = self.parameters + self.indices;
        let mut bindings = Assumptions::new(root);
        for b in self.binders[..self.parameters]
            .iter()
            .chain(&self.binders[base..])
            .rev()
        {
            if !bindings.push(work, b.expression)? {
                return Ok(false);
            }
        }
        if bindings.len == 0 {
            return Ok(false);
        }
        let result = query(
            work,
            root,
            &bindings,
            Query::RecursorType,
            None,
            scope,
            environment,
        )?;
        Ok(result)
    }
}
