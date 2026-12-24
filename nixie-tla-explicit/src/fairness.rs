//! The fairness a specification assumes, clause by clause: its instances, and
//! whether a cycle of concrete states satisfies them.

use std::sync::Arc;

use nixie_tla::kera::{Kera, KeraRef, Name};
use nixie_tla::{Evaluator, Lowerer, Value};
use nixie_tla_syntax::ast::{FairnessKind, Ident, Junct, Pattern, QuantKind};
use nixie_tla_syntax::{Expr, ExprKind, FairnessClause, Module};

use crate::trace::State;

/// Weak (`WF`) or strong (`SF`) fairness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// `WF_v(A)`: continuously enabled, then taken infinitely often.
    Weak,
    /// `SF_v(A)`: enabled infinitely often, then taken infinitely often.
    Strong,
}

/// One fairness assumption the lasso search makes: `WF_v(A)` or `SF_v(A)`
/// for one action, with the quantifiers of `\A p \in P : …` instantiated.
#[derive(Debug, Clone)]
pub struct Instance {
    /// Weak or strong.
    pub kind: Kind,
    /// The clause this instance instantiates, briefly rendered.
    pub rendered: String,
    /// The binders instantiated: `(name, its value)`, what the evaluator
    /// binds to read [`Instance::step`] on a concrete state.
    pub bindings: Vec<(Name, Value)>,
    /// `c \in P`, one per instantiated binder group: the instance is an
    /// assumption for a real member only.
    pub guards: Vec<KeraRef>,
    /// The action alone: `A` with the binders instantiated.
    pub action: KeraRef,
    /// The subscript as a state function.
    pub subscript: KeraRef,
    /// `⟨A⟩_v`: the action, and the subscript's variables changing.
    pub step: KeraRef,
}

/// A stack entry of [`decompose`]: the clause (or part of one) still to
/// read, in its module, under the quantifiers scoped above it, and through
/// the named instances it was reached by (`K!Fairness` inside `Y!Spec`: `Y`,
/// then `K`) – whose substitutions every node found in it is lowered under.
type Pending<'a> = (
    &'a Module,
    &'a Expr,
    Vec<(&'a Pattern, &'a Expr)>,
    Vec<(&'a Expr, bool)>,
    Vec<String>,
);

/// One `WF`/`SF` node of a clause, with the quantifiers above it.
struct Raw<'a> {
    kind: Kind,
    subscript: &'a Expr,
    action: &'a Expr,
    binders: Vec<(&'a Pattern, &'a Expr)>,
    /// The conditions the node sits under (`IF c THEN … ELSE …`, `c =>
    /// …`), each with the polarity it must have: decided per instance.
    conditions: Vec<(&'a Expr, bool)>,
    home: &'a Module,
    /// The named instances the node was reached through, outermost first
    /// (`Y!Spec`'s fairness through `Y`; `K!Fairness` inside it through `Y`
    /// and `K`), if any: the ones its parts are lowered under.
    through: Vec<String>,
}

/// Split a clause into its fairness nodes, each with the quantifiers that
/// scope it. `\A p \in P : WF_v(A(p)) /\ SF_w(B(p))` is two.
///
/// A name the clause stands for is expanded as the specification's own walk
/// expands one: `K!Fairness`, a temporal-level member of a named instance of
/// no parameters, is read in the instantiated module and **through** the
/// instance ([`Lowerer::named_temporal_member`]); a bare `Delivers`, a
/// temporal-level definition where it is written ([`Lowerer::temporal_named`]).
/// A clause of a behaviour formula reached through an instance (`Spec ==
/// Y!Spec`, `FairnessClause::through`) is read through it, and a member
/// inside it through both. The first thing that is neither is the error, by
/// name.
fn decompose<'a>(
    clause: &FairnessClause<'a>,
    low: &mut Lowerer<'a>,
) -> Result<Vec<Raw<'a>>, String> {
    let mut out = Vec::new();
    let through: Vec<String> = clause.through.clone();
    let mut stack: Vec<Pending<'a>> =
        vec![(clause.home, clause.expr, Vec::new(), Vec::new(), through)];
    while let Some((home, e, binders, conditions, through)) = stack.pop() {
        let not_fairness = || {
            format!(
                "`{}` is not a fairness condition",
                nixie_tla_syntax::behavior::brief(e)
            )
        };
        match &e.kind {
            ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } => {
                stack.push((home, inner, binders, conditions, through));
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut yes = conditions.clone();
                yes.push((cond, true));
                let mut no = conditions;
                no.push((cond, false));
                stack.push((home, else_branch, binders.clone(), no, through.clone()));
                stack.push((home, then_branch, binders, yes, through));
            }
            ExprKind::Infix { op, lhs, rhs, .. } if op == "=>" => {
                let mut c = conditions;
                c.push((lhs, true));
                stack.push((home, rhs, binders, c, through));
            }
            // `c \/ F` is `~c => F`: fairness behind a constant, written
            // as a disjunction (`~On \/ (WF … /\ SF …)`).
            ExprKind::Infix { op, lhs, rhs, .. } if op == "\\/" => {
                let mut c = conditions;
                c.push((lhs, false));
                stack.push((home, rhs, binders, c, through));
            }
            ExprKind::Quant {
                kind: QuantKind::Forall,
                bounds,
                body,
            } => {
                let mut scoped = binders;
                for b in bounds {
                    for p in &b.patterns {
                        scoped.push((p, &b.domain));
                    }
                }
                stack.push((home, body, scoped, conditions, through));
            }
            ExprKind::Junction {
                kind: Junct::And,
                items,
            } => {
                for item in items.iter().rev() {
                    stack.push((
                        home,
                        item,
                        binders.clone(),
                        conditions.clone(),
                        through.clone(),
                    ));
                }
            }
            ExprKind::Infix { op, lhs, rhs, .. } if op == "/\\" => {
                stack.push((
                    home,
                    rhs,
                    binders.clone(),
                    conditions.clone(),
                    through.clone(),
                ));
                stack.push((home, lhs, binders, conditions, through));
            }
            ExprKind::Fairness {
                kind,
                subscript,
                body,
            } => out.push(Raw {
                kind: if kind == &FairnessKind::Weak {
                    Kind::Weak
                } else {
                    Kind::Strong
                },
                subscript: subscript.as_ref(),
                action: body.as_ref(),
                binders,
                conditions,
                home,
                through,
            }),
            ExprKind::UnboundedQuant {
                kind: QuantKind::Forall,
                ..
            } => {
                return Err(format!(
                    "`{}` quantifies a fairness condition over an unbounded set; the members to \
                     instantiate it per process are not known",
                    clause.rendered
                ));
            }
            // `K!Fairness`: a temporal-level member of a named instance,
            // its body read in the instantiated module, through the instance
            // and through any the clause is already read through.
            ExprKind::Name(q) if q.is_qualified() => match low.named_temporal_member(home, q) {
                Some((target, body)) => {
                    let mut inner = through;
                    inner.push(q.path[0].name.clone());
                    stack.push((target, body, binders, conditions, inner))
                }
                None => {
                    return Err(format!(
                        "`{}` is not a fairness condition: `{}` is not a temporal-level member of \
                         a named instance of no parameters",
                        clause.rendered,
                        nixie_tla_syntax::behavior::brief(e)
                    ));
                }
            },
            // A definition the clause names, or one named inside it, that is
            // temporal-level where it is written: its body, as the
            // specification's walk expands such a name.
            ExprKind::Name(q) => match q.base() {
                Some(id) => match low.temporal_named(home, &id.name) {
                    Some((m, body)) => stack.push((m, body, binders, conditions, through)),
                    None => return Err(not_fairness()),
                },
                None => return Err(not_fairness()),
            },
            _ => return Err(not_fairness()),
        }
    }
    Ok(out)
}

/// One part of a fairness node – its subscript, action, a domain or a
/// condition – lowered in the node's own module: through the named
/// instances it was reached by, under their substitutions; at the root, as
/// the role of a formula written inline is.
fn lower_part<'a>(
    low: &mut Lowerer<'a>,
    root: &'a Module,
    raw: &Raw<'a>,
    e: &'a Expr,
    rendered: &str,
) -> Result<KeraRef, String> {
    let named = |e: nixie_tla::LowerError| format!("`{rendered}`: {e}");
    if raw.through.is_empty() {
        low.lower_expr_in(root, raw.home, e).map_err(named)
    } else {
        low.lower_expr_through(&raw.through, e).map_err(named)
    }
}

/// Lower every clause to the instances the lasso encoding assumes.
///
/// `low` is the specification's own lowerer (so a `.cfg`'s substitutions
/// reach the clause's names) and `root` the module the check reads roles in.
///
/// # Errors
///
/// The first construct that cannot be assumed faithfully, by name: a
/// fairness domain without statically known members, a tuple pattern over
/// a non-tuple candidate, a primed subscript, a lowering error.
pub fn lower<'a>(
    clauses: &[FairnessClause<'a>],
    low: &mut Lowerer<'a>,
    root: &'a Module,
) -> Result<Vec<Instance>, String> {
    let mut out: Vec<Instance> = Vec::new();
    let mut eval = Evaluator::new();
    for clause in clauses {
        for raw in decompose(clause, low)? {
            let lowered = |low: &mut Lowerer<'a>, e: &'a Expr| {
                lower_part(low, root, &raw, e, &clause.rendered)
            };
            let subscript = lowered(low, raw.subscript)?;
            if crate::roles::mentions_prime(&subscript) {
                return Err(format!(
                    "`{}` has a primed subscript; the subscript of a fairness condition is a \
                     state function",
                    clause.rendered
                ));
            }
            // The domains, once; their candidates are what the clause is
            // instantiated over.
            let mut domains = Vec::with_capacity(raw.binders.len());
            for (pattern, domain) in &raw.binders {
                let d = lowered(low, domain)?;
                let candidates = crate::frames::closed_elements(&d, crate::frames::MAX_CANDIDATES)
                    .ok_or_else(|| {
                        format!(
                            "`{}` quantifies fairness over a set with no statically known members; \
                         the instances to assume it per member are not known",
                            clause.rendered
                        )
                    })?;
                domains.push((*pattern, d, candidates));
            }
            // Instantiate: every combination of the binder groups' candidates.
            let mut combos: Vec<Vec<(&Pattern, KeraRef)>> = vec![Vec::new()];
            for (pattern, _, candidates) in &domains {
                let mut next = Vec::new();
                for c in &combos {
                    for cand in candidates {
                        let mut c = c.clone();
                        c.push((*pattern, Arc::clone(cand)));
                        next.push(c);
                    }
                }
                combos = next;
            }
            for combo in combos {
                let mut guards = Vec::new();
                let mut bindings: Vec<(Name, Value)> = Vec::new();
                for ((pattern, domain, _), (_, cand)) in domains.iter().zip(&combo) {
                    guards.push(Kera::In(Arc::clone(cand), Arc::clone(domain)).rc());
                    let parts: Vec<KeraRef> = match (pattern, cand.as_ref()) {
                        (Pattern::Name(_), _) => vec![Arc::clone(cand)],
                        (Pattern::Tuple(ids), Kera::Tuple(xs)) if ids.len() == xs.len() => {
                            xs.iter().map(Arc::clone).collect()
                        }
                        (Pattern::Tuple(_), _) => {
                            return Err(format!(
                                "`{}` binds a tuple pattern over a candidate that is not a \
                                 tuple of the same arity",
                                clause.rendered
                            ));
                        }
                    };
                    for (id, part) in idents(pattern).zip(&parts) {
                        let value = eval
                            .eval(part)
                            .map_err(|e| format!("`{}`: {e}", clause.rendered))?;
                        bindings.push((Name::from(id.name.clone()), value));
                        low.bind_constant(&id.name, Arc::clone(part));
                    }
                }
                // The conditions the node sits under, decided for this
                // instance: from its bound values and the constants alone.
                // One that reads the state is refused – a fairness conjunct
                // of the specification is a formula of the behaviour's
                // first state, and a guard read per state would assume it
                // elsewhere.
                let mut applies = Ok(true);
                for (cond, polarity) in &raw.conditions {
                    let decided = lowered(low, cond).and_then(|c| {
                        eval.eval(&c).map_err(|e| {
                            format!(
                                "`{}`: a condition of the fairness clause must be decided \
                                     by its bound values and the constants ({e})",
                                clause.rendered
                            )
                        })
                    });
                    match decided {
                        Ok(Value::Bool(b)) if b == *polarity => {}
                        Ok(Value::Bool(_)) => {
                            applies = Ok(false);
                            break;
                        }
                        Ok(other) => {
                            applies = Err(format!(
                                "`{}`: a condition of the fairness clause is {}, not a boolean",
                                clause.rendered,
                                other.kind()
                            ));
                            break;
                        }
                        Err(e) => {
                            applies = Err(e);
                            break;
                        }
                    }
                }
                let action = lowered(low, raw.action);
                // Withdraw the bindings before anything else is lowered.
                for (name, _) in &bindings {
                    low.unbind_constant(name.as_str());
                }
                if !applies? {
                    continue;
                }
                let action = action?;
                let step = Kera::And(vec![Arc::clone(&action), changed(&subscript)]).rc();
                out.push(Instance {
                    kind: raw.kind,
                    rendered: clause.rendered.clone(),
                    bindings,
                    guards,
                    action,
                    subscript: Arc::clone(&subscript),
                    step,
                });
            }
        }
    }
    Ok(out)
}

/// The identifiers a bound pattern names, in order.
fn idents(pattern: &Pattern) -> impl Iterator<Item = &Ident> {
    let names: Vec<&Ident> = match pattern {
        Pattern::Name(id) => vec![id],
        Pattern::Tuple(ids) => ids.iter().collect(),
    };
    names.into_iter()
}

/// `v' # v` for a subscript: for a tuple, **some** component changes. It
/// is the exact negation of `UNCHANGED v` – `<<A>>_<<a, b>>` is
/// `A /\ (a' # a \/ b' # b)` in TLA+ – and the first version here
/// required every component to change. With the usual `vars == <<x, y>>`
/// that read a step as taken only when both variables moved, so an action
/// that moves one of them was never "taken" on its own cycle: enabled at
/// every state of it and taken nowhere is the definition of a `WF`
/// violation, and a fair lasso was ruled out as unfair.
fn changed(subscript: &KeraRef) -> KeraRef {
    let differs =
        |x: &KeraRef| Kera::Not(Kera::Eq(Kera::Prime(Arc::clone(x)).rc(), Arc::clone(x)).rc()).rc();
    if let Kera::Tuple(items) = subscript.as_ref() {
        return Kera::Or(items.iter().map(differs).collect()).rc();
    }
    differs(subscript)
}

/// What a concrete examination of a candidate lasso found about its fairness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// Every assumption holds of the lasso's cycle.
    Satisfied,
    /// An assumption is violated: the lasso is not a behaviour of the
    /// specification. Per violated instance, the cycle states the examination
    /// **found enabling** its action – all of them for `WF`, some for `SF` –
    /// which is what a block may generalize from: for `WF`, any lasso whose
    /// cycle stays within those states; for `SF`, any lasso whose cycle
    /// contains one of them; and, in both, that takes no step of the
    /// instance's action – unfair by the same evidence.
    Violated {
        /// `(instance, cycle positions that enable its action)`.
        by: Vec<(usize, Vec<usize>)>,
        /// Which clause, and why, for the diagnostic.
        why: String,
    },
}

/// Whether each fairness instance is *assumed* of a state: its guards hold.
/// A candidate the domain did not admit makes no assumption.
///
/// # Errors
///
/// The first guard the evaluator cannot decide.
pub fn assumed(instances: &[Instance], state: &State) -> Result<Vec<bool>, String> {
    let mut ev = Evaluator::new();
    let mut out = Vec::with_capacity(instances.len());
    for inst in instances {
        let mut holds = true;
        for g in &inst.guards {
            match ev.eval_state(g, state) {
                Ok(Value::Bool(b)) => holds &= b,
                Ok(v) => {
                    return Err(format!(
                        "`{}`: its domain membership evaluated to {v}, not a Boolean",
                        inst.rendered
                    ));
                }
                Err(e) => {
                    return Err(format!(
                        "`{}`: its domain membership could not be evaluated: {e}",
                        inst.rendered
                    ));
                }
            }
        }
        out.push(holds);
    }
    Ok(out)
}

/// Whether each instance's action is taken on a concrete step `(a, b)`.
///
/// # Errors
///
/// The first step the evaluator cannot decide.
pub fn taken_on(instances: &[Instance], a: &State, b: &State) -> Result<Vec<bool>, String> {
    taken_where(instances, &vec![true; instances.len()], a, b)
}

/// [`taken_on`] of the instances `assumed` marks; `false` of the others, whose
/// actions are not evaluated. An instance that is not assumed is of a value
/// outside its quantifier's domain (`\A t \in IF Third THEN {"a", "b"} ELSE
/// {"a"}`, instantiated at `"b"` with `Third` false), and its action need not
/// have a value there: `st["b"]` is outside `st`'s domain.
fn taken_where(
    instances: &[Instance],
    assumed: &[bool],
    a: &State,
    b: &State,
) -> Result<Vec<bool>, String> {
    let mut ev = Evaluator::new();
    let mut out = Vec::with_capacity(instances.len());
    for (inst, assumed) in instances.iter().zip(assumed) {
        if !assumed {
            out.push(false);
            continue;
        }
        let mut env = a.clone();
        for (name, value) in &inst.bindings {
            env.insert(name.clone(), value.clone());
        }
        match ev.eval_action(&inst.step, &env, b) {
            Ok(Value::Bool(b)) => out.push(b),
            Ok(v) => {
                return Err(format!(
                    "`{}`: its action evaluates to {v} on a cycle step, not a Boolean",
                    inst.rendered
                ));
            }
            Err(e) => {
                return Err(format!(
                    "`{}`: its action could not be evaluated on a cycle step: {e}",
                    inst.rendered
                ));
            }
        }
    }
    Ok(out)
}

/// Evaluate a lasso's fairness on its concrete cycle: `cycle` are the cycle
/// states (positions `l..k-1` of the trace, so `cycle[i] -> cycle[i+1]` is a
/// step and the last returns to the first), `enabled_at` answers `ENABLED`
/// for an instance index and a state.
///
/// # Errors
///
/// The first instance or step that cannot be decided.
pub fn examine(
    instances: &[Instance],
    cycle: &[State],
    mut enabled_at: impl FnMut(usize, &State) -> Result<bool, String>,
) -> Result<Verdict, String> {
    let assumed = assumed(instances, &cycle[0])?;
    let mut taken = vec![false; instances.len()];
    for pair in cycle.windows(2) {
        let here = taken_where(instances, &assumed, &pair[0], &pair[1])?;
        for (t, h) in taken.iter_mut().zip(here) {
            *t |= h;
        }
    }
    // The closing step: the last state's successor is the first.
    let closing = taken_where(
        instances,
        &assumed,
        cycle.last().expect("non-empty"),
        &cycle[0],
    )?;
    for (t, h) in taken.iter_mut().zip(closing) {
        *t |= h;
    }
    let mut by: Vec<(usize, Vec<usize>)> = Vec::new();
    let mut why: Vec<String> = Vec::new();
    for (i, inst) in instances.iter().enumerate() {
        if !assumed[i] || taken[i] {
            continue;
        }
        let mut enabling = Vec::new();
        for (p, st) in cycle.iter().enumerate() {
            if enabled_at(i, st)? {
                enabling.push(p);
            }
        }
        let violated = match inst.kind {
            Kind::Weak => enabling.len() == cycle.len(),
            Kind::Strong => !enabling.is_empty(),
        };
        if violated {
            by.push((i, enabling));
            why.push(format!(
                "`{}`: the action is enabled at {} of the loop's {} state(s) and taken on no \
                 loop step",
                inst.rendered,
                by.last().map_or(0, |(_, e)| e.len()),
                cycle.len()
            ));
        }
    }
    if by.is_empty() {
        return Ok(Verdict::Satisfied);
    }
    Ok(Verdict::Violated {
        by,
        why: why.join("; "),
    })
}
