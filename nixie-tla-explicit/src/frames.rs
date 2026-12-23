//! Per-step candidate **universes** for set-valued state variables (issue #20).
//!
//! # The problem
//!
//! A set-valued `VARIABLE` encodes to one opaque set-sorted SMT variable per
//! step. The set theory reasons about it exactly – membership, union,
//! equality – but a **bounded quantifier** over it has nothing to instantiate
//! with: the encoder needs a candidate list, and an opaque variable has none.
//! That single gap is the corpus's largest blocker class.
//!
//! # The frame idea
//!
//! Apalache solves this with arena cells whose element lists are padded and
//! chosen by oracle constraints. Per this repository's design note, we keep
//! the native set theory and instead derive a candidate **universe** per
//! set-valued variable:
//!
//! * `U_v` starts as the elements of the value `Init` assigns (or the set an
//!   `v \in S` initial conjunct names).
//! * every assignment `v' = rhs` in `Next` contributes the elements of
//!   `rhs` – where reading a set-valued variable yields *its* universe, so
//!   `v' = v \ {t}` inherits and `v' = v \cup {..}` extends it; and
//!   existential binders over enumerable domains are instantiated per
//!   candidate, so `\E t \in v : v' = v \ {t}` stays inside `U_v`.
//! * the assignment set is iterated to a fixpoint (or the candidate budget,
//!   whichever comes first) and a variable whose fixpoint does not exist is
//!   simply **not framed** – it keeps today's honest refusal.
//!
//! # Why that is sound
//!
//! Membership is never taken on faith: a frame candidate is offered to the
//! solver guarded by `candidate \in v@k` on the **real** variable term, so an
//! over-approximate universe changes nothing about which behaviours exist.
//! What the universe must guarantee is the *other* direction – that no member
//! of `v@k` is missing – because a `\A x \in v` instantiated over a universe
//! that misses a member would skip it. The fixpoint guarantees it by
//! induction: `v@0`'s elements are `Init`'s assignment's elements, and every
//! `rhs`'s elements are in `U_v` by construction, so `v@k \subseteq U_v`
//! along every behaviour the transition allows. The bounded checker carries the
//! belt-and-suspenders form of that argument behind a paranoid flag: ask the
//! solver directly whether `Init /\ Trans_{<k} /\ ~(v@k \subseteq U_v)` is
//! satisfiable, and fail closed if it is.
//!
//! The walk is explicit-stack throughout: a lowered transition is
//! user-controlled input and this pass must not grow the native stack.

use std::collections::HashMap;
use std::sync::Arc;

use nixie_tla::kera::{Kera, KeraRef};
use nixie_tla::lower::subst_term;

/// The most members a set may have for a formula to be instantiated over them,
/// in the solver's encoding and in a quantified fairness clause.
pub const MAX_CANDIDATES: usize = 4_096;

/// The binders in scope at a node of the walk, for a binder that is **not**
/// instantiated per candidate because its values are sets or functions: the
/// domain of `\E X \in SUBSET S` has `2^|S|` members, and instantiating the
/// body over the *elements* of `S` (the reading an element binder gets)
/// would take `X` for one of them – `S' = X` then offers a string where a
/// set is expected, the assignment reads as unreadable, and the variable is
/// left unframed (`Fix365_ExistsSubset.tla`). What the analysis needs of
/// such a binder is one fact: every member `X` may have is a member of `S`.
#[derive(Debug, Clone)]
pub(crate) enum Bound {
    /// A set-valued binder over `SUBSET base`: its members are among the
    /// base's.
    Subset(KeraRef),
    /// A function-valued binder over `[set -> T]`: its keys are among the
    /// set's.
    Keys(KeraRef),
}

/// The binders in scope, by name (issue #20).
pub(crate) type Scope = HashMap<String, Bound>;

/// The analysis result: for each framable set-valued variable, its candidate
/// universe as kernel terms (state reads left symbolic – the solver ties
/// them; only *binder* variables are instantiated, and only over enumerable
/// domains).
#[derive(Debug, Default, Clone)]
pub struct Frames {
    /// One universe per variable name, in derivation order (deduplicated by
    /// term identity).
    pub universe: HashMap<String, Vec<KeraRef>>,
    /// Candidate **key** universes for the `DOMAIN` of function-valued state
    /// variables (issue #20, step 5): `b' = [x \in S |-> e]` contributes
    /// `elements(S)`, `b' = [b EXCEPT ![k] = v]` contributes the inherited
    /// keys plus `k`, `b' \in [S -> T]` contributes `elements(S)`. A
    /// bounded quantifier over `DOMAIN b` then instantiates over these,
    /// guarded by membership in the **real** domain term – the same
    /// solver-mediated presence the set frames use.
    pub fun_universe: HashMap<String, Vec<KeraRef>>,
    /// Candidate **range** universes for function-valued state variables
    /// whose values are sets (`msgs: A -> Set(MESSAGE)`, `mis.tla`): the
    /// members every `msgs[a]` may hold, closed under the assignments as the
    /// set frames are. A read `msgs[a]` – a native set term with no candidate
    /// list of its own – is then enumerated over it, guarded by membership in
    /// the real term, which is what lets a variant filter, a powerset or a
    /// quantifier over `msgs[a]` instantiate instead of declining.
    pub range_universe: HashMap<String, Vec<KeraRef>>,
}

/// The state key a function-into-sets variable's range universe is kept
/// under: the variable's own key holds its **domain** keys.
fn range_key(v: &str) -> String {
    format!("{v}@@range")
}

/// Why a variable could not be framed. Not an error – an unframed variable
/// keeps the previous behaviour, and the decline it produced.
#[derive(Debug, Clone, PartialEq, Eq)]
enum NoFrame {
    /// The universe outgrew the candidate budget.
    TooMany(usize),
    /// An assignment the analysis cannot read: the right-hand side is a set
    /// with no certain-superset reading (a powerset, a function set, a
    /// domain it cannot enumerate), so nothing it may add is known.
    Unreadable,
    /// The rounds ended with a universe still growing: none is a fixpoint.
    Unsettled,
}

/// The analysis input.
pub struct Input<'a> {
    /// The lowered `Init`.
    pub init: &'a KeraRef,
    /// The lowered (and skolemized) `Next`.
    pub next: &'a KeraRef,
    /// The set-valued state variables, by name.
    pub set_vars: Vec<String>,
    /// The function-valued state variables, by name – the subjects of the
    /// domain-key universes.
    pub fun_vars: Vec<String>,
    /// The function-valued state variables whose values are **sets**, by
    /// name – the subjects of the range universes (a subset of `fun_vars`).
    pub range_vars: Vec<String>,
    /// The candidate budget, the same ceiling the arena respects.
    pub max_candidates: usize,
}

/// Derive the frames, or the empty set where a variable cannot be framed.
#[must_use]
pub fn analyze(input: &Input<'_>) -> Frames {
    let mut state: HashMap<String, Result<Vec<KeraRef>, NoFrame>> = HashMap::new();
    for v in &input.set_vars {
        state.insert(v.clone(), Ok(Vec::new()));
    }
    for v in &input.fun_vars {
        state.entry(v.clone()).or_insert_with(|| Ok(Vec::new()));
    }
    for v in &input.range_vars {
        state.insert(range_key(v), Ok(Vec::new()));
    }
    // Which extractor an assignment's right-hand side gets: a set variable
    // contributes its elements, a function variable the keys of its domain,
    // a function into sets both (the range under its own key).
    let fun_set: std::collections::HashSet<String> = input.fun_vars.iter().cloned().collect();
    let range_set: std::collections::HashSet<String> = input.range_vars.iter().cloned().collect();
    let kinds = |v: &str| {
        if range_set.contains(v) {
            VarKind::FunIntoSet
        } else if fun_set.contains(v) {
            VarKind::Fun
        } else {
            VarKind::Set
        }
    };
    // An `Init` that never mentions a set variable leaves it at the empty
    // universe, which the transition's assignments may grow; one that
    // assigns it something the walk cannot read poisons it.
    // An assignment the walk cannot read poisons its variable, here and
    // at every later round: `S \in SUBSET (1..10)` says nothing about
    // which members `S` has, and no universe the transitions grow can be a
    // superset of them. (`--paranoid` found the omission on `Rand.tla`:
    // `S` took its *empty* initial universe for a frame, the transition's
    // `S' = (S \ {c}) \cup {c + c}` – `c` a skolem witness – grew it to
    // one term, and `S@0 \subseteq {c + c}` was falsified.)
    let mut unreadable: std::collections::HashSet<String> = std::collections::HashSet::new();
    // Iterate `Init`'s and the transition's assignments to a fixpoint –
    // `Init` in every round, not once as a seed: its assignments read each
    // other's variables too (`t = {4, 5} /\ s = t \cup {1}` gives `s` the
    // members of `t`, which `t`'s own assignment names in the same formula),
    // and a seed read against the empty state took `s` at `{1}` alone – the
    // universe missing exactly the members a quantifier would skip.
    // Termination: each round only adds candidates, and a universe past the
    // budget poisons its variable for good. The rounds are capped for cost,
    // and a run still growing at the cap frames nothing: a universe that is
    // not a fixpoint must not be handed out, since a quantifier
    // instantiated over it would skip exactly the members the next round
    // would have added (`x' = x \cup {m + 1}` under `\E m \in x` grows
    // by one a round, for as long as the budget allows, and `\A m \in x :
    // m <= 5` read over `1..5` alone held of a state holding `6`).
    let rounds = input
        .set_vars
        .len()
        .saturating_add(input.fun_vars.len())
        .saturating_add(input.range_vars.len())
        .saturating_mul(4)
        .saturating_add(16);
    // What each universe holds, by value, kept across the rounds. The
    // rounds' deduplication reads it; it once formatted every term of
    // every universe on every round, which was two thirds of the
    // preparation of a specification with many rounds.
    let mut held: HashMap<String, rustc_hash::FxHashSet<KeraRef>> = HashMap::new();
    let mut settled = false;
    for _ in 0..rounds {
        let mut grown = HashMap::new();
        collect_assignments(
            input.init,
            false,
            &state,
            &HashMap::new(),
            &kinds,
            &mut grown,
            input.max_candidates,
            &mut unreadable,
        );
        collect_assignments(
            input.next,
            true,
            &state,
            &HashMap::new(),
            &kinds,
            &mut grown,
            input.max_candidates,
            &mut unreadable,
        );
        let changed = merge_into(&mut state, &mut held, grown, input.max_candidates);
        poison(&mut state, &mut unreadable);
        if !changed {
            settled = true;
            break;
        }
    }
    if !settled {
        for u in state.values_mut() {
            if u.is_ok() {
                *u = Err(NoFrame::Unsettled);
            }
        }
    }
    let mut universes: HashMap<String, Vec<KeraRef>> = HashMap::new();
    let mut fun_universes: HashMap<String, Vec<KeraRef>> = HashMap::new();
    let mut range_universes: HashMap<String, Vec<KeraRef>> = HashMap::new();
    for (v, u) in state {
        if let Ok(elems) = u
            && !elems.is_empty()
        {
            if let Some(name) = v.strip_suffix("@@range") {
                range_universes.insert(name.to_string(), elems);
            } else if fun_set.contains(v.as_str()) {
                fun_universes.insert(v, elems);
            } else {
                universes.insert(v, elems);
            }
        }
    }
    // An empty universe is dropped: the walk cannot distinguish "empty" from
    // "unmentioned", and the conservative reading leaves the variable
    // unframed, declining as before.
    Frames {
        universe: universes,
        fun_universe: fun_universes,
        range_universe: range_universes,
    }
}

/// Mark every variable whose assignment this round could not be read as
/// unframed. Once poisoned, a variable stays so: `merge_into` only touches
/// the `Ok` entries.
fn poison(
    state: &mut HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    unreadable: &mut std::collections::HashSet<String>,
) {
    for v in unreadable.drain() {
        state.insert(v, Err(NoFrame::Unreadable));
    }
}

/// How a variable's assignment sites are read: the elements of the assigned
/// set, or the keys of the assigned function's domain.
#[derive(Clone, Copy, PartialEq, Eq)]
enum VarKind {
    Set,
    Fun,
    /// A function whose values are sets: its domain's keys and the members
    /// of its values are both collected.
    FunIntoSet,
}

/// Merge one round's collected candidates into the fixpoint state. `false`
/// when nothing changed – the fixpoint is reached.
fn merge_into(
    state: &mut HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    held: &mut HashMap<String, rustc_hash::FxHashSet<KeraRef>>,
    grown: HashMap<String, Vec<KeraRef>>,
    max_candidates: usize,
) -> bool {
    let mut changed = false;
    for (v, elems) in grown {
        if let Ok(cur) = state.entry(v.clone()).or_insert_with(|| Ok(Vec::new())) {
            // Deduplicated by value, not by pointer: a round's inherited
            // candidates come back as fresh `Arc`s of values already
            // present, and pointer identity would grow the universe with
            // value-duplicates until the budget poisons a variable whose
            // true universe is small.
            // A term may hold a memo table, which has interior mutability;
            // it hashes by its address and compares by pointer, so a
            // term's hash and equality do not change while it is in a set.
            #[allow(clippy::mutable_key_type)]
            let seen = held
                .entry(v.clone())
                .or_insert_with(|| cur.iter().cloned().collect());
            let mut poisoned = false;
            for e in elems {
                let e = eval_literal(&e).unwrap_or(e);
                if !seen.insert(Arc::clone(&e)) {
                    continue;
                }
                if cur.len() >= max_candidates {
                    poisoned = true;
                    break;
                }
                cur.push(e);
                changed = true;
            }
            if poisoned {
                state.insert(v, Err(NoFrame::TooMany(max_candidates)));
            }
        }
    }
    changed
}

/// Ground-evaluate one element to its literal, when it evaluates.
fn eval_literal(e: &KeraRef) -> Option<KeraRef> {
    let v = nixie_tla::Evaluator::new().eval(e).ok()?;
    value_literal(&v)
}

/// Walk a formula's conjunct/disjunct structure, instantiating enumerable
/// existential binders, and collect every set-variable assignment's element
/// terms into `out`.
fn collect_assignments(
    t: &KeraRef,
    next_state: bool,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    kinds: &dyn Fn(&str) -> VarKind,
    out: &mut HashMap<String, Vec<KeraRef>>,
    max_candidates: usize,
    unreadable: &mut std::collections::HashSet<String>,
) {
    nixie_base::stack_guard!();
    let mut work: Vec<&KeraRef> = vec![t];
    while let Some(cur) = work.pop() {
        match cur.as_ref() {
            Kera::And(xs) | Kera::Or(xs) => work.extend(xs.iter()),
            // An enumerable binder is instantiated per candidate: each
            // candidate's body is a behaviour the quantifier admits, so its
            // assignments are assignment sites. A binder over a domain with
            // no enumerable reading is left alone – its body is still walked
            // structurally, and any assignment under it that does not depend
            // on the binder is still collected (the symbolic reads stay
            // symbolic; presence is solver-mediated either way).
            //
            // A binder whose values are sets or functions is never
            // instantiated – `SUBSET S` has `2^|S|` members and `[S -> T]`
            // more – but is kept in [`Scope`] as one fact about its members
            // ([`Bound`]), so `S' = X` under `\E X \in SUBSET S` reads as
            // "the members of `S`", which is the cover the universe needs.
            Kera::Exists { var, set, body } | Kera::Forall { var, set, body } => {
                let bound = match set.as_ref() {
                    Kera::Powerset(base) => elements(base, state, scope, max_candidates)
                        .map(|_| Bound::Subset(Arc::clone(base))),
                    Kera::FunSet { set: keys, .. } => elements(keys, state, scope, max_candidates)
                        .map(|_| Bound::Keys(Arc::clone(keys))),
                    _ => None,
                };
                match bound {
                    Some(b) => {
                        let mut inner = scope.clone();
                        inner.insert(var.as_str().to_string(), b);
                        collect_assignments(
                            body,
                            next_state,
                            state,
                            &inner,
                            kinds,
                            out,
                            max_candidates,
                            unreadable,
                        );
                    }
                    None => match elements(set, state, scope, max_candidates) {
                        Some(dom) if dom.len() <= max_candidates => {
                            for d in dom {
                                let instantiated = subst_term(body, var, &d);
                                collect_assignments(
                                    &instantiated,
                                    next_state,
                                    state,
                                    scope,
                                    kinds,
                                    out,
                                    max_candidates,
                                    unreadable,
                                );
                            }
                        }
                        _ => work.push(body),
                    },
                }
            }
            // Both branches of an `IF` are behaviours; their assignments are
            // collected unconditionally, which only ever over-approximates
            // the universe – the guards are the solver's business.
            Kera::Ite(_, a, b) => {
                work.push(a);
                work.push(b);
            }
            Kera::Eq(lhs, rhs) => {
                collect_eq(
                    lhs,
                    rhs,
                    next_state,
                    state,
                    scope,
                    kinds,
                    out,
                    max_candidates,
                    unreadable,
                );
                collect_eq(
                    rhs,
                    lhs,
                    next_state,
                    state,
                    scope,
                    kinds,
                    out,
                    max_candidates,
                    unreadable,
                );
            }
            Kera::In(member, set) => {
                // The nondeterministic assignment shape `v' \in S` (in an
                // action) or `v \in S` (in `Init`). A function variable
                // over `[S -> T]` takes `S`'s elements for its keys (the
                // `\in [S -> T]` encoding pins the domain to exactly `S`).
                if let Some(v) = primed_or_plain_var(member, next_state) {
                    let rhs = match (kinds(&v), set.as_ref()) {
                        (VarKind::Fun | VarKind::FunIntoSet, Kera::FunSet { set: inner, .. }) => {
                            inner
                        }
                        _ => set,
                    };
                    // The keys alone are offered below; the range of a
                    // function into sets is read from the function set's
                    // codomain here, and from nothing else in this shape.
                    let keys_only = |n: &str| {
                        if n == v && kinds(n) == VarKind::FunIntoSet {
                            VarKind::Fun
                        } else {
                            kinds(n)
                        }
                    };
                    if kinds(&v) == VarKind::FunIntoSet
                        && let Kera::FunSet { cod, .. } = set.as_ref()
                    {
                        // `msgs \in [D -> SUBSET B]` (Fix365_ExistsSubset2):
                        // the values are subsets of `B`, so the members they
                        // may hold are `B`'s. Any other codomain says nothing
                        // the range can be read from.
                        let members = match cod.as_ref() {
                            Kera::Powerset(base) => elements(base, state, scope, max_candidates),
                            _ => None,
                        };
                        match members {
                            Some(ms) => {
                                let cur = out.entry(range_key(&v)).or_default();
                                for m in ms {
                                    if !cur.iter().any(|c| Arc::ptr_eq(c, &m)) {
                                        cur.push(m);
                                    }
                                }
                            }
                            None => {
                                unreadable.insert(range_key(&v));
                            }
                        }
                    }
                    if kinds(&v) == VarKind::Set {
                        offer_in_set_of_sets(
                            &v,
                            rhs,
                            state,
                            scope,
                            out,
                            max_candidates,
                            unreadable,
                        );
                    } else {
                        offer(
                            &v,
                            rhs,
                            state,
                            scope,
                            &keys_only,
                            out,
                            max_candidates,
                            unreadable,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

/// One side of an `=` is a (possibly primed, possibly tuple-decomposed)
/// variable and the other its assigned value.
#[allow(clippy::too_many_arguments)]
fn collect_eq(
    lhs: &KeraRef,
    rhs: &KeraRef,
    next_state: bool,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    kinds: &dyn Fn(&str) -> VarKind,
    out: &mut HashMap<String, Vec<KeraRef>>,
    max_candidates: usize,
    unreadable: &mut std::collections::HashSet<String>,
) {
    let Some(vs) = assigned_vars(lhs, next_state) else {
        return;
    };
    match vs.as_slice() {
        [(v, None)] => offer(v, rhs, state, scope, kinds, out, max_candidates, unreadable),
        // A tuple assignment `<<a', b'>> = <<e1, e2>>`: elementwise, when
        // the right side is a tuple of the same arity.
        _ => {
            if let Kera::Tuple(items) = rhs.as_ref()
                && items.len() == vs.len()
            {
                for ((v, _), item) in vs.iter().zip(items.iter()) {
                    offer(
                        v,
                        item,
                        state,
                        scope,
                        kinds,
                        out,
                        max_candidates,
                        unreadable,
                    );
                }
            }
        }
    }
}

/// The variables an `=` left-hand side assigns, with their position in a
/// tuple decomposition (`None` for a plain `v' = ..`).
fn assigned_vars(lhs: &KeraRef, next_state: bool) -> Option<Vec<(String, Option<usize>)>> {
    match lhs.as_ref() {
        Kera::Prime(inner) => match inner.as_ref() {
            Kera::Var(n) => Some(vec![(n.to_string(), None)]),
            Kera::Tuple(items) => {
                let mut out = Vec::with_capacity(items.len());
                for (i, it) in items.iter().enumerate() {
                    if let Kera::Prime(inner2) = it.as_ref()
                        && let Kera::Var(n) = inner2.as_ref()
                    {
                        out.push((n.to_string(), Some(i)));
                    } else {
                        return None;
                    }
                }
                Some(out)
            }
            _ => None,
        },
        // In `Init` there is no prime; a bare variable name on the left of
        // `=` is the assignment.
        Kera::Var(n) if !next_state => Some(vec![(n.to_string(), None)]),
        _ => None,
    }
}

/// The variable a (primed, in an action; plain, in `Init`) term is, when it
/// is one.
fn primed_or_plain_var(t: &KeraRef, next_state: bool) -> Option<String> {
    match t.as_ref() {
        Kera::Prime(inner) if next_state => match inner.as_ref() {
            Kera::Var(n) => Some(n.to_string()),
            _ => None,
        },
        Kera::Var(n) if !next_state => Some(n.to_string()),
        _ => None,
    }
}

/// Add the elements of `rhs` to variable `v`'s collected candidates.
#[allow(clippy::too_many_arguments)]
fn offer(
    v: &str,
    rhs: &KeraRef,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    kinds: &dyn Fn(&str) -> VarKind,
    out: &mut HashMap<String, Vec<KeraRef>>,
    max_candidates: usize,
    unreadable: &mut std::collections::HashSet<String>,
) {
    // Only framed state variables have universes.
    if !state.contains_key(v) {
        return;
    }
    let elems = match kinds(v) {
        VarKind::Set => elements(rhs, state, scope, max_candidates),
        VarKind::Fun => dom_keys(rhs, state, scope, max_candidates),
        VarKind::FunIntoSet => {
            let keys = dom_keys(rhs, state, scope, max_candidates);
            // The range under its own key, with the same discipline: an
            // unreadable value poisons the range, never silently narrows it.
            let range_key = range_key(v);
            let members = range_members(rhs, state, scope, max_candidates);
            match members {
                Some(ms) => {
                    let cur = out.entry(range_key).or_default();
                    for m in ms {
                        if !cur.iter().any(|c| Arc::ptr_eq(c, &m)) {
                            cur.push(m);
                        }
                    }
                }
                None => {
                    unreadable.insert(range_key);
                }
            }
            keys
        }
    };
    // A right-hand side with no certain-superset reading: whatever this
    // assignment may add is unknown, so no universe of `v` can be sound –
    // not the one `Init` gave it, not the one other sites grow. Recorded
    // here, applied by the caller once the round's readable offers are in
    // (`poison`), so a round never reports a poisoned variable as grown.
    let elems = match elems {
        Some(e) => Some(e),
        None => {
            unreadable.insert(v.to_string());
            None
        }
    };
    if let Some(elems) = elems {
        let cur = out.entry(v.to_string()).or_default();
        for e in elems {
            if !cur.iter().any(|c| Arc::ptr_eq(c, &e)) {
                cur.push(e);
            }
        }
    }
}

/// The members a function-into-sets variable's values may hold after an
/// assignment to it: for `[x \in D |-> e]`, the elements of `e` read at each
/// key of `D`; for `[f EXCEPT ![k] = v]`, `f`'s own range and the elements
/// of `v`; for a conditional function, both branches; for a plain read of
/// another such variable, its range. `None` for anything else: what the
/// assignment may add is then unknown.
fn range_members(
    t: &KeraRef,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    max_candidates: usize,
) -> Option<Vec<KeraRef>> {
    nixie_base::stack_guard!(None);
    let mut out: Vec<KeraRef> = Vec::new();
    let mut work: Vec<&KeraRef> = vec![t];
    while let Some(cur) = work.pop() {
        match cur.as_ref() {
            Kera::FunDef { .. } | Kera::RecFun(_) => {
                let (var, set, body) = match cur.as_ref() {
                    Kera::FunDef { var, set, body } => (var, set, body),
                    Kera::RecFun(f) => (&f.var, &f.set, &f.body),
                    _ => return None,
                };
                // The domain as a *set* (a literal is one): its elements.
                for k in elements(set, state, scope, max_candidates)? {
                    let at = subst_term(body, var, &k);
                    out.extend(elements(&at, state, scope, max_candidates)?);
                }
            }
            Kera::Except { fun, value, .. } => {
                out.extend(range_members(fun, state, scope, max_candidates)?);
                out.extend(elements(value, state, scope, max_candidates)?);
            }
            Kera::Ite(_, a, b) => {
                work.push(a);
                work.push(b);
            }
            Kera::Var(n) => match state.get(&range_key(n.as_str())) {
                Some(Ok(u)) => out.extend(u.iter().map(Arc::clone)),
                _ => return None,
            },
            _ => return None,
        }
    }
    Some(out)
}

/// A set-valued variable's members under `v \in S`: `v`'s value is one
/// member of `S`, and every member of `S` is itself a set, so the members
/// `v` may have are the members of `S`'s members – not `S`'s members. The
/// first reading gave `CigaretteSmokers.tla`'s `dealer` – `dealer \in
/// Offers`, `Offers` a set of sets of ingredients – a universe of *sets of
/// ingredients*, which is not a member list of `dealer` at any sort (the
/// containment obligation could not be stated).
///
/// A member that is not a set term but is only *known to be a subset* of a
/// base – `v \in SUBSET T` – is read through its base: a cover. The
/// candidate budget bounds each list.
#[derive(Debug, Default)]
struct Members {
    /// The members of `S`, each a set-valued term.
    sets: Vec<KeraRef>,
    /// Bases every member of `S` is a subset of.
    covers: Vec<KeraRef>,
}

/// The members of `S` in `v \in S`, for a set-valued `v`: each is itself a
/// set ([`Members`]), or `None` when the shape has no reading that is
/// certain to include every member – the same one-directional contract as
/// [`elements`], in one more nesting.
fn members_of_sets(
    t: &KeraRef,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    max_candidates: usize,
) -> Option<Members> {
    nixie_base::stack_guard!(None);
    let mut out = Members::default();
    let mut work: Vec<&KeraRef> = vec![t];
    while let Some(cur) = work.pop() {
        match cur.as_ref() {
            Kera::SetEnum(xs) => out.sets.extend(xs.iter().map(Arc::clone)),
            // A ground set folded ahead of time (the explicit engine's): its
            // members, each as the literal it is.
            Kera::Value(v) => {
                let nixie_tla::Value::Set(m) = &**v else {
                    return None;
                };
                for x in m.iter() {
                    out.sets.push(nixie_tla::kera::value_literal(x)?);
                }
            }
            Kera::SetBin(op, a, b) => {
                use nixie_tla::kera::SetOp;
                match op {
                    SetOp::Union => {
                        work.push(a);
                        work.push(b);
                    }
                    // `a \cap b \subseteq a` and `a \ b \subseteq a`: the
                    // left side's members cover the result's.
                    SetOp::Intersect | SetOp::Difference => work.push(a),
                }
            }
            // A set-valued variable read: its own universe, which for a
            // set-of-sets variable is a list of set terms.
            Kera::Var(n) => match state.get(n.as_str()) {
                Some(Ok(u)) => out.sets.extend(u.iter().map(Arc::clone)),
                _ => return None,
            },
            // The keys of a function whose keys are sets.
            Kera::Domain(f) => out.sets.extend(dom_keys(f, state, scope, max_candidates)?),
            Kera::Filter { set, .. } => work.push(set),
            Kera::Ite(_, a, b) => {
                work.push(a);
                work.push(b);
            }
            // Every member of `SUBSET T` is a subset of `T`.
            Kera::Powerset(base) => out.covers.push(Arc::clone(base)),
            // The members of `UNION S` are the members of `S`'s members; a
            // cover on `S`'s members says nothing certain about the shape of
            // *their* members, so it is refused.
            Kera::BigUnion(s) => {
                let inner = members_of_sets(s, state, scope, max_candidates)?;
                if !inner.covers.is_empty() {
                    return None;
                }
                if inner.sets.len() > max_candidates {
                    return None;
                }
                for m in &inner.sets {
                    out.sets.extend(elements(m, state, scope, max_candidates)?);
                }
            }
            // The image of a map: the mapped body per candidate of the
            // domain, instantiated.
            Kera::Map { var, set, expr } => {
                let dom = elements(set, state, scope, max_candidates)?;
                if dom.len() > max_candidates {
                    return None;
                }
                for d in dom {
                    out.sets.push(subst_term(expr, var, &d));
                }
            }
            // Integers are not sets; anything else has no reading here that
            // is certain to include every member.
            _ => return None,
        }
        if out.sets.len() > max_candidates || out.covers.len() > max_candidates {
            return None;
        }
    }
    Some(out)
}

/// Add to set-valued variable `v`'s candidates the members its members may
/// have under `v \in S` ([`members_of_sets`]): every member of each of
/// `S`'s member sets, and every member of each cover. `None` from the
/// reading poisons the variable, as [`offer`] does.
fn offer_in_set_of_sets(
    v: &str,
    rhs: &KeraRef,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    out: &mut HashMap<String, Vec<KeraRef>>,
    max_candidates: usize,
    unreadable: &mut std::collections::HashSet<String>,
) {
    // Only framed state variables have universes.
    if !state.contains_key(v) {
        return;
    }
    let Some(members) = members_of_sets(rhs, state, scope, max_candidates) else {
        unreadable.insert(v.to_string());
        return;
    };
    let mut elems = Vec::new();
    for s in members.sets.iter().chain(members.covers.iter()) {
        match elements(s, state, scope, max_candidates) {
            Some(es) => elems.extend(es),
            None => {
                unreadable.insert(v.to_string());
                return;
            }
        }
        if elems.len() > max_candidates {
            unreadable.insert(v.to_string());
            return;
        }
    }
    let cur = out.entry(v.to_string()).or_default();
    for e in elems {
        if !cur.iter().any(|c| Arc::ptr_eq(c, &e)) {
            cur.push(e);
        }
    }
}

/// The candidate elements of a **closed** set-valued kernel term – one with
/// no state-variable read in it – or `None` when it has no enumerable
/// reading. The fairness domain of a quantified clause (issue #47) is read
/// through this: its members must be known before any state exists.
pub(crate) fn closed_elements(t: &KeraRef, max_candidates: usize) -> Option<Vec<KeraRef>> {
    elements(t, &HashMap::new(), &HashMap::new(), max_candidates)
}

/// The candidate elements of a set-valued kernel term, or `None` when the
/// term has no enumerable reading.
///
/// Over-approximations are sound in one direction only – the universe may
/// offer candidates that are not members (presence is solver-mediated), so
/// an intersection keeps one side's candidates and a filter keeps its base's.
/// What it may never do is *miss* an element, which is why a shape without a
/// certain superset reading is `None`, and the variable stays unframed.
fn elements(
    t: &KeraRef,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    max_candidates: usize,
) -> Option<Vec<KeraRef>> {
    nixie_base::stack_guard!(None);
    let mut out: Vec<KeraRef> = Vec::new();
    let mut work: Vec<&KeraRef> = vec![t];
    while let Some(cur) = work.pop() {
        match cur.as_ref() {
            Kera::SetEnum(xs) => out.extend(xs.iter().map(Arc::clone)),
            // A ground set folded ahead of time (the explicit engine's): its
            // members, each as the literal it is.
            Kera::Value(v) => {
                let nixie_tla::Value::Set(m) = &**v else {
                    return None;
                };
                for x in m.iter() {
                    out.push(nixie_tla::kera::value_literal(x)?);
                }
            }
            Kera::SetBin(op, a, b) => {
                use nixie_tla::kera::SetOp;
                match op {
                    SetOp::Union => {
                        work.push(a);
                        work.push(b);
                    }
                    // `a \cap b \subseteq a` and `a \ b \subseteq a`: the
                    // left side's candidates cover the result.
                    SetOp::Intersect | SetOp::Difference => work.push(a),
                }
            }
            // A set-valued variable read: a binder in scope first (its
            // members are covered by its domain's, [`Bound`]), then its own
            // universe (a variable whose universe is not (yet) derivable
            // offers none, which propagates the refusal honestly).
            Kera::Var(n) => match (scope.get(n.as_str()), state.get(n.as_str())) {
                (Some(Bound::Subset(base)), _) => {
                    out.extend(elements(base, state, scope, max_candidates)?)
                }
                // A function-into-sets variable in a set position (`g' = f`
                // for two such functions) is its range.
                _ if state.contains_key(&range_key(n.as_str())) => {
                    match state.get(&range_key(n.as_str())) {
                        Some(Ok(u)) => out.extend(u.iter().map(Arc::clone)),
                        _ => return None,
                    }
                }
                (_, Some(Ok(u))) => out.extend(u.iter().map(Arc::clone)),
                _ => return None,
            },
            // `f[a]` in a set position: the members some `f[a]` may hold –
            // the range universe, an over-approximation per key.
            Kera::FunApp(f, _) if state.contains_key(&range_key(name_of(f)?)) => {
                match state.get(&range_key(name_of(f)?)) {
                    Some(Ok(u)) => out.extend(u.iter().map(Arc::clone)),
                    _ => return None,
                }
            }
            // `DOMAIN f` in a set position: the function's domain keys –
            // the same extractor a function variable's assignment uses, so
            // `v' = v \cup DOMAIN b` and `b' = [x \in DOMAIN b |-> ..]`
            // read one table.
            Kera::Domain(f) => {
                let keys = dom_keys(f, state, scope, max_candidates)?;
                out.extend(keys);
            }
            // A filter keeps a subset of its base; the base's candidates
            // cover it.
            Kera::Filter { set, .. } => work.push(set),
            // A set-valued conditional is one of its branches: both are
            // candidates, an over-approximation in the sound direction.
            Kera::Ite(_, a, b) => {
                work.push(a);
                work.push(b);
            }
            // `w = [S -> T]`: every function from `S` to `T`, one per choice
            // of a value per key, bounded as the encoder's own enumeration is
            // (`Encoder`'s `MAX_FUNCTIONS`). Each is spelled as a function
            // constructor on `S` whose body picks the chosen value by the
            // key, which the encoder evaluates into the same graph it builds
            // for the set itself. More than the bound: no reading, and the
            // variable stays unframed as before.
            Kera::FunSet { set, cod } => {
                let keys = elements(set, state, scope, max_candidates)?;
                let values = elements(cod, state, scope, max_candidates)?;
                const MAX_FUNCTIONS: usize = 64;
                let count = if values.is_empty() {
                    if keys.is_empty() { 1 } else { 0 }
                } else {
                    values
                        .len()
                        .checked_pow(u32::try_from(keys.len().max(1)).unwrap_or(u32::MAX))
                        .unwrap_or(usize::MAX)
                };
                if count > MAX_FUNCTIONS {
                    return None;
                }
                let domain = Kera::SetEnum(keys.iter().map(Arc::clone).collect()).rc();
                let mut choice = vec![0usize; keys.len()];
                for n in 0..count {
                    let var = nixie_tla::kera::Name::from(format!("@fs_{n}"));
                    // `ite(x = k1, v1, ite(x = k2, v2, … x))`, built from the end.
                    let mut body = Kera::Var(var.clone()).rc();
                    for (k, c) in keys.iter().zip(choice.iter()).rev() {
                        let eq = Kera::Eq(Kera::Var(var.clone()).rc(), Arc::clone(k)).rc();
                        body = Kera::Ite(eq, Arc::clone(&values[*c]), body).rc();
                    }
                    out.push(
                        Kera::FunDef {
                            var,
                            set: Arc::clone(&domain),
                            body,
                        }
                        .rc(),
                    );
                    let mut i = 0;
                    while i < choice.len() {
                        choice[i] += 1;
                        if choice[i] < values.len() {
                            break;
                        }
                        choice[i] = 0;
                        i += 1;
                    }
                }
            }
            // `v \in SUBSET T` says `v`'s members are among `T`'s: the base
            // is the superset. (Read as "unreadable", this poisoned
            // `chosen` in `MCConsensus.tla` – `chosen \in SUBSET {"a", "b",
            // "c"}` – and took a deadlock verdict with it; read as *nothing*,
            // it was `Rand.tla`'s falsified frame.)
            Kera::Powerset(base) => work.push(base),
            // `v \in UNION S`: the members of `S`'s members, each of which
            // must itself be a readable set.
            Kera::BigUnion(s) => {
                let parts = elements(s, state, scope, max_candidates)?;
                for p in parts {
                    out.extend(elements(&p, state, scope, max_candidates)?);
                }
            }
            // `A \X B \X …`: every tuple, one component per set – the
            // product, bounded by the candidate budget. `mis.tla`'s
            // `Nb \in SUBSET (Nodes \X Nodes)` is the shape: the cover is
            // the product, and a product with no reading here left `Nb`
            // unframed.
            Kera::Times(parts) => {
                let mut combos: Vec<KeraRef> = vec![Kera::Tuple(Vec::new()).rc()];
                for part in parts {
                    let es = elements(part, state, scope, max_candidates)?;
                    let mut next = Vec::with_capacity(combos.len().saturating_mul(es.len()));
                    for c in &combos {
                        let Kera::Tuple(prefix) = c.as_ref() else {
                            return None;
                        };
                        for e in &es {
                            let mut items = prefix.clone();
                            items.push(Arc::clone(e));
                            next.push(Kera::Tuple(items).rc());
                        }
                    }
                    combos = next;
                    if combos.len() > max_candidates {
                        return None;
                    }
                }
                out.extend(combos);
            }
            // `[a: A, b: B]`: every record, one value per field set.
            Kera::RecordSet(fields) => {
                let mut combos: Vec<KeraRef> = vec![Kera::Record(Vec::new()).rc()];
                for (name, set) in fields {
                    let es = elements(set, state, scope, max_candidates)?;
                    let mut next = Vec::with_capacity(combos.len().saturating_mul(es.len()));
                    for c in &combos {
                        let Kera::Record(prefix) = c.as_ref() else {
                            return None;
                        };
                        for e in &es {
                            let mut items = prefix.clone();
                            items.push((name.clone(), Arc::clone(e)));
                            next.push(Kera::Record(items).rc());
                        }
                    }
                    combos = next;
                    if combos.len() > max_candidates {
                        return None;
                    }
                }
                out.extend(combos);
            }
            // A variant filter (issue #17) keeps the payloads of one tag.
            // The binder it feeds ranges over **payloads**, so each
            // **same-tag** base candidate is wrapped in the tag's getter –
            // the kernel term for `VariantGetUnsafe(tag, candidate)`, which
            // the encoder reads through the datatype selector exactly as a
            // filtered member would be. Wrapping a wrong-tag candidate
            // instead would type the getter's payload as a fresh open
            // record – the merged row then carries a payload `sort_of`
            // refuses, and the frame dies at its own over-approximation.
            // The tag a `Variant` candidate carries is exactly the tag the
            // filter keeps, so selecting on it is exact, not a guess.
            Kera::VariantFilter { tag, set } => {
                let base = elements(set, state, scope, max_candidates)?;
                if base.len() > max_candidates {
                    return None;
                }
                for b in base {
                    if let Kera::Variant { tag: t, .. } = b.as_ref()
                        && t == tag
                    {
                        out.push(
                            Kera::VariantGet {
                                tag: tag.clone(),
                                value: b,
                                or_else: None,
                            }
                            .rc(),
                        );
                    }
                }
            }
            // A map's elements are the mapped body per candidate of the
            // domain – instantiated, so the body's reads become concrete
            // where the binder made them symbolic.
            Kera::Map { var, set, expr } => {
                let dom = elements(set, state, scope, max_candidates)?;
                if dom.len() > max_candidates {
                    return None;
                }
                for d in dom {
                    out.push(subst_term(expr, var, &d));
                }
            }
            // A ground range: enumerated. The evaluator gives the value; the
            // elements return as integer terms.
            Kera::Range(..) => {
                let r = nixie_tla::Evaluator::new()
                    .eval(cur)
                    .ok()
                    .and_then(|v| match v {
                        nixie_tla::Value::Set(s) => Some(s),
                        _ => None,
                    })?;
                if r.len() > max_candidates {
                    return None;
                }
                for v in r.iter().cloned() {
                    if let nixie_tla::Value::Int(i) = v {
                        out.push(Kera::Int(i.to_string()).rc());
                    } else {
                        return None;
                    }
                }
            }
            // Anything else – a function set, a powerset, a flattened union,
            // an opaque operator – has no certain-superset reading here.
            _ => return None,
        }
        if out.len() > max_candidates {
            return None;
        }
    }
    Some(normalize_elements(out))
}

/// Ground and deduplicate a candidate list.
///
/// An arithmetic element like `1 + 1` collected under an instantiated binder
/// is a *term* distinct from the literal `2` it equals, and pointer
/// deduplication keeps both – the fixpoint then grows a universe of
/// syntactically-distinct, value-identical candidates (`(1+1)+1` beside
/// `2+1`), which the solver pays for at every membership. Evaluating what
/// evaluates collapses them to their literals; what stays symbolic stays a
/// term. Deduplicated by value, so the universe counts *values*, not
/// spellings.
fn normalize_elements(elems: Vec<KeraRef>) -> Vec<KeraRef> {
    // By value, as a set of the terms themselves. This formatted every
    // element and kept the strings, which – called for every assignment on
    // every round of the fixpoint – was most of the preparation of a
    // specification with many rounds and large universes.
    // As in `merge_into`: the memo table a term may hold hashes by its
    // address, so the term is a stable key.
    #[allow(clippy::mutable_key_type)]
    let mut seen: rustc_hash::FxHashSet<KeraRef> = rustc_hash::FxHashSet::default();
    let mut out = Vec::with_capacity(elems.len());
    let mut eval = nixie_tla::Evaluator::new();
    for e in elems {
        let e = match eval.eval(&e) {
            Ok(v) => match value_literal(&v) {
                Some(k) => k,
                None => e,
            },
            Err(_) => e,
        };
        if seen.insert(Arc::clone(&e)) {
            out.push(e);
        }
    }
    out
}

/// The kernel literal for a ground value, when it has one.
fn value_literal(v: &nixie_tla::Value) -> Option<KeraRef> {
    match v {
        nixie_tla::Value::Int(i) => Some(Kera::Int(i.to_string()).rc()),
        nixie_tla::Value::Str(s) => Some(Kera::Str(s.clone()).rc()),
        nixie_tla::Value::Bool(b) => Some(Kera::Bool(*b).rc()),
        _ => None,
    }
}

/// The names a frame universe is keyed by, for diagnostics.
#[must_use]
pub fn framed_vars(frames: &Frames) -> Vec<String> {
    let mut out: Vec<String> = frames.universe.keys().cloned().collect();
    out.sort();
    out
}

/// The candidate **domain keys** of a function-valued kernel term, or `None`
/// when the term's domain has no enumerable reading (issue #20, step 5).
///
/// The same one-directional contract as [`elements`]: the keys offered may
/// over-approximate the true domain (presence is solver-mediated, guarded by
/// membership in the real domain term), but may never miss one – which is
/// why an unreadable shape is `None` and the variable stays unframed.
/// The name a function term is read through, when it is a plain variable.
fn name_of(f: &KeraRef) -> Option<&str> {
    match f.as_ref() {
        Kera::Var(n) => Some(n.as_str()),
        _ => None,
    }
}

fn dom_keys(
    t: &KeraRef,
    state: &HashMap<String, Result<Vec<KeraRef>, NoFrame>>,
    scope: &Scope,
    max_candidates: usize,
) -> Option<Vec<KeraRef>> {
    nixie_base::stack_guard!(None);
    let mut out: Vec<KeraRef> = Vec::new();
    let mut work: Vec<&KeraRef> = vec![t];
    while let Some(cur) = work.pop() {
        match cur.as_ref() {
            // `[x \in S |-> e]` (and a recursive function over `S`): the
            // domain is exactly `S`.
            Kera::FunDef { set, .. } => {
                out.extend(elements(set, state, scope, max_candidates)?);
            }
            Kera::RecFun(f) => {
                out.extend(elements(&f.set, state, scope, max_candidates)?);
            }
            // `f \in [S -> T]` pins the domain to exactly `S`.
            Kera::FunSet { set, .. } => {
                let dom = elements(set, state, scope, max_candidates)?;
                out.extend(dom);
            }
            // `[f EXCEPT ![k] = v]`: the domain inherits `f`'s keys and adds
            // `k` (a store extends, never shrinks).
            Kera::Except { fun, index, .. } => {
                let base = dom_keys(fun, state, scope, max_candidates)?;
                out.extend(base);
                out.push(Arc::clone(index));
            }
            // A function-valued variable read: a binder in scope first (its
            // keys are covered by its domain's, [`Bound::Keys`]), then its
            // own key universe.
            Kera::Var(n) => match (scope.get(n.as_str()), state.get(n.as_str())) {
                (Some(Bound::Keys(keys)), _) => {
                    out.extend(elements(keys, state, scope, max_candidates)?)
                }
                (_, Some(Ok(u))) => out.extend(u.iter().map(Arc::clone)),
                _ => return None,
            },
            // `DOMAIN (DOMAIN f)` is not a TLA+ shape a function value has;
            // reading the inner function's keys directly would be wrong in
            // the missing-key direction. Refused.
            Kera::Domain(_) => return None,
            // A record literal: its domain is its field names.
            Kera::Record(fields) => {
                for (k, _) in fields {
                    out.push(Kera::Str(k.clone()).rc());
                }
            }
            // A tuple literal: its domain is `1..n`.
            Kera::Tuple(xs) => {
                for i in 1..=xs.len() {
                    out.push(Kera::Int(i.to_string()).rc());
                }
            }
            // Both branches of a conditional function.
            Kera::Ite(_, a, b) => {
                work.push(a);
                work.push(b);
            }
            _ => return None,
        }
        if out.len() > max_candidates {
            return None;
        }
    }
    Some(out)
}
