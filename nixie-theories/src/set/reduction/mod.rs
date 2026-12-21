//! Finite sets: the defining axioms, generated at assert time.
//!
//! # Where this sits
//!
//! CVC5 solves finite sets *lazily* (`src/theory/sets`): an equality engine
//! over set terms plus membership facts, with `checkDownwardsClosure`,
//! `checkUpwardsClosure` and `checkDisequalities` run to a fixpoint, and
//! cardinality in a module of its own. It also has `set_reduction.cpp`, which
//! reduces some set constructs to definitions up front.
//!
//! This is the reduction, done for the whole quantifier-free fragment. Every
//! membership atom the problem can reach is given its defining clauses when
//! the assertion is encoded, so the SAT layer and EUF decide sets without a
//! mid-search propagator. The reason is not simplicity: a theory solver here
//! holds only `&TermManager` during search and cannot create the membership
//! atoms or disequality witnesses it would need – the same constraint that
//! makes `ArrayTheory` pre-create its extensionality witnesses at encode time.
//!
//! # The axioms
//!
//! For an element `e` and each shape of set, the membership atom is *defined*:
//!
//! ```text
//! e in (as set.empty T)   <=>  false
//! e in (set.singleton y)  <=>  e = y
//! e in (set.union a b)    <=>  e in a  \/  e in b
//! e in (set.inter a b)    <=>  e in a  /\  e in b
//! e in (set.minus a b)    <=>  e in a  /\  ~(e in b)
//! ```
//!
//! and the two relations between whole sets are decided by their members:
//!
//! ```text
//! (set.subset a b)  =>  (e in a => e in b)          for every element e
//! ~(set.subset a b) =>  k in a /\ ~(k in b)         for a fresh witness k
//! (= a b)           =>  (e in a <=> e in b)         for every element e
//! ~(= a b)          =>  (k in a) xor (k in b)       for a fresh witness k
//! ```
//!
//! The witness is what makes **extensionality** decidable: two sets that are
//! not equal must differ *somewhere*, and naming that place is the only way to
//! turn a disequality into something the rest of the solver can use. It is the
//! same move as `ArrayTheory`'s extensionality witness, and as CVC5's
//! `checkDisequalities`.
//!
//! # Cardinality
//!
//! `cardinality` decides the ground cardinality
//! fragment: counting equations over the ground elements with one slack per
//! (set, element-list), inclusion–exclusion over twin terms, the slack
//! lattice, subset↔size rules, finite-universe bounds, complement over
//! finite sorts, and `set.choose`. Its caps (cone size, element-list length)
//! and the constructs it declines raise the honesty gate
//! (`Solver::set_terms_unconstrained`) so a `Sat`
//! resting on an unreduced cardinality degrades to `Unknown`.

#![allow(
    missing_docs,
    reason = "docs lag for this module's items (part of the 202-item backlog counted in issue #58); the module docs state the contract"
)]

use crate::prelude::*;

/// Completeness caps for the finite-set reduction (configured by the caller;
/// defaults match `SolverKnobs::default()`).
#[derive(Debug, Clone, Copy)]
pub struct SetCaps {
    /// Derived elements per sort (images, tuple products, joins).
    pub set_derived_elements: usize,
    /// Implicit / explicit set-equality pair budget.
    pub set_pair_budget: usize,
    /// Total set axioms minted in one reduction pass.
    pub set_axiom_budget: usize,
    /// Cardinality cone size ceiling.
    pub set_cone_sets: usize,
    /// Ground elements counted per cardinality cone.
    pub set_count_elements: usize,
}

impl Default for SetCaps {
    fn default() -> Self {
        Self {
            set_derived_elements: 24,
            set_pair_budget: 4096,
            set_axiom_budget: 200_000,
            set_cone_sets: 192,
            set_count_elements: 24,
        }
    }
}

impl SetCaps {
    pub(super) fn report_fired(&self, name: &str, actual: usize, limit: usize) {
        Self::report_cap_fired(name, actual, limit);
    }

    pub(super) fn report_cap_fired(name: &str, actual: usize, limit: usize) {
        if tracing::enabled!(target: "nixie_solver::caps", tracing::Level::DEBUG) {
            tracing::debug!(target: "nixie_solver::caps", "[cap] {name} actual={actual} cap={limit}");
        }
    }
}

use nixie_core::{SortKind, TermId, TermKind, TermManager};

mod cardinality;

/// How a set term is built.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Shape {
    Empty,
    Singleton(TermId),
    Union(TermId, TermId),
    Inter(TermId, TermId),
    Minus(TermId, TermId),
    /// `(ite c a b)` at a set sort.
    ///
    /// Structured, and it must be treated as such here rather than left
    /// opaque. The generic mux pass (`Solver::eliminate_nonbool_ite`) does
    /// own this sort, but it runs *after* this reduction, so by the time the
    /// conditional equalities exist the survey that would have picked them up
    /// has already happened. Leaving it opaque made `(= (ite c {1} {2}) {})`
    /// answer `Sat` – a wrong `sat`, since neither branch is empty.
    ///
    Ite(TermId, TermId, TermId),
    /// `(set.complement s)`.
    Complement(TermId),
    /// `(rel.join r s)`.
    Join(TermId, TermId),
    /// `(rel.product r s)`.
    Product(TermId, TermId),
    /// `(rel.transpose r)`.
    Transpose(TermId),
    /// `(rel.iden s)` – the operand is a plain set.
    Iden(TermId),
    /// `(as set.universe (Set T))`.
    Univ,
    /// A set-sorted variable or other opaque term: it has no structure, so its
    /// membership atoms are free and constrained only by the relations the
    /// problem states about it.
    ///
    /// Sound only because every *structured* set-sorted term is either matched
    /// above or reaches its structure through EUF congruence: `f(x)`,
    /// `(select a i)` and a datatype selector are all opaque *as terms* but are
    /// merged with whatever they are equal to, and a membership atom over a
    /// merged term is congruent to one over its representative. A bound
    /// variable is the case that is **not** rescued that way, which is why
    /// [`survey`] refuses to walk under a binder.
    Opaque,
}

fn shape_of(set: TermId, manager: &TermManager) -> Shape {
    match manager.get(set).map(|t| &t.kind) {
        Some(TermKind::SetEmpty(_)) => Shape::Empty,
        Some(TermKind::SetSingleton(e)) => Shape::Singleton(*e),
        Some(TermKind::SetUnion(a, b)) => Shape::Union(*a, *b),
        Some(TermKind::SetInter(a, b)) => Shape::Inter(*a, *b),
        Some(TermKind::SetMinus(a, b)) => Shape::Minus(*a, *b),
        Some(TermKind::SetComplement(a)) => Shape::Complement(*a),
        Some(TermKind::SetUniv(_)) => Shape::Univ,
        Some(TermKind::Ite(c, a, b)) => Shape::Ite(*c, *a, *b),
        Some(TermKind::SetRelJoin(a, b)) => Shape::Join(*a, *b),
        Some(TermKind::SetRelProduct(a, b)) => Shape::Product(*a, *b),
        Some(TermKind::SetRelTranspose(a)) => Shape::Transpose(*a),
        Some(TermKind::SetRelIden(a)) => Shape::Iden(*a),
        _ => Shape::Opaque,
    }
}

/// The statically known members a set is confined to, if there are any.
///
/// Cardinality is only exact when the answer is `Some`. The recursion is finer
/// than "every leaf is a literal", because two of the three operators only
/// ever *shrink* their left operand:
///
/// ```text
/// set.empty        known, with no members at all
/// set.singleton x  known: {x}
/// a \cup b         known iff BOTH are: a union can grow past either side
/// a \cap b         known iff EITHER is: the result is inside both
/// a \minus b       known iff `a` is:    the result is inside `a`
/// anything else    unknown: an opaque set variable may hold anything
/// ```
///
/// So `S \cap v` and `S \minus v` have exact cardinalities even when `v` is an
/// unconstrained set variable, which is the common shape in practice and one a
/// coarser rule would decline.
///
/// Budget on **derived** element growth per sort: the join's splits and
/// the compose's glued tuples re-enter the next pass's survey as fresh
/// elements, and each pass then derives more of them – unbounded
/// feedback, measured at 12 → 39 → 91 → 148 elements across the asserts
/// of a five-line script. CVC5 never re-derives: its
/// `computeMembersForBinOpRel` composes lazily over equivalence-class
/// member representatives, cached per representative. The eager
/// reduction's honest analogue is a budget: crossing it skips further
/// split derivation and raises the reduction's `incomplete` flag, so a
/// `Sat` resting on an under-derived relation fragment degrades to
/// `Unknown` (an `Unsat` stays – every emitted axiom is valid
/// regardless). User-surveyed elements are never counted against it –
/// the input's own size is not feedback. Aligned with the counting cap
/// ([`cardinality`]'s `MAX_COUNT_ELEMENTS`): the same population drives
/// both passes' pair products. A row of the solver's knobs
/// (`NIXIE_CAPS`), reported on firing.
fn max_derived_elements(knobs: &SetCaps) -> usize {
    knobs.set_derived_elements
}

/// The member lists the assertion stack **pins** opaque sets to, by set
/// term: see [`pinned_supports`].
pub(super) type Pins = FxHashMap<TermId, Vec<TermId>>;

/// The returned list may contain duplicates and terms that are only
/// *candidates* – membership still decides which are really in. That is what
/// makes the de-duplication in [`cardinality_axiom`] necessary.
///
/// `pins` confines an **opaque** set that an asserted top-level equality
/// equates with a confined term ([`pinned_supports`]) – the cardinality pass
/// reads the support with them, so a set pinned to a confined one has an
/// exact count.
fn support_with(
    set: TermId,
    manager: &mut TermManager,
    depth: usize,
    pins: &Pins,
) -> Option<Vec<TermId>> {
    nixie_core::stack_guard!(None);
    // Bounded: the walk follows a term the user wrote.
    const MAX_SUPPORT_DEPTH: usize = 64;
    if depth > MAX_SUPPORT_DEPTH {
        return None;
    }
    match shape_of(set, manager) {
        Shape::Empty => Some(Vec::new()),
        Shape::Singleton(e) => Some(vec![e]),
        Shape::Union(a, b) => {
            let mut xs = support_with(a, manager, depth + 1, pins)?;
            xs.extend(support_with(b, manager, depth + 1, pins)?);
            Some(xs)
        }
        Shape::Inter(a, b) => support_with(a, manager, depth + 1, pins)
            .or_else(|| support_with(b, manager, depth + 1, pins)),
        Shape::Minus(a, _) => support_with(a, manager, depth + 1, pins),
        // The result *is* one of the branches, so the two supports together
        // confine it – the same argument as a union, and it needs both.
        Shape::Ite(_, a, b) => {
            let mut xs = support_with(a, manager, depth + 1, pins)?;
            xs.extend(support_with(b, manager, depth + 1, pins)?);
            Some(xs)
        }
        // A complement's members are everything *but* the operand's – not
        // confined to any finite list.
        Shape::Complement(_) => None,
        // The universe set's members are the whole element sort: confined
        // only when that sort is finite, whose inhabitants are not
        // term-enumerable here. `cardinality` states |U| directly instead.
        Shape::Univ => None,
        // The converse's members are the operand's reversed, so a confined
        // operand confines it – each reversed once, bounded by the same
        // list.
        Shape::Transpose(r) => support_with(r, manager, depth + 1, pins)
            .map(|xs| xs.iter().map(|&e| reverse_tuple(e, manager)).collect()),
        // The diagonal of a confined set is confined: one pair per member.
        Shape::Iden(x) => support_with(x, manager, depth + 1, pins)
            .map(|xs| xs.iter().map(|&e| duplicate_tuple(e, manager)).collect()),
        // A product's members are the pairs of the operands': confined
        // when both are, with the pair count the product of the two –
        // bounded, because a support list is already bounded by the caps
        // upstream.
        Shape::Product(a, b) => {
            let xs = support_with(a, manager, depth + 1, pins)?;
            let ys = support_with(b, manager, depth + 1, pins)?;
            const MAX_PRODUCT_SUPPORT: usize = 256;
            if xs.len().saturating_mul(ys.len()) > MAX_PRODUCT_SUPPORT {
                return None;
            }
            let mut out = Vec::with_capacity(xs.len() * ys.len());
            for &x in &xs {
                for &y in &ys {
                    out.push(full_concat_tuple(x, y, manager));
                }
            }
            Some(out)
        }
        // A join's members pair through an existentially witnessed middle:
        // not statically confined (which middles connect is what the search
        // decides).
        Shape::Join(_, _) => None,
        // Pinned by an asserted equality to a confined term, else free.
        Shape::Opaque => pins.get(&set).cloned(),
    }
}

/// The member lists the assertion stack pins opaque sets to (issue #49).
///
/// An equality that is a **top-level conjunct of an asserted formula** –
/// `(assert (= d (set.union (set.singleton 1) (set.singleton 2))))`, or
/// such a conjunct of an earlier assertion's conjoined axioms – holds in
/// every model of the stack, so `d`'s members are exactly its other
/// side's; when that side is confined to a known list ([`support_with`]),
/// so is `d`. The same holds transitively for an equality to a set that is
/// itself pinned, hence the fixpoint. Only top-level conjuncts count: an
/// equality under a `not`, an `or` or an implication is not a fact about
/// the stack, and a pin read off one would be a fabrication – with one
/// exception: an asserted disjunction **every** branch of which equates a set
/// variable with some term ([`confined_by`]) pins it to those terms' supports
/// together, since one of the branches holds in every model. That is a
/// transition relation's frame: `b' = b \ {e}` in one action and
/// `UNCHANGED b` in another confine `b'` to `b`'s members either way (issue
/// #203; unpinned, `b'` took a slack, and its cardinality the whole cone of
/// every branch and its twins).
///
/// What a pin buys is the shape of a disequality witness. A pair whose two
/// sides are both confined differs – if it differs – at an element of the
/// two lists, so `(= a b) \u{2228} ⦁_e (e ∈ a ⊕ e ∈ b)` states extensionality
/// for it without minting an element. A fresh witness is an **open integer
/// question**: the singleton pairs the TLA+ encoder emits for every
/// function domain (`name$dom` against `{k}`, one per key) each minted one,
/// and six opaque sets equal to a two-element union took 32 s and 548 681
/// decisions – 235 of them ending in a complete assignment the arithmetic
/// final check refuted, two literals at a time. With the pins read, the same
/// query is a handful of propagations (measured in
/// `agent/memory/studies/2026-11-27-set-pinned-pairs.md`).
///
/// Returns the pins and the **upper bounds**: for a set `a` with an asserted
/// top-level `(set.subset a c)` whose `c` is confined, the list `c` is
/// confined to. `a`'s own members are not known – it may be a next-state
/// variable under a disjunction of transitions – but each of them is in that
/// list, which is what a disequality witness for a pair `(a, b)` needs:
/// `a \ b` lies in `a`'s bound and `b \ a` in `b`'s support, so a witness
/// drawn from the two is a witness (`Bug1682.tla`: 45 transitions each
/// assert `messages' = messages \cup {m}` under a disjunction, and every one
/// of the 45 pairs minted a fresh element – `messages'` is pinned by none of
/// them, but `messages' \subseteq Message` holds throughout).
fn pinned_supports(roots: &[TermId], manager: &mut TermManager) -> (Pins, Pins) {
    let mut eqs: Vec<(TermId, TermId)> = Vec::new();
    let mut subsets: Vec<(TermId, TermId)> = Vec::new();
    // One arm of a mux over sets: `(=> c (= v t))`, `v` a set-sorted variable.
    let mut mux_arms: Vec<(TermId, TermId, TermId)> = Vec::new();
    // A set variable every branch of an asserted disjunction equates with
    // one of these terms: see [`confined_by`].
    let mut disjunctive: Vec<(TermId, Vec<TermId>)> = Vec::new();
    let mut confined_memo: FxHashMap<TermId, Confined> = FxHashMap::default();
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = roots.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let Some(data) = manager.get(t) else {
            continue;
        };
        match &data.kind {
            TermKind::And(args) => stack.extend(args.iter().copied()),
            TermKind::Eq(a, b)
                if is_set_sorted(*a, manager) && is_set_sorted(*b, manager) && a != b =>
            {
                eqs.push((*a, *b));
            }
            TermKind::SetSubset(a, c)
                if is_set_sorted(*a, manager) && is_set_sorted(*c, manager) && a != c =>
            {
                subsets.push((*a, *c));
            }
            TermKind::Or(_) | TermKind::Ite(..) => {
                let confined = confined_by(t, manager, &mut confined_memo);
                disjunctive.extend(confined.iter().map(|(&v, ts)| (v, ts.clone())));
            }
            TermKind::Implies(c, body) => {
                if let Some(d) = manager.get(*body)
                    && let TermKind::Eq(x, y) = d.kind
                {
                    for (v, t) in [(x, y), (y, x)] {
                        if matches!(manager.get(v).map(|d| &d.kind), Some(TermKind::Var(_)))
                            && is_set_sorted(v, manager)
                            && is_set_sorted(t, manager)
                        {
                            mux_arms.push((*c, v, t));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    // The mux the non-Bool `ite` elimination writes: `(=> c (= v t))` and
    // `(=> (not c) (= v e))` beside each other. `v` is `t` or `e` in every
    // model, so a pair of confined branches confines it – and with it, every
    // opaque set asserted equal to a union through it. Without this the
    // variable broke the pin of each domain built over a guarded candidate
    // (`f @@ g` over `DOMAIN f \cup DOMAIN g`: `dom' = (ite (2 \in dom f)
    // {1} {}) \cup {2} \cup {3}`), and every pair of those domains minted a
    // fresh witness, each an element every set then needed an axiom against
    // – `Test951.tla`'s domains, 54 witnesses and 7 492 axioms at depth 3,
    // the query growing 2.4x a step.
    let mut muxes: Vec<(TermId, TermId, TermId)> = Vec::new();
    for &(c, v, t) in &mux_arms {
        let not_c = manager.mk_not(c);
        if let Some(&(_, _, e)) = mux_arms.iter().find(|(c2, v2, _)| *c2 == not_c && *v2 == v) {
            muxes.push((v, t, e));
        }
    }
    let mut pins: Pins = Pins::default();
    let mut uppers: Pins = Pins::default();
    // The lists the supports read: the pins, and – for a set with none – its
    // upper bound. A bound is a list every member of the set is in, which is
    // all a support claims (its elements are candidates, membership decides),
    // so a set bounded by a confined one is confined: `Init` choosing
    // `s \subseteq {…}` confines `s` and every pin built over it – a
    // transition's `s' = s \ {e}`, its count – where an equality alone
    // confined nothing (issue #203).
    let view = |pins: &Pins, uppers: &Pins| -> Pins {
        let mut v = pins.clone();
        for (k, list) in uppers {
            v.entry(*k).or_insert_with(|| list.clone());
        }
        v
    };
    loop {
        let mut changed = false;
        let confined = view(&pins, &uppers);
        for &(a, b) in &eqs {
            for (x, y) in [(a, b), (b, a)] {
                if pins.contains_key(&x) {
                    continue;
                }
                if let Some(list) = support_with(y, manager, 0, &confined) {
                    pins.insert(x, distinct(list));
                    changed = true;
                }
            }
        }
        for &(v, t, e) in &muxes {
            if pins.contains_key(&v) {
                continue;
            }
            if let (Some(mut xs), Some(ys)) = (
                support_with(t, manager, 0, &confined),
                support_with(e, manager, 0, &confined),
            ) {
                xs.extend(ys);
                pins.insert(v, distinct(xs));
                changed = true;
            }
        }
        // A disjunctive pin: `v` is one of the listed terms in every model,
        // so a list of confined terms confines it – the same argument as the
        // mux, over any number of branches.
        for (v, ts) in &disjunctive {
            if pins.contains_key(v) {
                continue;
            }
            let mut xs: Vec<TermId> = Vec::new();
            let mut all = true;
            for &t in ts {
                match support_with(t, manager, 0, &confined) {
                    Some(list) => xs.extend(list),
                    None => {
                        all = false;
                        break;
                    }
                }
            }
            if all {
                pins.insert(*v, distinct(xs));
                changed = true;
            }
        }
        for &(a, c) in &subsets {
            if uppers.contains_key(&a) {
                continue;
            }
            // The bound's own support, or its bound (a subset of a subset).
            if let Some(list) = support_with(c, manager, 0, &confined) {
                uppers.insert(a, distinct(list));
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    (view(&pins, &uppers), uppers)
}

/// `list` without its repeated terms, in first-seen order. A pin's list is
/// read by every pin built over it: a transition's next-state set is pinned
/// to the supports of all its branches together, and the step after to all
/// of those again, so a list that kept its repeats grew by the branch count
/// at every step – a billion-byte allocation by the third (issue #203).
fn distinct(list: Vec<TermId>) -> Vec<TermId> {
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    list.into_iter().filter(|e| seen.insert(*e)).collect()
}

/// For each set variable a formula confines, the terms it equals one of.
type Confined = FxHashMap<TermId, Vec<TermId>>;

/// The set variables `t` **confines**: `v ↦ [t₁, …, tₖ]` when every model of
/// `t` makes `v` equal to one of the `tᵢ`.
///
/// An equality `(= v u)` confines `v` to `[u]`; a conjunction confines what
/// any of its conjuncts does; a disjunction (or a Boolean `ite`, a disjunction
/// of its two guarded branches) confines what *every* branch does, to the
/// branches' lists together. This is the frame of a transition relation: a
/// next-state set every action assigns (`b' = b \ {e}` in one, `UNCHANGED b`
/// in another) is one of those terms, whichever action is taken. Read only
/// off an **asserted** disjunction ([`pinned_supports`]), so the confinement
/// is a fact about every model of the stack; a branch that does not assign
/// `v` leaves it unconfined.
fn confined_by(
    t: TermId,
    manager: &TermManager,
    memo: &mut FxHashMap<TermId, Confined>,
) -> Confined {
    nixie_core::stack_guard!(FxHashMap::default());
    if let Some(c) = memo.get(&t) {
        return c.clone();
    }
    let out: Confined = match manager.get(t).map(|d| d.kind.clone()) {
        Some(TermKind::Eq(a, b)) => {
            let mut c = Confined::default();
            for (v, u) in [(a, b), (b, a)] {
                if v != u
                    && matches!(manager.get(v).map(|d| &d.kind), Some(TermKind::Var(_)))
                    && is_set_sorted(v, manager)
                    && is_set_sorted(u, manager)
                {
                    c.entry(v).or_insert_with(|| vec![u]);
                }
            }
            c
        }
        Some(TermKind::And(args)) => {
            let mut c = Confined::default();
            for &arg in &args {
                for (v, ts) in confined_by(arg, manager, memo) {
                    // Either conjunct's confinement holds; the first is kept.
                    c.entry(v).or_insert(ts);
                }
            }
            c
        }
        Some(TermKind::Or(args)) => {
            let mut branches = args.iter();
            let mut c = match branches.next() {
                Some(&first) => confined_by(first, manager, memo),
                None => Confined::default(),
            };
            for &arg in branches {
                if c.is_empty() {
                    break;
                }
                let next = confined_by(arg, manager, memo);
                c.retain(|v, _| next.contains_key(v));
                for (v, ts) in &mut c {
                    if let Some(more) = next.get(v) {
                        ts.extend(more.iter().copied());
                    }
                }
            }
            c
        }
        Some(TermKind::Ite(_, x, y))
            if manager
                .get(t)
                .is_some_and(|d| d.sort == manager.sorts.bool_sort) =>
        {
            let mut c = confined_by(x, manager, memo);
            let other = confined_by(y, manager, memo);
            c.retain(|v, _| other.contains_key(v));
            for (v, ts) in &mut c {
                if let Some(more) = other.get(v) {
                    ts.extend(more.iter().copied());
                }
            }
            c
        }
        _ => Confined::default(),
    };
    memo.insert(t, out.clone());
    out
}

/// How a related pair of sets states that it differs, when it differs.
#[derive(Debug, Clone)]
enum DiseqWitness {
    /// A fresh element `k` with `(k ∈ a) xor (k ∈ b)`: for a pair with
    /// an unconfined side, whose difference may lie anywhere.
    Fresh(TermId, TermId),
    /// The pair's own candidates, when both sides are confined to known
    /// lists: `(= a b) \u{2228} ⦁_e (e ∈ a) xor (e ∈ b)` over their union.
    /// Mints nothing (see [`pinned_supports`]).
    Among(Vec<TermId>),
    /// No eager witness: the pair is an equality the formula states only
    /// conditionally, and a candidate that denies it is given its differing
    /// element when it appears (`Solver::refine_set_disequalities`) – among
    /// the elements the model already has where one differs, as most
    /// transitions do, and a fresh one otherwise. The eager witness cost an
    /// element per disjunct of a transition, every set a membership axiom
    /// against it, and every counting sum a summand (issue #195).
    Lazy,
}

/// `(e ∈ a /\ e ∉ b) \/ (e ∉ a /\ e ∈ b)`: the two sets differ at `e`.
/// A membership over a singleton or the empty set folds in the builder
/// (`e ∈ {x}` *is* `e = x`), so a confined pair's clause carries no atom a
/// definition would have to settle later.
fn symmetric_difference_at(e: TermId, a: TermId, b: TermId, manager: &mut TermManager) -> TermId {
    let ia = manager.mk_set_member(e, a);
    let ib = manager.mk_set_member(e, b);
    let not_ia = manager.mk_not(ia);
    let not_ib = manager.mk_not(ib);
    let only_a = manager.mk_and([ia, not_ib]);
    let only_b = manager.mk_and([ib, not_ia]);
    manager.mk_or([only_a, only_b])
}

// ======== tuple helpers (the relation operators' term algebra) ========
//
// Tuples are single-constructor datatypes (`TermManager::tuple_sort`), so
// these are thin structural builders; every one is hash-consed and
// therefore stable across the per-assert re-runs of `reduce`.

/// The number of components of a tuple-sorted term's sort.
fn tuple_arity(t: TermId, manager: &TermManager) -> Option<usize> {
    let sort = manager.get(t)?.sort;
    manager.tuple_field_sorts_of(sort).map(|f| f.len())
}

/// The shared-boundary sorts of a join: `(n₁ - 1, middle, n₂ - 1)` from
/// the two operand tuple arities, when they are relations whose boundary
/// sorts agree.
fn join_arities(
    r1: TermId,
    r2: TermId,
    manager: &TermManager,
) -> Option<(usize, nixie_core::SortId, usize)> {
    let e1 = element_sort(r1, manager)?;
    let e2 = element_sort(r2, manager)?;
    let f1 = manager.tuple_field_sorts_of(e1)?;
    let f2 = manager.tuple_field_sorts_of(e2)?;
    let (n1, n2) = (f1.len(), f2.len());
    if n1 == 0 || n2 == 0 {
        return None;
    }
    let middle = *f1.last()?;
    if *f2.first()? != middle {
        return None;
    }
    // The FULL operand arities. (This once returned the decremented front
    // and back lengths while the join definition arm indexed with it as
    // the full arity – a binary ⨝ binary built the splits `(k)` and
    // `(k, 1, 3)` instead of `(1, k)` and `(k, 3)`, cross-sort elements
    // that no faithful model could value.)
    Some((n1, middle, n2))
}

/// `sel_i(t)`: the i-th component as a selector term. Uniform for any
/// tuple term – constructor or variable – because EUF and the datatype
/// axioms own selector semantics (a selector of a constructor folds at
/// encode time; of a variable it is the accessor the theory decides).
fn select_i(t: TermId, i: usize, manager: &mut TermManager) -> TermId {
    manager.mk_tuple_select(i, t)
}

/// The tuple arity of a set's element sort (non-tuple elements read as 1).
fn tuple_arity_of_set(set: TermId, manager: &TermManager) -> Option<usize> {
    element_sort(set, manager)
        .and_then(|e| manager.tuple_field_sorts_of(e))
        .map(|f| f.len())
}

/// The component-reversed tuple of `t` (`(a, b) -> (b, a)`).
fn reverse_tuple(t: TermId, manager: &mut TermManager) -> TermId {
    let arity = tuple_arity(t, manager).unwrap_or(0);
    if arity == 0 {
        return t;
    }
    let mut parts: Vec<TermId> = (0..arity).map(|i| select_i(t, i, manager)).collect();
    parts.reverse();
    manager.mk_tuple(&parts)
}

/// The diagonal pair `(e, e)`.
fn duplicate_tuple(e: TermId, manager: &mut TermManager) -> TermId {
    manager.mk_tuple(&[e, e])
}

/// The **product** concatenation: all of `u`'s columns then all of `v`'s.
fn full_concat_tuple(u: TermId, v: TermId, manager: &mut TermManager) -> TermId {
    let nu = tuple_arity(u, manager).unwrap_or(1).max(1);
    let nv = tuple_arity(v, manager).unwrap_or(1).max(1);
    let mut parts: Vec<TermId> = (0..nu).map(|i| select_i(u, i, manager)).collect();
    parts.extend((0..nv).map(|i| select_i(v, i, manager)));
    manager.mk_tuple(&parts)
}

/// The **join** concatenation: `u`'s columns except its last, then `v`'s
/// except its first – the shared middle column is dropped (CVC5's
/// `computeMembersForBinOpRel` glue; `(a,b) ⨝ (b,c) = (a,c)`).
fn concat_tuple(u: TermId, v: TermId, manager: &mut TermManager) -> TermId {
    let nu = tuple_arity(u, manager).unwrap_or(1).max(1);
    let nv = tuple_arity(v, manager).unwrap_or(1).max(1);
    let mut parts: Vec<TermId> = (0..nu.saturating_sub(1))
        .map(|i| select_i(u, i, manager))
        .collect();
    parts.extend((1..nv).map(|i| select_i(v, i, manager)));
    manager.mk_tuple(&parts)
}

/// Whether a term is *plausible as an element* for the purposes of
/// membership-congruence traversal.
///
/// The congruence block ties `member(x, s)` to `member(y, s)` across
/// equalities `x = y`. Traversing through **arithmetic composites** –
/// `set.card` terms, the counting sums, the slack variables inside them –
/// used to make each pass's own axioms seed the next pass's element list
/// with those composites (12 → 19 → 59 elements in four asserts), which
/// both quadratically grew the de-duplication guards and eventually tripped
/// the element cap. The composites the *reduction* introduces never appear
/// in a user membership atom, so refusing to traverse them keeps the
/// element list stable across passes at no cost to user inputs: an element
/// term the user actually wrote (`x`, `x + 1`, `f x`) still enters the
/// element list directly from the survey of their membership atoms, and
/// its equalities to other plausible terms still tie.
/// Whether a term's spelling contains one of the join skolem variables
/// (`@set_join_*`) – i.e. it is itself split-derived.
/// Whether every leaf equality of an unfolded tuple-equality antecedent
/// is *committable*: both sides of each leaf `Eq` sit in one group of the
/// equality-adjacency closure. A pair whose leaves straddle groups has no
/// Boolean anywhere that could commit its antecedent, so the congruence
/// implication would be vacuous for every assignment. Explicit-stack: the
/// conjunction can be arbitrarily wide.
fn same_leaves_connected(
    same: TermId,
    connected: &FxHashMap<nixie_core::SortId, FxHashSet<TermId>>,
    manager: &TermManager,
) -> bool {
    if same == manager.true_id {
        return true; // identical components: the axiom forces agreement
    }
    let mut stack = vec![same];
    while let Some(t) = stack.pop() {
        let Some(data) = manager.get(t) else { continue };
        match &data.kind {
            TermKind::And(args) => stack.extend(args.iter().copied()),
            TermKind::Eq(a, b) => {
                let Some(sa) = manager.get(*a).map(|d| d.sort) else {
                    return false;
                };
                let Some(sb) = manager.get(*b).map(|d| d.sort) else {
                    return false;
                };
                if sa != sb {
                    return false;
                }
                let Some(group) = connected.get(&sa) else {
                    return false;
                };
                if !group.contains(a) || !group.contains(b) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn spells_join_skolem(t: TermId, manager: &TermManager) -> bool {
    let mut stack = vec![t];
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        let Some(data) = manager.get(cur) else {
            continue;
        };
        if let TermKind::Var(name) = &data.kind {
            let n = manager.resolve_str(*name);
            if nixie_core::reserved::is_reserved_tag(n, "set-join") {
                return true;
            }
        }
        stack.extend(nixie_core::ast::traversal::get_children(&data.kind));
    }
    false
}

fn element_plausible(t: TermId, manager: &TermManager) -> bool {
    let Some(data) = manager.get(t) else {
        return false;
    };
    match &data.kind {
        // Encoder-internal variables (`__nixie_*`, `$p*`) are never user
        // elements; their defining equalities (`$p = ite …`) are the ite/
        // purification rewrites, and traversing them only mints membership
        // atoms for proxies – which then grow the element list every pass.
        TermKind::Var(name) => {
            let n = manager.resolve_str(*name);
            !nixie_core::reserved::is_encoder_proxy(n)
        }
        TermKind::IntConst(_)
        | TermKind::RealConst(_)
        | TermKind::BitVecConst { .. }
        | TermKind::FfConst { .. }
        | TermKind::StringLit(_)
        | TermKind::FpLit { .. }
        | TermKind::FpPlusInfinity { .. }
        | TermKind::FpMinusInfinity { .. }
        | TermKind::FpPlusZero { .. }
        | TermKind::FpMinusZero { .. }
        | TermKind::FpNaN { .. }
        | TermKind::Apply { .. }
        | TermKind::DtConstructor { .. }
        | TermKind::DtSelector { .. }
        | TermKind::Select(_, _)
        // Set-valued terms are elements of nested `Set (Set …)` sorts.
        | TermKind::SetEmpty(_)
        | TermKind::SetUniv(_)
        | TermKind::SetSingleton(_)
        | TermKind::SetUnion(_, _)
        | TermKind::SetInter(_, _)
        | TermKind::SetMinus(_, _)
        | TermKind::SetComplement(_)
        | TermKind::SetChoose(_) => true,
        // Arithmetic composites (`set.card`, sums, `ite`, the linear
        // operators), Booleans, and string projections do not participate
        // in congruence *traversal*. A user membership over such a term
        // still counts it – via the survey – as an element.
        _ => false,
    }
}

/// Whether a term is set-sorted.
fn is_set_sorted(t: TermId, manager: &TermManager) -> bool {
    manager
        .get(t)
        .and_then(|d| manager.sorts.get(d.sort))
        .is_some_and(|s| matches!(s.kind, SortKind::Set(_)))
}

/// The element sort of a set-sorted term.
pub fn element_sort(t: TermId, manager: &TermManager) -> Option<nixie_core::SortId> {
    let d = manager.get(t)?;
    match manager.sorts.get(d.sort).map(|s| &s.kind) {
        Some(SortKind::Set(e)) => Some(*e),
        _ => None,
    }
}

/// A pair's disequality witness: one element per ordered pair, named after
/// it – stable across the reduction's re-runs and shared with the
/// candidate-time minting, so the eager and the lazy witness of one pair are
/// one term (the story of why it is keyed on the pair is at its first use,
/// in [`reduce`]).
pub fn pair_witness(
    manager: &mut TermManager,
    sort: nixie_core::SortId,
    a: TermId,
    b: TermId,
) -> TermId {
    manager.mk_var(
        &nixie_core::reserved::reserved_name("set-ext", &format!("{}!{}", a.0, b.0)),
        sort,
    )
}

/// A pair of terms in term-id order, so two spellings of one relation are
/// one key.
fn unordered_pair(a: TermId, b: TermId) -> (TermId, TermId) {
    if a.0 < b.0 { (a, b) } else { (b, a) }
}

/// Everything a formula's set reasoning needs, gathered in one walk.
#[derive(Default)]
pub struct Survey {
    /// Every set-sorted term, in discovery order.
    sets: Vec<TermId>,
    seen_sets: FxHashSet<TermId>,
    /// Element terms, grouped by their sort – an `Int` element can never be a
    /// member of a `Set Bool`, so instantiating across sorts would be waste.
    pub elements: FxHashMap<nixie_core::SortId, Vec<TermId>>,
    seen_elements: FxHashSet<TermId>,
    /// `(= a b)` atoms between set-sorted terms.
    pub set_equalities: Vec<(TermId, TermId, TermId)>,
    /// `(= a b)` atoms between terms that are *not* sets, which are the
    /// element equalities membership has to be congruent over.
    element_equalities: Vec<(TermId, TermId)>,
    /// `(set.subset a b)` atoms.
    subsets: Vec<(TermId, TermId, TermId)>,
    /// `set.card(s)` terms seen, paired with their argument.
    cardinalities: Vec<(TermId, TermId)>,
    /// `set.choose(s)` terms seen, paired with their argument.
    chooses: Vec<(TermId, TermId)>,
    /// The set equalities the stack asserts **false**: a `(not (= a b))`
    /// with set-sorted sides that is an assertion of its own or a direct
    /// conjunct of one. A disequality that holds in every model needs its
    /// differing element in every model; an equality the formula states only
    /// conditionally (a disjunct of a transition) is a pair the search may
    /// keep true, and its witness is minted when a candidate denies it (see
    /// `reduce`).
    asserted_diseq: FxHashSet<(TermId, TermId)>,
    /// Set-sorted terms that sit as an **argument of another theory's term**
    /// – a field of a datatype constructor, a value stored in an array. Such
    /// a term is merged with another by *that* theory's congruence (two
    /// constructor applications made equal decompose into an equality of
    /// their set fields), an equality no formula states and this survey
    /// would never see: `(= (@p {1} ∪ {2}) (@p {2} ∪ {1}))` was answered
    /// `sat` for the negation, EUF being free to keep two spellings of one
    /// set apart. Pairing them restores extensionality where it is needed.
    exposed: FxHashSet<TermId>,
}

impl Survey {
    fn add_set(&mut self, s: TermId) {
        if self.seen_sets.insert(s) {
            self.sets.push(s);
        }
    }

    fn add_element(&mut self, e: TermId, sort: nixie_core::SortId) {
        if self.seen_elements.insert(e) {
            self.elements.entry(sort).or_default().push(e);
        }
    }
}

/// Walk the formulas, collecting set terms, element terms and set relations.
///
/// Explicit stack: an asserted formula is user input and may nest arbitrarily.
///
/// # Walking under a binder
///
/// This descends into quantifier bodies, and a bound variable in this AST is
/// an ordinary named `Var` – so a set-sorted bound name is the *same*
/// hash-consed term as a free one of that name, and any axiom mentioning it
/// is emitted at the top level, where the name reads free.
///
/// That is sound, and the argument is worth writing down because the shape
/// looks like variable capture. Every axiom [`reduce`] emits is a **tautology
/// of the theory of finite sets in all of its variables** – `e \in {y}` is
/// `e = y` for *every* `e` and `y`, `(= a b)` implies agreement on every
/// element for *every* `a` and `b`. Reading a bound name as a free one
/// therefore instantiates a valid universally-quantified lemma at a fresh
/// variable, which is still valid. The unguarded arms (`Empty`, `Singleton`)
/// are over ground constructors, and the guarded arms carry their own
/// hypothesis.
///
/// What it is not is *complete*: a membership atom that only exists after a
/// quantifier is instantiated never gets an axiom of its own, because
/// instantiation happens after this runs. The cost of that is `Unknown`, not a
/// wrong answer – memberships over an opaque set are free atoms the SAT layer
/// owns, and an instantiated copy is the same term.
pub fn survey(roots: &[TermId], manager: &TermManager) -> Survey {
    let mut out = Survey::default();
    // The asserted set disequalities: an assertion that is a `(not (= a b))`
    // of sets, or has one as a direct conjunct. Nothing below a disjunction,
    // an implication or a quantifier is a fact of the stack.
    for &root in roots {
        match manager.get(root).map(|d| &d.kind) {
            Some(TermKind::Not(inner)) => {
                if let Some(TermKind::Eq(a, b)) = manager.get(*inner).map(|d| &d.kind)
                    && is_set_sorted(*a, manager)
                    && is_set_sorted(*b, manager)
                {
                    out.asserted_diseq.insert(unordered_pair(*a, *b));
                }
            }
            Some(TermKind::And(args)) => {
                for &c in args {
                    if let Some(TermKind::Not(inner)) = manager.get(c).map(|d| &d.kind)
                        && let Some(TermKind::Eq(a, b)) = manager.get(*inner).map(|d| &d.kind)
                        && is_set_sorted(*a, manager)
                        && is_set_sorted(*b, manager)
                    {
                        out.asserted_diseq.insert(unordered_pair(*a, *b));
                    }
                }
            }
            _ => {}
        }
    }
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = roots.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let Some(data) = manager.get(t) else { continue };

        if is_set_sorted(t, manager) {
            out.add_set(t);
        }
        match &data.kind {
            TermKind::SetMember(e, s) => {
                if let Some(es) = element_sort(*s, manager) {
                    out.add_element(*e, es);
                }
            }
            TermKind::SetSingleton(e) => {
                if let Some(es) = element_sort(t, manager) {
                    out.add_element(*e, es);
                }
            }
            TermKind::SetChoose(s) => {
                out.chooses.push((t, *s));
                // `set.choose(s)` participates in element counting as well:
                // it *is* an element of `s` whenever `s` is nonempty, so its
                // membership atom has to exist for the cardinality equation
                // to see it.
                if let Some(es) = element_sort(*s, manager) {
                    out.add_element(t, es);
                }
            }
            TermKind::DtConstructor { args, .. } => {
                for a in args.iter() {
                    if is_set_sorted(*a, manager) {
                        out.exposed.insert(*a);
                    }
                }
            }
            TermKind::Store(_, _, v) => {
                if is_set_sorted(*v, manager) {
                    out.exposed.insert(*v);
                }
            }
            TermKind::SetSubset(a, b) => out.subsets.push((t, *a, *b)),
            TermKind::SetCard(a) => out.cardinalities.push((t, *a)),
            TermKind::Eq(a, b) if is_set_sorted(*a, manager) => {
                out.set_equalities.push((t, *a, *b));
            }
            TermKind::Eq(a, b) => {
                out.element_equalities.push((*a, *b));
            }
            _ => {}
        }
        stack.extend(nixie_core::ast::traversal::get_children(&data.kind));
    }
    out
}

/// The result of reducing a formula's set constraints.
pub struct Reduction {
    /// Formulas to assert alongside the original.
    pub axioms: Vec<TermId>,
    /// Whether a construct outside this reduction was seen, so the caller
    /// must keep the honesty gate raised.
    pub incomplete: bool,
    /// The reduction stopped at the axiom budget. The caller then mints no
    /// more set axioms for this solver: every later pass would re-mint the
    /// same hundreds of thousands onto every new assertion, and the verdict
    /// is `Unknown` (or a trusted `Unsat` on fewer axioms) either way.
    pub axiom_budget: bool,
    /// The equality atoms of the implicit pairs, whose disequality witness
    /// is lazy: the search is asked to try them equal first. Nothing in the
    /// formula states them, so equal is the choice that costs no witness;
    /// a constraint that needs them apart flips the atom and the lazy mint
    /// gives it its element.
    pub prefer_equal: Vec<TermId>,
}

/// Generate the defining axioms for every set constraint in `roots`.
///
/// **All assertions together, never one at a time.** An element introduced by
/// one assertion has to meet an equality asserted in another: given `a = b`,
/// `x \in a` and `x \notin b` as three separate assertions, surveying each
/// alone produces no axiom relating `x` to the equality, and the solver
/// answers `Sat` to an unsatisfiable problem. That is a wrong `sat`, and it is
/// what this signature exists to prevent.
///
/// The axioms are *valid* – each is a consequence of the theory of finite sets
/// – so asserting them alongside the original formula preserves both
/// satisfiability and unsatisfiability. They are also *sufficient* for the
/// fragment they cover: every membership atom the formula can reach is defined
/// in terms of its children, down to `set.empty`, a singleton, or an opaque
/// set-sorted variable whose members are genuinely free.
//
// The set-pair budget as a named cap. A PlusCal-translated BMC unrolling
// asserts one `$dom` set-equality per function variable per step, so a
/// 6-step two-array query carries ~45 equality atoms and the old fixed 48
/// tripped the honesty gate on exactly the shape the BMC pipeline produces
/// (`Unknown` where a 4-step counterexample exists). 256 covers depth-10
/// unrollings of the corpus multiprocess specs with the same headroom
/// `MAX_ARRAY_WITNESS_PAIRS` gives the array theory; the cap itself stays
/// (each pair costs a witness, `sets x pairs` axioms), overflow still
/// degrades to `Unknown` rather than silently weakening the encoding. A row
/// of the solver's knobs (`NIXIE_CAPS`). Both `reduce` and
/// `survey_for_model` must agree, which is why this is one function.
fn max_set_pairs(knobs: &SetCaps) -> usize {
    knobs.set_pair_budget
}

pub fn reduce(roots: &[TermId], manager: &mut TermManager, knobs: &SetCaps) -> Reduction {
    let mut s = survey(roots, manager);
    let mut axioms = Vec::new();

    if s.sets.is_empty() {
        return Reduction {
            axioms,
            incomplete: !s.cardinalities.is_empty(),
            axiom_budget: false,
            prefer_equal: Vec::new(),
        };
    }

    // Disequality witnesses first, because a witness is itself an element and
    // must take part in every membership definition below.
    let mut witnesses: Vec<(TermId, TermId, DiseqWitness)> = Vec::new();
    let mut elements = s.elements.clone();
    // What the stack pins opaque sets to, read once per reduction; the
    // witness loop below decides, per pair, between a fresh element and
    // the pair's own candidates with it.
    let (pins, uppers) = pinned_supports(roots, manager);
    if tracing::enabled!(target: "nixie_solver::sets", tracing::Level::TRACE) {
        let printer = nixie_core::smtlib::Printer::new(manager);
        let mut names: Vec<String> = pins
            .iter()
            .map(|(t, xs)| format!("{}:{}", printer.print_term(*t), xs.len()))
            .collect();
        names.sort();
        tracing::trace!(target: "nixie_solver::sets", "[set-pins] {names:?}");
        let mut names: Vec<String> = uppers
            .iter()
            .map(|(t, xs)| format!("{}:{}", printer.print_term(*t), xs.len()))
            .collect();
        names.sort();
        tracing::trace!(target: "nixie_solver::sets", "[set-uppers] {names:?}");
        let mut top: Vec<String> = Vec::new();
        let mut seen = FxHashSet::default();
        let mut stack: Vec<TermId> = roots.to_vec();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            let Some(d) = manager.get(t) else { continue };
            match &d.kind {
                TermKind::And(args) => stack.extend(args.iter().copied()),
                TermKind::Eq(a, b) if is_set_sorted(*a, manager) => top.push(printer.print_term(t)),
                _ => {}
            }
        }
        top.sort();
        tracing::trace!(target: "nixie_solver::sets", "[set-top-eqs] {top:?}");
    }
    // The witness is named after **the pair it witnesses**, not by a counter.
    //
    // `reduce` runs once per `assert`, over the whole assertion stack, and a
    // counter restarts each time – so the same name, and therefore (names
    // being hash-consed) the same SMT variable, was handed to a *different*
    // pair on a later call. The axioms from the two calls then demanded that
    // one element witness two unrelated disequalities, which is not a
    // consequence of anything and can make a satisfiable problem `unsat`.
    // Keying on the pair makes the witness stable across calls and unique to
    // its pair, which is what the axiom means.

    // One witness per set relation. `(= a b)` and `(set.subset a b)` both need
    // a place where the two sets can differ.
    //
    // **Every pair of same-sorted set terms is a relation here, not only the
    // ones the formula writes down.** There is no set theory *solver* – the
    // classification `TermTheory::Set` has no consumer – so `set.member` is
    // not a congruence-closed symbol, and two membership atoms over sets the
    // solver merges *at solve time* are unrelated SAT variables. Every
    // equality this reduction does not see is therefore invisible:
    //
    // ```smt2
    // (assert (set.member 5 (select (store a 1 (as set.empty (Set Int))) 1)))
    // ```
    //
    // answered `sat`. The array theory merges the select with the empty set,
    // but nothing connects `(set.member 5 <select>)` to `(set.member 5
    // set.empty)`, whose axiom says it is false. The same happens between two
    // set *variables* the solver equates through `f(x)`/`f(y)` with `x = y`.
    //
    // Relating such a pair restores what congruence would have given: the
    // equality atom is decided by EUF whatever derived it, and the axioms
    // below then force the memberships to agree.
    //
    // Only pairs with an **opaque** side. Two structurally determined sets –
    // `set.empty`, a singleton, a union, an `ite` over those – have every
    // membership atom defined by their children, so a derived equality between
    // them says nothing their definitions do not already; being hash-consed,
    // the solver can only merge two of them through an equality that *is* in
    // the formula, and that one is surveyed. An opaque term is the one whose
    // value another theory decides: a variable, a `select`, an uninterpreted
    // application. That is the whole source of the problem, and restricting to
    // it keeps the quadratic small.
    //
    // The cap exists because the pair count is quadratic in set terms and each
    // pair costs a witness, which is itself an element every set then needs an
    // axiom against – `sets x pairs`, so cubic if pairs were left unbounded.
    // Overflowing it raises the honesty gate, so the price of the bound is
    // `Unknown` rather than a silently weaker encoding. A control run with
    // these pairs switched off entirely was no faster on the corpus, so the
    // bound is insurance rather than a measured hot spot.
    let mut prefer_equal: Vec<TermId> = Vec::new();
    let mut relations: Vec<(TermId, TermId)> = s
        .set_equalities
        .iter()
        .chain(s.subsets.iter())
        .map(|&(_, a, b)| (a, b))
        .collect();
    // The equality-shaped subset of `relations`: the pairs whose atom,
    // when committed true, makes the two sets *one* set. Cardinality needs
    // these separately from the subsets (an equality forces the card
    // terms equal; a subset only bounds them) – see [`cardinality::reduce`]
    // – and the model synthesizer needs them for its equality classes.
    let mut eq_pairs: Vec<(TermId, TermId)> =
        s.set_equalities.iter().map(|&(_, a, b)| (a, b)).collect();
    // **Choose pairs, early.** `choose(s) = choose(t)` is conditioned on the
    // equality atom `(= s t)`, and that atom is decided by exactly the
    // extensional machinery below – witnesses, definitions, adjacency. A
    // pair that enters only at the axiom-minting stage (where the
    // congruence implications are built) conditions on an atom nobody ever
    // defines, and `CHOOSE x \in {1, 2} : TRUE = CHOOSE y \in {2, 1} :
    // TRUE` – the same set in two orders – goes undecided. So the pairs are
    // enumerated here, registered with the equality machinery, and the
    // implications are minted later from this very list.
    const MAX_CHOOSE_PAIRS: usize = 128;
    let mut choose_pairs: Vec<(TermId, TermId, TermId, TermId)> = Vec::new();
    let mut pair_budget_exceeded = false;
    for (i, &(uc, tc)) in s.chooses.iter().enumerate() {
        for &(ud, td) in s.chooses.iter().skip(i + 1) {
            if tc == td || element_sort(tc, manager) != element_sort(td, manager) {
                continue;
            }
            if choose_pairs.len() >= MAX_CHOOSE_PAIRS {
                pair_budget_exceeded = true;
                break;
            }
            choose_pairs.push((uc, ud, tc, td));
        }
    }
    for &(_, _, tc, td) in &choose_pairs {
        relations.push((tc, td));
        eq_pairs.push((tc, td));
    }
    // The implicit opaque/constructor pairs, shared verbatim with the
    // model synthesizer ([`survey_for_model`]) so the two never diverge.
    let (implicit, more) = implicit_pairs(&s, relations.len(), max_set_pairs(knobs), manager);
    pair_budget_exceeded |= more;
    relations.extend(implicit.iter().copied());
    eq_pairs.extend(implicit);
    for &(a, b) in &relations {
        let Some(es) = element_sort(a, manager) else {
            continue;
        };
        if witnesses
            .iter()
            .any(|(wa, wb, _)| (*wa == a && *wb == b) || (*wa == b && *wb == a))
        {
            continue;
        }
        // A pair both of whose sides are confined to known lists differs
        // at an element of those lists, if it differs at all (see
        // [`pinned_supports`]): stated over the elements, minting nothing.
        // A side with no support but an upper bound (an asserted subset
        // of a confined set) contributes that bound: its members are all in
        // it, so a difference lies within the two lists.
        let mut side = |x: TermId| -> Option<Vec<TermId>> {
            support_with(x, manager, 0, &pins).or_else(|| uppers.get(&x).cloned())
        };
        let confined = match (side(a), side(b)) {
            (Some(xs), Some(ys)) => {
                // De-duplicated by term: a support list may repeat an
                // element, and one disjunct per element is the clause.
                let mut unique: Vec<TermId> = Vec::with_capacity(xs.len() + ys.len());
                for e in xs.into_iter().chain(ys) {
                    if !unique.contains(&e) {
                        unique.push(e);
                    }
                }
                Some(unique)
            }
            _ => None,
        };
        // A pair no assertion denies – an equality the formula states
        // conditionally, or one of the implicit pairs another theory's
        // congruence relates – waits for a candidate that denies it before
        // it costs an element (`DiseqWitness::Lazy`). Its congruence half is
        // emitted as for any pair; only the escape is deferred, and
        // `Solver::refine_set_disequalities` mints it over the elements the
        // model has. An asserted disequality, a `choose` pair and a pair
        // that is also a subset subject keep their eager witness: the first
        // holds in every model, and the other two are read by rules that
        // want the witness in place at assert time.
        let key = unordered_pair(a, b);
        let conditional = !s.asserted_diseq.contains(&key)
            && !s
                .subsets
                .iter()
                .any(|&(_, x, y)| unordered_pair(x, y) == key)
            && !choose_pairs
                .iter()
                .any(|&(_, _, x, y)| unordered_pair(x, y) == key);
        let witness = match confined {
            Some(elems) => DiseqWitness::Among(elems),
            None if conditional => {
                if !s
                    .set_equalities
                    .iter()
                    .any(|&(_, x, y)| unordered_pair(x, y) == key)
                {
                    prefer_equal.push(manager.mk_eq(a, b));
                }
                DiseqWitness::Lazy
            }
            None => {
                let k = pair_witness(manager, es, a, b);
                let ka = manager.mk_set_member(k, a);
                let kb = manager.mk_set_member(k, b);
                // The witness may already be an element: prior passes'
                // conjoined axioms contain its membership atoms, so the
                // fresh survey lists it again. Pushing duplicates made the
                // element list grow by every witness on every pass,
                // tripping the counting cap on the most ordinary multi-set
                // inputs.
                let list = elements.entry(es).or_default();
                if !list.contains(&k) {
                    list.push(k);
                }
                DiseqWitness::Fresh(ka, kb)
            }
        };
        witnesses.push((a, b, witness));
    }
    // **A subset is directed, and the pair list above is not.** A pair is
    // witnessed once whichever way round it is first written, which is right
    // for an equality and for a subset written the same way round: an
    // element of `a \ b` is a place where `a` and `b` differ. It is not
    // right for `(set.subset a b)` when the pair entered as `(b, a)` – from
    // `(= b a)`, or from the converse subset. The denied subset then found
    // no witness of its own and was owed nothing: `{} = p` beside
    // `~(p \subseteq {})` left the subset atom free (found beside issue #194,
    // by the same element-free fuzz). The equality's fresh element cannot
    // serve both directions either – two incomparable sets need an element
    // on each side – so a reversed subset gets its own, named after the
    // ordered pair; a confined pair's candidates are the same list read
    // either way.
    let mut reversed_subsets: Vec<(TermId, TermId, DiseqWitness)> = Vec::new();
    for &(_, a, b) in &s.subsets {
        if witnesses.iter().any(|(wa, wb, _)| *wa == a && *wb == b)
            || reversed_subsets
                .iter()
                .any(|(wa, wb, _)| *wa == a && *wb == b)
        {
            continue;
        }
        let Some((_, _, converse)) = witnesses.iter().find(|(wa, wb, _)| *wa == b && *wb == a)
        else {
            continue;
        };
        let Some(es) = element_sort(a, manager) else {
            continue;
        };
        let directed = match converse {
            DiseqWitness::Among(list) => DiseqWitness::Among(list.clone()),
            DiseqWitness::Fresh(..) | DiseqWitness::Lazy => {
                let k = pair_witness(manager, es, a, b);
                let ka = manager.mk_set_member(k, a);
                let kb = manager.mk_set_member(k, b);
                let list = elements.entry(es).or_default();
                if !list.contains(&k) {
                    list.push(k);
                }
                DiseqWitness::Fresh(ka, kb)
            }
        };
        reversed_subsets.push((a, b, directed));
    }

    // Cardinality comes *before* the membership definitions below, because
    // building the counting cone introduces new set terms – the `a ∩ b`
    // twins of every `a ∪ b` whose size the problem constrains – and those
    // twins need membership definitions of their own from the loop that
    // follows. See [`cardinality`].
    // ======== the join's derived elements, BEFORE cardinality ========
    //
    // The join definition mints its splits (`u = (front, k)`, `v = (k,
    // back)`) and the middle skolem `k` – and those are *elements*: the
    // counting equations must see them in the same pass, or a final
    // assert's split is never counted and `(a,c) ∈ r ⨝ s` with `r` pinned
    // exactly to a non-matching pair answers `sat` (a false `sat`: `J` is
    // determined by its operands). Deriving them here – ahead of
    // [`cardinality::reduce`] – keeps the axiom emission in the definition
    // loop below (the terms are hash-consed, so the second build is the
    // same term).
    let mut rel_incomplete = false;
    for &set in &s.sets {
        let Shape::Join(r1, r2) = shape_of(set, manager) else {
            continue;
        };
        let Some((n1, middle_sort, _n2)) = join_arities(r1, r2, manager) else {
            continue;
        };
        let Some(es) = element_sort(set, manager) else {
            continue;
        };
        let elems = match elements.get(&es) {
            Some(list) => list.clone(),
            None => continue,
        };
        // Only *user-reachable* elements get splits. A split of a
        // split-derived element re-derives memberships the original's split
        // and the compose rule already force, and minting them feeds the
        // axioms back into the next pass's survey – the element lists then
        // grow without bound across asserts (measured: the join-pairs cap
        // overflowed on a three-assert script). A split-derived element is
        // recognizable by its `@set_join_*` skolem component.
        let mut user_elems: Vec<TermId> = Vec::with_capacity(elems.len());
        for e in elems {
            if !spells_join_skolem(e, manager) {
                user_elems.push(e);
            }
        }
        // The derived-element budget (see [`MAX_DERIVED_ELEMENTS`]): once
        // a target list is full, further splits for this join are skipped
        // and the honesty flag goes up. The `+ 2` leaves room for the
        // (`u`, `v`) pair each iteration itself pushes, so a list never
        // overshoots the cap and starves the compose pass that runs
        // after (measured: 13 → 25 with a plain `>=` check, which then
        // killed every compose pair).
        let target_sorts: Vec<nixie_core::SortId> = [
            element_sort(r1, manager),
            element_sort(r2, manager),
            Some(middle_sort),
        ]
        .into_iter()
        .flatten()
        .collect();
        for e in user_elems {
            let cap = max_derived_elements(knobs);
            if target_sorts
                .iter()
                .any(|sort| elements.get(sort).is_some_and(|l| l.len() + 2 > cap))
            {
                knobs.report_fired("set_derived_elements", target_sorts.len(), cap);
                rel_incomplete = true;
                break;
            }
            let total = tuple_arity(e, manager).unwrap_or(n1.max(1));
            let k = manager.mk_var(
                &nixie_core::reserved::reserved_name("set-join", &format!("{}!{}", set.0, e.0)),
                middle_sort,
            );
            let mut left: Vec<TermId> = (0..n1.saturating_sub(1))
                .map(|i| select_i(e, i, manager))
                .collect();
            left.push(k);
            let mut r2_parts = vec![k];
            r2_parts.extend((n1.saturating_sub(1)..total).map(|i| select_i(e, i, manager)));
            let u = manager.mk_tuple(&left);
            let v = manager.mk_tuple(&r2_parts);
            // The splits are *elements*: they join the bucket keyed by
            // their OWN sort (the operand's tuple sort). `element_sort`
            // would read it as a set's element sort – `None` for a tuple –
            // and the push silently never happened, leaving the counting
            // equations blind to the splits (a final assert's join split
            // was never counted).
            for derived in [u, v] {
                let Some(ds) = manager.get(derived).map(|d| d.sort) else {
                    continue;
                };
                if let Some(list) = elements.get_mut(&ds)
                    && !list.contains(&derived)
                {
                    list.push(derived);
                }
            }
            if let Some(list) = elements.get_mut(&middle_sort)
                && !list.contains(&k)
            {
                list.push(k);
            }
        }
    }

    let pre_card_len = axioms.len();
    let card = cardinality::reduce(
        &s,
        &elements,
        &relations,
        &eq_pairs,
        &pins,
        manager,
        &mut axioms,
        knobs,
    );
    // The counting equations mint de-duplication guards – equality atoms
    // BETWEEN ELEMENTS (`e = earlier`) – that did not exist when this pass's
    // survey ran. The congruence block below reads `s.element_equalities`,
    // so without this extension those guard equalities are unaudited for
    // exactly one pass: SAT may commit `k = 5` while `k ∈ S` and `5 ∉ S`
    // coexist, an arrangement no set family realizes (an unfaithful model,
    // and the membership disagreement it hides is a wrong-`sat` shape).
    // Re-surveying just the new axioms and extending the equality list
    // closes the gap in the same pass that opened it.
    {
        let mut seen: FxHashSet<(TermId, TermId)> = s
            .element_equalities
            .iter()
            .map(|&(a, b)| if a.0 < b.0 { (a, b) } else { (b, a) })
            .collect();
        let mut stack: Vec<TermId> = axioms[pre_card_len..].to_vec();
        while let Some(t) = stack.pop() {
            let Some(data) = manager.get(t) else { continue };
            if let TermKind::Eq(a, b) = &data.kind {
                let (ea, eb) = (*a, *b);
                if element_plausible(ea, manager)
                    && element_plausible(eb, manager)
                    && manager.get(ea).map(|d| d.sort) == manager.get(eb).map(|d| d.sort)
                    && seen.insert(if ea.0 < eb.0 { (ea, eb) } else { (eb, ea) })
                {
                    s.element_equalities.push((ea, eb));
                }
            }
            stack.extend(nixie_core::ast::traversal::get_children(&data.kind));
        }
    }
    // Relation constructs the reduction cannot faithfully relate raise
    // `rel_incomplete` (declared before the join pre-pass above): a
    // malformed join, a compose-pair budget overflow below, or the
    // derived-element budget crossing.

    // ======== derived elements: the relation operators' projections ========
    //
    // `transpose`, `product` and `iden` define their memberships through
    // tuples built from *their element list's* selectors – reversed
    // tuples, projections and diagonals that live in the OPERANDS' sorts.
    // Adding them to those sorts' lists before the definition loop runs
    // means a compound operand's own definition covers them in this same
    // pass, not the next.
    {
        let mut derived: Vec<(nixie_core::SortId, TermId)> = Vec::new();
        for &set in &s.sets {
            match shape_of(set, manager) {
                Shape::Transpose(r) => {
                    if let (Some(es_t), Some(es_r)) =
                        (element_sort(set, manager), element_sort(r, manager))
                        && let Some(elems) = elements.get(&es_t).cloned()
                    {
                        for e in elems {
                            derived.push((es_r, reverse_tuple(e, manager)));
                        }
                    }
                }
                Shape::Product(a, b) => {
                    let (Some(es_p), Some(es_a), Some(es_b)) = (
                        element_sort(set, manager),
                        element_sort(a, manager),
                        element_sort(b, manager),
                    ) else {
                        continue;
                    };
                    let na = tuple_arity_of_set(a, manager).unwrap_or(1);
                    let elems = elements.get(&es_p).cloned().unwrap_or_default();
                    for e in elems {
                        let left: Vec<TermId> = (0..na).map(|i| select_i(e, i, manager)).collect();
                        let proj_a = if na == 1 {
                            left.first().copied().unwrap_or(e)
                        } else {
                            manager.mk_tuple(&left)
                        };
                        let arity = tuple_arity(e, manager).unwrap_or(na);
                        let right: Vec<TermId> =
                            (na..arity).map(|i| select_i(e, i, manager)).collect();
                        let proj_b = if right.len() == 1 {
                            right[0]
                        } else {
                            manager.mk_tuple(&right)
                        };
                        derived.push((es_a, proj_a));
                        derived.push((es_b, proj_b));
                    }
                }
                Shape::Iden(x) => {
                    if let (Some(es_i), Some(es_x)) =
                        (element_sort(set, manager), element_sort(x, manager))
                        && let Some(elems) = elements.get(&es_i).cloned()
                    {
                        for e in elems {
                            derived.push((es_x, select_i(e, 0, manager)));
                        }
                    }
                }
                _ => {}
            }
        }
        for (sort, term) in derived {
            if let Some(list) = elements.get_mut(&sort)
                && !list.contains(&term)
            {
                list.push(term);
            }
        }
    }

    // ======== tuple surjectivity ========
    //
    // Every tuple-sorted element equals its selector rebuild
    // (`e = (sel₁ e, …, selₙ e)`): the datatype constructor-surjectivity
    // axiom, which the internally-declared tuple sorts never receive from
    // a `declare-datatype`. Without it, a rebuilt spelling of a witness
    // (built by the model layer, or by anything else that projects and
    // reconstructs) carried independently decided membership atoms, and
    // the model could not value both spellings faithfully – the collision
    // that used to decline relation sorts wholesale.
    {
        let mut surjectivity: Vec<(TermId, TermId)> = Vec::new();
        for (&sort, list) in elements.iter() {
            let fields = manager.tuple_field_sorts_of(sort);
            let Some(fields) = fields else {
                continue;
            };
            // Shape does not identify a datatype: a TLA tuple or a user
            // datatype with @t1.. selectors can have the same fields as the
            // canonical @tuple sort while remaining a distinct sort. Rebuild
            // with this declaration's constructor, as in CVC5's typed tuple
            // construction, never with mk_tuple's canonical constructor.
            let constructor = manager
                .sorts
                .datatype_name(sort)
                .and_then(|name| manager.sorts.get_datatype(name))
                .and_then(|def| def.constructors.first())
                .map(|ctor| manager.sorts.resolve_spur(ctor.name).to_string());
            let Some(constructor) = constructor else {
                rel_incomplete = true;
                continue;
            };
            for &e in list {
                let parts: Vec<TermId> = (0..fields.len())
                    .map(|i| manager.mk_tuple_select(i, e))
                    .collect();
                let rebuild = manager.mk_dt_constructor(&constructor, parts, sort);
                surjectivity.push((e, rebuild));
            }
        }
        for (e, rebuild) in surjectivity {
            axioms.push(manager.mk_eq(e, rebuild));
        }
    }

    let mut definition_sets: Vec<TermId> = s.sets.clone();
    definition_sets.extend(card.extra_sets.iter().copied());

    // **The axiom budget.** Past it the reduction stops and reports itself
    // incomplete: the query is `Unknown` either way (the honesty gate
    // refuses a reduction this incomplete), and minting on is what runs out
    // of memory – `MC_LamportMutexTyped.tla` reached 300 sets and 280
    // elements and witnesses, 550 000 axioms, and a 512 MB allocation that
    // failed before the gate could say so. Checked at the pass boundaries.
    macro_rules! axiom_budget {
        ($after:expr) => {
            if axioms.len() > knobs.set_axiom_budget {
                knobs.report_fired(
                    "set_axiom_budget",
                    axioms.len(),
                    knobs.set_axiom_budget,
                );
                if tracing::enabled!(target: "nixie_solver::sets", tracing::Level::DEBUG) {
                    tracing::debug!(target: "nixie_solver::sets",
                        "[set] incomplete: axiom_budget={} after {} (over {}), sets={}",
                        axioms.len(), $after, knobs.set_axiom_budget, s.sets.len());
                }
                return Reduction {
                    axioms,
                    incomplete: true,
                    axiom_budget: true,
                    prefer_equal,
                };
            }
        };
    }
    // Define every membership atom, for every element of the matching sort.
    // `pre_defs_len` marks where the definitions (and everything after:
    // witnesses, subsets, choose congruence) begin – the membership-
    // congruence pass at the end re-scans exactly that range for the `Eq`
    // terms those passes mint.
    let pre_defs_len = axioms.len();
    for &set in &definition_sets {
        let Some(es) = element_sort(set, manager) else {
            continue;
        };
        let Some(elems) = elements.get(&es).cloned() else {
            continue;
        };
        let shape = shape_of(set, manager);
        for e in elems {
            let atom = manager.mk_set_member(e, set);
            match shape {
                // Nothing is in the empty set.
                Shape::Empty => {
                    let neg = manager.mk_not(atom);
                    axioms.push(neg);
                }
                Shape::Singleton(y) => {
                    let same = manager.mk_eq(e, y);
                    axioms.push(manager.mk_eq(atom, same));
                }
                Shape::Union(a, b) => {
                    let ia = manager.mk_set_member(e, a);
                    let ib = manager.mk_set_member(e, b);
                    let either = manager.mk_or([ia, ib]);
                    axioms.push(manager.mk_eq(atom, either));
                }
                Shape::Inter(a, b) => {
                    let ia = manager.mk_set_member(e, a);
                    let ib = manager.mk_set_member(e, b);
                    let both = manager.mk_and([ia, ib]);
                    axioms.push(manager.mk_eq(atom, both));
                }
                Shape::Minus(a, b) => {
                    let ia = manager.mk_set_member(e, a);
                    let ib = manager.mk_set_member(e, b);
                    let not_b = manager.mk_not(ib);
                    let both = manager.mk_and([ia, not_b]);
                    axioms.push(manager.mk_eq(atom, both));
                }
                // `e \in (ite c a b)` is `ite c (e \in a) (e \in b)`: the
                // condition is a Bool the SAT layer already owns, so this
                // needs no case split of its own.
                Shape::Ite(c, a, b) => {
                    let ia = manager.mk_set_member(e, a);
                    let ib = manager.mk_set_member(e, b);
                    let picked = manager.mk_ite(c, ia, ib);
                    axioms.push(manager.mk_eq(atom, picked));
                }
                // `e \in ~s` is exactly `e \notin s`: complement is
                // pointwise, which is what makes its membership fragment
                // decidable without any universe reasoning.
                Shape::Complement(inner) => {
                    let ii = manager.mk_set_member(e, inner);
                    let not_inner = manager.mk_not(ii);
                    axioms.push(manager.mk_eq(atom, not_inner));
                }
                // Every element of the element sort is in the universe set.
                // (The builder already folds `x \in U` to `true`; this arm
                // is the belt to that braces for elements introduced after
                // the term was built.)
                Shape::Univ => {
                    axioms.push(atom);
                }
                // ======== relations (CVC5 `theory_sets_rels` rules, eager) ========
                //
                // `e \in transpose(r)  <=>  rev(e) \in r`: the converse's
                // members are the operand's, reversed. `rev(e)` is built
                // from selectors, so it works for any tuple term.
                Shape::Transpose(r) => {
                    let rev = reverse_tuple(e, manager);
                    let in_r = manager.mk_set_member(rev, r);
                    axioms.push(manager.mk_eq(atom, in_r));
                }
                // `(t, u) \in a × b  <=>  t \in a ∧ u \in b`: the pair's
                // projections. A non-tuple operand reads as a one-field
                // tuple, so plain sets pair too.
                Shape::Product(a, b) => {
                    let na = tuple_arity_of_set(a, manager)
                        .or_else(|| element_sort(a, manager).map(|_| 1))
                        .unwrap_or(1);
                    let nb = tuple_arity_of_set(b, manager)
                        .or_else(|| element_sort(b, manager).map(|_| 1))
                        .unwrap_or(1);
                    let total = na + nb;
                    let left: Vec<TermId> = (0..na).map(|i| select_i(e, i, manager)).collect();
                    let right: Vec<TermId> = (na..total).map(|i| select_i(e, i, manager)).collect();
                    let proj_a = if na == 1 {
                        left[0]
                    } else {
                        manager.mk_tuple(&left)
                    };
                    let proj_b = if nb == 1 {
                        right[0]
                    } else {
                        manager.mk_tuple(&right)
                    };
                    let ia = manager.mk_set_member(proj_a, a);
                    let ib = manager.mk_set_member(proj_b, b);
                    let both = manager.mk_and([ia, ib]);
                    axioms.push(manager.mk_eq(atom, both));
                }
                // `(a, b) \in iden(s)  <=>  a \in s ∧ a = b`: the diagonal.
                Shape::Iden(x) => {
                    let f0 = select_i(e, 0, manager);
                    let f1 = select_i(e, 1, manager);
                    let same = manager.mk_eq(f0, f1);
                    let in_s = manager.mk_set_member(f0, x);
                    let both = manager.mk_and([same, in_s]);
                    axioms.push(manager.mk_eq(atom, both));
                }
                // `e \in r ⨝ s  =>  ∃x. split₁ \in r ∧ split₂ \in s`, with
                // the witness skolemized per (element, join) exactly like
                // the disequality witnesses. The converse is the compose
                // rule below, over ground pairs.
                Shape::Join(r1, r2) => {
                    let Some((n1, middle_sort, _n2)) = join_arities(r1, r2, manager) else {
                        // Malformed (the parser checks this; a
                        // builder-made term may still slip through) –
                        // decline honestly.
                        rel_incomplete = true;
                        continue;
                    };
                    // Only *user-reachable* elements get splits here too –
                    // the pre-pass above derives exactly those, and a split
                    // of a split-derived element only re-derives what the
                    // original's split and the compose rule already force
                    // (while feeding the cross-pass element feedback).
                    // The derived-element budget applies for the same
                    // reason as in the pre-pass, with the same `+ 2` room
                    // for the pair this arm pushes.
                    if spells_join_skolem(e, manager) {
                        continue;
                    }
                    if [
                        element_sort(r1, manager),
                        element_sort(r2, manager),
                        Some(middle_sort),
                    ]
                    .iter()
                    .any(|sort| {
                        sort.is_some_and(|sort| {
                            elements
                                .get(&sort)
                                .is_some_and(|l| l.len() + 2 > max_derived_elements(knobs))
                        })
                    }) {
                        rel_incomplete = true;
                        continue;
                    }
                    // The result tuple's columns are `e[0..n1-1] ++ (the
                    // middle) ++ e[n1-1..]`: the forward split recovers an
                    // `r1` member (e's front plus the witness) and an `r2`
                    // member (the witness plus e's back).
                    let total = tuple_arity(e, manager).unwrap_or(n1.max(1));
                    let k = manager.mk_var(
                        &nixie_core::reserved::reserved_name(
                            "set-join",
                            &format!("{}!{}", set.0, e.0),
                        ),
                        middle_sort,
                    );
                    let mut left: Vec<TermId> = (0..n1.saturating_sub(1))
                        .map(|i| select_i(e, i, manager))
                        .collect();
                    left.push(k);
                    let mut r2_parts = vec![k];
                    r2_parts.extend((n1.saturating_sub(1)..total).map(|i| select_i(e, i, manager)));
                    let u = manager.mk_tuple(&left);
                    let v = manager.mk_tuple(&r2_parts);
                    let iu = manager.mk_set_member(u, r1);
                    let iv = manager.mk_set_member(v, r2);
                    let both = manager.mk_and([iu, iv]);
                    axioms.push(manager.mk_implies(atom, both));
                    // The witness and its splits are elements (keyed by
                    // their own sort; see the pre-pass above).
                    for derived in [u, v] {
                        let Some(ds) = manager.get(derived).map(|d| d.sort) else {
                            continue;
                        };
                        if let Some(list) = elements.get_mut(&ds)
                            && !list.contains(&derived)
                        {
                            list.push(derived);
                        }
                    }
                    if let Some(list) = elements.get_mut(&middle_sort)
                        && !list.contains(&k)
                    {
                        list.push(k);
                    }
                }
                // An opaque set's members are free *of a definition*. They
                // are not free of each other; see the congruence axioms
                // below.
                Shape::Opaque => {}
            }
        }
    }
    axiom_budget!("the membership definitions");

    // **Membership is a function of the element**, so two elements the solver
    // makes equal are in exactly the same sets.
    //
    // A theory solver gets this from congruence closure and never states it. A
    // ground reduction has to, and not stating it is a wrong `sat`: with
    // `Nodes` an opaque set, `x \in Nodes`, `y = x` and `~(y \in Nodes)` were
    // three independent Booleans and all three could be satisfied at once. The
    // shape that found it is the most ordinary one there is –
    //
    //     Init == x \in Nodes     Next == UNCHANGED x     Inv == x \in Nodes
    //
    // – which has no counterexample at all and was reported as violated at
    // step 1, because `x@1 = x@0` said nothing about their membership.
    //
    // Stated over the equalities the formula **contains**, not over every pair
    // of elements. Every pair is what congruence means, and it is also what
    // made a two-line satisfiable problem take fifty seconds and come back
    // `Unknown`: a candidate list is mostly literals, and the axiom for two
    // distinct literals has a false antecedent and no content. Chains still
    // close, because `x = y` and `y = z` each get their axiom and the two
    // compose.
    //
    // Stated for every set of the matching sort, not only the opaque ones: for
    // a structured set the property follows from its definition, but only
    // because the *base* atoms it is defined from are congruent, and those
    // bottom out in opaque sets.
    // Congruence is only ever stated at an **opaque** set (see below), so a
    // formula with none needs none of this – not the adjacency map, not the
    // closure, not the axioms. That is most of them: a TLA+ specification's
    // sets are overwhelmingly literals, ranges and unions of those, whose
    // membership is *defined* above. Checking first is what keeps the cost on
    // the specifications that actually have an opaque set in them.
    axiom_budget!("the relations");
    // ======== the join compose rule (CVC5's `computeMembersForBinOpRel`) ========
    //
    // `u \in r1 ∧ v \in r2 ∧ last(u) = first(v)  =>  concat(u, v) \in J`:
    // the backward half of the join's membership definition, over ground
    // pairs. The equality guard makes it conditional, so it is stated for
    // every pair rather than only the matching ones; the pair count is
    // quadratic in the element lists, so it is capped and an overflow
    // raises the honesty gate.
    const MAX_JOIN_PAIRS: usize = 512;
    let mut join_pairs = 0usize;
    for &set in &s.sets {
        let Shape::Join(r1, r2) = shape_of(set, manager) else {
            continue;
        };
        let Some((n1, _middle, _n2)) = join_arities(r1, r2, manager) else {
            rel_incomplete = true;
            continue;
        };
        let (Some(es_j), Some(es1), Some(es2)) = (
            element_sort(set, manager),
            element_sort(r1, manager),
            element_sort(r2, manager),
        ) else {
            continue;
        };
        let empty: Vec<TermId> = Vec::new();
        // Split-derived elements are skipped as compose operands: pairing
        // them re-derives conclusions the user-reachable pairs already
        // force (glue((1,k),(k,3)) is glue((1,·),(·,3)) again), while the
        // pair product they add is what overflows the cap.
        let us: Vec<TermId> = elements
            .get(&es1)
            .unwrap_or(&empty)
            .iter()
            .copied()
            .filter(|&u| !spells_join_skolem(u, manager))
            .collect();
        let vs: Vec<TermId> = elements
            .get(&es2)
            .unwrap_or(&empty)
            .iter()
            .copied()
            .filter(|&v| !spells_join_skolem(v, manager))
            .collect();
        for &u in &us {
            let arity_u = tuple_arity(u, manager).unwrap_or(n1);
            let Some(last_u) = (0..arity_u).map(|i| select_i(u, i, manager)).last() else {
                continue;
            };
            for &v in &vs {
                let arity_v = tuple_arity(v, manager).unwrap_or(1);
                let Some(first_v) = (arity_v > 0).then(|| select_i(v, 0, manager)) else {
                    continue;
                };
                if join_pairs >= MAX_JOIN_PAIRS {
                    rel_incomplete = true;
                    break;
                }
                join_pairs += 1;
                let glued = concat_tuple(u, v, manager);
                let _ = es_j;
                let in_u = manager.mk_set_member(u, r1);
                let in_v = manager.mk_set_member(v, r2);
                let boundary = manager.mk_eq(last_u, first_v);
                let prem = manager.mk_and([in_u, in_v, boundary]);
                let conc = manager.mk_set_member(glued, set);
                axioms.push(manager.mk_implies(prem, conc));
                // The glued tuple is an element of the join's sort: the
                // next pass's survey (and this pass's counting, via the
                // elements map) account for it.
                if let Some(list) = elements.get_mut(&es_j)
                    && !list.contains(&glued)
                {
                    list.push(glued);
                }
            }
        }
    }

    let any_opaque = s
        .sets
        .iter()
        .any(|&set| shape_of(set, manager) == Shape::Opaque);
    if any_opaque {
        // Which terms congruence is worth stating for: those **connected by
        // equalities to something the formula actually tests for membership**.
        //
        // Not every equality, and not only the ones whose sides are already
        // elements. Not every equality, because the axiom's own `set.member` makes
        // its term an element, the definition loop above instantiates every set
        // against every element, and `reduce` runs once per `assert` – stating it
        // for `pc' = pc + 1` and its like turned a four-minute corpus into a
        // quarter of an hour by that route. Not only the already-elements,
        // because an unrolling connects `x@0` to `x@2` *through* `x@1`, which
        // appears in no membership atom of its own and would break the chain.
        //
        // So: seed with the elements, then close over the equalities.
        let mut connected: FxHashMap<nixie_core::SortId, FxHashSet<TermId>> = elements
            .iter()
            .map(|(k, v)| (*k, v.iter().copied().collect()))
            .collect();
        {
            // A single walk out from the seeds, over an adjacency map built once.
            //
            // The obvious way to close this is to sweep the equalities until
            // nothing changes, and that is **quadratic** in their number – which
            // in a bounded unrolling is every `x' = e` and every `s = "foo"` in
            // every step, thousands of them, re-swept once per `assert`. That, and
            // not the axioms it produces, is what made the corpus take twenty
            // minutes.
            let mut adjacent: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
            for &(x, y) in &s.element_equalities {
                // Only plausible-element edges are traversable; see
                // [`element_plausible`]. Without this filter the reduction's
                // own counting equations (`|s| = Σ + slack`) enter as element
                // equalities and each pass seeds the next with fresh
                // composites.
                if !element_plausible(x, manager) || !element_plausible(y, manager) {
                    continue;
                }
                adjacent.entry(x).or_default().push(y);
                adjacent.entry(y).or_default().push(x);
            }
            for (es, group) in &mut connected {
                let mut frontier: Vec<TermId> = group.iter().copied().collect();
                while let Some(t) = frontier.pop() {
                    let Some(nexts) = adjacent.get(&t) else {
                        continue;
                    };
                    for &n in nexts {
                        if manager.get(n).map(|d| d.sort) != Some(*es) {
                            continue;
                        }
                        if group.insert(n) {
                            frontier.push(n);
                        }
                    }
                }
            }
        }
        for &(x, y) in &s.element_equalities {
            if !element_plausible(x, manager) || !element_plausible(y, manager) {
                continue;
            }
            let Some(es) = manager.get(x).map(|d| d.sort) else {
                continue;
            };
            let Some(group) = connected.get(&es) else {
                continue;
            };
            if !group.contains(&x) || !group.contains(&y) {
                continue;
            }
            // Only emit memberships whose definitions were generated above.
            // Equality-chain intermediates can be array reads or applications
            // that were never surveyed as elements. Minting their memberships
            // here leaves them free of set-equality/constructor semantics and
            // lets model synthesis mistake an auxiliary assignment for a fact.
            // Candidate refinement relates the actual elements directly, so
            // equality chains still imply their membership congruence.
            if !elements
                .get(&es)
                .is_some_and(|members| members.contains(&x) && members.contains(&y))
            {
                continue;
            }
            for &set in &s.sets {
                if element_sort(set, manager) != Some(es) {
                    continue;
                }
                // **Opaque sets only.** A structured set's membership is *defined*
                // from its bases by the loop above – `e \in (a \cup b)` is
                // `e \in a \/ e \in b` – so congruence at the bases gives it at
                // the union, and every chain of definitions bottoms out in opaque
                // sets. Stating it at every set as well is redundant, and it is
                // not cheap redundancy: it took the corpus from four minutes to
                // twenty.
                if shape_of(set, manager) != Shape::Opaque {
                    continue;
                }
                let same = manager.mk_eq(x, y);
                let mx = manager.mk_set_member(x, set);
                let my = manager.mk_set_member(y, set);
                let agree = manager.mk_eq(mx, my);
                axioms.push(manager.mk_implies(same, agree));
            }
        }
    }

    // `(= a b)` for sets is extensional equality.
    //
    // Iterated over the **witnessed pairs**, not over the equality atoms the
    // formula happens to contain: an equality the solver derives rather than
    // reads is exactly the case that was answering `sat`. The atom is built
    // here where the formula does not have one; it is hash-consed, so a
    // surveyed `(= a b)` is the same term and nothing is duplicated.
    for (a, b, witness) in &witnesses {
        let Some(es) = element_sort(*a, manager) else {
            continue;
        };
        // No element of this sort is a pair with nothing to agree on, not a
        // pair with nothing to say: the escape below is still owed. Skipping
        // the pair here left `(= {} (p \cap d))` a free atom when `p` and `d`
        // were both pinned empty and the problem named no element at all –
        // the confined pair's clause is then the equality itself, and it was
        // never stated (issue #194).
        let elems = elements.get(&es).cloned().unwrap_or_default();
        let atom = manager.mk_eq(*a, *b);
        for e in elems {
            let ia = manager.mk_set_member(e, *a);
            let ib = manager.mk_set_member(e, *b);
            let agree = manager.mk_eq(ia, ib);
            axioms.push(manager.mk_implies(atom, agree));
        }
        // ...and if they differ, they differ *somewhere*: at the fresh
        // witness, or – for a pair both of whose sides are confined – at
        // one of their own elements, which is every place they can.
        match witness {
            DiseqWitness::Fresh(ka, kb) => {
                let differs = manager.mk_xor(*ka, *kb);
                let neg = manager.mk_not(atom);
                axioms.push(manager.mk_implies(neg, differs));
            }
            DiseqWitness::Lazy => {}
            DiseqWitness::Among(list) => {
                let mut escapes = Vec::with_capacity(list.len());
                for &e in list {
                    escapes.push(symmetric_difference_at(e, *a, *b, manager));
                }
                axioms.push(manager.mk_or(core::iter::once(atom).chain(escapes)));
            }
        }
    }

    // `(set.subset a b)`.
    for &(atom, a, b) in &s.subsets {
        let Some(es) = element_sort(a, manager) else {
            continue;
        };
        // As for the equalities above: with no element of the sort the
        // escape is still owed (`p \subseteq q` denied, both inside `{}`).
        let elems = elements.get(&es).cloned().unwrap_or_default();
        for e in elems {
            let ia = manager.mk_set_member(e, a);
            let ib = manager.mk_set_member(e, b);
            let implies = manager.mk_implies(ia, ib);
            axioms.push(manager.mk_implies(atom, implies));
        }
        let escape = match witnesses
            .iter()
            .chain(reversed_subsets.iter())
            .find(|(wa, wb, _)| *wa == a && *wb == b)
        {
            Some((_, _, DiseqWitness::Fresh(ka, kb))) => {
                let not_kb = manager.mk_not(*kb);
                Some(manager.mk_and([*ka, not_kb]))
            }
            Some((_, _, DiseqWitness::Lazy)) => None,
            Some((_, _, DiseqWitness::Among(list))) => {
                let mut escapes = Vec::with_capacity(list.len());
                for &e in list {
                    let ia = manager.mk_set_member(e, a);
                    let ib = manager.mk_set_member(e, b);
                    let not_ib = manager.mk_not(ib);
                    escapes.push(manager.mk_and([ia, not_ib]));
                }
                Some(manager.mk_or(escapes))
            }
            None => None,
        };
        // Not a subset: some element is in `a` and not in `b` – the
        // witness, or (confined pair) one of the pair's own.
        if let Some(escapes) = escape {
            let neg = manager.mk_not(atom);
            axioms.push(manager.mk_implies(neg, escapes));
        }
    }

    // **`choose` is a function symbol: equal arguments give equal results.**
    // Z3 and CVC5 get this from the equality engine (`choose` is an ordinary
    // congruence-tracked application); here a set-sorted equality atom is a
    // SAT variable the reduction itself relates, so the congruence has to be
    // stated over the pairs of choose terms the survey found. Without it,
    // `S = T ∧ |S| ≥ 1 ∧ choose(S) ≠ choose(T)` answered `Sat` – the member
    // axioms let both chooses sit in the (equal) sets as two distinct
    // elements, and nothing forced the two applications to agree.
    //
    // The antecedent is the equality atom of the two *arguments*; for an
    // opaque pair that is exactly the atom the pair machinery above relates
    // (and EUF commits when a derivation exists), and for an asserted
    // equality it is the assertion itself, hash-consed to the same term.
    // From the list enumerated before the witness minting – the pairs are
    // already registered with the equality machinery there, so the
    // antecedent here is an atom with a definition rather than a hope.
    for &(ua, ub, ta, tb) in &choose_pairs {
        let same = manager.mk_eq(ta, tb);
        let agree = manager.mk_eq(ua, ub);
        axioms.push(manager.mk_implies(same, agree));
    }
    // `choose(ite c a b) = ite c (choose a) (choose b)`: with `c` the ite
    // *is* `a`, so the two chooses must agree – but the equality atom the
    // pair rule above conditions on (`ite c a b = a`) is never asserted by
    // anyone, so without this the valid identity went unstated and
    // `c ∧ choose(ite c A B) ≠ choose(A)` answered `Sat`. The cardinality
    // analogue (`|ite c a b| = ite c |a| |b|`) is already exact in
    // [`cardinality`]; this is the same shape for the element the ite
    // yields. Minting `choose a`/`choose b` is sound – the SET_CHOOSE axiom
    // the next survey emits for a minted term is valid for every set – and
    // hash-consing keeps it stable across the per-assert re-runs.
    for &(u, t) in &s.chooses {
        if let Shape::Ite(c, a, b) = shape_of(t, manager) {
            let ca = manager.mk_set_choose(a);
            let cb = manager.mk_set_choose(b);
            let picked = manager.mk_ite(c, ca, cb);
            axioms.push(manager.mk_eq(u, picked));
        }
    }

    axiom_budget!("the join compose rule and the choose congruence");
    // ======== membership congruence ========
    //
    // Runs **last**: the equalities it feeds on are minted by the passes
    // above – the definitions loop's singleton unfoldings, the counting
    // guards, the extensional witnesses below – and the adjacency must see
    // them in the same pass, or a one-assert script's pairs are refused
    // (measured: the singleton's `e ∈ {t} ↔ e = t` folds its own axiom to
    // `true` in the builder – `mk_set_member(e, singleton)` *is* the
    // equality – so the surviving `Eq` nodes live inside the witness
    // axioms, minted only here at the end).
    //
    // Congruence is needed exactly where a set's membership is not
    // per-element defined from congruent bases: **opaque sets** (no
    // definition at all) and **joins** (their membership is defined
    // forward – the split – plus a compose over ground spellings, so
    // base congruence does not propagate to the compound). A formula
    // whose sets are all literal leaves and iff-defined compounds
    // (`set.singleton`, unions, …) needs none of this – every membership
    // atom there is one Boolean with a fixed meaning.
    let needs_congruence = s
        .sets
        .iter()
        .any(|&set| matches!(shape_of(set, manager), Shape::Opaque | Shape::Join(..)));
    let mut congruence_budget_exceeded = false;
    if needs_congruence {
        // Extend the equality list with the `Eq` terms the passes above
        // minted – the same extension the post-cardinality re-survey does,
        // over everything minted since the definitions loop began.
        {
            let mut seen: FxHashSet<(TermId, TermId)> = s
                .element_equalities
                .iter()
                .map(|&(a, b)| if a.0 < b.0 { (a, b) } else { (b, a) })
                .collect();
            let mut stack: Vec<TermId> = axioms[pre_defs_len..].to_vec();
            while let Some(t) = stack.pop() {
                let Some(data) = manager.get(t) else { continue };
                if let TermKind::Eq(a, b) = &data.kind {
                    let (ea, eb) = (*a, *b);
                    if element_plausible(ea, manager)
                        && element_plausible(eb, manager)
                        && manager.get(ea).map(|d| d.sort) == manager.get(eb).map(|d| d.sort)
                        && seen.insert(if ea.0 < eb.0 { (ea, eb) } else { (eb, ea) })
                    {
                        s.element_equalities.push((ea, eb));
                    }
                }
                stack.extend(nixie_core::ast::traversal::get_children(&data.kind));
            }
        }
        // Which terms congruence is worth stating for: those **connected by
        // equalities to something the formula actually tests for membership**.
        //
        // Not every equality, and not only the ones whose sides are already
        // elements. Not every equality, because the axiom's own `set.member` makes
        // its term an element, the definition loop above instantiates every set
        // against every element, and `reduce` runs once per `assert` – stating it
        // for `pc' = pc + 1` and its like turned a four-minute corpus into a
        // quarter of an hour by that route. Not only the already-elements,
        // because an unrolling connects `x@0` to `x@2` *through* `x@1`, which
        // appears in no membership atom of its own and would break the chain.
        //
        // So: seed with the elements, then close over the equalities.
        let mut connected: FxHashMap<nixie_core::SortId, FxHashSet<TermId>> = elements
            .iter()
            .map(|(k, v)| (*k, v.iter().copied().collect()))
            .collect();
        // The sides of the collected equalities seed their sorts' groups
        // too: a component-level equality (`x = 3`, `k = 2`) relates two
        // terms that are *leaves* of tuple elements rather than elements
        // of their own – no membership atom ever mentions them directly,
        // so the element seed alone leaves their sort's group empty and
        // the constructor-pair filter below would refuse exactly the
        // pairs an asserted component equality makes committable (a
        // wrong-`sat` the pass exists to close).
        for &(a, b) in &s.element_equalities {
            if let (Some(sa), Some(sb)) = (
                manager.get(a).map(|d| d.sort),
                manager.get(b).map(|d| d.sort),
            ) && sa == sb
            {
                let group = connected.entry(sa).or_default();
                group.insert(a);
                group.insert(b);
            }
        }
        {
            // A single walk out from the seeds, over an adjacency map built once.
            //
            // The obvious way to close this is to sweep the equalities until
            // nothing changes, and it is **quadratic** in their number – which
            // in a bounded unrolling is every `x' = e` and every `s = "foo"` in
            // every step, thousands of them, re-swept once per `assert`. That, and
            // not the axioms it produces, is what made the corpus take twenty
            // minutes.
            let mut adjacent: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
            for &(x, y) in &s.element_equalities {
                // Only plausible-element edges are traversable; see
                // [`element_plausible`]. Without this filter the reduction's
                // own counting equations (`|s| = Σ + slack`) enter as element
                // equalities and each pass seeds the next with fresh
                // composites.
                if !element_plausible(x, manager) || !element_plausible(y, manager) {
                    continue;
                }
                adjacent.entry(x).or_default().push(y);
                adjacent.entry(y).or_default().push(x);
            }
            for (es, group) in &mut connected {
                let mut frontier: Vec<TermId> = group.iter().copied().collect();
                while let Some(t) = frontier.pop() {
                    let Some(nexts) = adjacent.get(&t) else {
                        continue;
                    };
                    for &n in nexts {
                        if manager.get(n).map(|d| d.sort) != Some(*es) {
                            continue;
                        }
                        if group.insert(n) {
                            frontier.push(n);
                        }
                    }
                }
            }
        }
        for &(x, y) in &s.element_equalities {
            if !element_plausible(x, manager) || !element_plausible(y, manager) {
                continue;
            }
            let Some(es) = manager.get(x).map(|d| d.sort) else {
                continue;
            };
            let Some(group) = connected.get(&es) else {
                continue;
            };
            if !group.contains(&x) || !group.contains(&y) {
                continue;
            }
            // Only emit memberships whose definitions were generated above.
            // Equality-chain intermediates can be array reads or applications
            // that were never surveyed as elements. Minting their memberships
            // here leaves them free of set-equality/constructor semantics and
            // lets model synthesis mistake an auxiliary assignment for a fact.
            // Candidate refinement relates the actual elements directly, so
            // equality chains still imply their membership congruence.
            if !elements
                .get(&es)
                .is_some_and(|members| members.contains(&x) && members.contains(&y))
            {
                continue;
            }
            for &set in &s.sets {
                if element_sort(set, manager) != Some(es) {
                    continue;
                }
                // **Opaque sets and joins.** A structured set's membership
                // is *defined* from its bases by the loop above – `e ∈ (a
                // ∪ b)` is `e ∈ a ∨ e ∈ b` – so congruence at the bases
                // gives it at the union, and every chain of definitions
                // bottoms out in opaque sets. A **join is the exception**:
                // its definition is a forward split per element plus a
                // compose over ground spellings, so congruence at the
                // operands does not reach the compound's own membership
                // atoms – `t = (1,x) ∧ x = 3 ∧ (1,3) ∈ r ⨝ s ∧ t ∉ r ⨝ s`
                // answered `sat` before joins were listed here. Stating it
                // at every set as well is redundant, and it is not cheap
                // redundancy: it took the corpus from four minutes to
                // twenty.
                if !matches!(shape_of(set, manager), Shape::Opaque | Shape::Join(..)) {
                    continue;
                }
                let same = manager.mk_eq(x, y);
                let mx = manager.mk_set_member(x, set);
                let my = manager.mk_set_member(y, set);
                let agree = manager.mk_eq(mx, my);
                axioms.push(manager.mk_implies(same, agree));
            }
        }

        // **Tuple-constructor pairs.** `mk_eq` unfolds a constructor
        // equality componentwise (datatype injectivity as a builder
        // rewrite), so two ctor-spelled tuple elements never carry a
        // syntactic `Eq` between them: their equality is decided at the
        // *component* level – the join's skolem middle `k = 2` pinned by
        // the counting guards or an extensional singleton, a user's
        // `x = 3` by an assertion – and the syntactic loop above is
        // blind to exactly those pairs. Membership is a function of the
        // element's *value*: `C(xs) = C(ys) → (C(xs) ∈ S ↔ C(ys) ∈ S)`,
        // and the antecedent `mk_eq(x, y)` *is* the componentwise
        // conjunction after the unfold – this states the dual of the
        // injectivity rewrite directly. Without it, `k = 2` committed
        // beside `(k,3) ∈ s` and `(2,3) ∉ s` answered `sat` – an
        // arrangement no set family realizes (the model side's collision
        // repair caught the shape only as a declined display, never as a
        // verdict).
        //
        // Three filters keep the pass's cost where the soundness risk is:
        //
        // * **Vacuous pairs** – a constantly unequal component (`1 = 2`)
        //   folds the antecedent to `false` and the implication says
        //   nothing; skipped.
        // * **Unconnected pairs** – the antecedent's leaf equalities are
        //   committable only if an `Eq` atom relating the two sides
        //   *exists somewhere* (an assertion, a counting guard, an
        //   extensional singleton's unfolding – collected into the
        //   adjacency above, closed transitively). A pair whose leaves
        //   sit in different groups of that closure cannot have its
        //   antecedent committed by any Boolean the formula owns, so the
        //   implication is vacuous for every assignment – skipped. This
        //   is also what keeps the join's split/compose feedback
        //   affordable: feedback elements (splits of glued tuples) carry
        //   fresh skolem components no equality relates, so their pairs
        //   drop out instead of weaving a quadratic implication web.
        // * **Fully-constant spellings first** – every closed door pairs
        //   a constant tuple against one carrying a variable or skolem
        //   component (`(2,3)` vs `(k,3)`, `(1,3)` vs `(1,x)`), while the
        //   feedback population is mostly constant glued tuples; sorting
        //   the constants first lets the (free) const×const vacuous
        //   pairs precede the const×nonconst pairs the doors need, so a
        //   tight budget still covers them.
        //
        // The pair product carries a budget as the backstop: overflowing
        // it raises the honesty gate (`incomplete`) – a skipped pair here
        // is a wrong-`sat` shape, never a cost saving.
        const MAX_CONGRUENCE_PAIRS: usize = 1024;
        let mut congruence_pairs = 0usize;
        'pairs: for (&es, list) in elements.iter() {
            let fully_constant = |e: TermId| -> bool {
                manager.get(e).is_some_and(|d| {
                    matches!(&d.kind,
                    TermKind::DtConstructor { args, .. }
                        if args.iter().all(|&a| matches!(
                            manager.get(a).map(|d| &d.kind),
                            Some(TermKind::IntConst(_))
                                | Some(TermKind::RealConst(_))
                                | Some(TermKind::StringLit(_))
                        )))
                })
            };
            let mut ctors: Vec<TermId> = list
                .iter()
                .copied()
                .filter(|&e| {
                    manager.get(e).is_some_and(|d| {
                        matches!(d.kind, TermKind::DtConstructor { .. })
                            && manager.tuple_field_sorts_of(d.sort).is_some()
                    })
                })
                .collect();
            ctors.sort_by_key(|&e| !fully_constant(e));
            for (i, &x) in ctors.iter().enumerate() {
                for &y in ctors.iter().skip(i + 1) {
                    let same = manager.mk_eq(x, y);
                    if same == manager.false_id {
                        continue; // a component pair is constantly unequal
                    }
                    // Every leaf equality of the unfolded antecedent must
                    // be committable: both leaves in one group of the
                    // equality closure. `mk_and` flattens, so the leaves
                    // of the conjunction are exactly the component `Eq`s.
                    if !same_leaves_connected(same, &connected, manager) {
                        continue;
                    }
                    for &set in &s.sets {
                        if element_sort(set, manager) != Some(es) {
                            continue;
                        }
                        if !matches!(shape_of(set, manager), Shape::Opaque | Shape::Join(..)) {
                            continue;
                        }
                        if congruence_pairs >= MAX_CONGRUENCE_PAIRS {
                            congruence_budget_exceeded = true;
                            break 'pairs;
                        }
                        congruence_pairs += 1;
                        let mx = manager.mk_set_member(x, set);
                        let my = manager.mk_set_member(y, set);
                        let agree = manager.mk_eq(mx, my);
                        axioms.push(manager.mk_implies(same, agree));
                    }
                }
            }
        }
    }

    // `set.card`, exact where the members are confined to a known list and
    // *declined* otherwise: an under-constrained cardinality is a free
    // integer, and a model that picks one arbitrarily is not a model.
    let incomplete =
        pair_budget_exceeded || rel_incomplete || congruence_budget_exceeded || card.incomplete;
    if tracing::enabled!(target: "nixie_solver::sets", tracing::Level::DEBUG) && incomplete {
        tracing::debug!(target: "nixie_solver::sets",
            "[set] incomplete: pair_budget={pair_budget_exceeded} rel={rel_incomplete} congruence={congruence_budget_exceeded} card={} sets={} eqs={}",
            card.incomplete,
            s.sets.len(),
            s.set_equalities.len()
        );
    }

    if tracing::enabled!(target: "nixie_solver::sets", tracing::Level::TRACE) {
        let printer = nixie_core::smtlib::Printer::new(manager);
        for (i, axiom) in axioms.iter().enumerate() {
            tracing::trace!(target: "nixie_solver::sets", "[set-axiom {i}] {}", printer.print_term(*axiom));
        }
    }
    if tracing::enabled!(target: "nixie_solver::sets", tracing::Level::DEBUG) {
        let fresh = witnesses
            .iter()
            .filter(|(_, _, w)| matches!(w, DiseqWitness::Fresh(..)))
            .count();
        for (a, b, w) in &witnesses {
            if matches!(w, DiseqWitness::Fresh(..)) {
                tracing::debug!(target: "nixie_solver::sets",
                    "[set-reduction] fresh pair: {:?} {} | {:?} {}",
                    shape_of(*a, manager),
                    nixie_core::smtlib::Printer::new(manager).print_term(*a),
                    shape_of(*b, manager),
                    nixie_core::smtlib::Printer::new(manager).print_term(*b)
                );
            }
        }
        let elements: Vec<String> = s
            .elements
            .iter()
            .map(|(sort, es)| format!("{sort:?}:{}", es.len()))
            .collect();
        tracing::debug!(target: "nixie_solver::sets",
            "[set-reduction] sets={} elements=[{}] eqs={} subsets={} relations={} witnesses={} (fresh {fresh}) axioms={} incomplete={incomplete} (pair_budget={pair_budget_exceeded} rel={rel_incomplete} congruence={congruence_budget_exceeded} card={})",
            s.sets.len(),
            elements.join(", "),
            s.set_equalities.len(),
            s.subsets.len(),
            relations.len(),
            witnesses.len(),
            axioms.len(),
            card.incomplete,
        );
    }

    Reduction {
        axioms,
        incomplete,
        axiom_budget: false,
        prefer_equal,
    }
}

/// The implicit opaque/constructor pairs: every pair of same-sorted set
/// terms with an opaque side that the formula never equates explicitly.
///
/// Factored out of [`reduce`] so the model synthesizer
/// ([`survey_for_model`]) relates *exactly* the same pairs – the equality
/// classes the synthesizer builds must match the equality atoms the
/// reduction created axioms for, or the two would disagree about which
/// sets are one set. `start_len` is the number of relations already
/// collected (asserted equalities and subsets), so the `budget` accounting
/// is identical to the inline loop this replaced.
fn implicit_pairs(
    s: &Survey,
    start_len: usize,
    budget: usize,
    manager: &TermManager,
) -> (Vec<(TermId, TermId)>, bool) {
    let mut pairs: Vec<(TermId, TermId)> = Vec::new();
    let mut overflowed = false;
    let mut by_sort: FxHashMap<nixie_core::SortId, Vec<TermId>> = FxHashMap::default();
    for &set in &s.sets {
        if let Some(es) = element_sort(set, manager) {
            by_sort.entry(es).or_default().push(set);
        }
    }
    // Pair-eligibility: opaque terms pair with opaque terms and with the
    // *constructors* (`∅`, `{x}`, `U`) – never with compound `∪`/`∩`/`\`/
    // `ite` terms. Constructors are stable under hash-consing, so the pair
    // set – and with it the witness element list – is stable across the
    // per-assert re-runs of `reduce`; the compound terms the reduction
    // itself creates (twins, chain unions) would otherwise mint fresh
    // pairs every pass and grow the element list without bound. A compound
    // term's memberships are *defined* from its operands, and the operands
    // are already paired, so the insurance this loop buys for them is
    // negligible – and the one documented case it exists for
    // (`select`-over-`store` merged with `(as set.empty …)`) is a
    // constructor pair, kept.
    let pair_eligible = |t: TermId| {
        matches!(
            shape_of(t, manager),
            Shape::Opaque | Shape::Empty | Shape::Singleton(_) | Shape::Univ
        )
    };
    // An opaque term whose value another theory decides: a `select`, an
    // uninterpreted application, a datatype selector. A plain variable is
    // not one. Congruence merges two *applications* when their arguments
    // merge (`(select a i)` with `(select b i)` under `a = b`), and nothing
    // but an equality atom – one the survey sees – ever merges a variable
    // with anything. Pairs whose opaque sides are all variables were pure
    // insurance, and costly insurance: each minted a witness element that
    // every set then needed a membership axiom against, and its `(= x {e})`
    // atom, free in the search, was read by the model builder as a committed
    // class merge whenever the completion happened to phase it true
    // (`Bug1682.tla`: 170 witnesses, 114 000 axioms, the pair budget gone at
    // depth 1 – a spec whose `messages` variable has no equality at all).
    let opaque_application = |t: TermId| {
        shape_of(t, manager) == Shape::Opaque
            && !matches!(manager.get(t).map(|d| &d.kind), Some(TermKind::Var(_)))
    };
    // A set term another theory's term exposes as an argument (see
    // `Survey::exposed`) pairs like an opaque application does, and
    // whatever its shape: its equality with another exposed term is
    // decided by that theory's congruence, not by a formula atom.
    let exposed = |t: TermId| s.exposed.contains(&t);
    'pairs: for group in by_sort.values() {
        for (i, a) in group.iter().enumerate() {
            let a_opaque = opaque_application(*a) || exposed(*a);
            for b in group.iter().skip(i + 1) {
                if !a_opaque && !opaque_application(*b) && !exposed(*b) {
                    continue;
                }
                if (!pair_eligible(*a) && !exposed(*a)) || (!pair_eligible(*b) && !exposed(*b)) {
                    continue;
                }
                if start_len + pairs.len() >= budget {
                    // Over the budget the query is `Unknown` whatever this
                    // mints (the honesty gate refuses a reduction this
                    // incomplete), and what it mints is the expensive part:
                    // one witness per pair, an axiom per set per witness –
                    // `MC_LamportMutexTyped.tla` reached 450 pairs over 390
                    // sets, a million axioms, and died past the memory cap
                    // before the gate could say so. Nothing is minted for
                    // the implicit pairs, then: the same `Unknown`, cheap.
                    overflowed = true;
                    SetCaps::report_cap_fired(
                        "set_pair_budget",
                        start_len + pairs.len() + 1,
                        budget,
                    );
                    pairs.clear();
                    break 'pairs;
                }
                // Canonical order (by term id): the survey's discovery
                // order changes as assertions accumulate, and an
                // order-flipped pass minted a *second* witness for the
                // same disequality (`@set_ext_a_b` beside `@set_ext_b_a`)
                // with the opposite xor orientation – two skolems the
                // model then had to value, whose defaulted-equal collision
                // declined the whole sort. One unordered pair, one
                // witness, stable across passes.
                let (lo, hi) = if a.0 < b.0 { (*a, *b) } else { (*b, *a) };
                if pairs.contains(&(lo, hi)) || pairs.contains(&(hi, lo)) {
                    continue;
                }
                pairs.push((lo, hi));
            }
        }
    }
    (pairs, overflowed)
}

/// The model-time view of a formula's set constraints, for
/// [`super::model`]. Deterministic from the assertion stack (the same
/// survey the reduction ran), so the relations here are exactly the ones
/// the reduction created atoms for.
pub struct ModelSurvey {
    /// Every set-sorted term, in discovery order.
    pub sets: Vec<TermId>,
    /// Element terms grouped by sort.
    pub elements: FxHashMap<nixie_core::SortId, Vec<TermId>>,
    /// Asserted `(set.subset a b)` atoms: `(atom, a, b)`.
    pub subsets: Vec<(TermId, TermId, TermId)>,
    /// Every pair whose equality atom `mk_eq(a, b)` the reduction relates:
    /// asserted equalities plus the implicit pairs.
    pub eq_pairs: Vec<(TermId, TermId)>,
    /// `set.choose` terms: `(choose, set)`.
    pub chooses: Vec<(TermId, TermId)>,
}

/// Survey the assertion stack for model synthesis. The reduction's axioms
/// are conjoined onto the user's assertions, so surveying the stack sees
/// every term the reduction created (twins, witnesses, counting sums) as
/// well as the user's own.
pub fn survey_for_model(roots: &[TermId], manager: &TermManager, knobs: &SetCaps) -> ModelSurvey {
    let s = survey(roots, manager);
    let (implicit, _overflowed) = implicit_pairs(
        &s,
        s.set_equalities.len() + s.subsets.len(),
        max_set_pairs(knobs),
        manager,
    );
    let mut eq_pairs: Vec<(TermId, TermId)> =
        s.set_equalities.iter().map(|&(_, a, b)| (a, b)).collect();
    eq_pairs.extend(implicit);
    ModelSurvey {
        sets: s.sets.clone(),
        elements: s.elements.clone(),
        subsets: s.subsets.clone(),
        eq_pairs,
        chooses: s.chooses.clone(),
    }
}

#[cfg(test)]
mod tuple_reconstruction_tests;
