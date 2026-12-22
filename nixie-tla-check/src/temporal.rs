//! Liveness-to-safety for temporal properties: the **lasso** encoding
//! (issue #29).
//!
//! A temporal property describes behaviours, and a bounded unrolling only
//! ever sees a finite prefix. Biere–Artho–Schuppan's construction makes a
//! finite prefix stand for an infinite behaviour by requiring it to be a
//! **lasso**: a prefix followed by a loop that closes back onto an earlier
//! state. Apalache realises it as a specification rewrite (`LoopEncoder`,
//! `TableauEncoder`) and checks an ordinary invariant on the rewritten
//! specification; this module does the same, on kernel terms:
//!
//! * `__InLoop` – a Boolean state variable, false initially, monotone
//!   (`__InLoop => __InLoop'`), true from the first state *after* the
//!   loop's start;
//! * `__saved_<v>` – one frozen copy per state variable (and per tableau
//!   node variable), holding the value at loop entry
//!   (`__saved_v' = IF __InLoop' = __InLoop THEN __saved_v ELSE v`);
//! * the **tableau** – per temporal node `N`, `__temporal_N` (its truth at
//!   the current unrolled state) and `__temporal_N_unroll[_prev]` (its
//!   value assuming the path goes around the loop), with the recurrence
//!   `N <=> outer(arg, N')` and `unroll <=> outer(prev, inner(InLoop',
//!   arg))`, and at the close `unroll => N` for `[]`, `N => unroll` for
//!   `<>`, with `prev = unroll`;
//! * the checked invariant: `__LoopOK => __<prop>_init`, where
//!   `__LoopOK == __InLoop /\\ \\A v : v = __saved_v` and `__<prop>_init`
//!   is the property's root node captured in `Init`.
//!
//! "No counterexample within k" therefore means *no lasso of k steps or
//! fewer carries a violation* – never "the property holds".
//!
//! Soundness rests on the invariant being an ordinary state predicate of an
//! ordinary (rewritten) specification: the solver finds a lasso exactly when
//! the finite recurrence is satisfiable, and the trace is replayed by the
//! evaluator step by step like any other, with the loop close (`__LoopOK`)
//! re-evaluated independently on the last state.
//!
//! # Stuttering (issue #51)
//!
//! A TLA+ specification is `Init /\ [][Next]_v`, and `[Next]_v` is
//! `Next \/ UNCHANGED v`: every behaviour may stutter, forever, in any
//! state it reaches. The lasso's transition relation therefore carries the
//! stuttering step too ([`Stuttering::Allowed`], the default): a loop made
//! of stuttering steps is a behaviour, and `<>(x = 2)` under
//! `Next == x' = x + 1` from `0` is violated by the one that stutters in
//! its first state – the counterexample TLC reports. A fairness assumption
//! is what rules such loops out when its action is enabled there
//! ([`crate::fairness`]), which is the ordinary role of `WF`.
//!
//! [`Stuttering::Excluded`] is Apalache's reading (`--no-stutter`): its
//! `LoopEncoder.addLoopLogicToNext` conjoins the loop logic with `next` as
//! is, so a behaviour that stutters forever is not a behaviour of its
//! encoded system, and its `ManyBoxes`/`LongLoops`/`NoLoopsNoProblems`
//! "Liveness" cells pass on a cycle whose first state violates the property
//! once stuttering is allowed. Kept for parity runs, and named in every
//! answer it gives.

use std::sync::Arc;

use nixie_tla::kera::{Kera, KeraRef, Name, Temporal};

/// The lasso-encoded specification: drop-in replacements for `Init`/`Next`
/// plus the state invariant that a violating lasso falsifies.
#[derive(Debug, Clone)]
pub struct Lasso {
    /// The rewritten `Init`: the original, `__InLoop = FALSE`, every
    /// `__saved_v = v`, and the tableau's initial values.
    pub init: KeraRef,
    /// The rewritten `Next`: the original, the `__InLoop` update, the
    /// `__saved_` updates, and the tableau's step equations.
    pub next: KeraRef,
    /// `__LoopOK => __<prop>_init`, as a state predicate.
    pub invariant: KeraRef,
    /// The names of the auxiliary state variables (every one Boolean or a
    /// copy of a spec variable's sort), for the caller's declarations and
    /// trace decoding.
    pub aux_variables: Vec<String>,
    /// The state variables the loop closes over, by name.
    pub loop_variables: Vec<String>,
    /// `__LoopOK`, for the trace decoder (the `loop` field).
    pub loop_ok: KeraRef,
    /// The root node variable, for the trace decoder.
    pub root: Name,
    /// The specification's own `Init`, before the rewrite: what an explicit
    /// state graph enumerates initial states with (issue #48).
    pub plain_init: KeraRef,
    /// The specification's own transition relation, before the rewrite:
    /// `Next`, with the stuttering step when `unchanged` was given. What an
    /// explicit state graph enumerates successors with (issue #48).
    pub transition: KeraRef,
    /// The property as the lowerer returned it: the tree the tableau was
    /// built from, kept for the explicit lasso evaluation of an unbounded
    /// proof (issue #48).
    pub prop: Temporal,
}

/// Whether the lasso's transition relation permits a **stuttering step**
/// (issue #51).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stuttering {
    /// TLA+'s semantics, and the default: `[Next]_v` is
    /// `Next \/ UNCHANGED v`, so a behaviour may stutter forever in any
    /// state, and a loop of a lasso may be made of stuttering steps. A
    /// property that only stuttering violates is violated; a fairness
    /// assumption rules the stuttering loops out where its action is
    /// enabled, which is `WF`'s ordinary role.
    Allowed,
    /// Apalache's semantics (`--no-stutter`): the lasso is over `Next`
    /// alone, as its `LoopEncoder` writes it. A behaviour that stutters
    /// forever is not a behaviour of the encoded system, so a property
    /// that holds of every non-stuttering lasso is reported as not
    /// violated within the bound even when TLC finds the stuttering
    /// counterexample. For comparison against the oracle, nothing else.
    Excluded,
}

/// The lasso prefix. Chosen to collide with nothing a TLA+ user can write
/// (`__` is not a legal identifier start in TLA+... it *is* legal, but the
/// Apalache-reserved `__` prefix is the ecosystem's convention for "mine,
/// not yours"; the names follow Apalache's so a user reading a trace
/// recognises them).
pub const IN_LOOP: &str = "__InLoop";
/// The loop-close predicate's conventional name (Apalache's); here it is a
/// term, not a definition, but traces and messages name it the same.
pub const LOOP_OK: &str = "__LoopOK";
/// The frozen copies' prefix (`__saved_<v>`); what a trace hides as bookkeeping.
pub const SAVED: &str = "__saved_";
/// The tableau's prefix (`__temporal_N`); what a trace hides as bookkeeping.
pub const TEMPORAL: &str = "__temporal_";
const INIT_SUFFIX: &str = "_init";
fn v(name: &str) -> KeraRef {
    Kera::Var(Name::from(name.to_string())).rc()
}

fn and(xs: Vec<KeraRef>) -> KeraRef {
    Kera::And(xs).rc()
}

fn or(xs: Vec<KeraRef>) -> KeraRef {
    Kera::Or(xs).rc()
}

fn eq(a: KeraRef, b: KeraRef) -> KeraRef {
    Kera::Eq(a, b).rc()
}

fn not(a: KeraRef) -> KeraRef {
    Kera::Not(a).rc()
}

fn prime(a: KeraRef) -> KeraRef {
    Kera::Prime(a).rc()
}

fn ite(c: KeraRef, t: KeraRef, e: KeraRef) -> KeraRef {
    Kera::Ite(c, t, e).rc()
}

fn implies(a: KeraRef, b: KeraRef) -> KeraRef {
    or(vec![not(a), b])
}

fn iff(a: KeraRef, b: KeraRef) -> KeraRef {
    and(vec![implies(Arc::clone(&a), Arc::clone(&b)), implies(b, a)])
}

/// Build the lasso encoding of `init`/`next` for the property `prop` over
/// the state variables `vars`, **assuming** the fairness `fairness` states
/// (issue #47; see [`crate::fairness`]).
///
/// `unchanged` is the stuttering step as a kernel equality – `UNCHANGED v`
/// for the specification's subscript `v`, or for every state variable under
/// `INIT`/`NEXT` – and the rewritten `Next` is `Next \/ unchanged` when it
/// is given ([`Stuttering::Allowed`]; issue #51). `None` is
/// [`Stuttering::Excluded`], Apalache's lasso.
///
/// Per instance the rewritten `Next` carries `__fair_taken_i' =
/// __fair_taken_i \/ (InLoop' /\ <A>_v)`, the one statement about a cycle a
/// bounded query makes exactly; the checker examines every candidate lasso
/// on its concrete cycle for the rest ([`crate::fairness`]) and rules out
/// the unfair ones with clauses that read `__fair_taken_i`.
///
/// `vars` must list **every** state variable of the specification: a
/// variable the loop does not close over would let the lasso "return" to
/// a state that differs in it – a behaviour the specification does not
/// have, and a counterexample it cannot produce.
#[must_use]
pub fn encode(
    init: KeraRef,
    next: KeraRef,
    prop: &Temporal,
    vars: &[String],
    fairness: &[crate::fairness::Instance],
    unchanged: Option<KeraRef>,
) -> Lasso {
    let in_loop = v(IN_LOOP);
    let in_loop_p = prime(Arc::clone(&in_loop));
    // The stuttering step (issue #51): `[Next]_v` is `Next \/ UNCHANGED v`.
    // A stutter step is a step of the transition relation like any other –
    // the tableau reads it, `__InLoop` may turn true on it, a fairness
    // accumulator is not set by it (`<A>_v` requires `v` to change) – so
    // a loop that stutters is a lasso the search finds.
    let transition = match &unchanged {
        Some(u) => or(vec![Arc::clone(&next), Arc::clone(u)]),
        None => Arc::clone(&next),
    };
    let next = transition.clone();

    // ======== the tableau ========
    let mut t = Tableau::default();
    let root = t.build_root(prop);

    // Every tableau node variable is a state variable the loop closes over,
    // so each gets a frozen copy too (Apalache: `createAllVarCopiesInLoop`
    // over the extended variable list).
    let mut aux: Vec<String> = vec![IN_LOOP.to_string()];
    let mut saved: Vec<(KeraRef, KeraRef)> = vars
        .iter()
        .map(|name| {
            aux.push(format!("{SAVED}{name}"));
            (v(name), v(&format!("{SAVED}{name}")))
        })
        .collect();
    // Only the **node** variables get frozen copies (Apalache:
    // `createGenericNodeVarExs(nodeVarEx, nodeLoopVarEx)` – the `unroll`
    // and `_prev` auxiliaries get none). Their values at the close are
    // pinned by the tableau's own `prev = unroll` and `unroll => node`
    // instead. Freezing them too over-constrains: `prev@close` would be
    // `prev` at loop entry while the recurrence's `prev' = unroll` makes it
    // `unroll` one step back, and the two disagree on every lasso whose
    // loop is longer than one state – the lasso then never closes and
    // every box property "holds".
    for n in &t.decls {
        aux.push(n.clone());
    }
    for n in &t.node_vars {
        aux.push(format!("{SAVED}{n}"));
        saved.push((v(n), v(&format!("{SAVED}{n}"))));
    }

    // ======== Init ========
    let mut init_parts: Vec<KeraRef> = vec![
        Arc::clone(&init),
        eq(Arc::clone(&in_loop), Kera::Bool(false).rc()),
    ];
    init_parts.extend(saved.iter().map(|(x, s)| eq(Arc::clone(s), Arc::clone(x))));
    init_parts.extend(t.init.iter().cloned());

    // ======== Next ========
    let mut next_parts: Vec<KeraRef> = vec![
        next,
        // `__InLoop' \in BOOLEAN /\ __InLoop => __InLoop'`
        or(vec![
            eq(Arc::clone(&in_loop_p), Kera::Bool(true).rc()),
            eq(Arc::clone(&in_loop_p), Kera::Bool(false).rc()),
        ]),
        implies(Arc::clone(&in_loop), Arc::clone(&in_loop_p)),
    ];
    for (x, s) in &saved {
        // `__saved_x' = IF __InLoop' = __InLoop THEN __saved_x ELSE x`
        next_parts.push(eq(
            prime(Arc::clone(s)),
            ite(
                eq(Arc::clone(&in_loop_p), Arc::clone(&in_loop)),
                Arc::clone(s),
                Arc::clone(x),
            ),
        ));
    }
    next_parts.extend(t.next.iter().cloned());

    // ======== fairness (issue #47) ========
    //
    // `__fair_taken_i` accumulates "a loop step took the action", in
    // positive polarity throughout: it starts FALSE and only ever grows. It
    // is what an unfair lasso's block reads (`~taken` at the close); the
    // enabledness a fairness assumption also depends on is a universal over
    // next states, which no bounded query states exactly, so the checker
    // establishes it on each candidate lasso's concrete cycle instead (see
    // `crate::fairness`).
    for (i, inst) in fairness.iter().enumerate() {
        let taken_name = format!("{}taken_{i}", crate::fairness::AUX_PREFIX);
        aux.push(taken_name.clone());
        let taken = v(&taken_name);
        init_parts.push(eq(Arc::clone(&taken), Kera::Bool(false).rc()));
        next_parts.push(eq(
            prime(Arc::clone(&taken)),
            or(vec![
                Arc::clone(&taken),
                and(vec![Arc::clone(&in_loop_p), Arc::clone(&inst.step)]),
            ]),
        ));
    }

    // ======== LoopOK ========
    let mut ok_parts: Vec<KeraRef> = vec![Arc::clone(&in_loop)];
    ok_parts.extend(saved.iter().map(|(x, s)| eq(Arc::clone(x), Arc::clone(s))));
    ok_parts.extend(t.close.iter().cloned());
    let loop_ok = and(ok_parts);

    // ======== the invariant ========
    let invariant = implies(Arc::clone(&loop_ok), Arc::clone(&root.init));

    Lasso {
        init: and(init_parts),
        next: and(next_parts),
        invariant,
        aux_variables: aux,
        loop_variables: vars.to_vec(),
        loop_ok,
        root: root.init_name,
        plain_init: init,
        transition,
        prop: prop.clone(),
    }
}

/// One temporal node's tableau pieces: the equations the node variables
/// contribute to `Init`, to `Next`, and to the loop close.
#[derive(Default)]
struct Tableau {
    /// Every auxiliary variable declared, in post-order (deterministic names).
    decls: Vec<String>,
    /// The subset of `decls` that are **node** variables – the ones that
    /// get a frozen copy for the loop close (the `unroll`/`_prev`
    /// auxiliaries do not; see `encode`).
    node_vars: Vec<String>,
    init: Vec<KeraRef>,
    next: Vec<KeraRef>,
    close: Vec<KeraRef>,
}

/// What [`Tableau::build_root`] returns for the property: the captured
/// `__<i>_init` (its variable name and its reading term).
struct Root {
    init: KeraRef,
    init_name: Name,
}

impl Tableau {
    fn fresh(&mut self, suffix: &str) -> String {
        let n = format!("{TEMPORAL}{}{suffix}", self.decls.len());
        self.decls.push(n.clone());
        n
    }

    /// Declare a **node variable**: a Boolean state variable whose value is
    /// defined at `Init` and at every step by `define`, read back as the
    /// variable (never as the defining term – the variable *is* the node's
    /// truth, and the loop close pins it across the seam).
    fn node_var(&mut self, define: impl Fn() -> KeraRef) -> KeraRef {
        let name = self.fresh("");
        // No frozen copy for a propositional node: its value is a function
        // of its children's **current** values, which the close pins
        // directly (each box/diamond node has its copy), so pinning it too
        // adds an `ite` equation per step and says nothing new.
        let x = v(&name);
        let d = define();
        // `Init`: node = op(args). `Next`: node' = op(args) – Apalache's
        // `createPropositionalOperNodeExs`, whose arguments are the
        // children's **current** values, which the box/diamond equations
        // then read at the next state through their own `node'`.
        self.init.push(eq(Arc::clone(&x), Arc::clone(&d)));
        self.next.push(eq(prime(Arc::clone(&x)), d));
        x
    }

    /// The tableau of one temporal-level subformula: its node variable.
    /// State predicates are read directly; every other node gets a variable
    /// (Apalache's `createPropositionalOperNodeExs`).
    fn build(&mut self, t: &Temporal) -> KeraRef {
        nixie_core::stack_guard!(Kera::Bool(false).rc());
        match t {
            Temporal::Node(k) => Arc::clone(k),
            Temporal::Always(inner) | Temporal::Eventually(inner) => {
                let is_box = matches!(t, Temporal::Always(_));
                let arg = self.build(inner);
                let in_loop_p = prime(v(IN_LOOP));
                // The node variable is defined against its own next value
                // and the unroll auxiliary against the lookback, so the
                // three names are reserved first and the equations written
                // after, in the node variable's own slots.
                let node_name = self.fresh("");
                self.node_vars.push(node_name.clone());
                let unroll_name = self.fresh("_unroll");
                let prev_name = self.fresh("_unroll_prev");
                let node = v(&node_name);
                let unroll = v(&unroll_name);
                let prev = v(&prev_name);
                let initial = Kera::Bool(is_box).rc();
                // Only the **lookback** is fixed at `Init`. Apalache's
                // `TableauEncoder` also fixes `unroll` there (`auxVarInitEx`,
                // TRUE for `[]`, FALSE for `<>`), and its step-0 equation
                // then contradicts that for every lasso whose loop starts in
                // state 0: `unroll@0 = prev@0 /\ (~InLoop@1 \/ arg@0)` is
                // FALSE there when a box argument fails in state 0 (or TRUE
                // for a diamond argument that holds), while `Init` says the
                // opposite. Such a lasso is then unrepresentable, and its
                // violation is found only one step later, rotated to start
                // in state 1 – or, within a bound that reaches the shorter
                // form only, not at all: `<>(x = 1)` on the 2-cycle
                // `(0,0) -> (1,0) -> (0,0)` was "not violated by any lasso
                // of 2 steps or fewer". Leaving `unroll@0` to its equation
                // is exact in every case – `prev@0` is the neutral element
                // the product starts from – and adds lassoes, never removes
                // one. (Found while testing fairness, issue #47.)
                self.init.push(eq(Arc::clone(&prev), initial));
                // node <=> outer(arg, node') – a `Next` equation only: it
                // reads the node's next value. (`Init` sets just the
                // unroll lookback above; Apalache's `nextExs` carry this
                // one and its `initExs` do not.)
                self.next.push(eq(
                    Arc::clone(&node),
                    if is_box {
                        and(vec![Arc::clone(&arg), prime(Arc::clone(&node))])
                    } else {
                        or(vec![Arc::clone(&arg), prime(Arc::clone(&node))])
                    },
                ));
                // unroll <=> outer(prev, inner(InLoop', arg)) – on the
                // **current** state's variables, reading only `InLoop'`:
                // `unroll@k` is `[]P`'s value at `k` assuming the path
                // goes around, accumulated from the lookback `prev@k` (which
                // is `unroll@k-1`, by `prev' = unroll`) and `P@k`, unless
                // the step out of `k` enters the loop (the prime). Priming
                // `unroll` here instead would shift the accumulation one
                // state and leave the close's `unroll => node` vacuous on
                // every box – the first version of this module did, and
                // `[](x = 9)` on a two-cycle "held".
                let unroll_def = if is_box {
                    and(vec![
                        Arc::clone(&prev),
                        or(vec![not(Arc::clone(&in_loop_p)), Arc::clone(&arg)]),
                    ])
                } else {
                    or(vec![
                        Arc::clone(&prev),
                        and(vec![Arc::clone(&in_loop_p), Arc::clone(&arg)]),
                    ])
                };
                self.next.push(eq(Arc::clone(&unroll), unroll_def));
                // prev' = unroll
                self.next
                    .push(eq(prime(Arc::clone(&prev)), Arc::clone(&unroll)));
                // close: unroll => node (box) / node => unroll (diamond);
                // prev = unroll
                self.close.push(if is_box {
                    implies(Arc::clone(&unroll), Arc::clone(&node))
                } else {
                    implies(Arc::clone(&node), Arc::clone(&unroll))
                });
                self.close.push(eq(Arc::clone(&prev), Arc::clone(&unroll)));
                node
            }
            Temporal::Not(inner) => {
                let a = self.build(inner);
                self.node_var(|| not(Arc::clone(&a)))
            }
            Temporal::And(a, b) => {
                let (x, y) = (self.build(a), self.build(b));
                self.node_var(|| and(vec![Arc::clone(&x), Arc::clone(&y)]))
            }
            Temporal::Or(a, b) => {
                let (x, y) = (self.build(a), self.build(b));
                self.node_var(|| or(vec![Arc::clone(&x), Arc::clone(&y)]))
            }
            Temporal::Implies(a, b) => {
                let (x, y) = (self.build(a), self.build(b));
                self.node_var(|| implies(Arc::clone(&x), Arc::clone(&y)))
            }
            Temporal::Equiv(a, b) => {
                let (x, y) = (self.build(a), self.build(b));
                self.node_var(|| iff(Arc::clone(&x), Arc::clone(&y)))
            }
            Temporal::Ite(c, t, e) => {
                let (c, x, y) = (self.build(c), self.build(t), self.build(e));
                self.node_var(|| ite(Arc::clone(&c), Arc::clone(&x), Arc::clone(&y)))
            }
        }
    }

    /// Build the property's tableau and capture the root's value at `Init`
    /// in `__<i>_init` (Apalache's `__<formula>_init`, `UNCHANGED` after).
    fn build_root(&mut self, prop: &Temporal) -> Root {
        let node = self.build(prop);
        let init_name = self.fresh(INIT_SUFFIX);
        self.node_vars.push(init_name.clone());
        let init = v(&init_name);
        self.init.push(eq(Arc::clone(&init), Arc::clone(&node)));
        self.next.push(unchanged(Arc::clone(&init)));
        Root {
            init,
            init_name: Name::from(init_name),
        }
    }
}

/// `UNCHANGED x` as a kernel equality.
fn unchanged(x: KeraRef) -> KeraRef {
    eq(prime(x.clone()), x)
}
