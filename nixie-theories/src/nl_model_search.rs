//! Model-based nonlinear integer search – the portable essence of z3's
//! `theory_arith` nonlinear plugin (`src/smt/theory_arith_nl.h`,
//! `process_non_linear`).
//!
//! z3 solves QF_NIA fast not with CAD but with a Simplex tableau over a
//! *linearised* system (each nonlinear monomial is a fresh variable) plus a
//! model-based loop: find a feasible rational model, check that every monomial
//! variable actually equals the product of its factors, and when it does not,
//! branch on an integer variable appearing in a violated monomial. CAD's
//! doubly-exponential projection never runs.
//!
//! This module is a self-contained, sound port of that idea:
//!   * Linearise the top-level comparison conjuncts (monomials → fresh Simplex
//!     variables) and solve the relaxation. The linearisation is a *relaxation*
//!     (monomial variables are unconstrained), so **linear-relaxation-infeasible
//!     ⇒ the original is UNSAT** – a sound `Unsat`.
//!   * Otherwise branch-and-bound toward an integer model, applying local
//!     monomial repair, and **concretely verify** the full original formula
//!     before reporting `Sat` (so a spurious relaxed model can never yield a
//!     wrong `Sat`).
//!
//! Two extensions over the bare relaxation close the gap that defeated it on
//! the VeryMax family (industrial termination VCs):
//!   * **In-tableau monomial repair** (`repair_monomials_via_simplex`): pin each
//!     inconsistent monomial `m` to `∏ value(factors)` and re-run Simplex –
//!     turning `m ≠ x·y` into an explainable infeasibility (a real conflict)
//!     instead of a silent concrete-fail.
//!   * **Disjunctive case-split** (`bool_split`): the relaxation only sees
//!     flat arithmetic conjuncts, so a feasible integer model can still fail a
//!     structural `or`/Boolean conjunct the tableau never encoded. When the
//!     integer/monomial search dead-ends, we case-split a falsified `or`
//!     conjunct, asserting each disjunct (linearised, or split as a two-way
//!     integer disequality) into the relaxation in turn – DPLL-style Boolean
//!     search inlined into the model-based search. This is what solves
//!     `896.smt2` (z3-sat) and the rest of the VeryMax SAT cluster.
//!
//! The whole search runs on a dedicated large-stack worker thread so the
//! recursion (integer B&B → disjunctive split → B&B …) is safe up to the node
//! bound regardless of the caller's stack size.
//!
//! Reference: `theory_arith_nl.h::process_non_linear`, `check_monomial_assignments`,
//! `find_nl_var_for_branching`.

use crate::arithmetic::nla::checked_neg_r64;
use crate::arithmetic::simplex::{checked_add_r64, checked_mul_r64};
use crate::prelude::*;
use nixie_math::rational::r64;
use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use num_traits::{ToPrimitive, Zero};

use crate::arithmetic::simplex::{LinExpr, Simplex, VarId, checked_sub_r64};
use nixie_core::ast::{TermId, TermKind, TermManager};

use crate::ania_ground::{
    ArrayInterp, eval_assertions_true, eval_bool, eval_bool_under, eval_int, eval_int_under,
    shared_interpretation,
};
use crate::nl_dispatch::{NlDispatchResult, NlSatModel};
use crate::prelude::FxHashMap;
use crate::prelude::HashMap;

/// Bound on branch-and-bound nodes (each node re-runs Simplex).
const MAX_BB_NODES: usize = 4_000;
/// Bound on branch-and-bound *recursion depth* – kept equal to the node
/// bound so the real limit is total work, not stack depth. The search runs on
/// a dedicated large-stack worker thread (see `nia_search_core`), so deep
/// recursion is safe; this only guards against pathological unbounded chains
/// (sound to bail – returns `None` → unknown, never a wrong answer).
const MAX_BB_DEPTH: usize = MAX_BB_NODES;
/// Bound on monomial-repair fixpoint iterations per node.
const MAX_REPAIR_ITERS: usize = 32;
/// Bound on the in-tableau monomial value-repair loop (`m := ∏ factors`,
/// re-Simplex) per branch-and-bound node. Each iteration re-pins every
/// inconsistent monomial to the product of the current integer factor values
/// and re-checks feasibility; the loop ends when every monomial is
/// self-consistent (→ concrete verify) or re-Simplex is infeasible (→ a real
/// monomial conflict → branch). See `repair_monomials_via_simplex`.
const MAX_MONO_REPAIR_ITERS: usize = 64;
const REASON: u32 = 0;

/// Upper bound on the number of *free* Boolean variables (after grounding the
/// `(= spur φ)` interface equalities) to exhaustively case-split before the
/// model-based search. Each free Boolean doubles the number of cases, so this
/// is capped to keep the split tractable. (Industrial QF_NIA rarely carries
/// more than a handful after grounding.)
const MAX_FREE_BOOL_CASESPLIT: usize = 8;

/// Whether any `div`/`mod` subterm across `assertions` has a symbolic
/// (non-constant) divisor – the case [`try_model_based_nia_search`] must
/// defer to CDCL(T) rather than guess on.
pub(crate) fn assertions_have_symbolic_divmod(
    assertions: &[TermId],
    manager: &TermManager,
) -> bool {
    use nixie_core::ast::{TermKind, collect_subterms};
    // A divisor is "constant" iff it evaluates to a definite integer, so a
    // folded expression like `(2*3)-1` or `-4` counts (matches v0.3.2's
    // `resolve_int_divisor`); a variable or any non-ground term does not.
    let divisor_is_constant = |d: TermId| crate::ania_ground::eval_ground_int(d, manager).is_some();
    for &a in assertions {
        for st in collect_subterms(a, manager) {
            if let Some(t) = manager.get(st) {
                match t.kind {
                    TermKind::Div(_, d) | TermKind::Mod(_, d) => {
                        // Real-sorted division uses exact-rational semantics,
                        // not the Euclidean integer identity this dispatcher
                        // encodes; deferring it avoids a spurious (Euclidean)
                        // `Unsat`. Symbolic (non-constant) divisor likewise has
                        // no polynomial encoding. Either way -> CDCL(T).
                        let is_real = manager
                            .sorts
                            .get(t.sort)
                            .is_some_and(|s| matches!(s.kind, nixie_core::sort::SortKind::Real));
                        if is_real || !divisor_is_constant(d) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    false
}

/// Fold resolvable `select`-over-store-tower reads (at a ground integer
/// index) into their integer values throughout `assertions`, returning the
/// rewritten assertions. Unresolvable reads – an unwritten index of an
/// unknown base (a declared array var) – are left in place; `fully_evaluable`
/// then rejects the goal and the search defers, so no `Sat` is fabricated on
/// an unread index (Sat-only; cf. 34e854fc). Ports v0.3.2's `nl_eval`
/// select handling into the model-based search.
pub(crate) fn fold_array_reads(assertions: Vec<TermId>, manager: &mut TermManager) -> Vec<TermId> {
    // Collect resolvable (select_term, value) pairs first, to keep the
    // immutable collect/eval borrows separate from the mutable `mk_int`.
    let mut resolved: Vec<(TermId, BigInt)> = Vec::new();
    for &a in &assertions {
        for st in nixie_core::ast::collect_subterms(a, manager) {
            if let Some(val) = crate::ania_ground::eval_select_term(st, manager) {
                resolved.push((st, val));
            }
        }
    }
    if resolved.is_empty() {
        return assertions;
    }
    let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
    for (st, val) in resolved {
        subst.insert(st, manager.mk_int(val));
    }
    assertions
        .into_iter()
        .map(|a| manager.substitute(a, &subst))
        .collect()
}

/// Search for a concretely verified nonlinear-integer model.
///
/// Returns `Some(Sat)` only with a verified witness. Unsupported or exhausted
/// searches return `None` so the caller can fall through to another procedure.
pub(crate) fn try_model_based_nia_search(
    assertions: &[TermId],
    manager: &mut TermManager,
) -> Option<NlDispatchResult> {
    // Defer to CDCL(T) when any `div`/`mod` carries a symbolic (non-constant)
    // divisor: the defining identity `a = q*n + r` is itself nonlinear in `n`,
    // so neither this relaxation nor the search can soundly encode it. Without
    // this gate the search would treat the `mod`/`div` application as an
    // opaque free variable, solve the rest, and return a `Sat` that ignores
    // the division constraint entirely (an unsound guess). Matches v0.3.2's
    // `ensure_divmod_witness` deferral via `resolve_int_divisor`.
    if assertions_have_symbolic_divmod(assertions, manager) {
        return None;
    }
    // Ground Boolean interface equalities `(= spur φ)` introduced by
    // purification / Tseitin preprocessing: substitute each Boolean spur
    // variable by its defining formula throughout, so the residual formula
    // contains only evaluable Boolean connectives over arithmetic atoms (no
    // free Boolean leaves). Without this, `fully_evaluable` rejects any
    // formula carrying a Boolean spur (the dominant VeryMax shape) and the
    // search never runs. Substitution is semantics-preserving; the concrete
    // verification at the end remains the soundness backstop.
    let (grounded, bool_defs) = ground_bool_interface_eqs_with_defs(assertions, manager);
    // Fold resolvable array reads (select over a store tower at a constant
    // index) into their values, so the relaxation sees `8*n = 72` rather than
    // `(select (store A 3 8) 3) * n = 72`. Unresolvable reads stay put and
    // `fully_evaluable` bails -> defer (Sat-only). Ports v0.3.2's `nl_eval`.
    let grounded = fold_array_reads(grounded, manager);
    let free_bools = free_bool_vars_in(&grounded, manager);
    // Shared branch-and-bound node budget across every case so the total work
    // of the (potentially 2^k-sized) Boolean split stays bounded.
    let mut nodes = 0usize;

    // No free Boolean variables: search the grounded assertions directly.
    if free_bools.is_empty() {
        let result = nia_search_core(&grounded, manager, &mut nodes);
        return attach_truth_pins(result, &bool_defs, &FxHashMap::default(), manager);
    }
    // Too many free Booleans to enumerate: fall through (CAD / other paths).
    if free_bools.len() > MAX_FREE_BOOL_CASESPLIT {
        return None;
    }
    // A handful of free Booleans: enumerate their 2^k truth assignments and
    // run the core (sat-only) search on each substituted case. The original
    // formula is SAT iff some case yields a concretely-verified model, which
    // we report.  We do NOT aggregate the cases into an `Unsat`: per-case
    // relaxation-infeasibility is an *uncertified* refutation (see
    // `nia_search_core`), and the project's soundness standard requires a
    // definite `Unsat` for nonlinear integer arithmetic to come from the
    // certified CAD/B&B core that dispatch falls through to, not from this
    // relaxation.  An undecided split therefore returns `None`.
    let n = free_bools.len();
    for bits in 0u32..(1u32 << n) {
        let mut sub: FxHashMap<TermId, TermId> = FxHashMap::default();
        for (i, &v) in free_bools.iter().enumerate() {
            sub.insert(
                v,
                if (bits >> i) & 1 == 1 {
                    manager.mk_true()
                } else {
                    manager.mk_false()
                },
            );
        }
        let cased: Vec<TermId> = grounded
            .iter()
            .map(|&a| manager.substitute(a, &sub))
            .collect();
        // `nia_search_core` is sat-only (see the relaxation note there): it
        // never returns `Unsat`. A `None` means "no certified verdict"; keep
        // the whole Boolean split honest rather than aggregating relaxation
        // infeasibility into an uncertified `Unsat`.
        if let Some(r) = nia_search_core(&cased, manager, &mut nodes) {
            return attach_truth_pins(Some(r), &bool_defs, &sub, manager);
        }
    }
    None
}

/// Core model-based search on a single, already Boolean-grounded (and
/// case-split) assertion set. Linearise the comparison conjuncts, solve the
/// relaxation (infeasible ⇒ sound `Unsat`), then bounded concrete enumeration
/// and integer branch-and-bound with monomial repair – each returning `Sat`
/// only on a concretely verified witness.
#[cfg(feature = "std")]
fn nia_search_core(
    assertions: &[TermId],
    manager: &mut TermManager,
    nodes: &mut usize,
) -> Option<NlDispatchResult> {
    // Give the worker exclusive access to the manager. `TermManager` is
    // `Send` but deliberately not `Sync` because its bump arena contains
    // interior bookkeeping cells. Building `Relaxation` on the caller and
    // then sharing its `&TermManager` with the worker therefore both failed
    // all-features builds and misstated the ownership model. Moving this
    // unique borrow into the scoped worker guarantees there is no concurrent
    // arena access while retaining the large stack required by bounded B&B.
    std::thread::scope(|scope| {
        let handle = std::thread::Builder::new()
            .stack_size(512 * 1024 * 1024)
            .spawn_scoped(scope, move || {
                nia_search_core_on_worker(assertions, manager, nodes)
            })
            .ok()?;
        handle.join().ok().flatten()
    })
}

/// Without threads to spawn (no OS), the search runs on the caller's stack:
/// the deep bounded B&B then depends on the embedder's stack size.
#[cfg(not(feature = "std"))]
fn nia_search_core(
    assertions: &[TermId],
    manager: &mut TermManager,
    nodes: &mut usize,
) -> Option<NlDispatchResult> {
    nia_search_core_on_worker(assertions, manager, nodes)
}

/// Execute one nonlinear search after its unique `TermManager` borrow has
/// moved onto the large-stack worker thread.
fn nia_search_core_on_worker(
    assertions: &[TermId],
    manager: &TermManager,
    nodes: &mut usize,
) -> Option<NlDispatchResult> {
    let mut atom_conjuncts: Vec<(TermId, TermId, Cmp)> = Vec::new();
    let mut has_other = false;
    for &a in assertions {
        flatten_collect(a, manager, &mut atom_conjuncts, &mut has_other);
    }
    let _ = has_other; // non-comparison conjuncts are covered by the concrete check
    if atom_conjuncts.is_empty() {
        return None;
    }
    if !fully_evaluable(assertions, manager) {
        return None;
    }
    let int_vars = free_int_vars(assertions, manager);
    if int_vars.is_empty() {
        return None;
    }
    let mut s = Relaxation::build(&atom_conjuncts, &int_vars, manager)?;
    // Linear-relaxation-infeasible is, in principle, a sound refutation (the
    // monomial-variable linearisation is a true relaxation, so an infeasible
    // relaxation has no original model).  We do NOT report `Unsat` from here:
    // this is the *uncertified* relaxation, and the project's soundness
    // standard for nonlinear integer arithmetic requires a definite `Unsat`
    // to come from the certified CAD/B&B core (`dispatch_nia_constraints`'s
    // `NiaSolver` arm under `unsat_is_trustworthy`), not from this relaxation
    // – which has been the source of false-`Unsat` regressions (see
    // `audit_solver_p3c::nonlinear_atom_is_not_spuriously_decided`).  Returning
    // `None` routes the goal to that certified core, which either proves
    // `Unsat` or honestly answers `Unknown`.
    if s.simplex.check().is_err() {
        return None;
    }
    // Bounded concrete enumeration over a heuristic box: many industrial QF_NIA
    // SAT instances (termination VCs) have small models, so enumerating a small
    // integer box and concretely verifying the full formula is a cheap, sound,
    // and surprisingly effective model finder. Sound for Sat (verified); cannot
    // prove Unsat (a model may live outside the box), so it only short-circuits
    // Sat and otherwise falls through.  The box is centred on the solved
    // relaxation's rounded values (see `bounded_concrete_search`).
    let center: HashMap<TermId, i64> = s
        .var
        .iter()
        .map(|(&t, &v)| {
            let rv = s.simplex.value(v);
            (t, r64::round_i64(rv))
        })
        .collect();
    let center = (!center.is_empty()).then_some(center);
    for attempt in [center.as_ref(), None] {
        if let Some(witness) =
            bounded_concrete_search(&int_vars, &atom_conjuncts, assertions, manager, attempt)
        {
            return Some(NlDispatchResult::sat_with(
                witness
                    .into_iter()
                    .map(|(t, v)| (t, BigRational::from_integer(v)))
                    .collect(),
            ));
        }
    }
    // Value-exclusion of *unbounded* monomial factors
    // (see `pick_branch`) is productive on VeryMax SAT instances but ascends
    // on UNSAT ones (e.g. `x*x = 2`), recursing up to `MAX_BB_NODES` deep; that
    // is safe on this worker's dedicated large stack. `MAX_BB_NODES` bounds
    // total work so a doomed ascent still terminates quickly (a tiny
    // relaxation turns over thousands of nodes in milliseconds).
    s.search(assertions, manager, nodes, 0)
}

/// Complete a witness's Boolean half with the DEFINITION pins only,
/// preserving any truth pins already present (case-split choices).
/// See [`truth_pins`].
///
/// Called from `nlsat` alone, so it is compiled where that module is: in a
/// build without the `nlsat` feature (the TLA crates' dependency edge is
/// one) it was dead code under `-D warnings`.
#[cfg(feature = "nlsat")]
pub(crate) fn attach_definition_truths_to(
    model: &mut crate::nl_dispatch::NlSatModel,
    defs: &FxHashMap<TermId, TermId>,
    manager: &TermManager,
) {
    let truths = truth_pins(&model.assignments, defs, &FxHashMap::default(), manager);
    model.truths.extend(truths);
}

/// Merge [`truth_pins`] into a dispatch result's witness: rebuilds the
/// `Sat` model with the Boolean half attached (numeric channels pass through
/// untouched).
fn attach_truth_pins(
    result: Option<NlDispatchResult>,
    defs: &FxHashMap<TermId, TermId>,
    choices: &FxHashMap<TermId, TermId>,
    manager: &TermManager,
) -> Option<NlDispatchResult> {
    let Some(NlDispatchResult::Sat(model)) = result else {
        return None;
    };
    let truths = truth_pins(&model.assignments, defs, choices, manager);
    Some(NlDispatchResult::Sat(NlSatModel {
        assignments: model.assignments,
        algebraic: model.algebraic,
        truths,
    }))
}

/// Free Boolean-sorted variables referenced anywhere in `assertions`.
fn free_bool_vars_in(assertions: &[TermId], manager: &TermManager) -> Vec<TermId> {
    let bool_sort = manager.sorts.bool_sort;
    let mut out = Vec::new();
    let mut visited = HashSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(n) = manager.get(id) else { continue };
        if let TermKind::Var(_) = &n.kind
            && n.sort == bool_sort
        {
            out.push(id);
        }
        push_children(&n.kind, &mut stack);
    }
    out
}

/// Substitute Boolean spur variables by their defining formulas.
///
/// Scans every assertion for equalities `(= v φ)` (in either direction)
/// where `v` is a Boolean-sorted `Var` and `φ` is any Boolean-sorted term,
/// recording `v ↦ φ`. Chains (`v₁ ↦ (… v₂ …)`, `v₂ ↦ ψ`) are resolved by a
/// bounded fixpoint over the map itself. Every assertion is then rewritten
/// with the resolved map, so the residual formula references no free
/// Boolean leaf that would otherwise defeat concrete evaluation
/// (`eval_bool` returns `None` for an unassigned Boolean `Var`).
///
/// Semantics-preserving: replacing a variable by an equal term cannot change
/// satisfiability, and the concrete verification at the end of the search
/// remains the soundness backstop. A pure relay (cloned inputs) when no such
/// definitions exist.
/// [`ground_bool_interface_eqs`], also returning the definition map it
/// substituted (`bool_var := defining formula`).  The caller needs it to pin
/// the definition Booleans' values into the eventual witness: the grounding
/// erases them from the verified formula, so without re-deriving their
/// value (`φ` under the numeric witness) the printed model would complete
/// them with a default that can contradict the very values it prints.
pub(crate) fn ground_bool_interface_eqs_with_defs(
    assertions: &[TermId],
    manager: &mut TermManager,
) -> (Vec<TermId>, FxHashMap<TermId, TermId>) {
    let mut defs: FxHashMap<TermId, TermId> = FxHashMap::default();
    collect_bool_defs_into(assertions, manager, &mut defs);
    ground_with_defs(assertions, manager, defs)
}

/// Collect the conjunct-level Boolean definitions `(= b φ)` (see
/// [`ground_bool_interface_eqs_with_defs`]).  Pure collection: no term is
/// created, so this also serves callers that only need the map – e.g. the
/// dispatch-level witness completion below.
pub(crate) fn collect_bool_defs_into(
    assertions: &[TermId],
    manager: &TermManager,
    defs: &mut FxHashMap<TermId, TermId>,
) {
    let bool_sort = manager.sorts.bool_sort;
    let is_bool_var = |t: TermId| -> bool {
        manager
            .get(t)
            .is_some_and(|n| n.sort == bool_sort && matches!(n.kind, TermKind::Var(_)))
    };
    let is_bool_sorted =
        |t: TermId| -> bool { manager.get(t).is_some_and(|n| n.sort == bool_sort) };

    {
        // Collect definitions from **conjunct level only**: the direct
        // children of the top-level conjunction (or a whole assertion),
        // descending through `and` and no further.  A `(= spur φ)` there is
        // the purification/Tseitin interface shape this grounding exists
        // for.  An `(= b φ)` *nested inside another term* (e.g. the
        // `(= (= b true) ψ)` guard encoding, or an equality under a
        // disjunction) is a **constraint on `b`**, not a definition:
        // substituting `b := φ` from such a site would silently pin the
        // variable and strengthen the goal, hiding models (observed as a
        // missed `sat` on a `(= (= b true) (not (= z 0)))` guard whose true
        // model wants `b = false`).
        let mut stack: Vec<TermId> = assertions.to_vec();
        let mut seen = HashSet::new();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let Some(n) = manager.get(id) else { continue };
            match &n.kind {
                TermKind::And(xs) => stack.extend(xs.iter().copied()),
                TermKind::Eq(a, b) => {
                    let (va, vb) = (is_bool_var(*a), is_bool_var(*b));
                    if va && is_bool_sorted(*b) {
                        defs.entry(*a).or_insert(*b);
                    } else if vb && is_bool_sorted(*a) {
                        defs.entry(*b).or_insert(*a);
                    }
                }
                _ => {}
            }
        }
    }
}

fn ground_with_defs(
    assertions: &[TermId],
    manager: &mut TermManager,
    mut defs: FxHashMap<TermId, TermId>,
) -> (Vec<TermId>, FxHashMap<TermId, TermId>) {
    if defs.is_empty() {
        return (assertions.to_vec(), defs);
    }

    // Resolve chains: substitute the map into each definition until it is
    // stable (bounded – `substitute` does not recurse into replacements, so a
    // single pass resolves one level of nesting). Any pathological cycle just
    // stops after the cap, leaving a free variable that `fully_evaluable`
    // catches downstream (no correctness impact).
    for _ in 0..16 {
        let mut changed = false;
        for v in defs.keys().copied().collect::<Vec<_>>() {
            let phi = defs[&v];
            let resolved = manager.substitute(phi, &defs);
            if resolved != phi {
                defs.insert(v, resolved);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let out: Vec<TermId> = assertions
        .iter()
        .map(|&a| manager.substitute(a, &defs))
        .collect();
    (out, defs)
}

/// Derive the Boolean half of a witness: the values the search DECIDED for
/// Boolean variables, which the verified (grounded) formula no longer
/// mentions.  Two sources:
///
/// * `choices` – the free-Boolean case split's assignments (part of the
///   satisfying assignment by construction);
/// * `defs` – the grounding's `bool_var := φ` map: the definition conjunct
///   `(= b φ)` became the tautology `(= φ φ)`, so the verified formula never
///   constrains the RECORDED value of `b`; pin `b := eval(φ)` under the
///   numeric witness (iterated to a fixpoint for definition chains).
///
/// A definition whose `φ` stays unevaluable under the witness is left
/// unpinned – the publication gate (`refuted_under`) abstains on unpinned
/// Booleans rather than fabricating a value.
fn truth_pins(
    numeric: &HashMap<TermId, BigRational>,
    defs: &FxHashMap<TermId, TermId>,
    choices: &FxHashMap<TermId, TermId>,
    manager: &TermManager,
) -> HashMap<TermId, bool> {
    let mut interp = crate::nl_eval::Interpretation::empty();
    for (&t, v) in numeric {
        interp.pin_num(t, v.clone());
    }
    let mut out: HashMap<TermId, bool> = HashMap::new();
    for (&b, &lit) in choices {
        let Some(node) = manager.get(lit) else {
            continue;
        };
        let v = matches!(node.kind, nixie_core::TermKind::True);
        interp.pin_truth(b, v);
        out.insert(b, v);
    }
    // Definition chains: resolve until stable, capped at |defs| + 1 rounds.
    for _ in 0..defs.len().saturating_add(1) {
        let mut changed = false;
        for (&b, &phi) in defs {
            if out.contains_key(&b) {
                continue;
            }
            if let Some(crate::nl_eval::Value::Truth(v)) =
                crate::nl_eval::evaluate(phi, manager, &interp)
            {
                interp.pin_truth(b, v);
                out.insert(b, v);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cmp {
    Ge,
    Le,
    Eq,
}

/// Flatten a top-level `and`; record arithmetic comparison conjuncts.
fn flatten_collect(
    term: TermId,
    manager: &TermManager,
    out: &mut Vec<(TermId, TermId, Cmp)>,
    has_other: &mut bool,
) {
    nixie_core::stack_guard!();
    let Some(t) = manager.get(term) else {
        *has_other = true;
        return;
    };
    match &t.kind {
        TermKind::And(args) => {
            for &a in args {
                flatten_collect(a, manager, out, has_other);
            }
        }
        TermKind::Ge(a, b) | TermKind::Gt(a, b) => out.push((*a, *b, Cmp::Ge)), // relax > to ≥
        TermKind::Le(a, b) | TermKind::Lt(a, b) => out.push((*a, *b, Cmp::Le)), // relax < to ≤
        TermKind::Eq(a, b) => {
            if manager
                .get(*a)
                .is_some_and(|n| n.sort == manager.sorts.bool_sort)
            {
                *has_other = true;
            } else {
                out.push((*a, *b, Cmp::Eq));
            }
        }
        _ => *has_other = true,
    }
}

fn fully_evaluable(assertions: &[TermId], manager: &TermManager) -> bool {
    let mut stack: Vec<TermId> = assertions.to_vec();
    let mut seen = HashSet::new();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(n) = manager.get(id) else {
            return false;
        };
        match &n.kind {
            TermKind::IntConst(_) | TermKind::True | TermKind::False => {}
            TermKind::Var(_) => {
                if n.sort != manager.sorts.int_sort {
                    return false;
                }
            }
            TermKind::Neg(a) | TermKind::Not(a) => stack.push(*a),
            TermKind::Add(xs) | TermKind::Mul(xs) | TermKind::And(xs) | TermKind::Or(xs) => {
                stack.extend(xs.iter().copied());
            }
            TermKind::Distinct(xs) => stack.extend(xs.iter().copied()),
            TermKind::Sub(a, b)
            | TermKind::Eq(a, b)
            | TermKind::Le(a, b)
            | TermKind::Lt(a, b)
            | TermKind::Ge(a, b)
            | TermKind::Gt(a, b)
            | TermKind::Implies(a, b)
            | TermKind::Xor(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            TermKind::Ite(c, a, b) => {
                stack.push(*c);
                stack.push(*a);
                stack.push(*b);
            }
            TermKind::Let { bindings, body } => {
                for &(_, v) in bindings.iter() {
                    stack.push(v);
                }
                stack.push(*body);
            }
            _ => return false,
        }
    }
    true
}

fn free_int_vars(assertions: &[TermId], manager: &TermManager) -> Vec<TermId> {
    let mut out = Vec::new();
    let mut visited = HashSet::new();
    let mut stack: Vec<TermId> = assertions.to_vec();
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(n) = manager.get(id) else {
            continue;
        };
        if let TermKind::Var(_) = &n.kind {
            if n.sort == manager.sorts.int_sort {
                out.push(id);
            }
            continue;
        }
        push_children(&n.kind, &mut stack);
    }
    out
}

fn push_children(kind: &TermKind, stack: &mut Vec<TermId>) {
    match kind {
        TermKind::Not(a) | TermKind::Neg(a) => stack.push(*a),
        TermKind::Add(xs) | TermKind::Mul(xs) | TermKind::And(xs) | TermKind::Or(xs) => {
            stack.extend(xs.iter().copied());
        }
        TermKind::Distinct(xs) => stack.extend(xs.iter().copied()),
        TermKind::Sub(a, b)
        | TermKind::Eq(a, b)
        | TermKind::Le(a, b)
        | TermKind::Lt(a, b)
        | TermKind::Ge(a, b)
        | TermKind::Gt(a, b)
        | TermKind::Implies(a, b)
        | TermKind::Xor(a, b) => {
            stack.push(*a);
            stack.push(*b);
        }
        TermKind::Ite(c, a, b) => {
            stack.push(*c);
            stack.push(*a);
            stack.push(*b);
        }
        TermKind::Let { bindings, body } => {
            for &(_, v) in bindings.iter() {
                stack.push(v);
            }
            stack.push(*body);
        }
        _ => {}
    }
}

type MonoKey = Vec<(TermId, u32)>;

/// A branch-and-bound decision. `FloorCeil` is the classic integer
/// integrality split on a *non-integral* variable (`v ≤ floor` / `v ≥ ceil`).
/// `Exclude` is z3's `branch_nl_int_var` shape for a variable that is already
/// integral but sits inside an *inconsistent* monomial (`m ≠ ∏ factors`): the
/// current integer value `k` cannot be part of a monomial-consistent model, so
/// the split `v ≤ k−1` / `v ≥ k+1` removes it from both children. Without
/// `Exclude` the search dead-ends whenever every variable is integral yet some
/// product is wrong – exactly the VeryMax shape that defeated the relaxation.
enum Branch {
    /// `var` is non-integral at `val`; split `var ≤ floor` | `var ≥ ceil`.
    FloorCeil {
        var: TermId,
        floor: Rational64,
        ceil: Rational64,
    },
    /// `var` is integral at `value` but is a factor of an inconsistent
    /// monomial; split `var ≤ value−1` | `var ≥ value+1`.
    Exclude { var: TermId, value: Rational64 },
}

/// Outcome of trying to force a Boolean term to a given polarity by adding
/// linear constraints to the relaxation. Used by the disjunctive case-split
/// ([`Relaxation::bool_split`]) to translate each `or` disjunct (or its
/// negation, via `not`) into relaxation work.
enum AssertPlan {
    /// The term was fully asserted as linear constraint(s) under the current
    /// push scope; proceed to re-check + recurse.
    Done,
    /// The term is trivially false under this polarity – this disjunct cannot
    /// contribute; skip it.
    Infeasible,
    /// The term forces a disequality `expr ≠ 0` (e.g. `(not (= v 0))`);
    /// the caller must split it into `expr ≤ −1` | `expr ≥ +1` (a two-way
    /// integer branch), since Simplex has no native disequality.
    SplitExpr(LinExpr),
    /// The term is satisfied, under this polarity, by making **any** of the
    /// listed subterms false (e.g. a negated conjunction `¬(c₁ ∧ … ∧ cₙ)`).
    /// The caller must try each child under its own push scope – a DPLL case
    /// split over the disjunction the relaxation cannot see.
    SplitAnyFalse(Vec<TermId>),
    /// The term is a disjunction (`or` directly under a forced conjunction,
    /// the dominant VeryMax `(and … (or A B) …)` guard shape): satisfied by
    /// making **any** of the listed subterms true. The caller tries each
    /// child under its own push scope.
    SplitAnyTrue(Vec<TermId>),
    /// The term is not a linearizable Boolean shape we handle (a Boolean
    /// equality between two non-constant formulas, `ite`, `distinct`, …);
    /// skip it. Skipping only loses completeness – never soundness – because
    /// every reported `Sat` is still concretely verified.
    Skip,
}

/// Comparison direction for [`Relaxation::assert_cmp`]. Distinct from the
/// top-level [`Cmp`] (which is the *relaxed* direction used while building the
/// relaxation) because here we assert the *exact* integer semantics of each
/// SMT comparison, including strict ones.
#[derive(Clone, Copy)]
enum CmpDir {
    Le,
    Ge,
    Eq,
    Lt,
    Gt,
}

struct Relaxation<'a> {
    manager: &'a TermManager,
    simplex: Simplex,
    var: HashMap<TermId, VarId>,
    mono: HashMap<MonoKey, VarId>,
    mono_def: Vec<(VarId, MonoKey)>,
    int_vars: Vec<TermId>,
    /// Equality conjuncts (lhs, rhs) used for model repair (solve-for-variable).
    eq_atoms: Vec<(TermId, TermId)>,
    /// DPLL trail of conjunct `TermId`s already forced true along the current
    /// branch (see the give-up arm of [`Relaxation::search`]).  A conjunct
    /// whose linear asserts are already on the tableau can still be
    /// *concretely* falsified (the relaxation satisfies it through a free
    /// monomial variable); re-forcing it re-runs an identical subtree, so the
    /// search must move on to the next falsified conjunct instead of cycling.
    forced_path: Vec<TermId>,
}

impl<'a> Relaxation<'a> {
    fn build(
        atoms: &[(TermId, TermId, Cmp)],
        int_vars: &[TermId],
        manager: &'a TermManager,
    ) -> Option<Self> {
        let mut s = Self {
            manager,
            simplex: Simplex::new(),
            var: HashMap::new(),
            mono: HashMap::new(),
            mono_def: Vec::new(),
            int_vars: int_vars.to_vec(),
            eq_atoms: atoms
                .iter()
                .filter(|(_, _, c)| *c == Cmp::Eq)
                .map(|&(l, r, _)| (l, r))
                .collect(),
            forced_path: Vec::new(),
        };
        for &v in int_vars {
            s.var.insert(v, s.simplex.new_var());
        }
        for &(lhs, rhs, cmp) in atoms {
            let mut e = s.translate(lhs)?;
            let r = s.translate(rhs)?;
            add_expr_scaled(&mut e, &r, Rational64::from_integer(-1))?;
            match cmp {
                Cmp::Ge => s.simplex.add_ge(e, REASON),
                Cmp::Le => s.simplex.add_le(e, REASON),
                Cmp::Eq => s.simplex.add_eq(e, REASON),
            }
        }
        Some(s)
    }

    fn translate(&mut self, term: TermId) -> Option<LinExpr> {
        nixie_core::stack_guard!(None);
        let n = self.manager.get(term)?;
        match &n.kind {
            TermKind::IntConst(k) => Some(LinExpr::constant(big_to_r64(k)?)),
            TermKind::Var(_) => Some(LinExpr::var(*self.var.get(&term)?)),
            TermKind::Neg(x) => {
                let mut e = self.translate(*x)?;
                e.negate();
                Some(e)
            }
            TermKind::Add(args) => {
                let mut acc = LinExpr::constant(Rational64::zero());
                for &a in args {
                    add_expr_scaled(&mut acc, &self.translate(a)?, Rational64::from_integer(1))?;
                }
                Some(acc)
            }
            TermKind::Sub(a, b) => {
                let mut e = self.translate(*a)?;
                add_expr_scaled(&mut e, &self.translate(*b)?, Rational64::from_integer(-1))?;
                Some(e)
            }
            TermKind::Mul(args) => self.translate_mul(args),
            _ => None,
        }
    }

    fn translate_mul(&mut self, args: &[TermId]) -> Option<LinExpr> {
        nixie_core::stack_guard!(None);
        let mut coeff = Rational64::from_integer(1);
        let mut powers: HashMap<TermId, u32> = HashMap::new();
        let mut stack: Vec<TermId> = args.to_vec();
        while let Some(id) = stack.pop() {
            let n = self.manager.get(id)?;
            match &n.kind {
                TermKind::IntConst(k) => coeff *= big_to_r64(k)?,
                TermKind::Neg(x) => {
                    coeff *= Rational64::from_integer(-1);
                    stack.push(*x);
                }
                TermKind::Mul(inner) => stack.extend(inner.iter().copied()),
                TermKind::Var(_) => *powers.entry(id).or_insert(0) += 1,
                // Compound factor (e.g. `(- 0 1)` = -1): translate it and fold
                // if it is a pure constant; a variable-bearing compound factor
                // (e.g. `(x+1)*y`) is not a single monomial – bail honestly.
                _ => {
                    let e = self.translate(id)?;
                    if e.terms.is_empty() {
                        coeff *= e.constant;
                    } else {
                        return None;
                    }
                }
            }
        }
        let mut distinct: Vec<(TermId, u32)> = powers.into_iter().collect();
        distinct.sort_by_key(|(t, _)| t.0);
        if distinct.is_empty() {
            Some(LinExpr::constant(coeff))
        } else if distinct.len() == 1 && distinct[0].1 == 1 {
            let v = *self.var.get(&distinct[0].0)?;
            let mut e = LinExpr::var(v);
            e.scale(coeff);
            Some(e)
        } else {
            let mvar = if let Some(&mv) = self.mono.get(&distinct) {
                mv
            } else {
                let mv = self.simplex.new_var();
                self.mono.insert(distinct.clone(), mv);
                self.mono_def.push((mv, distinct));
                mv
            };
            let mut e = LinExpr::var(mvar);
            e.scale(coeff);
            Some(e)
        }
    }

    /// Wrap a concrete integer witness as a dispatch `Sat` result.
    fn sat_result(witness: HashMap<TermId, BigInt>) -> NlDispatchResult {
        NlDispatchResult::sat_with(
            witness
                .into_iter()
                .map(|(t, v)| (t, BigRational::from_integer(v)))
                .collect(),
        )
    }

    /// Recursive branch-and-bound. `nodes` counts explored nodes across the
    /// whole search; `depth` bounds the recursion stack. Returns `Some(Sat)` on
    /// a verified witness, else `None`.
    fn search(
        &mut self,
        assertions: &[TermId],
        manager: &TermManager,
        nodes: &mut usize,
        depth: usize,
    ) -> Option<NlDispatchResult> {
        nixie_core::stack_guard!(None);
        *nodes += 1;
        if *nodes > MAX_BB_NODES || depth > MAX_BB_DEPTH {
            return None;
        }
        // Current rational model is feasible (caller ensured check() ok).
        if let Some(witness) = self.repair_and_verify(assertions, manager) {
            return Some(Self::sat_result(witness));
        }
        // In-tableau monomial value-repair (z3 `process_non_linear`, step 2):
        // pin each inconsistent monomial variable to the product of its
        // integer factors and re-run Simplex. If the system stays feasible,
        // the monomials become honest and we re-round + concretely verify. If
        // it goes infeasible, the current integer factor assignment is
        // incompatible with `m = x·y` – a real conflict the relaxation alone
        // could never surface. Either outcome only prunes or verifies; never
        // produces a wrong answer.
        if let Some(witness) = self.repair_monomials_via_simplex(assertions, manager) {
            return Some(Self::sat_result(witness));
        }
        let branch = match self.pick_branch() {
            Some(b) => b,
            None => {
                // No integer/monomial branch exists, yet the concrete check
                // fails: the culprit must be the Boolean *structure* the
                // relaxation cannot see. Case-split a falsified conjunct,
                // asserting it into the relaxation in turn. This is DPLL-style
                // Boolean search inlined into the model-based search; bounded
                // by `nodes` and sound (Sat only on concrete verify).
                // The concrete check fails on Boolean structure the
                // relaxation cannot see.  Force *one* falsified conjunct –
                // disjunctions first (after the bound-chain collapse of
                // [`Self::try_alternatives`] a disjunction is the cheap
                // decision), then any other shape (integer disequality,
                // constant-sided Boolean equality, negated conjunction)
                // through the `plan_assert_true` machinery – and return its
                // subtree's outcome.  The `forced_path` trail prevents a
                // deeper node from re-forcing a conjunct already forced on
                // this branch (a conjunct can stay *concretely* falsified
                // after forcing when the relaxation satisfies it through a
                // free monomial variable; re-forcing re-runs an identical
                // subtree).  Without any forcing arm the search dead-ends on
                // the first such conjunct: the box enumeration around the
                // (arbitrary) relaxation vertex is then the only escape, and
                // whether it covers the witness is luck, not procedure (the
                // 510/489 flip: a simplex pivot change moved the vertex, the
                // box missed the witness, and a previously `sat` goal became
                // `unknown`).
                let env = self.round_int_model();
                let base = self.forced_path.len();
                let Some(conjunct) = self
                    .find_falsified_conjunct(assertions, &env, &self.forced_path)
                    .or_else(|| {
                        self.find_falsified_conjunct_non_or(assertions, &env, &self.forced_path)
                    })
                else {
                    self.forced_path.truncate(base);
                    return None;
                };
                self.forced_path.push(conjunct);
                self.simplex.push();
                let r = if self
                    .manager
                    .get(conjunct)
                    .is_some_and(|n| matches!(n.kind, TermKind::Or(_)))
                {
                    self.bool_split(conjunct, assertions, manager, nodes, depth)
                } else {
                    self.exec_disjunct(conjunct, assertions, manager, nodes, depth)
                };
                self.simplex.pop();
                self.forced_path.truncate(base);
                return r;
            }
        };
        match branch {
            Branch::FloorCeil { var, floor, ceil } => {
                let vid = self.var[&var];
                // floor branch: x ≤ floor
                self.simplex.push();
                self.simplex.set_upper(vid, floor, REASON);
                let r = if self.simplex.check().is_ok() {
                    self.search(assertions, manager, nodes, depth + 1)
                } else {
                    None
                };
                self.simplex.pop();
                if r.is_some() {
                    return r;
                }
                // ceil branch: x ≥ ceil
                self.simplex.push();
                self.simplex.set_lower(vid, ceil, REASON);
                let r = if self.simplex.check().is_ok() {
                    self.search(assertions, manager, nodes, depth + 1)
                } else {
                    None
                };
                self.simplex.pop();
                r
            }
            Branch::Exclude { var, value } => {
                let vid = self.var[&var];
                let one = Rational64::from_integer(1);
                // lower child: var ≤ value − 1 (drop the current integer value)
                self.simplex.push();
                self.simplex.set_upper(vid, value - one, REASON);
                let r = if self.simplex.check().is_ok() {
                    self.search(assertions, manager, nodes, depth + 1)
                } else {
                    None
                };
                self.simplex.pop();
                if r.is_some() {
                    return r;
                }
                // upper child: var ≥ value + 1
                self.simplex.push();
                self.simplex.set_lower(vid, value + one, REASON);
                let r = if self.simplex.check().is_ok() {
                    self.search(assertions, manager, nodes, depth + 1)
                } else {
                    None
                };
                self.simplex.pop();
                r
            }
        }
    }

    /// Find a top-level conjunct of `assertions` that is a falsified `or`
    /// (descending through `and`). The relaxation cannot see disjunctions, so
    /// when the integer/monomial search dead-ends, a falsified `or` is the
    /// natural Boolean split point. Returns the first such `or` term.
    /// Find a top-level conjunct of `assertions` that is falsified under
    /// `env` and not already on the `skip` (forced-path) trail: an integer
    /// disequality `(not (= v c))`, a constant-sided Boolean equality
    /// `(= true (and …))`, a negated conjunction, a plain disjunction, …
    /// Descends through `and`; first falsified conjunct in walk order
    /// (deterministic – the child lists are `Vec`s).
    /// First falsified *disjunction* not on the `skip` trail.  A disjunction
    /// is the cheap decision – after the bound-chain collapse of
    /// [`Self::try_alternatives`] it is often a single simplex bound.
    fn find_falsified_conjunct(
        &self,
        assertions: &[TermId],
        env: &HashMap<TermId, BigInt>,
        skip: &[TermId],
    ) -> Option<TermId> {
        self.find_falsified_conjunct_pass(assertions, env, skip, true)
    }

    /// First falsified *non-disjunction* conjunct not on the `skip` trail.
    fn find_falsified_conjunct_non_or(
        &self,
        assertions: &[TermId],
        env: &HashMap<TermId, BigInt>,
        skip: &[TermId],
    ) -> Option<TermId> {
        self.find_falsified_conjunct_pass(assertions, env, skip, false)
    }

    /// One ordered pass of [`Self::find_falsified_conjunct`]: `ors_first`
    /// restricts the candidates to disjunctions (`true`) or non-disjunctions
    /// (`false`).  Deterministic walk order either way.
    fn find_falsified_conjunct_pass(
        &self,
        assertions: &[TermId],
        env: &HashMap<TermId, BigInt>,
        skip: &[TermId],
        ors_first: bool,
    ) -> Option<TermId> {
        let arrays: HashMap<TermId, ArrayInterp> = HashMap::new();
        let mut stack: Vec<TermId> = assertions.to_vec();
        while let Some(t) = stack.pop() {
            let Some(n) = self.manager.get(t) else {
                continue;
            };
            match &n.kind {
                TermKind::And(xs) => stack.extend(xs.iter().copied()),
                TermKind::Or(_) if ors_first => {
                    if !skip.contains(&t)
                        && !eval_bool(t, self.manager, &arrays, env).unwrap_or(false)
                    {
                        return Some(t);
                    }
                }
                TermKind::Or(_) => {}
                _ if ors_first => {}
                _ => {
                    if !skip.contains(&t)
                        && !eval_bool(t, self.manager, &arrays, env).unwrap_or(false)
                    {
                        return Some(t);
                    }
                }
            }
        }
        None
    }

    /// Case-split a falsified `or` conjunct: try each disjunct in turn, asserting
    /// it into the relaxation (under a push scope) and recursing. The first
    /// disjunct that yields a concretely-verified model wins. Sound (Sat only
    /// on concrete verify); bounded by `nodes`.
    fn bool_split(
        &mut self,
        or_term: TermId,
        assertions: &[TermId],
        manager: &TermManager,
        nodes: &mut usize,
        depth: usize,
    ) -> Option<NlDispatchResult> {
        let disjuncts: Vec<TermId> = self
            .manager
            .get(or_term)
            .and_then(|n| match &n.kind {
                TermKind::Or(xs) => Some(xs.iter().copied().collect()),
                _ => None,
            })
            .unwrap_or_default();
        self.try_alternatives(&disjuncts, assertions, manager, nodes, depth)
    }

    /// Case-split a list of alternative disjuncts, trying each under its own
    /// push scope until one yields a concretely-verified model.
    ///
    /// Sound *semantic pre-reduction*: a group of alternatives that are all
    /// unit bounds on the same variable in the same direction collapses to
    /// the weakest member – `v ≥ c₁ ∨ … ∨ v ≥ cₖ ≡ v ≥ minᵢ cᵢ` (dually
    /// `v ≤ maxⱼ dⱼ`).  Industrial VeryMax/T2 goals carry rank-function
    /// disjunctions with dozens of such bound alternatives (`∨ᵢ v ≥ i`);
    /// iterating them one-by-one burns the node budget long before the
    /// witnessing (strongest) alternative is reached, while the collapsed
    /// weakest bound admits the very same models – any value satisfying some
    /// original alternative satisfies it, and the concrete verifier still
    /// checks the *original* disjunction.  This mirrors the reference
    /// behaviour of Z3's `bool_rewriter::mk_eq_core`/`mk_or` clausification,
    /// which folds same-variable bound chains before the search sees them.
    fn try_alternatives(
        &mut self,
        children: &[TermId],
        assertions: &[TermId],
        manager: &TermManager,
        nodes: &mut usize,
        depth: usize,
    ) -> Option<NlDispatchResult> {
        /// One reduced alternative: a simplex-enforceable unit bound, or an
        /// arbitrary term to force through [`Self::exec_disjunct`].
        enum Alt {
            Bound {
                var: TermId,
                /// `true` ⇔ `v ≥ c`, `false` ⇔ `v ≤ c`.
                lower: bool,
                c: Rational64,
            },
            Term(TermId),
        }
        let mut alts: Vec<Alt> = Vec::with_capacity(children.len());
        for &d in children {
            match self.unit_bound_disjunct(d) {
                Some((var, lower, c)) => {
                    // Weaken an existing same-var same-direction bound in
                    // place (keep the larger model set), else record a new one.
                    let existing = alts.iter_mut().find_map(|a| match a {
                        Alt::Bound {
                            var: v,
                            lower: l,
                            c: prev,
                        } if *v == var && *l == lower => Some(prev),
                        _ => None,
                    });
                    match existing {
                        Some(prev) => {
                            if lower {
                                *prev = (*prev).min(c);
                            } else {
                                *prev = (*prev).max(c);
                            }
                        }
                        None => alts.push(Alt::Bound { var, lower, c }),
                    }
                }
                None => alts.push(Alt::Term(d)),
            }
        }
        for alt in alts {
            let r = match alt {
                Alt::Bound { var, lower, c } => {
                    let vid = match self.var.get(&var) {
                        Some(&vid) => vid,
                        None => continue,
                    };
                    self.simplex.push();
                    if lower {
                        self.simplex.set_lower(vid, c, REASON);
                    } else {
                        self.simplex.set_upper(vid, c, REASON);
                    }
                    let r = if self.simplex.check().is_ok() {
                        self.search(assertions, manager, nodes, depth + 1)
                    } else {
                        None
                    };
                    self.simplex.pop();
                    r
                }
                Alt::Term(d) => {
                    self.simplex.push();
                    let r = self.exec_disjunct(d, assertions, manager, nodes, depth);
                    self.simplex.pop();
                    r
                }
            };
            if r.is_some() {
                return r;
            }
        }
        None
    }

    /// Recognize a *unit bound* alternative `v ≥ c` / `v ≤ c` (integer-tight)
    /// in the shapes industrial encoders emit: `(≤ (+ (* -1 v) 0 74) 0)`,
    /// `(≥ v 3)`, negation-free strict variants included.  Returns
    /// `(var, is_lower_bound, c)` with `c` already rounded so the bound is
    /// exact over the integers.
    fn unit_bound_disjunct(&self, t: TermId) -> Option<(TermId, bool, Rational64)> {
        let n = self.manager.get(t)?;
        // Normalize to `expr REL 0` with REL ∈ {<, ≤, >, ≥}.
        let (lhs, rhs, strict, ge): (TermId, TermId, bool, bool) = match &n.kind {
            TermKind::Le(a, b) => (*a, *b, false, false),
            TermKind::Lt(a, b) => (*a, *b, true, false),
            TermKind::Ge(a, b) => (*a, *b, false, true),
            TermKind::Gt(a, b) => (*a, *b, true, true),
            _ => return None,
        };
        let mut terms: Vec<(BigInt, MonoKey)> = Vec::new();
        collect_terms(lhs, BigInt::from(1), self.manager, &mut terms);
        collect_terms(rhs, BigInt::from(-1), self.manager, &mut terms);
        if terms.is_empty() {
            return None;
        }
        // Merge like monomials.
        let mut merged: Vec<(BigInt, MonoKey)> = Vec::new();
        for (c, m) in terms {
            if let Some((pc, pm)) = merged.iter_mut().find(|(_, pm)| *pm == m) {
                *pc += c;
                let _ = pm;
            } else {
                merged.push((c, m));
            }
        }
        let mut constant = BigInt::from(0);
        let mut unit: Option<(TermId, BigInt)> = None;
        for (c, m) in merged {
            if m.is_empty() {
                constant += c;
                continue;
            }
            if m.len() == 1 && m[0].1 == 1 && unit.is_none() {
                unit = Some((m[0].0, c));
                continue;
            }
            return None; // multi-var / monomial / two var terms: not a unit bound
        }
        let (var, k) = unit?;
        if k.is_zero() {
            return None;
        }
        let kn = k.to_i64()?;
        let cn = constant.to_i64()?;
        // k·v + c REL 0  ⇔  v REL' (−c/k) with the direction flipped when k<0.
        let neg_c = checked_neg_r64(Rational64::from_integer(cn))?;
        let bound = neg_c / Rational64::from_integer(kn);
        // Integer-tighten: v ≥ b ⇒ v ≥ ⌈b⌉; v ≤ b ⇒ v ≤ ⌊b⌋; strict moves one.
        let lower = if k > BigInt::from(0) { ge } else { !ge };
        let c = match (lower, strict) {
            // v ≥ b ⇔ v ≥ ⌈b⌉;  v > b ⇔ v ≥ ⌊b⌋+1  (v integer);
            // v ≤ b ⇔ v ≤ ⌊b⌋;  v < b ⇔ v ≤ ⌈b⌉−1.
            (true, false) => r64::ceil(bound),
            (true, true) => checked_add_r64(r64::floor(bound), Rational64::from_integer(1))?,
            (false, false) => r64::floor(bound),
            (false, true) => checked_sub_r64(r64::ceil(bound), Rational64::from_integer(1))?,
        };
        Some((var, lower, c))
    }

    /// Assert disjunct `d` true under the current (already-pushed) scope and
    /// recurse. Handles a linearizable disjunct directly; a disequality
    /// disjunct (e.g. `(not (= v 0))`) via a two-way integer split; anything
    /// else is skipped.
    fn exec_disjunct(
        &mut self,
        d: TermId,
        assertions: &[TermId],
        manager: &TermManager,
        nodes: &mut usize,
        depth: usize,
    ) -> Option<NlDispatchResult> {
        nixie_core::stack_guard!(None);
        let plan = self.plan_assert_true(d);
        match plan {
            AssertPlan::Done => {
                if self.simplex.check().is_ok() {
                    self.search(assertions, manager, nodes, depth + 1)
                } else {
                    None
                }
            }
            AssertPlan::SplitExpr(e) => self.exec_diseq_split(e, assertions, manager, nodes, depth),
            AssertPlan::SplitAnyFalse(children) => {
                // The forced term is a hidden disjunction (e.g. a negated
                // conjunction): exactly one child needs to become false. Try
                // each child under its own scope – a DPLL case split the
                // relaxation cannot perform on its own.
                for child in children {
                    self.simplex.push();
                    let r = self.exec_make_false(child, assertions, manager, nodes, depth);
                    self.simplex.pop();
                    if r.is_some() {
                        return r;
                    }
                }
                None
            }
            AssertPlan::SplitAnyTrue(children) => {
                // The forced term is a disjunction: exactly one child needs to
                // become true. Each child gets its own scope (mirrors
                // [`Self::bool_split`], reachable from inside a forced
                // conjunction).
                for child in children {
                    self.simplex.push();
                    let r = self.exec_disjunct(child, assertions, manager, nodes, depth);
                    self.simplex.pop();
                    if r.is_some() {
                        return r;
                    }
                }
                None
            }
            AssertPlan::Infeasible | AssertPlan::Skip => None,
        }
    }

    /// Make `term` FALSE in the relaxation (one child case of
    /// [`AssertPlan::SplitAnyFalse`]) and recurse. Mirrors the `Done` /
    /// `SplitExpr` handling of [`Self::exec_disjunct`] at the negative
    /// polarity; any other plan skips this child (honest completeness loss).
    fn exec_make_false(
        &mut self,
        term: TermId,
        assertions: &[TermId],
        manager: &TermManager,
        nodes: &mut usize,
        depth: usize,
    ) -> Option<NlDispatchResult> {
        match self.plan_assert_false(term) {
            AssertPlan::Done => {
                if self.simplex.check().is_ok() {
                    self.search(assertions, manager, nodes, depth + 1)
                } else {
                    None
                }
            }
            AssertPlan::SplitExpr(e) => {
                // Making `term` false forces `expr ≠ 0`; split
                // `expr ≤ −1 | expr ≥ +1` – the same two-way integer branch
                // as the positive polarity.
                self.exec_diseq_split(e, assertions, manager, nodes, depth)
            }
            _ => None,
        }
    }

    /// Two-way integer branch on a disequality `e ≠ 0`: `e ≤ −1 | e ≥ +1`.
    /// Each side is asserted under its own push scope and searched.
    fn exec_diseq_split(
        &mut self,
        e: LinExpr,
        assertions: &[TermId],
        manager: &TermManager,
        nodes: &mut usize,
        depth: usize,
    ) -> Option<NlDispatchResult> {
        // child 1: expr ≤ −1  (i.e. expr + 1 ≤ 0)
        self.simplex.push();
        let mut lo = e.clone();
        lo.add_constant(Rational64::from_integer(1));
        self.simplex.add_le(lo, REASON);
        let r = if self.simplex.check().is_ok() {
            self.search(assertions, manager, nodes, depth + 1)
        } else {
            None
        };
        self.simplex.pop();
        if r.is_some() {
            return r;
        }
        // child 2: expr ≥ +1  (i.e. expr − 1 ≥ 0)
        self.simplex.push();
        let mut hi = e;
        hi.add_constant(Rational64::from_integer(-1));
        self.simplex.add_ge(hi, REASON);
        let r = if self.simplex.check().is_ok() {
            self.search(assertions, manager, nodes, depth + 1)
        } else {
            None
        };
        self.simplex.pop();
        r
    }

    /// Plan how to make `term` TRUE in the relaxation. Adds the implied linear
    /// constraints for `Done`; returns `SplitExpr` for a disequality the caller
    /// must branch on; `Skip` for unhandled shapes.
    fn plan_assert_true(&mut self, term: TermId) -> AssertPlan {
        nixie_core::stack_guard!(AssertPlan::Done);
        let Some(n) = self.manager.get(term) else {
            return AssertPlan::Skip;
        };
        match &n.kind {
            TermKind::True => AssertPlan::Done,
            TermKind::False => AssertPlan::Infeasible,
            TermKind::Not(x) => self.plan_assert_false(*x),
            TermKind::And(xs) => {
                for &x in xs {
                    match self.plan_assert_true(x) {
                        AssertPlan::Done => {}
                        other => return other,
                    }
                }
                AssertPlan::Done
            }
            // A disjunction is satisfied by any disjunct: the caller splits.
            // (Reaching this case inside a forced conjunction was the hole
            // that dead-ended the VeryMax `(and … (or A B) …)` shape.)
            TermKind::Or(xs) => AssertPlan::SplitAnyTrue(xs.to_vec()),
            // Arithmetic comparisons: translate lhs − rhs and bound it.
            TermKind::Le(a, b) => self.assert_cmp(*a, *b, CmpDir::Le),
            TermKind::Ge(a, b) => self.assert_cmp(*a, *b, CmpDir::Ge),
            TermKind::Lt(a, b) => self.assert_cmp(*a, *b, CmpDir::Lt),
            TermKind::Gt(a, b) => self.assert_cmp(*a, *b, CmpDir::Gt),
            TermKind::Eq(a, b) => {
                if Self::term_is_bool(self.manager, *a) {
                    // Constant-sided Boolean equalities fold to the other
                    // side (VeryMax spur interface: `(= true (and …))`):
                    // `(= true φ)` ≡ φ and `(= false φ)` ≡ ¬φ at this
                    // polarity. A general Boolean equality between two
                    // non-constant formulas stays `Skip` (honest gap – it
                    // needs a two-polarity split with no linear plan).
                    match (
                        self.manager.get(*a).map(|t| &t.kind),
                        self.manager.get(*b).map(|t| &t.kind),
                    ) {
                        (Some(TermKind::True), _) => self.plan_assert_true(*b),
                        (_, Some(TermKind::True)) => self.plan_assert_true(*a),
                        (Some(TermKind::False), _) => self.plan_assert_false(*b),
                        (_, Some(TermKind::False)) => self.plan_assert_false(*a),
                        _ => AssertPlan::Skip,
                    }
                } else {
                    self.assert_cmp(*a, *b, CmpDir::Eq)
                }
            }
            _ => AssertPlan::Skip,
        }
    }

    /// Plan how to make `term` FALSE in the relaxation (the polarity under
    /// `not`). Mirrors [`Self::plan_assert_true`] with negated comparisons;
    /// a negated equality becomes a disequality split.
    fn plan_assert_false(&mut self, term: TermId) -> AssertPlan {
        nixie_core::stack_guard!(AssertPlan::Done);
        let Some(n) = self.manager.get(term) else {
            return AssertPlan::Skip;
        };
        match &n.kind {
            TermKind::True => AssertPlan::Infeasible,
            TermKind::False => AssertPlan::Done,
            TermKind::Not(x) => self.plan_assert_true(*x),
            // ¬(∧ xs) = ∨(¬ xs): a *disjunction* of negated children – the
            // caller case-splits on which child becomes false
            // ([`AssertPlan::SplitAnyFalse`]).
            TermKind::And(xs) => AssertPlan::SplitAnyFalse(xs.to_vec()),
            // ¬(∨ xs) = ∧(¬ xs): assert every disjunct false.
            TermKind::Or(xs) => {
                for &x in xs {
                    match self.plan_assert_false(x) {
                        AssertPlan::Done => {}
                        other => return other,
                    }
                }
                AssertPlan::Done
            }
            TermKind::Le(a, b) => self.assert_cmp(*a, *b, CmpDir::Gt),
            TermKind::Ge(a, b) => self.assert_cmp(*a, *b, CmpDir::Lt),
            TermKind::Lt(a, b) => self.assert_cmp(*a, *b, CmpDir::Ge),
            TermKind::Gt(a, b) => self.assert_cmp(*a, *b, CmpDir::Le),
            TermKind::Eq(a, b) => {
                if Self::term_is_bool(self.manager, *a) {
                    // Constant-sided Boolean equality, negative polarity:
                    // falsifying `(= true φ)` means falsifying `φ`, and
                    // falsifying `(= false φ)` means satisfying `φ`.
                    match (
                        self.manager.get(*a).map(|t| &t.kind),
                        self.manager.get(*b).map(|t| &t.kind),
                    ) {
                        (Some(TermKind::True), _) => self.plan_assert_false(*b),
                        (_, Some(TermKind::True)) => self.plan_assert_false(*a),
                        (Some(TermKind::False), _) => self.plan_assert_true(*b),
                        (_, Some(TermKind::False)) => self.plan_assert_true(*a),
                        _ => AssertPlan::Skip,
                    }
                } else {
                    // a ≠ b  ⇒  (a−b) ≠ 0  ⇒  split ≤ −1 | ≥ +1
                    match self.diff_expr(*a, *b) {
                        Some(e) => AssertPlan::SplitExpr(e),
                        None => AssertPlan::Skip,
                    }
                }
            }
            _ => AssertPlan::Skip,
        }
    }

    /// Whether a term is Boolean-sorted (so its equality is a Boolean, not
    /// arithmetic, equality – handled by substitution, not the relaxation).
    fn term_is_bool(manager: &TermManager, t: TermId) -> bool {
        manager
            .get(t)
            .is_some_and(|n| n.sort == manager.sorts.bool_sort)
    }

    /// Translate `a − b` to a `LinExpr`, or `None` if not linearizable.
    fn diff_expr(&mut self, a: TermId, b: TermId) -> Option<LinExpr> {
        let mut e = self.translate(a)?;
        let r = self.translate(b)?;
        add_expr_scaled(&mut e, &r, Rational64::from_integer(-1))?;
        Some(e)
    }

    /// Assert `a (cmp) b` into the relaxation as `Done`, where the comparison
    /// direction is what must hold. Integer-strict semantics: `Lt` ⇒ `a−b ≤ −1`,
    /// `Gt` ⇒ `a−b ≥ +1` (valid because every variable is integer-sorted).
    fn assert_cmp(&mut self, a: TermId, b: TermId, dir: CmpDir) -> AssertPlan {
        let Some(mut e) = self.diff_expr(a, b) else {
            return AssertPlan::Skip;
        };
        match dir {
            CmpDir::Le => self.simplex.add_le(e, REASON),
            CmpDir::Ge => self.simplex.add_ge(e, REASON),
            CmpDir::Eq => self.simplex.add_eq(e, REASON),
            CmpDir::Lt => {
                // a < b  ⇒  a − b ≤ −1  ⇒  (a − b) + 1 ≤ 0
                e.add_constant(Rational64::from_integer(1));
                self.simplex.add_le(e, REASON);
            }
            CmpDir::Gt => {
                // a > b  ⇒  a − b ≥ +1  ⇒  (a − b) − 1 ≥ 0
                e.add_constant(Rational64::from_integer(-1));
                self.simplex.add_ge(e, REASON);
            }
        }
        AssertPlan::Done
    }

    /// Round the Simplex model to integers, run a bounded monomial-repair
    /// fixpoint, and concretely verify the full formula. Returns a witness
    /// iff verification succeeds.
    fn repair_and_verify(
        &self,
        assertions: &[TermId],
        manager: &TermManager,
    ) -> Option<HashMap<TermId, BigInt>> {
        let mut env: HashMap<TermId, BigInt> = HashMap::new();
        for v in &self.int_vars {
            let r = self.simplex.value(self.var[v]);
            let rounded = if r.is_integer() {
                r64_to_big(r)
            } else {
                r64_to_big(r64::floor(r))
            };
            env.insert(*v, rounded);
        }
        if self.concrete_sat(&env, assertions, manager) {
            return Some(env);
        }
        for _ in 0..MAX_REPAIR_ITERS {
            if !self.repair_step(&mut env) {
                break;
            }
            if self.concrete_sat(&env, assertions, manager) {
                return Some(env);
            }
        }
        None
    }

    fn concrete_sat(
        &self,
        env: &HashMap<TermId, BigInt>,
        assertions: &[TermId],
        manager: &TermManager,
    ) -> bool {
        let arrays: HashMap<TermId, ArrayInterp> = HashMap::new();
        // One copy of the environment for every assertion (it does not
        // change during the check); the per-term copy was paid once per
        // assertion (issue #75).
        let shared = shared_interpretation(assertions, manager, &arrays, env);
        for &a in assertions {
            let holds = match &shared {
                Some(interp) => eval_bool_under(a, manager, interp),
                None => eval_bool(a, manager, &arrays, env),
            };
            if !holds.unwrap_or(false) {
                return false;
            }
        }
        true
    }

    /// Equality-based model repair (z3 `theory_arith` style): for each
    /// violated equality conjunct `lhs = rhs`, view the polynomial as linear in
    /// one of its variables and solve for that variable (`v = -rest/coeff`),
    /// preferring an integer result. This is what lets a product equality such
    /// as `b9·a2 - a2 = 0` collapse to `b9 = 1` once `a2` is fixed.
    fn repair_step(&self, env: &mut HashMap<TermId, BigInt>) -> bool {
        let arrays: HashMap<TermId, ArrayInterp> = HashMap::new();
        // The environment is copied into the evaluator's interpretation
        // once for the whole scan: until the first repaired variable the
        // loop reads one unchanged `env`, and it returns at that repair, so
        // every atom of the scan reads the same interpretation.  Per-atom
        // copies made a scan of E atoms over V variables cost Θ(E·V) before
        // it changed one value (issue #75: 76 % of a product-equality
        // instance that then answered `unknown`).  Where an atom applies the
        // constant-array constructor the per-term build stays.
        let terms: Vec<TermId> = self.eq_atoms.iter().flat_map(|&(l, r)| [l, r]).collect();
        let shared = shared_interpretation(&terms, self.manager, &arrays, env);
        for &(lhs, rhs) in &self.eq_atoms {
            let (l, r) = match &shared {
                Some(interp) => (
                    eval_int_under(lhs, self.manager, interp),
                    eval_int_under(rhs, self.manager, interp),
                ),
                None => (
                    eval_int(lhs, self.manager, &arrays, env),
                    eval_int(rhs, self.manager, &arrays, env),
                ),
            };
            let (Some(l), Some(r)) = (l, r) else { continue };
            if l == r {
                continue; // equality already satisfied
            }
            // Try to solve `lhs - rhs = 0` for one variable, linearly.
            if let Some((v, new_val)) = solve_eq_for_var(lhs, rhs, self.manager, env) {
                env.insert(v, new_val);
                return true;
            }
        }
        false
    }

    /// In-tableau monomial value-repair (z3 `process_non_linear`, the
    /// repair-recheck-conflict loop). Under a fresh push scope, repeatedly
    /// round the integer factors and pin every monomial variable `m` whose
    /// relaxation value disagrees with `∏ value(factors)` to that product, then
    /// re-run Simplex. If every monomial becomes self-consistent, concretely
    /// verify and return a witness. If re-Simplex is infeasible, the current
    /// integer factor assignment is incompatible with `m = x·y` under the
    /// asserted atoms – return `None` so the caller branches away from it.
    /// Sound: a witness is returned only after [`Self::concrete_sat`]; `None`
    /// only declines to decide, so the worst a bug can do is miss a model.
    fn repair_monomials_via_simplex(
        &mut self,
        assertions: &[TermId],
        manager: &TermManager,
    ) -> Option<HashMap<TermId, BigInt>> {
        if self.mono_def.is_empty() {
            return None;
        }
        self.simplex.push();
        let outcome = self.mono_repair_loop(assertions, manager);
        self.simplex.pop();
        outcome
    }

    /// The bounded fixpoint body of [`Self::repair_monomials_via_simplex`],
    /// run under a push scope so every pin is undone by the caller's `pop`.
    fn mono_repair_loop(
        &mut self,
        assertions: &[TermId],
        manager: &TermManager,
    ) -> Option<HashMap<TermId, BigInt>> {
        for _ in 0..MAX_MONO_REPAIR_ITERS {
            let env = self.round_int_model();
            if self.concrete_sat(&env, assertions, manager) {
                return Some(env);
            }
            // Pin each monomial whose relaxation value ≠ ∏ factors to the
            // product of the current integer factor values.
            let mut pins: Vec<(VarId, Rational64)> = Vec::new();
            for &(mvar, ref factors) in &self.mono_def {
                let (prod_big, ok) = eval_product(factors, &env);
                if !ok {
                    continue;
                }
                let Some(prod) = big_to_r64(&prod_big) else {
                    continue;
                };
                if self.simplex.value(mvar) != prod {
                    pins.push((mvar, prod));
                }
            }
            if pins.is_empty() {
                // Every monomial is consistent with the integer factors, yet the
                // concrete check failed (a strict inequality or a linear
                // constraint the rounding broke). No further tableau repair can
                // help – hand back to branching.
                return None;
            }
            for (mvar, prod) in &pins {
                self.simplex.set_lower(*mvar, *prod, REASON);
                self.simplex.set_upper(*mvar, *prod, REASON);
            }
            if self.simplex.check().is_err() {
                // Infeasible: the integer factor assignment is incompatible
                // with `m = x·y` under the linear constraints – a real
                // conflict the relaxation alone could never surface.
                return None;
            }
            // Feasible: the monomials are now honest at the pins. Loop to
            // re-round the moved factor model and re-check consistency.
        }
        None
    }

    /// Round the current Simplex rational model of the integer variables to a
    /// `BigInt` environment (floor on non-integrals), matching
    /// [`Self::repair_and_verify`]'s rounding so both paths explore the same
    /// integer candidates.
    fn round_int_model(&self) -> HashMap<TermId, BigInt> {
        let mut env: HashMap<TermId, BigInt> = HashMap::new();
        for v in &self.int_vars {
            let r = self.simplex.value(self.var[v]);
            let rounded = if r.is_integer() {
                r64_to_big(r)
            } else {
                r64_to_big(r64::floor(r))
            };
            env.insert(*v, rounded);
        }
        env
    }

    /// Pick the next branch-and-bound decision (z3 `find_nl_var_for_branching` /
    /// `branch_nl_int_var`): split a non-integral integer var (preferably a
    /// monomial factor) floor/ceil; if all are integral, exclude the value of
    /// an inconsistent monomial's factor so an all-integral-but-monomially-
    /// wrong model does not dead-end the search.
    fn pick_branch(&self) -> Option<Branch> {
        let mono_var_ids: HashSet<TermId> = self
            .mono_def
            .iter()
            .flat_map(|(_, f)| f.iter().map(|(v, _)| *v))
            .collect();
        let mut mono_nonint: Option<TermId> = None;
        let mut any_nonint: Option<TermId> = None;
        for &v in &self.int_vars {
            let val = self.simplex.value(self.var[&v]);
            if val.is_integer() {
                continue;
            }
            if mono_var_ids.contains(&v) && mono_nonint.is_none() {
                mono_nonint = Some(v);
            }
            if any_nonint.is_none() {
                any_nonint = Some(v);
            }
        }
        if let Some(v) = mono_nonint.or(any_nonint) {
            let val = self.simplex.value(self.var[&v]);
            return Some(Branch::FloorCeil {
                var: v,
                floor: r64::floor(val),
                ceil: r64::ceil(val),
            });
        }
        // All integer variables are integral, yet the concrete check fails and
        // (typically) some monomial is inconsistent (`m ≠ ∏ factors`). Branch
        // on a factor of an inconsistent monomial by excluding its current
        // value (`v ≤ k−1` | `v ≥ k+1`) – z3's `branch_nl_int_var` shape.
        // Prefer the bounded factor with the smallest range (shallowest tree),
        // but fall back to an unbounded factor: many VeryMax models are only
        // reachable by excluding a variable that is unbounded in the relaxation.
        // (Unbounded exclusion can ascend on UNSAT instances, so the search runs
        // on a large-stack worker thread and is bounded by `MAX_BB_NODES`.)
        let env = self.round_int_model();
        // (var, current value, range if bounded)
        let mut best: Option<(TermId, Rational64, Option<Rational64>)> = None;
        for (_, factors) in &self.mono_def {
            let (prod_big, ok) = eval_product(factors, &env);
            if !ok {
                continue;
            }
            let Some(prod) = big_to_r64(&prod_big) else {
                continue;
            };
            let mvar = self.mono.get(factors).copied();
            let Some(mvar) = mvar else { continue };
            if self.simplex.value(mvar) == prod {
                continue; // monomial already consistent
            }
            for &(fvar, _p) in factors {
                let vid = match self.var.get(&fvar) {
                    Some(&vid) => vid,
                    None => continue,
                };
                let fval = self.simplex.value(vid);
                // Range over the NARROW parts only: a wide bound makes the
                // range unreadable here (the branch heuristic then treats
                // the variable as unbounded – a heuristic choice, never a
                // verdict).
                let range = match (self.simplex.get_lower(vid), self.simplex.get_upper(vid)) {
                    (Some(lo), Some(hi)) => lo
                        .value
                        .narrow()
                        .and_then(|l| hi.value.narrow().map(|h| (h.real, l.real)))
                        .and_then(|(h, l)| checked_sub_r64(h, l)),
                    _ => None,
                };
                let take = match (&best, range) {
                    (None, _) => true,
                    (Some((_, _, Some(br))), Some(r)) => r < *br,
                    (Some((_, _, None)), Some(_)) => true,
                    (_, None) => best.is_none(),
                };
                if take {
                    best = Some((fvar, fval, range));
                }
            }
        }
        let (var, value, _) = best?;
        Some(Branch::Exclude { var, value })
    }
}

/// `acc + scale · other`, or `None` when a coefficient or the constant leaves
/// the 64-bit rationals.  Every caller returns an `Option` and takes `None` as
/// "no relaxation of this atom", the honest `unknown`; the unchecked addition
/// overflowed instead (a left side near `i64::MIN` against a right side near
/// `i64::MAX`: the larger family of the near-limit crashes, see
/// `studies/2026-12-25-near-limit-constants.md`).
fn add_expr_scaled(acc: &mut LinExpr, other: &LinExpr, scale: Rational64) -> Option<()> {
    for &(v, c) in &other.terms {
        let scaled = checked_mul_r64(c, scale)?;
        match acc.terms.iter_mut().find(|(w, _)| *w == v) {
            Some(slot) => slot.1 = checked_add_r64(slot.1, scaled)?,
            None => acc.terms.push((v, scaled)),
        }
    }
    acc.terms.retain(|(_, c)| !c.is_zero());
    let scaled = checked_mul_r64(other.constant, scale)?;
    acc.constant = checked_add_r64(acc.constant, scaled)?;
    Some(())
}

const ENUM_BUDGET: u64 = 1_000_000;

/// Derive tight integer lower/upper bounds for `var` from unit comparison
/// conjuncts of the shape `var OP const` / `const OP var`.
fn unit_bounds_for_var(
    var: TermId,
    atoms: &[(TermId, TermId, Cmp)],
    manager: &TermManager,
) -> (Option<i64>, Option<i64>) {
    let mut lo: Option<i64> = None;
    let mut hi: Option<i64> = None;
    let is_var = |t: TermId| {
        manager
            .get(t)
            .is_some_and(|n| matches!(n.kind, TermKind::Var(_)) && t == var)
    };
    let const_of = |t: TermId| -> Option<i64> {
        manager.get(t).and_then(|n| match &n.kind {
            TermKind::IntConst(k) => k.to_i64(),
            _ => None,
        })
    };
    for &(lhs, rhs, cmp) in atoms {
        let (lv, lc, rv, rc) = (is_var(lhs), const_of(lhs), is_var(rhs), const_of(rhs));
        match (cmp, lv, rv, lc, rc) {
            // var ≥ c  (or var > c → var ≥ c+1)
            (Cmp::Ge, true, false, _, Some(c)) => lo = Some(lo.map_or(c, |x| x.max(c))),
            // c ≤ var  ⇔ var ≥ c  comes in as (Le, lhs=c, rhs=var)
            (Cmp::Le, false, true, Some(c), _) => lo = Some(lo.map_or(c, |x| x.max(c))),
            // var ≤ c
            (Cmp::Le, true, false, _, Some(c)) => hi = Some(hi.map_or(c, |x| x.min(c))),
            // c ≥ var  ⇔ var ≤ c  comes in as (Ge, lhs=c, rhs=var)
            (Cmp::Ge, false, true, Some(c), _) => hi = Some(hi.map_or(c, |x| x.min(c))),
            // var = c
            (Cmp::Eq, true, false, _, Some(c)) => {
                lo = Some(lo.map_or(c, |x| x.max(c)));
                hi = Some(hi.map_or(c, |x| x.min(c)));
            }
            (Cmp::Eq, false, true, Some(c), _) => {
                lo = Some(lo.map_or(c, |x| x.max(c)));
                hi = Some(hi.map_or(c, |x| x.min(c)));
            }
            _ => {}
        }
    }
    (lo, hi)
}

/// Enumerate a bounded integer box and return the first assignment that
/// satisfies the full assertion set (concretely verified). Returns `None` if
/// the box is too large or contains no model. The box width for unbounded
/// variables is chosen *adaptively* so the total cartesian product fits
/// `ENUM_BUDGET`: `width = floor((budget / tight_product) ^ (1/n_unbound))`.
/// This makes the search scale with variable count (small-n instances get a
/// wide box, large-n ones a narrow one) instead of a fixed width that either
/// skips large-n instances or starves small-n ones.
fn bounded_concrete_search(
    int_vars: &[TermId],
    atom_conjuncts: &[(TermId, TermId, Cmp)],
    assertions: &[TermId],
    manager: &TermManager,
    center: Option<&HashMap<TermId, i64>>,
) -> Option<HashMap<TermId, BigInt>> {
    // Per-variable tight bounds from unit comparison conjuncts.
    let mut tight: Vec<(TermId, i64, Option<i64>)> = Vec::with_capacity(int_vars.len());
    let mut tight_product: u64 = 1;
    for &v in int_vars {
        let (lo, hi) = unit_bounds_for_var(v, atom_conjuncts, manager);
        let lo = lo.unwrap_or_else(|| center.and_then(|c| c.get(&v).copied()).unwrap_or(0));
        if let Some(hi) = hi {
            if hi < lo {
                return None; // contradictory unit bounds
            }
            // `hi >= lo` here; the span saturates rather than wrapping at the
            // limits of the type.
            tight_product = tight_product.saturating_mul(
                u64::try_from(hi.saturating_sub(lo).saturating_add(1)).unwrap_or(u64::MAX),
            );
            if tight_product > ENUM_BUDGET {
                return None;
            }
            tight.push((v, lo, Some(hi)));
        } else {
            tight.push((v, lo, None));
        }
    }
    if tight.is_empty() {
        return None;
    }
    // Adaptive width for the unbounded variables.
    let n_unbound = tight.iter().filter(|(_, _, h)| h.is_none()).count() as u64;
    let width = if n_unbound == 0 {
        1u64
    } else {
        let remaining = (ENUM_BUDGET / tight_product.max(1)) as f64;
        let mut w = (remaining.powf(1.0 / n_unbound as f64)).floor() as u64;
        // Guard against f64 rounding: shrink until the product fits.
        while w > 1
            && w.saturating_pow(n_unbound as u32)
                .saturating_mul(tight_product)
                > ENUM_BUDGET
        {
            w -= 1;
        }
        w.max(1)
    };
    // Build the final domains.  Unbounded variables are centred on the
    // relaxation's (rounded) solution rather than their lower bound: small
    // industrial models cluster near the linear optimum, and the origin box
    // can never see negative-valued witnesses (observed on VeryMax
    // `slayer-3-new`, whose model lives at −8..8).
    let mut domains: Vec<(TermId, i64, i64)> = Vec::with_capacity(tight.len());
    for (v, lo, h) in tight {
        let hi = match h {
            Some(hi) => hi,
            None => {
                let half = ((width as i64) - 1) / 2;
                let c = center.and_then(|m| m.get(&v).copied()).unwrap_or(lo);
                // A window that runs off either end of the type is no window:
                // decline the enumeration rather than wrap.
                let lo = c.checked_sub(half)?;
                lo.checked_add(width as i64)?.checked_sub(1)?
            }
        };
        domains.push((v, lo, hi));
    }
    let mut idx: Vec<i64> = domains.iter().map(|(_, lo, _)| *lo).collect();
    loop {
        let env: HashMap<TermId, BigInt> = domains
            .iter()
            .zip(idx.iter())
            .map(|((v, _, _), &val)| (*v, BigInt::from(val)))
            .collect();
        if eval_assertions_true(assertions, manager, &env) {
            return Some(env);
        }
        // odometer increment
        let mut pos = 0;
        loop {
            if pos >= domains.len() {
                return None;
            }
            idx[pos] += 1;
            if idx[pos] <= domains[pos].2 {
                break;
            }
            idx[pos] = domains[pos].1;
            pos += 1;
        }
    }
}

fn eval_product(factors: &MonoKey, env: &HashMap<TermId, BigInt>) -> (BigInt, bool) {
    let mut product = BigInt::from(1);
    for &(v, p) in factors {
        let Some(val) = env.get(&v) else {
            return (BigInt::zero(), false);
        };
        let mut acc = BigInt::from(1);
        for _ in 0..p {
            acc *= val;
        }
        product *= &acc;
    }
    (product, true)
}

/// Solve the equality `lhs = rhs` for one variable under `env`, returning
/// `(var, new_value)` when the polynomial is linear in some variable `var`
/// with a nonzero (evaluated) coefficient and the solution `-rest/coeff` is an
/// integer. This is the model-repair step that collapses product equalities
/// such as `b9·a2 - a2 = 0` to `b9 = 1` once `a2` is fixed.
fn solve_eq_for_var(
    lhs: TermId,
    rhs: TermId,
    manager: &TermManager,
    env: &HashMap<TermId, BigInt>,
) -> Option<(TermId, BigInt)> {
    let mut terms: Vec<(BigInt, MonoKey)> = Vec::new();
    collect_terms(lhs, BigInt::from(1), manager, &mut terms);
    collect_terms(rhs, BigInt::from(-1), manager, &mut terms);
    // Merge like monomials.
    terms = merge_like(terms);
    // Variables appearing.
    let mut all_vars: HashSet<TermId> = HashSet::new();
    for (_, m) in &terms {
        for (v, _) in m {
            all_vars.insert(*v);
        }
    }
    for v in all_vars {
        // Reject if not linear in v (some term has v^≥2).
        let nonlinear = terms
            .iter()
            .any(|(_, m)| m.iter().any(|(u, p)| *u == v && *p >= 2));
        if nonlinear {
            continue;
        }
        // coeff_v = Σ (term.coeff · eval(mono without v)) over terms containing v^1
        // rest    = Σ (term.coeff · eval(mono))            over terms without v
        let mut coeff_v = BigInt::zero();
        let mut rest = BigInt::zero();
        let mut ok = true;
        for (c, m) in &terms {
            if m.iter().any(|(u, p)| *u == v && *p == 1) {
                let mut m_without: MonoKey = m.iter().filter(|(u, _)| *u != v).copied().collect();
                m_without.sort_by_key(|(t, _)| t.0);
                match eval_product(&m_without, env) {
                    (val, true) => coeff_v += c * &val,
                    _ => {
                        ok = false;
                        break;
                    }
                }
            } else {
                match eval_product(m, env) {
                    (val, true) => rest += c * &val,
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if !ok || coeff_v.is_zero() {
            continue;
        }
        // v = -rest / coeff_v (exact integer division)
        let neg_rest = -rest;
        let q = &neg_rest / &coeff_v;
        let rem = &neg_rest - &(&q * &coeff_v);
        if rem.is_zero() {
            return Some((v, q));
        }
    }
    None
}

/// Flatten an arithmetic term into `(coefficient, monomial)` pairs with the
/// given overall sign. `Mul` of multi-term factors expands via the cartesian
/// product. Non-polynomial sub-terms are silently dropped (the caller treats a
/// missing variable solution as "no repair").
fn collect_terms(
    term: TermId,
    sign: BigInt,
    manager: &TermManager,
    out: &mut Vec<(BigInt, MonoKey)>,
) {
    nixie_core::stack_guard!();
    let Some(n) = manager.get(term) else {
        return;
    };
    match &n.kind {
        TermKind::IntConst(k) => out.push((sign * k, Vec::new())),
        TermKind::Var(_) => out.push((sign, vec![(term, 1)])),
        TermKind::Neg(x) => collect_terms(*x, -sign, manager, out),
        TermKind::Add(args) => {
            for &a in args {
                collect_terms(a, sign.clone(), manager, out);
            }
        }
        TermKind::Sub(a, b) => {
            collect_terms(*a, sign.clone(), manager, out);
            collect_terms(*b, -sign, manager, out);
        }
        TermKind::Mul(args) => {
            // Start with the single constant term 1, then multiply in each factor.
            let mut acc: Vec<(BigInt, MonoKey)> = vec![(sign, Vec::new())];
            for &a in args {
                let mut factor_terms: Vec<(BigInt, MonoKey)> = Vec::new();
                collect_terms(a, BigInt::from(1), manager, &mut factor_terms);
                if factor_terms.is_empty() {
                    return; // non-polynomial factor → drop
                }
                let mut next: Vec<(BigInt, MonoKey)> = Vec::new();
                for (c1, m1) in &acc {
                    for (c2, m2) in &factor_terms {
                        let mut m: MonoKey = m1.iter().chain(m2.iter()).copied().collect();
                        // combine powers of the same variable
                        m.sort_by_key(|(t, _)| t.0);
                        let mut merged: MonoKey = Vec::new();
                        for (t, p) in m {
                            if let Some(last) = merged.last_mut()
                                && last.0 == t
                            {
                                last.1 += p;
                                continue;
                            }
                            merged.push((t, p));
                        }
                        next.push((c1 * c2, merged));
                    }
                }
                acc = next;
            }
            out.extend(acc);
        }
        _ => {}
    }
}

fn merge_like(terms: Vec<(BigInt, MonoKey)>) -> Vec<(BigInt, MonoKey)> {
    let mut map: BTreeMap<MonoKey, BigInt> = BTreeMap::new();
    for (c, mut m) in terms {
        m.sort_by_key(|(t, _)| t.0);
        *map.entry(m).or_insert_with(BigInt::zero) += c;
    }
    map.into_iter()
        .map(|(m, c)| (c, m))
        .filter(|(c, _)| !c.is_zero())
        .collect()
}

fn big_to_r64(b: &BigInt) -> Option<Rational64> {
    Some(Rational64::from_integer(b.to_i64()?))
}

fn r64_to_big(r: Rational64) -> BigInt {
    BigInt::from(*r.numer())
}

// Re-exports used by the public signature live in crate::nlsat; nothing else
// needs to leave this module.
