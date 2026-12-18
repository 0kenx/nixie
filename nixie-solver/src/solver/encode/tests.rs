//! Regression tests for [`super::skolem_candidates`]'s Skolem-candidate walk.
//!
//! Covers two changes to `collect_skolem_candidates_rec`:
//!
//! 1. The conversion from native recursion to an explicit worklist (so a
//!    pathologically deep term hits a graceful, bounded-native-stack loop
//!    instead of a fatal stack overflow no `Result` can report).
//! 2. Making the walk's `match` **exhaustive over every `TermKind`**, with no
//!    `_` catch-all. Before this change the walk covered only `Apply`,
//!    `Forall`/`Exists`, `And`/`Or`, `Not`/`Neg`,
//!    `Implies`/`Eq`/`Lt`/`Le`/`Gt`/`Ge`/`Sub`/`Div`/`Mod`, `Add`/`Mul`,
//!    `Ite`, and `Select`/`Store`; every BitVector operation, every
//!    FloatingPoint operation, every String operation, `Distinct`, `Let`,
//!    `Match`, `Xor`, and the datatype constructor/tester/selector forms fell
//!    into a `_ => {}` catch-all and were silently never descended into. A
//!    Skolem application nested under any of those was therefore never found
//!    as an MBQI candidate.
//!
//! Split out as a child module of `encode` (rather than appended inline) so
//! that `encode.rs` -- already close to the workspace's 2000-line-per-file
//! ceiling -- does not have to absorb the new test bulk; see
//! `euf/solver/tests.rs` for the identical precedent (file `X.rs` + child
//! module `X/tests.rs`).
//!
//! Two different inspection mechanisms are used below, deliberately:
//!
//! * The `visited: FxHashSet<TermId>` set the caller threads through records
//!   exactly which terms the walk reached, independent of whether any of
//!   them looked like a Skolem application. This is what the *preservation*
//!   tests use, since they are about the shape of the traversal itself.
//! * `MBQIIntegration::extra_candidates_snapshot` (a `#[cfg(test)]`-gated
//!   accessor added alongside this change, since `extra_candidates` is
//!   private to a different module tree -- `mbqi::integration` -- that
//!   plain module-descendant visibility does not reach) reports the actual
//!   MBQI candidate pool `self.mbqi.add_candidate` populated. This is what
//!   the *newly covered family* tests use below, since they are about the
//!   real, end-to-end, observable behaviour change: does a Skolem
//!   application under a bitvector/floating-point/string/etc. operation
//!   actually reach the candidate pool now.
use super::*;

/// Depth `n`: `wrap(wrap(wrap(...wrap(leaf)...)))`, built with a plain
/// iterative loop -- never a recursive helper, which would overflow before
/// the walk under test even ran.
///
/// `TermManager::mk_apply` performs no simplification (unlike, say, `mk_not`
/// or `mk_and`, which fold double negation and flatten nested conjunctions
/// respectively and so cannot be used to build genuine deep *nesting*): each
/// level's argument is the unique previous level's `TermId`, so every `wrap`
/// application is content-distinct and hash-consing cannot collapse the
/// chain.
fn build_apply_chain(manager: &mut TermManager, depth: usize) -> TermId {
    let int_sort = manager.sorts.int_sort;
    let mut term = manager.mk_var("leaf", int_sort);
    for _ in 0..depth {
        term = manager.mk_apply("wrap", [term], int_sort);
    }
    term
}

/// The point of the whole exercise: an embedder calling Nixie from a worker
/// thread with a conventional ~1 MiB stack must get a normal return, not a
/// process abort.  The pinned stack here is an eighth of that, paired with an
/// eighth of the depth, which pins the same bytes-per-frame ratio.
///
/// A Rust stack overflow is not a panic -- it is a fatal runtime abort that
/// `catch_unwind` cannot intercept -- so the only way to assert on it is to
/// run on a thread whose stack size is pinned small and observe that the
/// thread returns at all. "Returned at all" is necessary but not sufficient:
/// asserting the exact `visited` size additionally rules out a silent
/// partial walk (the same "unhandled input silently dropped" failure mode
/// this whole audit targets), which a bare depth cap could have produced.
/// This exercises the `Apply` arm repeatedly; the exhaustive-match rewrite
/// does not change how any single arm behaves, only how many arms exist, so
/// this test's exact expected count is unaffected by that rewrite.
#[test]
fn skolem_candidate_walk_survives_a_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let mut solver = Solver::new();
            let mut manager = TermManager::new();
            let deepest = build_apply_chain(&mut manager, DEPTH);

            let mut visited = FxHashSet::default();
            solver.collect_skolem_candidates_rec(deepest, &manager, &mut visited);

            // DEPTH `wrap` applications plus the one `leaf` variable.
            assert_eq!(
                visited.len(),
                DEPTH + 1,
                "the walk must reach every level of a {DEPTH}-deep chain, not stop partway"
            );
        })
        .expect("spawning a 128 KiB-stack thread should succeed");

    handle
        .join()
        .expect("the skolem-candidate walk must return on 128 KiB instead of overflowing it");
}

// ========  ========
// Behaviour preservation: families already covered before this change.
// ========  ========

/// Shallow, hand-checkable formula exercising connectives already covered
/// before this change (`And`, `Eq`, `Forall`, `Apply`), pinning the exact
/// reached set to prove the exhaustive-match rewrite leaves their handling
/// unchanged.
///
/// Shape (all under one top-level `forall`):
/// ```text
/// forall z .
///   and(
///     eq(sk!0(x), y),        -- Eq is covered: descends into both sides
///     normal_fn(x),          -- Apply is covered, but name has no sk/skf prefix
///   )
/// ```
#[test]
fn skolem_candidate_walk_preserves_previously_covered_connectives() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);

    // Reached through `Eq`, itself reached through `And`, itself reached
    // through `Forall`'s body.
    let sk_apply = manager.mk_apply("\\nixie.sk!0", [x], int_sort);
    let eq_atom = manager.mk_eq(sk_apply, y);

    // Reached through `And` (Apply is covered), but its name does not start
    // with "sk"/"skf" and so must never be treated as a candidate.
    let normal_apply = manager.mk_apply("normal_fn", [x], int_sort);

    let and_term = manager.mk_and(vec![eq_atom, normal_apply]);
    let forall_term = manager.mk_forall(vec![("z", int_sort)], and_term);

    let mut visited = FxHashSet::default();
    solver.collect_skolem_candidates_rec(forall_term, &manager, &mut visited);

    // Reached: the quantifier, the conjunction, both operands of the
    // equality (including the Skolem application and its own argument `x`),
    // the plain equality-comparison target `y`, and the harmless `Apply`
    // together with *its* argument `x` (already visited, deduped by the
    // `visited` set -- not double-counted).
    for reached in [forall_term, and_term, eq_atom, sk_apply, x, y, normal_apply] {
        assert!(
            visited.contains(&reached),
            "expected the walk to reach {reached:?}"
        );
    }

    // Precisely which Apply terms in the reached set would be registered as
    // MBQI candidates (fname starting with "sk"/"skf"): exactly `sk_apply`,
    // not `normal_apply`.
    let sk_prefixed_applies: Vec<TermId> = visited
        .iter()
        .copied()
        .filter(|&id| {
            manager.get(id).is_some_and(|t| {
                matches!(&t.kind, TermKind::Apply { func, .. }
                    if { let n = manager.resolve_str(*func); nixie_core::reserved::is_reserved_tag(n, "sk") || nixie_core::reserved::is_reserved_tag(n, "skf") })
            })
        })
        .collect();
    assert_eq!(
        sk_prefixed_applies,
        vec![sk_apply],
        "exactly one sk-prefixed Apply must be reachable: sk_apply itself"
    );
}

/// Second behaviour-preservation test: exercises the previously-covered
/// connectives the test above does not touch (`Not`, `Or`, `Implies`, `Ite`,
/// `Lt`/`Le`/`Gt`/`Ge`, `Sub`/`Div`/`Mod`, `Add`/`Mul`, `Exists`), asserting
/// that a Skolem application nested deep beneath all of them is still found.
/// None of these arms' internal logic changed in the exhaustive-match
/// rewrite (they were copied over unchanged, just regrouped alongside the
/// newly added arms), and this test is the empirical check of that claim.
#[test]
fn skolem_candidate_walk_preserves_remaining_previously_covered_connectives() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let sk_apply = manager.mk_apply("\\nixie.sk!9", [x], int_sort);
    let one = manager.mk_int(1);

    let add_t = manager.mk_add(vec![sk_apply, one]); // Add
    let sub_t = manager.mk_sub(add_t, one); // Sub
    let mul_t = manager.mk_mul(vec![sub_t, one]); // Mul
    // Divisors 2 and 3: a constant ±1 divisor folds away at construction
    // (the builder's identity fold), so it can no longer produce the
    // Div/Mod nodes this walk-coverage test exists to exercise.
    let two = manager.mk_int(2);
    let three = manager.mk_int(3);
    let div_t = manager.mk_div(mul_t, two); // Div
    let mod_t = manager.mk_mod(div_t, three); // Mod

    let lt_t = manager.mk_lt(mod_t, one); // Lt
    let le_t = manager.mk_le(mod_t, one); // Le
    let gt_t = manager.mk_gt(mod_t, one); // Gt
    let ge_t = manager.mk_ge(mod_t, one); // Ge

    let ite_t = manager.mk_ite(lt_t, le_t, gt_t); // Ite (le_t != gt_t, so this is not folded away)
    let not_t = manager.mk_not(ge_t); // Not
    let or_t = manager.mk_or(vec![ite_t, not_t]); // Or
    let implies_t = manager.mk_implies(or_t, ite_t); // Implies

    let exists_t = manager.mk_exists(vec![("w", int_sort)], implies_t); // Exists

    solver.collect_skolem_candidates(exists_t, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(int_sort);
    assert!(
        candidates.contains(&sk_apply),
        "sk!9(x) nested under Add/Sub/Mul/Div/Mod/Lt/Le/Gt/Ge/Ite/Not/Or/Implies/Exists \
         must still be registered as an MBQI candidate after the exhaustive-match rewrite"
    );
}

// ========  ========
// Newly covered families: each was in the old `_ => {}` catch-all and so
// could never find a nested Skolem application before this change.
// ========  ========

/// Regression: every BitVector `TermKind` fell into the pre-fix `_ => {}`
/// catch-all -- this is the task's own motivating example, `(bvadd (sk!0 x)
/// y)`, generalized slightly to `BvUlt` so the Skolem application's operation
/// is directly the (already Bool-sorted) quantifier body, with no extra
/// wrapper connective needed.
#[test]
fn skolem_candidate_found_under_bitvector_operation() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);

    let x = manager.mk_var("x", bv8);
    let y = manager.mk_var("y", bv8);
    let sk_apply = manager.mk_apply("\\nixie.sk!0", [x], bv8);
    let body = manager.mk_bv_ult(sk_apply, y);
    let forall = manager.mk_forall(vec![("x", bv8)], body);

    solver.collect_skolem_candidates(forall, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(bv8);
    assert!(
        candidates.contains(&sk_apply),
        "sk!0(x) nested under BvUlt must be registered as an MBQI candidate \
         (pre-fix, BvUlt fell into `_ => {{}}` and this would have been missed)"
    );
}

/// Regression: every FloatingPoint `TermKind` fell into the pre-fix `_ =>
/// {}` catch-all. `FpLeq` is Bool-sorted already and (comparisons being
/// exact) needs no rounding-mode argument, so it is used directly as the
/// quantifier body.
#[test]
fn skolem_candidate_found_under_floating_point_operation() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53); // IEEE 754 binary64

    let x = manager.mk_var("x", fp_sort);
    let y = manager.mk_var("y", fp_sort);
    let sk_apply = manager.mk_apply("\\nixie.sk!7", [x], fp_sort);
    let body = manager.mk_fp_leq(sk_apply, y);
    let forall = manager.mk_forall(vec![("x", fp_sort)], body);

    solver.collect_skolem_candidates(forall, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(fp_sort);
    assert!(
        candidates.contains(&sk_apply),
        "sk!7(x) nested under FpLeq must be registered as an MBQI candidate \
         (pre-fix, FpLeq fell into `_ => {{}}` and this would have been missed)"
    );
}

/// Regression: every String `TermKind` fell into the pre-fix `_ => {}`
/// catch-all -- this is the task's own motivating example, `(str.++ (sk!1
/// x) y)`, generalized to `StrContains` so it is directly the (already
/// Bool-sorted) quantifier body.
#[test]
fn skolem_candidate_found_under_string_operation() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let string_sort = manager.sorts.string_sort();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", string_sort);
    let sk_apply = manager.mk_apply("\\nixie.sk!8", [x], string_sort);
    let body = manager.mk_str_contains(sk_apply, y);
    let forall = manager.mk_forall(vec![("x", int_sort)], body);

    solver.collect_skolem_candidates(forall, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(string_sort);
    assert!(
        candidates.contains(&sk_apply),
        "sk!8(x) nested under StrContains must be registered as an MBQI candidate \
         (pre-fix, StrContains fell into `_ => {{}}` and this would have been missed)"
    );
}

/// Regression: `TermKind::Distinct` fell into the pre-fix `_ => {}`
/// catch-all -- this is exactly the task's own motivating example,
/// `(distinct (sk!1 x) y)`.
#[test]
fn skolem_candidate_found_under_distinct() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let sk_apply = manager.mk_apply("\\nixie.sk!1", [x], int_sort);
    let distinct_term = manager.mk_distinct(vec![sk_apply, y]);
    let forall = manager.mk_forall(vec![("x", int_sort)], distinct_term);

    solver.collect_skolem_candidates(forall, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(int_sort);
    assert!(
        candidates.contains(&sk_apply),
        "sk!1(x) nested under Distinct must be registered as an MBQI candidate \
         (pre-fix, Distinct fell into `_ => {{}}` and this would have been missed)"
    );
}

/// Regression: `TermKind::Let` fell into the pre-fix `_ => {}` catch-all --
/// this is exactly the task's own motivating example, `(let ((a (sk!2 x)))
/// ...)`. The Skolem application sits in the *bound value* position; the
/// walk must descend into bound values, not just the body.
#[test]
fn skolem_candidate_found_under_let_binding() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let sk_apply = manager.mk_apply("\\nixie.sk!2", [x], int_sort);
    let let_body = manager.mk_true();
    let let_term = manager.mk_let(vec![("a", sk_apply)], let_body);
    let forall = manager.mk_forall(vec![("x", int_sort)], let_term);

    solver.collect_skolem_candidates(forall, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(int_sort);
    assert!(
        candidates.contains(&sk_apply),
        "sk!2(x) bound in a Let must be registered as an MBQI candidate \
         (pre-fix, Let fell into `_ => {{}}` and this would have been missed)"
    );
}

/// Regression: `TermKind::Match` fell into the pre-fix `_ => {}` catch-all.
///
/// There is no `mk_match` smart constructor in `nixie-core`, and `MatchCase`
/// is not part of its public API surface (it is not re-exported from
/// `nixie_core::ast`, and the module that defines it is private) -- so from
/// this crate a `Match` term can only be built via the public `intern_term`
/// escape hatch, and only with an *empty* case list: `SmallVec::new()`
/// infers its element type from the field it is assigned to, so it never
/// needs to name `MatchCase` at all, unlike constructing an actual
/// `MatchCase` value would. This still genuinely exercises the arm's
/// traversal of `scrutinee` -- the position the Skolem application is placed
/// in below -- and is a real, executable proof for that half of the arm;
/// the other half (pushing each case's body) is exercised only by this
/// match having to compile exhaustively and by code review, not by a
/// runtime assertion here, because building a non-empty case list is not
/// possible from outside `nixie-core` without changing that crate.
#[test]
fn skolem_candidate_found_under_match_scrutinee() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", int_sort);
    let sk_apply = manager.mk_apply("\\nixie.sk!5", [x], int_sort);
    let match_term = manager.intern_term(
        TermKind::Match {
            scrutinee: sk_apply,
            cases: SmallVec::new(),
        },
        bool_sort,
    );
    let forall = manager.mk_forall(vec![("x", int_sort)], match_term);

    solver.collect_skolem_candidates(forall, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(int_sort);
    assert!(
        candidates.contains(&sk_apply),
        "sk!5(x) used as a Match scrutinee must be registered as an MBQI candidate \
         (pre-fix, Match fell into `_ => {{}}` and this would have been missed)"
    );
}

/// Regression: `TermKind::Xor` fell into the pre-fix `_ => {}` catch-all.
#[test]
fn skolem_candidate_found_under_xor() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", bool_sort);
    let y = manager.mk_var("y", bool_sort);
    let sk_apply = manager.mk_apply("\\nixie.sk!6", [x], bool_sort);
    let xor_term = manager.mk_xor(sk_apply, y);
    let forall = manager.mk_forall(vec![("x", bool_sort)], xor_term);

    solver.collect_skolem_candidates(forall, &manager);

    let candidates = solver.mbqi.extra_candidates_snapshot(bool_sort);
    assert!(
        candidates.contains(&sk_apply),
        "sk!6(x) nested under Xor must be registered as an MBQI candidate \
         (pre-fix, Xor fell into `_ => {{}}` and this would have been missed)"
    );
}

// ========  ========
// Tseitin-encoder hardening: memoisation (`Solver::encoded_terms`),
// iterative `extract_linear_terms`, iterative arith-split walks, and the
// depth-cap stack-budget measurement.
// ========  ========

use super::super::SolverResult;
use num_rational::Rational64;
use num_traits::Zero;

/// Depth `n` chain of implications `b_n => (b_{n-1} => (... => b_0))`, built
/// iteratively.  `mk_implies` folds only constant operands, so every level of
/// this chain is a distinct interned node and genuine nesting survives (the
/// n-ary `mk_and`/`mk_or` builders flatten nested conjunctions/disjunctions
/// and cannot be used here).
fn build_implies_chain(manager: &mut TermManager, depth: usize) -> TermId {
    let bool_sort = manager.sorts.bool_sort;
    let mut term = manager.mk_var("b0", bool_sort);
    for i in 1..=depth {
        let v = manager.mk_var(&format!("b{i}"), bool_sort);
        term = manager.mk_implies(v, term);
    }
    term
}

/// Doubling DAG: level `i+1` references level `i` **twice**, alternating
/// `And`/`Or` so the flattening `mk_and`/`mk_or` builders never merge a level
/// into its parent (they flatten only same-kind children; neither dedupes a
/// repeated argument).  `levels` levels give `levels` interned nodes but
/// `2^levels` root-to-leaf paths.
fn build_doubling_dag(manager: &mut TermManager, levels: usize) -> TermId {
    let bool_sort = manager.sorts.bool_sort;
    let mut term = manager.mk_var("leaf", bool_sort);
    for i in 0..levels {
        term = if i % 2 == 0 {
            manager.mk_and([term, term])
        } else {
            manager.mk_or([term, term])
        };
    }
    term
}

/// The memo must make the encoder visit each DAG *node* once, not each
/// *path*: 60 doubling levels are `2^60` paths, so this test finishing at all
/// (in milliseconds, with a clause count linear in the node count) is the
/// proof that shared sub-terms are no longer re-encoded.  Before the memo the
/// encoder hung at roughly depth 40 while emitting `2^n` duplicate clauses;
/// the assert-time `term_exceeds_encode_depth` pre-check cannot catch this
/// input because it measures *depth* (60 here) and prunes shared nodes.
#[test]
fn tseitin_memo_encodes_each_doubling_dag_node_once() {
    const LEVELS: usize = 60;

    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let root = build_doubling_dag(&mut manager, LEVELS);

    let lit = solver.encode(root, &mut manager);
    let clauses_after_first = solver.sat.num_clauses();

    // Every And/Or node emits at most 1 + arity clauses (both implication
    // directions at `Polarity::Both`); arity is 2 throughout, the leaf emits
    // none.  Anything superlinear in LEVELS means a node was re-encoded.
    assert!(
        clauses_after_first <= 4 * LEVELS + 8,
        "clause count must be linear in DAG nodes, got {clauses_after_first} \
         for {LEVELS} levels (exponential re-encoding?)"
    );

    // A second encode of the same root is a pure memo hit: the identical
    // literal comes back and no clause is re-emitted.
    let lit_again = solver.encode(root, &mut manager);
    assert_eq!(lit, lit_again, "memo hit must return the original literal");
    assert_eq!(
        solver.sat.num_clauses(),
        clauses_after_first,
        "a memo hit must not re-emit clauses"
    );
}

/// Stack-budget measurement for the recursive Tseitin encoder (the one
/// recursive pass that legitimately keeps its depth cap, because the cap
/// reports through a real error channel: `encode_depth_exceeded` →
/// `Unknown`).
///
/// A chain exactly [`super::super::ENCODE_DEPTH_LIMIT`] deep passes the
/// pre-check, so `encode_depth` recurses to the full cap.  Running it on a
/// 1 MiB thread proves the cap fires *before* the native stack dies on the
/// smallest stack an embedder plausibly hands us – at the cap's value at the
/// time of writing, measured at `opt-level = 1` (this workspace's dev
/// profile), the whole at-cap descent fits with headroom; see the constant's
/// doc comment for the measured numbers.
///
/// This is the one deep-nesting test in the crate whose stack must **not** be
/// scaled down with the others: it exercises a *deliberately recursive* pass
/// at a fixed depth (512, set by the production constant, not by a stack
/// ratio), and the measured requirement is >= 384 KiB.  A 128 KiB stack would
/// turn a passing test into a process abort.
#[test]
fn encode_at_cap_depth_survives_a_one_mib_stack() {
    const STACK_SIZE: usize = 1 << 20; // 1 MiB

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let mut solver = Solver::new();
            let mut manager = TermManager::new();
            let depth = super::super::ENCODE_DEPTH_LIMIT as usize;
            let chain = build_implies_chain(&mut manager, depth);

            let lit = solver.encode(chain, &mut manager);
            let _ = lit;
            assert!(
                !solver.asserted.encode_depth_exceeded,
                "a chain exactly at the cap must encode completely (the guard \
                 is `depth > LIMIT`, and the pre-check already admitted it)"
            );
        })
        .expect("spawning a 1 MiB-stack thread should succeed");

    handle
        .join()
        .expect("an at-cap encode must return on a 1 MiB stack instead of overflowing it");
}

/// `extract_linear_terms` is reached with the *whole operand* of a shallow
/// comparison atom (`(< chain 0)` is depth 2 for the encoder but `DEPTH`
/// for the linear parser), and its frames used to stack on top of
/// `encode_depth`'s – so it must never recurse natively.  The deep `Sub`
/// chain doubles as a semantic pin: `((x - 1) - 1) - ...` must fold to
/// exactly `x - DEPTH`, proving the conversion did not perturb scales.
#[test]
fn extract_linear_terms_deep_sub_chain_on_a_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let solver = Solver::new();
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let one = manager.mk_int(1);
            let mut chain = x;
            for _ in 0..DEPTH {
                chain = manager.mk_sub(chain, one);
            }

            let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
            let mut constant = num_rational::BigRational::zero();
            let mut overflow = false;
            let ok = solver.extract_linear_terms(
                chain,
                Rational64::from_integer(1),
                &mut terms,
                &mut constant,
                &manager,
                &mut overflow,
            );

            assert_eq!(ok, Some(()), "a deep Sub chain is linear");
            assert_eq!(
                terms.as_slice(),
                &[(x, Rational64::from_integer(1))],
                "the chain contributes exactly x with coefficient 1"
            );
            assert_eq!(
                constant,
                num_rational::BigRational::from_integer(num_bigint::BigInt::from(-(DEPTH as i64))),
                "each of the {DEPTH} subtractions contributes -1"
            );
        })
        .expect("spawning a 128 KiB-stack thread should succeed");

    handle
        .join()
        .expect("extract_linear_terms must return on a 128 KiB stack instead of overflowing it");
}

/// Same, for the one arm that carries resume state: `Mul` factors are
/// evaluated into per-factor contexts, and `(...((x * 1) * 1)...) * 1`
/// nests one `MulFrame` per level.  `mk_mul` does not fold a unit factor and
/// does not flatten nested products, so the nesting is genuine.  Multiplying
/// by 1 keeps the pinned coefficient exact at any depth (a factor of 2 would
/// overflow `i64` long before the depth matters).
#[test]
fn extract_linear_terms_deep_nested_mul_on_a_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let solver = Solver::new();
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let one = manager.mk_int(1);
            let mut chain = x;
            for _ in 0..DEPTH {
                chain = manager.mk_mul([chain, one]);
            }

            let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
            let mut constant = num_rational::BigRational::zero();
            let mut overflow = false;
            let ok = solver.extract_linear_terms(
                chain,
                Rational64::from_integer(1),
                &mut terms,
                &mut constant,
                &manager,
                &mut overflow,
            );

            assert_eq!(ok, Some(()), "x multiplied by 1 at any depth is linear");
            assert_eq!(
                terms.as_slice(),
                &[(x, Rational64::from_integer(1))],
                "the nested unit products contribute exactly x"
            );
            assert!(constant.is_zero());
        })
        .expect("spawning a 128 KiB-stack thread should succeed");

    handle
        .join()
        .expect("nested-Mul extract_linear_terms must return on 128 KiB instead of overflowing it");
}

/// Behaviour pins for the iterative `extract_linear_terms`: exact
/// coefficient lists (including order – callers see the append order),
/// constant folding through `Mul`, and every nonlinear reject the recursive
/// version produced.
#[test]
fn extract_linear_terms_semantic_pins() {
    let solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let z = manager.mk_var("z", int_sort);

    let run = |manager: &TermManager, term: TermId| {
        let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
        let mut constant = num_rational::BigRational::zero();
        let mut overflow = false;
        let ok = solver.extract_linear_terms(
            term,
            Rational64::from_integer(1),
            &mut terms,
            &mut constant,
            manager,
            &mut overflow,
        );
        (ok, terms, constant)
    };

    // 2*x + (y - 1) - (-z)  ==>  [(x,2), (y,1), (z,1)], constant -1,
    // in exactly that (left-to-right) append order.
    let two = manager.mk_int(2);
    let one = manager.mk_int(1);
    let two_x = manager.mk_mul([two, x]);
    let y_minus_1 = manager.mk_sub(y, one);
    let neg_z = manager.mk_neg(z);
    let sum = manager.mk_add([two_x, y_minus_1]);
    let expr = manager.mk_sub(sum, neg_z);
    let (ok, terms, constant) = run(&manager, expr);
    assert_eq!(ok, Some(()));
    assert_eq!(
        terms.as_slice(),
        &[
            (x, Rational64::from_integer(2)),
            (y, Rational64::from_integer(1)),
            (z, Rational64::from_integer(1)),
        ],
        "coefficients and append order must match the recursive version"
    );
    assert_eq!(
        constant,
        num_rational::BigRational::from(num_bigint::BigInt::from(-1))
    );

    // A pure-constant product folds into the constant: 3 * 2 => 6.
    let three = manager.mk_int(3);
    let const_prod = manager.mk_mul([three, two]);
    let (ok, terms, constant) = run(&manager, const_prod);
    assert_eq!(ok, Some(()));
    assert!(terms.is_empty());
    assert_eq!(
        constant,
        num_rational::BigRational::from(num_bigint::BigInt::from(6))
    );

    // Nonlinear rejects (all `None`, exactly as before):
    // two variable factors,
    let xy = manager.mk_mul([x, y]);
    assert_eq!(run(&manager, xy).0, None, "x*y is nonlinear");
    // a factor that is linear-with-offset,
    let one_plus_x = manager.mk_add([one, x]);
    let offset_prod = manager.mk_mul([one_plus_x, y]);
    assert_eq!(run(&manager, offset_prod).0, None, "(1+x)*y is nonlinear");
    // A multi-variable factor times a constant is genuinely linear
    // (`2*(x+y) = 2x + 2y`), so the iterative extractor accepts it and
    // distributes the constant coefficient.  The old recursive version
    // rejected it outright, which silently dropped the atom's theory
    // meaning and reported a false `sat` on the `20170829-Rodin` family;
    // accepting it is the fix (see the `MulFrame` doc on
    // [`Solver::extract_linear_terms`]).  Two genuinely non-constant
    // factors (the `x*y` and `(1+x)*y` cases above) are still rejected.
    let x_plus_y = manager.mk_add([x, y]);
    let multi_prod = manager.mk_mul([x_plus_y, two]);
    let (ok, terms, constant) = run(&manager, multi_prod);
    assert_eq!(ok, Some(()), "(x+y)*2 is linear: 2x + 2y");
    assert_eq!(
        terms.as_slice(),
        &[
            (x, Rational64::from_integer(2)),
            (y, Rational64::from_integer(2)),
        ],
        "the constant factor scales every variable term of the multi-variable factor"
    );
    assert_eq!(
        constant,
        num_rational::BigRational::from(num_bigint::BigInt::from(0))
    );

    // Failure leaves the caller's buffers untouched (the recursive version
    // left partial writes; the only caller discards them on None, so the
    // cleaner behaviour is safe – pin it so it stays deliberate).
    let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
    let mut constant = num_rational::BigRational::zero();
    let mut overflow = false;
    let pre_seeded = (z, Rational64::from_integer(7));
    terms.push(pre_seeded);
    let ok = solver.extract_linear_terms(
        xy,
        Rational64::from_integer(1),
        &mut terms,
        &mut constant,
        &manager,
        &mut overflow,
    );
    assert_eq!(ok, None);
    assert_eq!(terms.as_slice(), &[pre_seeded]);
    assert!(constant.is_zero());
}

/// The two arith-split walks run on MBQI instantiation results, which are
/// produced mid-`check` and never pass the assert-time depth gate – their
/// visited sets bound *work* on shared DAGs but not chain depth, so both were
/// converted to explicit stacks.  A 12 500-deep chain through their recursive
/// arms must return on a 128 KiB thread.
#[test]
fn arith_split_walks_survive_a_small_stack() {
    // Stack and depth scale together (1 MiB/100k -> 128 KiB/12.5k): the
    // ~10 B-per-frame threshold is the pin, so never raise one alone.
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let mut solver = Solver::new();
            let mut manager = TermManager::new();
            // `Implies` is a recursive arm of both walks (diseq-split descends
            // the consequent, trichotomy descends both sides).
            let deep = build_implies_chain(&mut manager, DEPTH);

            solver.add_arith_diseq_split(deep, &mut manager);
            solver.add_arith_eq_trichotomy(deep, &mut manager);
        })
        .expect("spawning a 128 KiB-stack thread should succeed");

    handle
        .join()
        .expect("the arith-split walks must return on a 128 KiB stack instead of overflowing it");
}

/// Semantic pin for the converted walks: the disequality sources still get
/// their trichotomy clauses.  `Distinct(x, y, z)` contributes all three
/// pairs; `not (= x y)` contributes one; a term with neither contributes
/// nothing.
#[test]
fn arith_split_walks_still_emit_trichotomy_clauses() {
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let z = manager.mk_var("z", int_sort);

    // Baseline: no disequality source, no clauses.
    let lt = manager.mk_lt(x, y);
    solver.add_arith_diseq_split(lt, &mut manager);
    assert_eq!(
        solver.sat.num_clauses(),
        0,
        "a bare comparison must not trigger any split"
    );

    // One negated equality => exactly one trichotomy clause (3 literals over
    // atoms `encode` creates on demand; clause count grows by exactly one
    // clause per pair beyond the atoms' own definitional clauses – assert
    // growth, not an exact count, to stay robust to atom-encoding details).
    let eq_xy = manager.mk_eq(x, y);
    let neq = manager.mk_not(eq_xy);
    let before = solver.sat.num_clauses();
    solver.add_arith_diseq_split(neq, &mut manager);
    let after_neq = solver.sat.num_clauses();
    assert!(
        after_neq > before,
        "not (= x y) must contribute a trichotomy clause"
    );

    // Distinct over three variables => three pairs, strictly more clauses.
    let distinct = manager.mk_distinct(vec![x, y, z]);
    solver.add_arith_diseq_split(distinct, &mut manager);
    assert!(
        solver.sat.num_clauses() > after_neq,
        "distinct(x, y, z) must contribute its pairwise trichotomy clauses"
    );
}

// ======== Depth-guard measurement coverage and the sticky-flag `Sat` gate. ========

/// `check_sat_only` skips the theory layer but must still respect the two
/// facts `assert` records *outside* the SAT clause database: an asserted
/// `False` (no clause is emitted for it – only `has_false_assertion` is set)
/// and an encoder-refused over-deep assertion (no clauses at all – only
/// `encode_depth_exceeded` is set).  Solving the remaining clauses alone
/// answered `Sat` for both, a silently wrong verdict rather than a
/// documented limitation of the pure-SAT entry point.
#[test]
fn check_sat_only_respects_false_and_truncation_flags() {
    // Asserted `False` => Unsat, even though no clause carries it.
    let mut solver = Solver::new();
    let mut manager = TermManager::new();
    let f = manager.mk_false();
    solver.assert(f, &mut manager);
    assert_eq!(
        solver.check_sat_only(&mut manager),
        SolverResult::Unsat,
        "check_sat_only must report an asserted false as Unsat"
    );

    // Encoder-refused deep assertion => Unknown, never a guessed Sat.  The
    // assert-time pre-check is an explicit-stack scan and the guard returns
    // before any recursive pass, so no small-stack thread is needed here.
    let mut solver = Solver::new();
    let deep = build_implies_chain(&mut manager, 100_000);
    solver.assert(deep, &mut manager);
    assert!(solver.asserted.encode_depth_exceeded);
    assert_eq!(
        solver.check_sat_only(&mut manager),
        SolverResult::Unknown,
        "check_sat_only must not guess over a truncated encoding"
    );
}

#[test]
fn generated_array_interfaces_encode_both_boolean_polarities_and_numeric_pins() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new();
    let b = tm.sorts.bool_sort;
    let int = tm.sorts.int_sort;
    let a_sort = tm.sorts.array(b, int);
    let a = tm.mk_var("a", a_sort);
    let p = tm.mk_var("p", b);
    let q = tm.mk_var("q", b);
    let condition = tm.mk_and([p, q]);
    let read = tm.mk_select(a, condition);
    let three = tm.mk_int(3);
    let atom = tm.mk_eq(read, three);
    solver.atoms.polarity_aware = true;
    solver
        .atoms
        .polarities
        .insert(condition, Polarity::Positive);
    solver.encode(atom, &mut tm);
    assert_eq!(
        solver.atoms.encoded_terms.get(&condition).map(|e| e.1),
        Some(Polarity::Both)
    );
    let nested_sort = tm.sorts.array(int, int);
    let nested = tm.mk_var("nested", nested_sort);
    let numeric_read = tm.mk_select(nested, three);
    let eq = tm.mk_eq(numeric_read, three);
    solver.encode(eq, &mut tm);
    assert_eq!(
        solver.arith_enc.interface_const_pins.get(&three),
        Some(&Rational64::from_integer(3))
    );
}

#[test]
fn resetting_the_solver_drops_interface_pins_and_proxy_ownership() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new();
    let int = tm.sorts.int_sort;
    let three = tm.mk_int(3);
    solver.pin_interface_const(three, &tm);
    let x = tm.mk_var("x", int);
    let fx = tm.mk_apply("f", [x], int);
    solver.collect_quantifier_funcs(fx, &tm);
    solver.quant.numarg_proxies.insert(three, x);
    assert!(!solver.arith_enc.interface_const_pins.is_empty());
    assert!(!solver.quant.quantifier_uf_funcs.is_empty());
    solver.reset();
    assert!(solver.arith_enc.interface_const_pins.is_empty());
    assert!(solver.quant.quantifier_uf_funcs.is_empty());
    assert!(solver.quant.numarg_proxies.is_empty());
}

#[test]
fn finite_interface_ownership_after_pop() {
    let mut ctx = crate::Context::new();
    let output = ctx.execute_script("(set-logic ALL)(declare-sort U 0)(declare-fun f ((_ BitVec 1)) U)
        (declare-const u U)(declare-const x (_ BitVec 1))(declare-const y (_ BitVec 1))(declare-const z (_ BitVec 1))
        (push 1)(assert (forall ((t (_ BitVec 1))) (= (f t) u)))(pop 1)
        (assert (distinct (f x) (f y) (f z)))(check-sat)").unwrap();
    let s = ctx.solver();
    assert!(
        s.quant.quantifier_uf_funcs.is_empty(),
        "owners={:?}",
        s.quant.quantifier_uf_funcs
    );
    assert_eq!(
        output,
        ["unsat"],
        "quant={} apps={} bv={} unified={} constraints={} stats={:?}",
        s.quant.has_quantifiers,
        s.euf.has_app_nodes(),
        s.bv.has_circuits(),
        s.bv.is_unified(),
        s.atoms.var_to_constraint.len(),
        s.statistics
    );
}

/// A shared sum is walked once per DAG node, not once per leaf path (issue
/// #78).  `d_i = d_{i-1} + d_{i-1}` has 41 nodes and 2⁴⁰ leaves; the walk
/// used to append every leaf (11 G instructions at depth 40, and no answer
/// beyond), and now restarts into its memoized mode and merges like terms as
/// they arrive: the form is `x` with coefficient 2³⁹.
#[test]
fn extract_linear_terms_walks_a_shared_dag_once_per_node() {
    let solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let one = manager.mk_int(1);
    let base = manager.mk_add([x, y, one]);
    let mut dag = base;
    for _ in 0..40 {
        dag = manager.mk_add([dag, dag]);
    }
    fn walk(
        solver: &Solver,
        manager: &TermManager,
        term: TermId,
    ) -> (
        Option<()>,
        bool,
        SmallVec<[(TermId, Rational64); 4]>,
        num_rational::BigRational,
    ) {
        let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
        let mut constant = num_rational::BigRational::zero();
        let mut overflow = false;
        let ok = solver.extract_linear_terms(
            term,
            Rational64::from_integer(1),
            &mut terms,
            &mut constant,
            manager,
            &mut overflow,
        );
        (ok, overflow, terms, constant)
    }

    let (ok, overflow, terms, constant) = walk(&solver, &manager, dag);
    assert_eq!(ok, Some(()));
    assert!(!overflow, "2^39 is inside `Rational64`");
    let scale = Rational64::from_integer(1 << 40);
    let mut expected = vec![(x, scale), (y, scale)];
    expected.sort_by_key(|&(t, _)| t);
    let mut got: Vec<(TermId, Rational64)> = terms.into_iter().collect();
    got.sort_by_key(|&(t, _)| t);
    assert_eq!(got, expected, "every leaf of the DAG is counted once");
    assert_eq!(
        constant,
        num_rational::BigRational::from_integer(num_bigint::BigInt::from(1i64 << 40))
    );

    // The memoized walk (a tree far larger than its DAG) and the historical
    // walk (no sharing) read the same form: `d_7` against the flat sum of
    // its 128 `x`s, 128 `y`s and 128 ones.  The historical walk appends one
    // entry per leaf and leaves the combining to its consumer; the memoized
    // one combines as it goes – so the two are compared combined.
    let combine = |terms: SmallVec<[(TermId, Rational64); 4]>| {
        let mut combined: Vec<(TermId, i128)> = Vec::new();
        for (term, coef) in terms {
            match combined.iter_mut().find(|(t, _)| *t == term) {
                Some((_, sum)) => *sum += i128::from(*coef.numer()),
                None => combined.push((term, i128::from(*coef.numer()))),
            }
        }
        combined
    };
    let mut shared = base;
    for _ in 0..7 {
        shared = manager.mk_add([shared, shared]);
    }
    let flat = manager.mk_add((0..128).flat_map(|_| [x, y, one]));
    let shared_walk = walk(&solver, &manager, shared);
    let flat_walk = walk(&solver, &manager, flat);
    assert_eq!(shared_walk.0, flat_walk.0);
    assert_eq!(shared_walk.1, flat_walk.1);
    assert_eq!(shared_walk.3, flat_walk.3);
    assert_eq!(combine(shared_walk.2), combine(flat_walk.2));
}

/// Past `i64` width the shared DAG takes the documented give-up: the narrow
/// walk fails with `overflow` set (the atom is gated to the exact retry),
/// and the exact walk reads the same DAG in one pass.
#[test]
fn extract_linear_terms_shared_dag_past_i64_width_overflows_and_the_exact_walk_reads_it() {
    let solver = Solver::new();
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let mut dag = x;
    for _ in 0..80 {
        dag = manager.mk_add([dag, dag]);
    }
    let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
    let mut constant = num_rational::BigRational::zero();
    let mut overflow = false;
    let ok = solver.extract_linear_terms(
        dag,
        Rational64::from_integer(1),
        &mut terms,
        &mut constant,
        &manager,
        &mut overflow,
    );
    assert_eq!(ok, None, "2^80 leaves no `Rational64` coefficient");
    assert!(overflow, "the width failure is reported as one");

    let mut exact: Vec<(TermId, num_rational::BigRational)> = Vec::new();
    let mut exact_constant = num_rational::BigRational::zero();
    let ok = solver.extract_linear_terms_exact(
        dag,
        num_rational::BigRational::from_integer(num_bigint::BigInt::from(1)),
        &mut exact,
        &mut exact_constant,
        &manager,
    );
    assert_eq!(ok, Some(()));
    assert_eq!(exact.len(), 1, "like terms are merged in the memoized walk");
    assert_eq!(
        exact[0].1,
        num_rational::BigRational::from_integer(num_bigint::BigInt::from(1) << 80)
    );
    assert_eq!(exact_constant, num_rational::BigRational::zero());
}

// ======== Difference-logic equalities take their bounds (issue #150) ========

/// The atoms the encoder minted for the four comparisons of `eq`'s two sides
/// as the manager ordered them, in the order `(<=, >=, <, >)`.
fn comparison_atoms(solver: &Solver, manager: &mut TermManager, eq: TermId) -> [bool; 4] {
    let TermKind::Eq(a, b) = manager
        .get(eq)
        .map(|t| t.kind.clone())
        .expect("an equality")
    else {
        panic!("an equality");
    };
    let terms = [
        manager.mk_le(a, b),
        manager.mk_ge(a, b),
        manager.mk_lt(a, b),
        manager.mk_gt(a, b),
    ];
    terms.map(|t| solver.atoms.term_to_var.contains_key(&t))
}

/// With the knob on, a declared `QF_IDL` reads a disequality through its
/// two bounds at assertion time; under no logic or another one the
/// trichotomy mints the strict pair.
#[test]
fn a_declared_qf_idl_splits_a_disequality_through_its_bounds() {
    let split = |logic: Option<&str>| {
        let mut solver = Solver::with_config(crate::solver::SolverConfig {
            knobs: crate::knobs::SolverKnobs {
                eq_bounds: true,
                ..Default::default()
            },
            ..crate::solver::SolverConfig::default()
        });
        if let Some(logic) = logic {
            solver.set_logic(logic);
        }
        let mut manager = TermManager::new();
        let int_sort = manager.sorts.int_sort;
        let x = manager.mk_var("x", int_sort);
        let y = manager.mk_var("y", int_sort);
        let eq = manager.mk_eq(x, y);
        let neq = manager.mk_not(eq);
        solver.add_arith_diseq_split(neq, &mut manager);
        comparison_atoms(&solver, &mut manager, eq)
    };
    assert_eq!(split(None), [false, false, true, true]);
    assert_eq!(split(Some("QF_IDL")), [true, true, false, false]);
    assert_eq!(split(Some("QF_LIA")), [false, false, true, true]);
}

/// The check-time pass, knob on: under a declared `QF_IDL` an equality the
/// goal asserts positively takes its bounds and mints no strict atom; under
/// no logic at all it keeps the trichotomy and mints no bound.
#[test]
fn the_check_time_pass_splits_a_positive_equality_under_the_declared_logic() {
    let build = |logic: Option<&str>| {
        let mut solver = Solver::with_config(crate::solver::SolverConfig {
            knobs: crate::knobs::SolverKnobs {
                eq_bounds: true,
                ..Default::default()
            },
            ..crate::solver::SolverConfig::default()
        });
        if let Some(logic) = logic {
            solver.set_logic(logic);
        }
        let mut manager = TermManager::new();
        let (bool_sort, int_sort) = (manager.sorts.bool_sort, manager.sorts.int_sort);
        let p = manager.mk_var("p", bool_sort);
        let x = manager.mk_var("x", int_sort);
        let y = manager.mk_var("y", int_sort);
        let one = manager.mk_int(1);
        let difference = manager.mk_sub(x, y);
        let eq = manager.mk_eq(difference, one);
        let clause = manager.mk_implies(p, eq);
        solver.assert(clause, &mut manager);
        solver.ensure_numeric_equality_splits(&mut manager);
        comparison_atoms(&solver, &mut manager, eq)
    };
    assert_eq!(build(Some("QF_IDL")), [true, true, false, false], "QF_IDL");
    assert_eq!(build(None), [false, false, true, true], "no logic");
}

/// The knob off is the default: a declared `QF_IDL` keeps the trichotomy.
#[test]
fn without_the_knob_a_declared_qf_idl_keeps_the_trichotomy() {
    let mut solver = Solver::new();
    solver.set_logic("QF_IDL");
    assert!(!crate::knobs::SolverKnobs::default().eq_bounds);
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let eq = manager.mk_eq(x, y);
    let neq = manager.mk_not(eq);
    solver.add_arith_diseq_split(neq, &mut manager);
    assert_eq!(
        comparison_atoms(&solver, &mut manager, eq),
        [false, false, true, true]
    );
}

// ======== The strict split of a passive-side equality is deferred (issue #145) ========

/// An assertion-time disequality walk and the check-time pass over the same
/// goal: `(deferred, atoms)` for `(x = y)` as the second argument describes
/// the rest of the goal.  `(x, y)` are Int variables.
fn deferred_split(
    logic: Option<&str>,
    knob: bool,
    rest: impl Fn(&mut Solver, &mut TermManager, TermId, TermId),
) -> (bool, [bool; 4]) {
    let mut solver = Solver::with_config(crate::solver::SolverConfig {
        knobs: crate::knobs::SolverKnobs {
            eq_defer_split: knob,
            eq_defer_split_uflia: knob,
            ..Default::default()
        },
        ..crate::solver::SolverConfig::default()
    });
    if let Some(logic) = logic {
        solver.set_logic(logic);
    }
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let (x, y) = (manager.mk_var("x", int_sort), manager.mk_var("y", int_sort));
    let eq = manager.mk_eq(x, y);
    solver.add_assertion_diseq_splits(manager.mk_not(eq), &mut manager);
    rest(&mut solver, &mut manager, x, y);
    solver.ensure_numeric_equality_splits(&mut manager);
    let pair = if x < y { (x, y) } else { (y, x) };
    (
        solver.distinct.deferred_numeric_eq_splits.contains(&pair),
        comparison_atoms(&solver, &mut manager, eq),
    )
}

/// Under a declared QF_UFIDL a disequality of two variables under no
/// arithmetic mints nothing when asserted: the pair is deferred to a final
/// check.  Under another logic, or with the knob off, the trichotomy stands.
#[test]
fn a_disequality_of_a_passive_side_is_deferred_under_the_declared_logic() {
    let none = |_: &mut Solver, _: &mut TermManager, _: TermId, _: TermId| {};
    assert_eq!(
        deferred_split(Some("QF_UFIDL"), true, none),
        (true, [false, false, false, false])
    );
    assert_eq!(
        deferred_split(Some("QF_LIA"), true, none),
        (false, [false, false, true, true])
    );
    assert_eq!(
        deferred_split(Some("QF_UFLIA"), false, none),
        (false, [false, false, true, true])
    );
}

/// A side that takes part in arithmetic keeps the clause on both sides: an
/// equality between two such sides is the search's to order from the start,
/// and one between an active side and an arithmetic compound is too.  A
/// compound against a passive variable defers.
#[test]
fn an_equality_between_arithmetic_sides_keeps_its_trichotomy() {
    let both_active = |solver: &mut Solver, manager: &mut TermManager, x: TermId, y: TermId| {
        let (l, r) = (manager.mk_lt(x, y), manager.mk_gt(y, x));
        solver.assert(manager.mk_or([l, r]), manager);
    };
    assert_eq!(
        deferred_split(Some("QF_UFLIA"), true, both_active),
        (false, [false, false, true, true])
    );
    let compound = |solver: &mut Solver, manager: &mut TermManager, _: TermId, y: TermId| {
        let one = manager.mk_int(1);
        let difference = manager.mk_sub(y, one);
        let eq = manager.mk_eq(y, difference);
        solver.assert(manager.mk_not(eq), manager);
    };
    // `(x = y)` is deferred; `(y = y - 1)`, a passive variable against a
    // compound, defers as well.
    assert_eq!(
        deferred_split(Some("QF_UFLIA"), true, compound),
        (true, [false, false, false, false])
    );
}

/// QF_UFLIA defers only under its own knob: the first slice's whole-logic
/// measurement lost 58 satisfiable Wisa goals there.  With both knobs on it
/// defers like QF_UFIDL.
#[test]
fn a_declared_qf_uflia_defers_only_under_its_own_knob() {
    let build = |uflia: bool| {
        let mut solver = Solver::with_config(crate::solver::SolverConfig {
            knobs: crate::knobs::SolverKnobs {
                eq_defer_split: true,
                eq_defer_split_uflia: uflia,
                ..Default::default()
            },
            ..crate::solver::SolverConfig::default()
        });
        solver.set_logic("QF_UFLIA");
        let mut manager = TermManager::new();
        let (x, y) = (
            manager.mk_var("x", manager.sorts.int_sort),
            manager.mk_var("y", manager.sorts.int_sort),
        );
        let eq = manager.mk_eq(x, y);
        solver.add_assertion_diseq_splits(manager.mk_not(eq), &mut manager);
        solver.ensure_numeric_equality_splits(&mut manager);
        (
            solver.distinct.deferred_numeric_eq_splits.len(),
            comparison_atoms(&solver, &mut manager, eq),
        )
    };
    assert_eq!(build(false), (0, [false, false, true, true]));
    assert_eq!(build(true), (1, [false, false, false, false]));
    let defaults = crate::knobs::SolverKnobs::default();
    assert!(defaults.eq_defer_split);
    assert!(!defaults.eq_defer_split_uflia);
}

/// A numeral, an `ite` result or the variable minted for it on either side
/// keeps the clause: `(= t c)` is the shape of a bound, and an `ite` result
/// is a definition whose value arithmetic determines.  Each equality is
/// asserted as a disequality and read for its own atoms.
#[test]
fn a_numeral_or_an_ite_result_on_either_side_keeps_the_trichotomy() {
    let atoms_after = |eq: fn(&mut TermManager) -> (TermId, TermId)| -> (usize, [bool; 4]) {
        let mut solver = Solver::new();
        solver.set_logic("QF_UFIDL");
        let mut manager = TermManager::new();
        let (eq, neq) = eq(&mut manager);
        solver.add_assertion_diseq_splits(neq, &mut manager);
        solver.ensure_numeric_equality_splits(&mut manager);
        let atoms = comparison_atoms(&solver, &mut manager, eq);
        (solver.distinct.deferred_numeric_eq_splits.len(), atoms)
    };
    let numeral = |manager: &mut TermManager| {
        let x = manager.mk_var("x", manager.sorts.int_sort);
        let three = manager.mk_int(3);
        let eq = manager.mk_eq(x, three);
        (eq, manager.mk_not(eq))
    };
    assert_eq!(atoms_after(numeral), (0, [false, false, true, true]));
    let ite = |manager: &mut TermManager| {
        let (int_sort, bool_sort) = (manager.sorts.int_sort, manager.sorts.bool_sort);
        let c = manager.mk_var("c", bool_sort);
        let (x, y, z) = (
            manager.mk_var("x", int_sort),
            manager.mk_var("y", int_sort),
            manager.mk_var("z", int_sort),
        );
        let ite = manager.mk_ite(c, y, z);
        let eq = manager.mk_eq(x, ite);
        (eq, manager.mk_not(eq))
    };
    assert_eq!(atoms_after(ite), (0, [false, false, true, true]));
}

/// A pair deferred when its assertion stood alone takes its clause at the
/// top of the check if a later assertion put both sides under arithmetic.
#[test]
fn a_pair_a_later_assertion_makes_active_is_split_at_the_check() {
    let mut solver = Solver::new();
    solver.set_logic("QF_UFIDL");
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let (x, y) = (manager.mk_var("x", int_sort), manager.mk_var("y", int_sort));
    let eq = manager.mk_eq(x, y);
    solver.add_assertion_diseq_splits(manager.mk_not(eq), &mut manager);
    assert_eq!(solver.distinct.deferred_numeric_eq_splits.len(), 1);
    assert_eq!(comparison_atoms(&solver, &mut manager, eq), [false; 4]);
    let one = manager.mk_int(1);
    let (sx, sy) = (manager.mk_add([x, one]), manager.mk_add([y, one]));
    let lt = manager.mk_lt(sx, sy);
    solver.assert(lt, &mut manager);
    solver.ensure_numeric_equality_splits(&mut manager);
    assert!(solver.distinct.deferred_numeric_eq_splits.is_empty());
    assert_eq!(
        comparison_atoms(&solver, &mut manager, eq),
        [false, false, true, true]
    );
}

/// The memo: a pair's clause is emitted once, and the deferral ends with it.
#[test]
fn the_split_memo_emits_once_and_ends_the_deferral() {
    let mut solver = Solver::new();
    solver.set_logic("QF_UFIDL");
    let mut manager = TermManager::new();
    let (x, y) = (
        manager.mk_var("x", manager.sorts.int_sort),
        manager.mk_var("y", manager.sorts.int_sort),
    );
    let pair = if x < y { (x, y) } else { (y, x) };
    solver.defer_numeric_eq_split(pair);
    assert!(solver.distinct.deferred_numeric_eq_splits.contains(&pair));
    assert!(solver.memo_numeric_eq_split(pair));
    assert!(!solver.memo_numeric_eq_split(pair));
    assert!(!solver.distinct.deferred_numeric_eq_splits.contains(&pair));
    assert!(solver.distinct.numeric_eq_split_pairs.contains(&pair));
}
