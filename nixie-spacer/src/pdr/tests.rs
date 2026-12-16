//! `tests`: tests for `pdr`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::chc::PredicateApp;

#[test]
fn test_spacer_creation() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let constraint = terms.mk_eq(x, zero);

    system.add_init_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        constraint,
        inv,
        [x],
    );

    let spacer = Spacer::new(&mut terms, &system);
    assert_eq!(spacer.stats().num_frames, 0);
}

#[test]
fn test_spacer_config() {
    let config = SpacerConfig {
        max_level: 100,
        max_pobs: 1000,
        max_smt_queries: 10000,
        use_inductive_gen: true,
        use_cegar: false,
        verbosity: 1,
    };

    assert_eq!(config.max_level, 100);
    assert_eq!(config.max_smt_queries, 10000);
    assert!(config.use_inductive_gen);
    assert!(!config.use_cegar);
}

#[test]
fn test_spacer_empty_system() {
    let mut terms = TermManager::new();
    let system = ChcSystem::new();

    let mut spacer = Spacer::new(&mut terms, &system);
    let result = spacer.solve();

    // Empty system is trivially safe - nothing can go wrong
    assert!(matches!(result, Ok(SpacerResult::Safe)));
}

#[test]
fn test_spacer_no_query() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let constraint = terms.mk_true();

    // Only init rule, no query
    system.add_init_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        constraint,
        inv,
        [x],
    );

    let mut spacer = Spacer::new(&mut terms, &system);
    let result = spacer.solve();

    assert!(matches!(result, Err(SpacerError::NoQuery)));
}

#[test]
fn test_spacer_simple_safe() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);

    // Init: x = 0 => Inv(x)
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init_constraint = terms.mk_eq(x, zero);

    system.add_init_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        init_constraint,
        inv,
        [x],
    );

    // Trans: Inv(x) /\ x' = x + 1 /\ x' < 10 => Inv(x')
    let x_prime = terms.mk_var("x'", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    let ten = terms.mk_int(10);
    let x_plus_one = terms.mk_add([x, one]);
    let trans_eq = terms.mk_eq(x_prime, x_plus_one);
    let bound = terms.mk_lt(x_prime, ten);
    let trans_constraint = terms.mk_and([trans_eq, bound]);

    system.add_transition_rule(
        [
            ("x".to_string(), terms.sorts.int_sort),
            ("x'".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x])],
        trans_constraint,
        inv,
        [x_prime],
    );

    // Query: Inv(x) /\ x < 0 => false
    let neg_constraint = terms.mk_lt(x, zero);
    system.add_query(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        neg_constraint,
    );

    let mut spacer = Spacer::new(&mut terms, &system);
    let result = spacer.solve();

    // The system is safe: x >= 0 is an inductive invariant, proved via the
    // consecution check with primed-state renaming.
    assert!(matches!(result, Ok(SpacerResult::Safe)));
}

#[test]
fn test_legacy_spacer() {
    let spacer = LegacySpacer::new();
    assert!(matches!(spacer.result, SpacerResult::Unknown));
}

/// Regression test for the `sweep-backend-misc` triage sweep:
/// `find_blocking_lemma` used to return whatever lemma happened to be
/// first in the level's lemma list, without checking that it actually
/// blocks the queried state. Set up several lemmas at the same level
/// where only *one* actually blocks the state in question, and verify
/// `find_blocking_lemma` returns that specific lemma (not merely "a"
/// lemma that happens to be first).
#[test]
fn test_find_blocking_lemma_returns_actual_blocker() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();
    let pred = system.declare_predicate("FblInv", [terms.sorts.int_sort]);
    // A query is required for `Spacer::new` to accept the system.
    let x = terms.mk_var("fbl_x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let neg = terms.mk_lt(x, zero);
    system.add_query(
        [("fbl_x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(pred, [x])],
        neg,
    );

    let mut spacer = Spacer::new(&mut terms, &system);

    // The state under test: x = 3.
    let three = spacer.terms.mk_int(3);
    let state = spacer.terms.mk_eq(x, three);

    // Several decoy lemmas that do NOT block x=3 (x != 5, x != 7, x !=
    // 9 are all satisfiable together with x=3), inserted first.
    for excluded in [5i64, 7, 9] {
        let val = spacer.terms.mk_int(excluded);
        let eq = spacer.terms.mk_eq(x, val);
        let ne = spacer.terms.mk_not(eq);
        spacer.frames.add_lemma(pred, ne, 1);
    }

    // The one lemma that DOES block x=3: x != 3.
    let three_again = spacer.terms.mk_int(3);
    let eq3 = spacer.terms.mk_eq(x, three_again);
    let blocking_formula = spacer.terms.mk_not(eq3);
    let blocking_id = spacer.frames.add_lemma(pred, blocking_formula, 1);

    // More decoys after it, so the true blocker isn't simply "last"
    // either.
    for excluded in [11i64, 13] {
        let val = spacer.terms.mk_int(excluded);
        let eq = spacer.terms.mk_eq(x, val);
        let ne = spacer.terms.mk_not(eq);
        spacer.frames.add_lemma(pred, ne, 1);
    }

    let found = spacer
        .find_blocking_lemma(pred, state, 1)
        .expect("SMT queries should not error")
        .expect("at least one lemma blocks x=3");

    assert_eq!(
        found, blocking_id,
        "find_blocking_lemma must return the lemma that actually \
             blocks the state, not just the first lemma at the level"
    );
}

/// SP-01 regression: MIC-style inductive generalization must actually drop
/// irrelevant literals from a blocking cube. The transition keeps `x`
/// constant and only increments `y`, so blocking the bad cube
/// `(x = 5 ∧ y = 3)` should generalize to the single-literal clause
/// `¬(x = 5)` – the `y = 3` literal is dropped because `¬(x = 5)` is
/// inductive on its own, whereas `¬(y = 3)` is not. This proves the
/// generalized lemma is strictly shorter than the raw cube.
#[test]
fn test_mic_generalize_drops_irrelevant_literal() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("MicInv", [terms.sorts.int_sort, terms.sorts.int_sort]);

    // Init: x = 0 ∧ y = 0 => Inv(x, y)
    let x = terms.mk_var("mic_x", terms.sorts.int_sort);
    let y = terms.mk_var("mic_y", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let ix = terms.mk_eq(x, zero);
    let iy = terms.mk_eq(y, zero);
    let init = terms.mk_and([ix, iy]);
    system.add_init_rule(
        [
            ("mic_x".to_string(), terms.sorts.int_sort),
            ("mic_y".to_string(), terms.sorts.int_sort),
        ],
        init,
        inv,
        [x, y],
    );

    // Trans: Inv(x, y) ∧ x' = x ∧ y' = y + 1 => Inv(x', y')
    let xp = terms.mk_var("mic_xp", terms.sorts.int_sort);
    let yp = terms.mk_var("mic_yp", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    let keep_x = terms.mk_eq(xp, x);
    let y_plus_one = terms.mk_add([y, one]);
    let step_y = terms.mk_eq(yp, y_plus_one);
    let trans = terms.mk_and([keep_x, step_y]);
    system.add_transition_rule(
        [
            ("mic_x".to_string(), terms.sorts.int_sort),
            ("mic_y".to_string(), terms.sorts.int_sort),
            ("mic_xp".to_string(), terms.sorts.int_sort),
            ("mic_yp".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x, y])],
        trans,
        inv,
        [xp, yp],
    );

    // A query so the system is well-formed (unused by this direct test).
    let neg = terms.mk_lt(x, zero);
    system.add_query(
        [
            ("mic_x".to_string(), terms.sorts.int_sort),
            ("mic_y".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x, y])],
        neg,
    );

    // Build the bad cube over the predicate's canonical current-state
    // variables, the same namespace real POB cubes use.
    let cur = canon_cur_vars(&mut terms, &system, inv);
    assert_eq!(cur.len(), 2);
    let five = terms.mk_int(5);
    let three = terms.mk_int(3);
    let lit_x = terms.mk_eq(cur[0], five);
    let lit_y = terms.mk_eq(cur[1], three);
    let post = terms.mk_and([lit_x, lit_y]);

    let mut spacer = Spacer::new(&mut terms, &system);
    spacer
        .initialize()
        .expect("initialization populates init reach facts");

    let raw_cube = crate::generalize::extract_cube(spacer.terms, post);
    assert_eq!(raw_cube.len(), 2, "raw blocking cube has two literals");

    let generalized = spacer
        .mic_generalize_cube(inv, post, 1)
        .expect("MIC generalization should not error");

    assert_eq!(
        generalized.len(),
        1,
        "MIC must drop the irrelevant y-literal, shrinking the cube 2 -> 1"
    );
    assert_eq!(
        generalized[0], lit_x,
        "the retained literal must be the inductive one (x = 5)"
    );
    assert!(
        generalized.len() < raw_cube.len(),
        "generalized lemma must be strictly shorter than the raw cube"
    );
}

// ======== an argument passed from the body to the head unchanged ========

/// `Inv(x, n) ∧ x < n ∧ x' = x + 1 ⇒ Inv(x', n)`: the rule hands `n` from
/// the body to the head as it is. The predecessor query and the inductive
/// check moved the post image onto the rule's own `n` while the transition
/// constraint spoke of the canonical current variable `n` had been mapped
/// to – two variables, one of them free – and the engine answered `Unsafe`
/// on a safe system (a "counterexample" from `x = 0, n = 1` into `x > n`)
/// after minutes of lemmas that were never inductive. Both images now land
/// on the canonical variable.
#[test]
fn an_unchanged_argument_is_one_variable_in_both_halves_of_a_step_query() {
    let mut terms = TermManager::new();
    let is = terms.sorts.int_sort;
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [is, is]);
    let (x, n, x1) = (
        terms.mk_var("x", is),
        terms.mk_var("n", is),
        terms.mk_var("x1", is),
    );
    let zero = terms.mk_int(0);
    let one = terms.mk_int(1);
    let vars = [("x".to_string(), is), ("n".to_string(), is)];
    let eq = terms.mk_eq(x, zero);
    let ge = terms.mk_ge(n, zero);
    let init = terms.mk_and([eq, ge]);
    system.add_init_rule(vars.clone(), init, inv, [x, n]);
    let lt = terms.mk_lt(x, n);
    let inc = terms.mk_add([x, one]);
    let step = terms.mk_eq(x1, inc);
    let trans = terms.mk_and([lt, step]);
    system.add_transition_rule(
        [
            ("x".to_string(), is),
            ("n".to_string(), is),
            ("x1".to_string(), is),
        ],
        [PredicateApp::new(inv, [x, n])],
        trans,
        inv,
        [x1, n],
    );
    let bad = terms.mk_gt(x, n);
    system.add_query(vars, [PredicateApp::new(inv, [x, n])], bad);
    let mut spacer = Spacer::new(&mut terms, &system);
    assert!(matches!(spacer.solve(), Ok(SpacerResult::Safe)));
}

/// The same shape, genuinely unsafe: with no `x < n` guard the counter
/// passes `n`, and the fixed query must still find it.
#[test]
fn an_unchanged_argument_still_reaches_a_real_counterexample() {
    let mut terms = TermManager::new();
    let is = terms.sorts.int_sort;
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [is, is]);
    let (x, n, x1) = (
        terms.mk_var("x", is),
        terms.mk_var("n", is),
        terms.mk_var("x1", is),
    );
    let zero = terms.mk_int(0);
    let one = terms.mk_int(1);
    let vars = [("x".to_string(), is), ("n".to_string(), is)];
    let eq = terms.mk_eq(x, zero);
    let ge = terms.mk_ge(n, zero);
    let init = terms.mk_and([eq, ge]);
    system.add_init_rule(vars.clone(), init, inv, [x, n]);
    let inc = terms.mk_add([x, one]);
    let step = terms.mk_eq(x1, inc);
    system.add_transition_rule(
        [
            ("x".to_string(), is),
            ("n".to_string(), is),
            ("x1".to_string(), is),
        ],
        [PredicateApp::new(inv, [x, n])],
        step,
        inv,
        [x1, n],
    );
    let bad = terms.mk_gt(x, n);
    system.add_query(vars, [PredicateApp::new(inv, [x, n])], bad);
    let mut spacer = Spacer::new(&mut terms, &system);
    assert!(matches!(spacer.solve(), Ok(SpacerResult::Unsafe)));
}

// ======== a query or init rule with a variable of its own (#207 MBP) ========

/// `Inv(x) ∧ x' = x + 1 ∧ x' > 3 → false` over `x = 0 → Inv(x)`, `Inv(x)
/// ∧ x' = x + 1 → Inv(x')`: the bad step exists (from `x = 3`, with witness
/// `x' = 4`). With MBP eliminating `x'` from the query before creating a POB,
/// Spacer projects `x > 2` and finds the counterexample (`Unsafe`) rather
/// than leaking `x'` into a lemma or refusing the system.
#[test]
fn a_query_with_a_variable_of_its_own_is_solved_via_mbp() {
    let mut terms = TermManager::new();
    let is = terms.sorts.int_sort;
    let (x, x1) = (terms.mk_var("x", is), terms.mk_var("x1", is));
    let zero = terms.mk_int(0);
    let one = terms.mk_int(1);
    let three = terms.mk_int(3);
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [is]);
    let v = [("x".to_string(), is)];
    let v2 = [("x".to_string(), is), ("x1".to_string(), is)];
    system.add_init_rule(v.clone(), terms.mk_eq(x, zero), inv, [x]);
    let inc = terms.mk_add([x, one]);
    let step = terms.mk_eq(x1, inc);
    system.add_transition_rule(v2.clone(), [PredicateApp::new(inv, [x])], step, inv, [x1]);
    let gt = terms.mk_gt(x1, three);
    let bad = terms.mk_and([step, gt]);
    system.add_query(v2, [PredicateApp::new(inv, [x])], bad);
    let mut spacer = Spacer::new(&mut terms, &system);
    assert_eq!(
        spacer.solve().expect("solve should not error"),
        SpacerResult::Unsafe,
        "x = 3 reaches x1 = 4 > 3"
    );
}

/// An init rule with an existential witness `c`: `x = c + 1 -> Inv(x)` with
/// query `Inv(x) ∧ x < 1 -> false` is `Unsafe` (witness `c = -1, x = 0`),
/// while `c >= 0 ∧ x = c + 1 -> Inv(x)` with the same query is `Safe`.
#[test]
fn an_init_rule_with_a_witness_is_solved_soundly() {
    // Unsafe case: unconstrained c.
    {
        let mut terms = TermManager::new();
        let is = terms.sorts.int_sort;
        let (x, c) = (terms.mk_var("x", is), terms.mk_var("c", is));
        let one = terms.mk_int(1);
        let mut system = ChcSystem::new();
        let inv = system.declare_predicate("Inv", [is]);
        let v = [("x".to_string(), is)];
        let v2 = [("x".to_string(), is), ("c".to_string(), is)];
        let plus = terms.mk_add([c, one]);
        let init = terms.mk_eq(x, plus);
        system.add_init_rule(v2, init, inv, [x]);
        system.add_query(v, [PredicateApp::new(inv, [x])], terms.mk_lt(x, one));
        let mut spacer = Spacer::new(&mut terms, &system);
        assert_eq!(
            spacer.solve().expect("solve should not error"),
            SpacerResult::Unsafe
        );
    }

    // Safe case: c >= 0 implies x >= 1.
    {
        let mut terms = TermManager::new();
        let is = terms.sorts.int_sort;
        let (x, c) = (terms.mk_var("x", is), terms.mk_var("c", is));
        let zero = terms.mk_int(0);
        let one = terms.mk_int(1);
        let mut system = ChcSystem::new();
        let inv = system.declare_predicate("Inv", [is]);
        let v = [("x".to_string(), is)];
        let v2 = [("x".to_string(), is), ("c".to_string(), is)];
        let plus = terms.mk_add([c, one]);
        let eq = terms.mk_eq(x, plus);
        let ge = terms.mk_ge(c, zero);
        let init = terms.mk_and([eq, ge]);
        system.add_init_rule(v2, init, inv, [x]);
        system.add_query(v, [PredicateApp::new(inv, [x])], terms.mk_lt(x, one));
        let mut spacer = Spacer::new(&mut terms, &system);
        assert_eq!(
            spacer.solve().expect("solve should not error"),
            SpacerResult::Safe
        );
    }
}

/// #207 obligation 4: LIA termination on a POB whose pre-image is infinite.
/// `x = 0 -> Inv(x)`, `Inv(x) ∧ y >= 0 ∧ x' = x + y -> Inv(x')`,
/// `Inv(x) ∧ x < 0 -> false`. Every `x < 0` has infinitely many integer
/// predecessors `(x - y)` with `y >= 0`, so point-cube enumeration diverges,
/// whereas MBP projects `y` and `x'` into `x < 0` and converges immediately.
#[test]
fn lia_infinite_preimage_pob_terminates_via_mbp() {
    let mut terms = TermManager::new();
    let is = terms.sorts.int_sort;
    let (x, y, x1) = (
        terms.mk_var("x", is),
        terms.mk_var("y", is),
        terms.mk_var("x1", is),
    );
    let zero = terms.mk_int(0);
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [is]);
    let vx = [("x".to_string(), is)];
    let vtrans = [
        ("x".to_string(), is),
        ("y".to_string(), is),
        ("x1".to_string(), is),
    ];
    system.add_init_rule(vx.clone(), terms.mk_eq(x, zero), inv, [x]);
    let y_ge_0 = terms.mk_ge(y, zero);
    let sum = terms.mk_add([x, y]);
    let step = terms.mk_eq(x1, sum);
    let trans = terms.mk_and([y_ge_0, step]);
    system.add_transition_rule(vtrans, [PredicateApp::new(inv, [x])], trans, inv, [x1]);
    system.add_query(vx, [PredicateApp::new(inv, [x])], terms.mk_lt(x, zero));

    let mut spacer = Spacer::new(&mut terms, &system);
    assert_eq!(
        spacer.solve().expect("solve should not error"),
        SpacerResult::Safe
    );
}

/// LRA system with uncountably infinite predecessor region:
/// `x = 0.0 -> Inv(x)`, `Inv(x) ∧ d >= 0.0 ∧ x' = x + d -> Inv(x')`,
/// `Inv(x) ∧ x < 0.0 -> false`. Point-cube PDR diverges over the reals;
/// Loos–Weispfenning MBP closes it immediately.
#[test]
fn lra_infinite_preimage_terminates_via_lw_mbp() {
    use num_rational::Rational64;

    let mut terms = TermManager::new();
    let rs = terms.sorts.real_sort;
    let (x, d, x1) = (
        terms.mk_var("x", rs),
        terms.mk_var("d", rs),
        terms.mk_var("x1", rs),
    );
    let zero = terms.mk_real(Rational64::from_integer(0));
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [rs]);
    let vx = [("x".to_string(), rs)];
    let vtrans = [
        ("x".to_string(), rs),
        ("d".to_string(), rs),
        ("x1".to_string(), rs),
    ];
    system.add_init_rule(vx.clone(), terms.mk_eq(x, zero), inv, [x]);
    let d_ge_0 = terms.mk_ge(d, zero);
    let sum = terms.mk_add([x, d]);
    let step = terms.mk_eq(x1, sum);
    let trans = terms.mk_and([d_ge_0, step]);
    system.add_transition_rule(vtrans, [PredicateApp::new(inv, [x])], trans, inv, [x1]);
    system.add_query(vx, [PredicateApp::new(inv, [x])], terms.mk_lt(x, zero));

    let mut spacer = Spacer::new(&mut terms, &system);
    assert_eq!(
        spacer.solve().expect("solve should not error"),
        SpacerResult::Safe
    );
}

/// Multi-predicate linear CHC with a 0-arity `fail` predicate (the standard
/// CHC-COMP pattern in `aeval-benchmarks`).
#[test]
fn multi_predicate_linear_and_zero_arity_fail() {
    let mut terms = TermManager::new();
    let safe_script = "(set-logic HORN)
(declare-fun |fail| () Bool)
(declare-fun |p| (Int) Bool)
(declare-fun |q| (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (p x))))
(assert (forall ((x Int) (y Int)) (=> (and (p x) (= y (+ x 1))) (q y))))
(assert (forall ((x Int) (y Int)) (=> (and (q x) (= y (+ x 1))) (p y))))
(assert (forall ((x Int)) (=> (and (q x) (< x 0)) fail)))
(assert (forall ((u Bool)) (=> fail false)))
(check-sat)";
    let sys_safe = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(safe_script)
        .expect("parse safe");
    let mut sp_safe = Spacer::new(&mut terms, &sys_safe);
    assert_eq!(sp_safe.solve().expect("solve safe"), SpacerResult::Safe);

    let unsafe_script = safe_script.replace("(< x 0)", "(= x 3)");
    let sys_unsafe = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(&unsafe_script)
        .expect("parse unsafe");
    let mut sp_unsafe = Spacer::new(&mut terms, &sys_unsafe);
    assert_eq!(
        sp_unsafe.solve().expect("solve unsafe"),
        SpacerResult::Unsafe
    );
}

/// Non-linear CHC (two predicates in rule body): `Leaf(x)` has `x >= 1`,
/// `Node(z)` combines two `Node`s by addition `z = x + y`. Query `Node(x) ∧ x < 1`
/// is `Safe`; query `Node(x) ∧ x = 3` is `Unsafe`.
#[test]
fn nonlinear_tree_chc_safe_and_unsafe() {
    let mut terms = TermManager::new();
    let safe_script = "(set-logic HORN)
(declare-fun Node (Int) Bool)
(assert (forall ((x Int)) (=> (= x 1) (Node x))))
(assert (forall ((x Int) (y Int) (z Int)) (=> (and (Node x) (Node y) (= z (+ x y))) (Node z))))
(assert (forall ((x Int)) (=> (and (Node x) (< x 1)) false)))
(check-sat)";
    let sys_safe = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(safe_script)
        .expect("parse safe");
    let mut sp_safe = Spacer::new(&mut terms, &sys_safe);
    assert_eq!(sp_safe.solve().expect("solve safe"), SpacerResult::Safe);

    let unsafe_script = safe_script.replace("(< x 1)", "(= x 3)");
    let sys_unsafe = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(&unsafe_script)
        .expect("parse unsafe");
    let mut sp_unsafe = Spacer::new(&mut terms, &sys_unsafe);
    assert_eq!(
        sp_unsafe.solve().expect("solve unsafe"),
        SpacerResult::Unsafe
    );
}

#[test]
fn s_split_15_soundness_never_reports_safe() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun |inv| ( Int Int Int ) Bool)
(assert (forall ( (A Int) (B Int) (C Int) ) (=> (and (and (= B 0) (= A 0) (= C 0))) (inv C B A))))
(assert (forall ( (A Int) (B Int) (C Int) (D Int) (E Int) (F Int) ) (=> (and (inv E F D) (and (= B (+ 1 F)) (= A (ite (<= 500 E) D (+ 2 D))) (= C (mod (+ 1 E) 1000)))) (inv C B A))))
(assert (forall ( (A Int) (B Int) (C Int) ) (=> (and (inv C B A) (and (= B A) (not (<= B 0)) (= C 0))) false)))
(check-sat)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse");
    let mut sp = Spacer::new(&mut terms, &sys);
    sp.set_deadline(Some(
        nixie_time::Instant::now() + std::time::Duration::from_secs(4),
    ));
    let res = sp.solve().expect("solve");
    assert_ne!(
        res,
        SpacerResult::Safe,
        "s_split_15 is UNSAFE (reachable at step 1000) and must never be reported Safe"
    );
}

/// Non-recursive helper predicates (`Step`, `Fail`) inline into the recursive
/// predicate `Inv`, eliminating extra predicates and fresh wiring variables.
#[test]
fn non_recursive_helper_predicates_inline_cleanly() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun Step (Int Int) Bool)
(declare-fun Fail () Bool)
(declare-fun Inv (Int) Bool)
(assert (forall ((a Int) (b Int)) (=> (= b (+ a 1)) (Step a b))))
(assert (forall ((x Int)) (=> (= x 0) (Inv x))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (Step x y)) (Inv y))))
(assert (forall ((x Int)) (=> (and (Inv x) (< x 0)) Fail)))
(assert (=> Fail false))
(check-sat)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse");
    let mut sp = Spacer::new(&mut terms, &sys);
    assert_eq!(sp.solve().expect("solve"), SpacerResult::Safe);
    assert_eq!(
        sp.active_preds.len(),
        1,
        "Step and Fail must be inlined away leaving only Inv"
    );
}

/// Equality-to-inequality strengthening turns `y = 0` exclusions into `y >= 1`
/// half-space invariants on additive tree CHCs (the `synthesis` family pattern).
#[test]
fn equality_to_inequality_strengthening_proves_additive_tree_safe() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun Start (Int Int) Bool)
(assert (forall ((x Int) (y Int)) (=> (and (= x 3) (= y 3)) (Start x y))))
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 1)) (Start x y))))
(assert (forall ((x Int) (y Int)) (=> (and (= x 0) (= y 2)) (Start x y))))
(assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int))
  (=> (and (Start e f) (Start c d) (= b (+ c e)) (= a (+ d f))) (Start b a))))
(assert (forall ((a Int) (b Int)) (=> (and (Start a b) (= a 3) (= b 0)) false)))
(check-sat)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse");
    let mut sp = Spacer::new(&mut terms, &sys);
    assert_eq!(sp.solve().expect("solve"), SpacerResult::Safe);
}

/// Global-guidance ray convex-hull extrapolation synthesizes relational
/// invariants (`b >= d`, `a - c <= 1`) on coupled counting loops instead of
/// diverging linearly on `b = 0, 1, 2, …`.
#[test]
fn global_guidance_ray_convex_hull_proves_upcount_safe() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun Inv (Int Int Int Int) Bool)
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (= b d) (= a 0) (>= d 0) (>= b 0) (= c 0)) (Inv a b c d))))
(assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int) (g Int) (h Int))
  (=> (and (Inv e f g h) (= g (- c 1)) (= f (+ b 1)) (= e (- a 1)) (>= h 1) (>= f 0) (= h (+ d 1)))
      (Inv a b c d))))
(assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int))
  (=> (and (Inv e f c d) (= e (- a 1)) (>= f 0) (not (>= d 1)) (= f (+ b 1)))
      (Inv a b c d))))
(assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int))
  (=> (and (Inv a b e f) (= e (- c 1)) (not (>= b 0)) (>= f 1) (= f (+ d 1)))
      (Inv a b c d))))
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (Inv a d b c) (not (>= d 0)) (not (>= c 1)) (not (= a (+ 1 b)))) false)))
(check-sat)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse");
    let mut sp = Spacer::new(&mut terms, &sys);
    sp.set_deadline(Some(
        nixie_time::Instant::now() + std::time::Duration::from_secs(5),
    ));
    assert_eq!(sp.solve().expect("solve"), SpacerResult::Safe);
}

/// Houdini init-conjunct seeding with non-strict weakening discovers jointly
/// inductive arithmetic invariants (e.g. `a <= b`, `b - c <= d`, `2a - b - c + d >= 0`).
#[test]
fn houdini_init_seeding_proves_jointly_inductive_system_safe() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun inv (Int Int Int Int) Bool)
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (>= d (- b c)) (>= d (- b a)) (not (<= b a)) (>= d (+ c (* (- 2) a) b)))
      (inv a b c d))))
(assert (forall ((a Int) (b Int) (c Int) (d Int) (e Int) (f Int) (g Int))
  (=> (and (inv b c f a)
           (= g (- a 1))
           (or (and (= d b) (= e (- c 1)) (not (= b c)))
               (and (= d (ite (<= b f) (+ 1 b) (- b 1))) (= e d) (= b c)))
           (not (= c f)))
      (inv d e f g))))
(assert (forall ((a Int) (b Int) (c Int) (d Int))
  (=> (and (inv a b c d) (<= d 0) (not (= b c))) false)))
(check-sat)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse");
    let mut sp = Spacer::new(&mut terms, &sys);
    sp.set_deadline(Some(
        nixie_time::Instant::now() + std::time::Duration::from_secs(5),
    ));
    assert_eq!(sp.solve().expect("solve"), SpacerResult::Safe);
}

/// A safety proof whose blocking queries keep asking arithmetic for a model
/// (`sally-chc-benchmarks/misc/Ex3`, the shortest of the fifteen `unknown`s
/// in `agent/memory/studies/2026-12-12-fifteen-unknowns.md`; `sat` for the
/// Horn clause set, which is `Safe` here).  The arithmetic solver's model
/// snapshot covered only the term variables whose ids fall below the number
/// of interned terms, so a term interned after a row – an incremental
/// session asserting over time, which is what this engine's persistent
/// solvers do – was read live while its equals were read from the leaf.
/// Two terms the tableau held equal published unequal, the model gate
/// refuted the candidate and blocked it, and a decidable proof came back
/// `unknown` in 0.2 s.  With the snapshot over every term's variable it is
/// proved in a quarter of a second.
#[test]
fn real_clock_safety_proof_is_not_refuted_by_the_model_gate() {
    let mut terms = TermManager::new();
    let script = "
        (set-logic HORN) (declare-fun |invariant| ( Real Real Real Real Real Real Real Real Real Real
        Real ) Bool) 
        (assert (forall ( (A Real) (B Real) (C Real) (D Real) (E Real) (F Real) (G Real) (H Real) (I
        Real) (J Real) (K Real) ) (=> (and (and (= H 0.0) (= G (+ 1.0 H)) (= F H) (= E 1.0) (= D 0.0)
        (= C (+ 1.0 D)) (= B D) (= A 1.0) (not (<= 5.0 K)) (not (<= 5.0 J)) (<= 0.0 K) (<= 0.0 J) (= I
        0.0)) ) (invariant A B C D E F G H I J K) ) ) ) 
        (assert (forall ( (A Real) (B Real) (C Real) (D Real) (E Real) (F Real) (G Real) (H Real) (I
        Real) (J Real) (K Real) (L Real) (M Real) (N Real) (O Real) (P Real) (Q Real) (R Real) (S Real)
        (T Real) (U Real) (V Real) ) (=> (and (invariant A C E G I K M O Q S U) (let ((a!1 (or (and (<=
        Q (+ (- 5.0) T)) (<= T (+ 5.0 Q)) (= P O) (= Q S) (= V U) (= H E)) (and (<= Q (+ (- 5.0) V))
        (<= V (+ 5.0 Q)) (= P M) (= Q U) (= T S) (= H G))))) (let ((a!2 (or (and a!1 (= R Q)) (and (or
        (= R S) (= R U)) (<= R S) (<= R U) (not (<= S Q)) (not (<= U Q)) (= P O) (= T S) (= V U) (= H
        G))))) (and (= J 1.0) (= I 1.0) (= F (+ 1.0 H)) (= E (+ 1.0 G)) (= D H) (= C G) (= B 1.0) (= A
        1.0) (= N (+ 1.0 P)) (= M (+ 1.0 O)) (= L P) a!2 (= K O)))) ) (invariant B D F H J L N P R T V)
        ) ) ) 
        (assert (forall ( (A Real) (B Real) (C Real) (D Real) (E Real) (F Real) (G Real) (H Real) (I
        Real) (J Real) (K Real) ) (=> (and (invariant A B C D E F G H I J K) (let ((a!1 (not (<= (-
        1.0) (+ H (* (- 1.0) D))))) (a!2 (not (<= (+ H (* (- 1.0) D)) 1.0)))) (or a!1 a!2)) ) false ) )
        ) (check-sat) (exit)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse Ex3");
    let mut spacer = Spacer::new(&mut terms, &sys);
    assert_eq!(spacer.solve().expect("solve Ex3"), SpacerResult::Safe);
}

/// A straight-line HORN chain of `n` edges: `P₀(0)`, `Pᵢ₊₁(x + 1) :- Pᵢ(x)`,
/// and a query at the end.  With `strict` the query is out of reach.
fn horn_chain(n: usize, strict: bool) -> String {
    let mut s = String::from("(set-logic HORN)\n");
    for i in 0..=n {
        s.push_str(&format!("(declare-fun P{i} (Int) Bool)\n"));
    }
    s.push_str("(assert (forall ((x Int)) (=> (= x 0) (P0 x))))\n");
    for i in 0..n {
        s.push_str(&format!(
            "(assert (forall ((x Int)(y Int)) (=> (and (P{i} x) (= y (+ x 1))) (P{} y))))\n",
            i + 1
        ));
    }
    let op = if strict { ">" } else { ">=" };
    s.push_str(&format!(
        "(assert (forall ((x Int)) (=> (and (P{n} x) ({op} x {n})) false)))\n(check-sat)"
    ));
    s
}

/// Every helper of a 64-edge chain has one definition and one use: the
/// inlining composes them into one rule, and PDR has nothing to search.
/// The pair took 4.5 G instructions before the pass existed.
#[test]
fn a_chain_of_sixty_four_edges_composes_to_one_rule() {
    for (strict, expected) in [(true, SpacerResult::Safe), (false, SpacerResult::Unsafe)] {
        let mut terms = TermManager::new();
        let sys = crate::chccomp::ChcCompParser::new(&mut terms)
            .parse(&horn_chain(64, strict))
            .expect("parse");
        let mut sp = Spacer::new(&mut terms, &sys);
        assert!(sp.initialize().expect("initialize"));
        assert_eq!(sp.norm_rules.len(), 1, "one rule after composition");
        assert!(
            sp.active_preds.is_empty(),
            "no predicate left to search over"
        );
        assert_eq!(sp.solve().expect("solve"), expected);
    }
}

/// Longer than the 128 rounds the inlining once stopped at: the second half
/// of a 256-edge chain was left for PDR, at 19 G instructions.
#[test]
fn a_chain_longer_than_the_old_round_cap_composes_too() {
    let mut terms = TermManager::new();
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(&horn_chain(256, true))
        .expect("parse");
    let mut sp = Spacer::new(&mut terms, &sys);
    assert!(sp.initialize().expect("initialize"));
    assert_eq!(sp.norm_rules.len(), 1, "one rule after composition");
    assert_eq!(sp.solve().expect("solve"), SpacerResult::Safe);
}

/// The definition and its caller spell their variables alike (`x`, `y`): the
/// inlining must give the definition's own `x` a fresh name.  Captured, the
/// definition's `y = x + 1` would become `x = x + 1` under the caller's
/// `x`, `R` would never be derived, and the reached query would read `sat`.
#[test]
fn a_definition_variable_the_caller_also_names_is_renamed() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun Q (Int) Bool)(declare-fun P (Int) Bool)(declare-fun R (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Q x))))
(assert (forall ((x Int) (y Int)) (=> (and (Q x) (= y (+ x 1))) (P y))))
(assert (forall ((x Int) (y Int)) (=> (and (P x) (= y (+ x 1))) (R y))))
(assert (forall ((x Int)) (=> (= x 3) false)))
(assert (forall ((x Int)) (=> (R x) (= x 3))))
(check-sat)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse");
    let mut sp = Spacer::new(&mut terms, &sys);
    assert_eq!(sp.solve().expect("solve"), SpacerResult::Unsafe);
}

/// A guard an intermediate edge cannot satisfy composes to `false`, and the
/// chain's end is out of reach; without it the end is reached.
#[test]
fn a_contradictory_intermediate_guard_ends_the_chain() {
    let with_guard = |guard: &str| {
        let mut s = String::from("(set-logic HORN)\n");
        for i in 0..=8 {
            s.push_str(&format!("(declare-fun P{i} (Int) Bool)\n"));
        }
        s.push_str("(assert (forall ((x Int)) (=> (= x 0) (P0 x))))\n");
        for i in 0..8 {
            s.push_str(&format!(
                "(assert (forall ((x Int)(y Int)) (=> (and (P{i} x) (= y (+ x 1)) {guard}) (P{} y))))\n",
                i + 1
            ));
        }
        s.push_str("(assert (forall ((x Int)) (=> (and (P8 x) (>= x 8)) false)))\n(check-sat)");
        s
    };
    for (guard, expected) in [
        ("(< y 5)", SpacerResult::Safe),
        ("true", SpacerResult::Unsafe),
    ] {
        let mut terms = TermManager::new();
        let sys = crate::chccomp::ChcCompParser::new(&mut terms)
            .parse(&with_guard(guard))
            .expect("parse");
        let mut sp = Spacer::new(&mut terms, &sys);
        assert_eq!(sp.solve().expect("solve"), expected, "guard {guard}");
    }
}

/// A helper with two uses is inlined into both of them; a recursive
/// predicate beside the chain is left alone (it is on a cycle), and the
/// loop's own induction still decides the system.
#[test]
fn a_helper_used_twice_composes_and_a_recursive_predicate_stays() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun Start (Int) Bool)(declare-fun Helper (Int) Bool)
(declare-fun Left (Int) Bool)(declare-fun Right (Int) Bool)
(declare-fun Loop (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Start x))))
(assert (forall ((x Int)(y Int)) (=> (and (Start x) (= y (+ x 1))) (Helper y))))
(assert (forall ((x Int)) (=> (Helper x) (Left x))))
(assert (forall ((x Int)) (=> (Helper x) (Right x))))
(assert (forall ((x Int)) (=> (Right x) (Loop x))))
(assert (forall ((x Int)(y Int)) (=> (and (Loop x) (< x 10) (= y (+ x 1))) (Loop y))))
(assert (forall ((x Int)) (=> (and (Left x) (> x 1)) false)))
(assert (forall ((x Int)) (=> (and (Loop x) (> x 10)) false)))
(check-sat)";
    let sys = crate::chccomp::ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse");
    let loop_id = sys
        .predicates()
        .find(|p| p.name == "Loop")
        .expect("Loop is declared")
        .id;
    let helper_id = sys
        .predicates()
        .find(|p| p.name == "Helper")
        .expect("Helper is declared")
        .id;
    let mut sp = Spacer::new(&mut terms, &sys);
    assert!(sp.initialize().expect("initialize"));
    assert!(
        sp.active_preds.contains(&loop_id),
        "the recursive Loop stays; found {:?}",
        sp.active_preds
    );
    assert!(
        !sp.active_preds.contains(&helper_id),
        "the helper composes away; found {:?}",
        sp.active_preds
    );
    assert_eq!(sp.solve().expect("solve"), SpacerResult::Safe);
}
