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

    let raw_cube = Generalizer::extract_cube(spacer.terms, post);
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

// ======== a query or init rule with a variable of its own ========

/// `Inv(x) ∧ x' = x + 1 ∧ x' > 3 → false` over `x = 0 → Inv(x)`, `Inv(x)
/// ∧ x' = x + 1 → Inv(x')`: the bad step exists (from `x = 3`), and the
/// engine answered `Safe`, learning `¬(x' = x + 1 ∧ x' > 3)` with `x'`
/// free – an existential of the rule read as one constant shared by every
/// lemma. A rule whose constraint becomes a state fact may carry no
/// variable of its own; one that does is outside the fragment, and the
/// answer is `Unknown`, never a verdict.
#[test]
fn a_query_with_a_variable_of_its_own_is_outside_the_fragment() {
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
    assert!(
        matches!(spacer.solve(), Ok(SpacerResult::Unknown)),
        "a rule with a variable of its own is refused, not answered"
    );
}

/// The same for an init rule: a witness of the initial state is a variable
/// the fact `F_0` would carry dangling.
#[test]
fn an_init_rule_with_a_witness_is_outside_the_fragment() {
    let mut terms = TermManager::new();
    let is = terms.sorts.int_sort;
    let (x, c) = (terms.mk_var("x", is), terms.mk_var("c", is));
    let one = terms.mk_int(1);
    let mut system = ChcSystem::new();
    let inv = system.declare_predicate("Inv", [is]);
    let v = [("x".to_string(), is)];
    let v2 = [("x".to_string(), is), ("c".to_string(), is)];
    // x = c + 1 -> Inv(x)
    let plus = terms.mk_add([c, one]);
    let init = terms.mk_eq(x, plus);
    system.add_init_rule(v2, init, inv, [x]);
    system.add_query(
        v.clone(),
        [PredicateApp::new(inv, [x])],
        terms.mk_lt(x, one),
    );
    let mut spacer = Spacer::new(&mut terms, &system);
    assert!(matches!(spacer.solve(), Ok(SpacerResult::Unknown)));
}
