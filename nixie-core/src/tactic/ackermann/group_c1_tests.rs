//! `group_c1_tests`: tests for `ackermann`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::{TermKind, TermManager};

/// Regression: `collect_func_apps`' hand-written match ended in `_ => {}`,
/// so it never descended into `Str*`/`Fp*`/`Dt*`/`Match` nodes. An
/// application of `f` hidden under one of those was neither collected nor
/// able to taint `f`, so the *other* occurrences of `f` were
/// Ackermannized while that one stayed a real `f` -- exactly the
/// decoupling `collect_func_apps`' own doc comment says is unsound.
#[test]
fn applications_under_a_datatype_constructor_are_seen() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let a = manager.mk_int(1);
    let f_a = manager.mk_apply("f", [a], int_sort);
    // Bury f(1) under a datatype constructor, which the old walk skipped.
    let wrapped = manager.mk_dt_constructor("mk", [f_a], int_sort);
    let b = manager.mk_int(2);
    let f_b = manager.mk_apply("f", [b], int_sort);
    let eq = manager.mk_eq(wrapped, f_b);

    let tactic = AckermannizeTactic::new(&mut manager);
    let bound = tactic.collect_bound_names(&[eq]);
    let mut apps = Vec::new();
    let mut tainted = crate::prelude::FxHashSet::default();
    let mut visited = crate::prelude::FxHashSet::default();
    tactic.collect_func_apps(eq, &bound, &mut apps, &mut tainted, &mut visited);

    assert_eq!(
        apps.len(),
        2,
        "both f-applications must be collected, including the one under \
             the constructor: {apps:?}"
    );
}

/// Regression: taint used to be computed against a lexical scope stack
/// while `visited` was keyed on `TermId` alone. Because terms are
/// hash-consed, `f(x)` occurring both free and under `forall x` is one
/// `TermId`; whichever occurrence was reached first won, so the
/// quantified one could be suppressed and `f` never tainted. Taint is now
/// goal-global, which over-approximates safely.
#[test]
fn a_shared_application_under_a_binder_taints_its_symbol() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let zero = manager.mk_int(0);
    let free_use = manager.mk_eq(f_x, zero);
    let quantified_use = manager.mk_forall([("x", int_sort)], free_use);
    let p = manager.mk_apply("P", [x], bool_sort);
    let _ = p;

    // The free use is listed first so it is reached before the binder.
    let goal = Goal::new(vec![free_use, quantified_use]);
    let mut tactic = AckermannizeTactic::new(&mut manager);
    let result = tactic
        .apply_mut(&goal)
        .expect("test operation should succeed");

    assert!(
        matches!(result, TacticResult::NotApplicable),
        "f has a quantifier-bound-argument occurrence, so nothing may be \
             Ackermannized; got {result:?}"
    );
}

/// `collect_func_apps` walks with an explicit heap stack: a term far
/// deeper than any native stack could hold must return rather than abort.
#[test]
fn collect_func_apps_survives_a_deep_chain_on_a_tiny_stack() {
    const DEPTH: usize = 60_000;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let mut chain = manager.mk_int(0);
            for _ in 0..DEPTH {
                chain = manager.mk_apply("f", [chain], int_sort);
            }

            let tactic = AckermannizeTactic::new(&mut manager);
            let bound = tactic.collect_bound_names(&[chain]);
            let mut apps = Vec::new();
            let mut tainted = crate::prelude::FxHashSet::default();
            let mut visited = crate::prelude::FxHashSet::default();
            tactic.collect_func_apps(chain, &bound, &mut apps, &mut tainted, &mut visited);
            apps.len()
        })
        .expect("test thread must spawn");

    assert_eq!(handle.join().ok(), Some(DEPTH));
}

/// Sanity pin: a purely ground goal still Ackermannizes.
#[test]
fn ground_applications_are_still_eliminated() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let a = manager.mk_int(1);
    let b = manager.mk_int(2);
    let f_a = manager.mk_apply("f", [a], int_sort);
    let f_b = manager.mk_apply("f", [b], int_sort);
    let eq = manager.mk_eq(f_a, f_b);

    let goal = Goal::new(vec![eq]);
    let mut tactic = AckermannizeTactic::new(&mut manager);
    let result = tactic
        .apply_mut(&goal)
        .expect("test operation should succeed");
    let TacticResult::SubGoals(goals) = result else {
        panic!("expected ground applications to be eliminated, got {result:?}");
    };
    // No `Apply` node may survive in the transformed assertions.
    for &assertion in &goals[0].assertions {
        for sub in crate::ast::traversal::collect_subterms(assertion, tactic.manager) {
            assert!(
                !matches!(
                    tactic.manager.get(sub).map(|t| &t.kind),
                    Some(TermKind::Apply { .. })
                ),
                "an uninterpreted application survived Ackermannization"
            );
        }
    }
}
