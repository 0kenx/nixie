//! `tests`: tests for `virtual_substitution`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_collect_candidates_descends_below_negation() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let bound = manager.mk_int(3);
    let atom = manager.mk_gt(x, bound);
    let formula = manager.mk_not(atom);

    let mut lower_bounds = Vec::new();
    let mut equalities = Vec::new();
    collect_candidates(formula, x, &manager, &mut lower_bounds, &mut equalities);

    // The bound below the negation must not be dropped.
    assert_eq!(lower_bounds, vec![bound]);
    assert!(equalities.is_empty());
}

#[test]
fn test_collect_candidates_conjunction_pin() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let lo = manager.mk_int(1);
    let eq_rhs = manager.mk_int(7);
    let gt = manager.mk_gt(x, lo);
    let eq = manager.mk_eq(x, eq_rhs);
    let formula = manager.mk_and([gt, eq]);

    let mut lower_bounds = Vec::new();
    let mut equalities = Vec::new();
    collect_candidates(formula, x, &manager, &mut lower_bounds, &mut equalities);

    assert_eq!(lower_bounds, vec![lo]);
    assert_eq!(equalities, vec![eq_rhs]);
}

#[test]
fn test_collect_candidates_shared_dag_is_fast() {
    // 55 levels of a two-strand DAG: 2^55 nodes if shared sub-terms were
    // re-expanded.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let one = manager.mk_int(1);
    let mut a = manager.mk_gt(x, zero);
    let mut b = manager.mk_gt(x, one);
    for _ in 0..55 {
        let next_a = manager.mk_implies(a, b);
        let next_b = manager.mk_implies(b, a);
        a = next_a;
        b = next_b;
    }

    let mut lower_bounds = Vec::new();
    let mut equalities = Vec::new();
    collect_candidates(a, x, &manager, &mut lower_bounds, &mut equalities);
    lower_bounds.sort_by_key(|t| t.0);
    let mut expected = vec![zero, one];
    expected.sort_by_key(|t| t.0);
    assert_eq!(lower_bounds, expected);
}

#[test]
fn test_collect_candidates_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let zero = manager.mk_int(0);
            let mut formula = manager.mk_gt(x, zero);
            for _ in 0..60_000 {
                formula = manager.mk_not(formula);
            }

            let mut lower_bounds = Vec::new();
            let mut equalities = Vec::new();
            collect_candidates(formula, x, &manager, &mut lower_bounds, &mut equalities);
            lower_bounds.len()
        })
        .expect("thread spawn should succeed");

    assert_eq!(handle.join().expect("deep walk must not overflow"), 1);
}

#[test]
fn test_simplify_formula_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let zero = manager.mk_int(0);
            let mut formula = manager.mk_gt(x, zero);
            for _ in 0..20_000 {
                formula = manager.mk_not(formula);
            }
            simplify_formula(formula, &mut manager)
        })
        .expect("thread spawn should succeed");

    // Returning at all is the proof that the walk is iterative.
    let _ = handle.join().expect("deep simplify must not overflow");
}
