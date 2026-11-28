//! `deep_walk_tests`: tests for `mbi`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_collect_variables_sees_apply_arguments() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let fx = manager.mk_apply("f", [x], int_sort);
    let zero = manager.mk_int(0);
    let formula = manager.mk_gt(fx, zero);

    let solver = MbiSolver::new();
    let vars = solver.collect_variables(formula, &manager);
    assert!(vars.contains(&x), "variable under an application was lost");
}

#[test]
fn test_eval_bool_shared_dag_is_fast() {
    // 55 levels of a two-strand DAG: without memoization this is 2^55
    // evaluations.
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let p = manager.mk_var("p", bool_sort);
    let q = manager.mk_var("q", bool_sort);
    let (mut a, mut b) = (p, q);
    for _ in 0..55 {
        let next_a = manager.mk_implies(a, b);
        let next_b = manager.mk_implies(b, a);
        a = next_a;
        b = next_b;
    }

    let solver = MbiSolver::new();
    let mut assign = HashMap::new();
    assign.insert(p, true);
    assign.insert(q, false);
    assert!(solver.eval_bool(a, &assign, &manager).is_some());
    assert!(solver.is_boolean_formula(a, &manager));
}

#[test]
fn test_eval_bool_ite_does_not_evaluate_untaken_branch() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let int_sort = manager.sorts.int_sort;
    let p = manager.mk_var("p", bool_sort);
    let q = manager.mk_var("q", bool_sort);
    // The else-branch is outside the propositional fragment.
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let unsupported = manager.mk_gt(x, zero);
    let ite = manager.mk_ite(p, q, unsupported);

    let solver = MbiSolver::new();
    let mut assign = HashMap::new();
    assign.insert(p, true);
    assign.insert(q, false);
    assert_eq!(solver.eval_bool(ite, &assign, &manager), Some(false));

    // Taking the unsupported branch is reported honestly.
    assign.insert(p, false);
    assert_eq!(solver.eval_bool(ite, &assign, &manager), None);
}

#[test]
fn test_eval_bool_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let bool_sort = manager.sorts.bool_sort;
            let p = manager.mk_var("p", bool_sort);
            let mut formula = p;
            for _ in 0..60_000 {
                formula = manager.mk_not(formula);
            }

            let solver = MbiSolver::new();
            let mut assign = HashMap::new();
            assign.insert(p, true);
            let value = solver.eval_bool(formula, &assign, &manager);
            let is_bool = solver.is_boolean_formula(formula, &manager);
            (value, is_bool)
        })
        .expect("thread spawn should succeed");

    let (value, is_bool) = handle.join().expect("deep evaluation must not overflow");
    // 60_000 negations is an even number of negations.
    assert_eq!(value, Some(true));
    assert!(is_bool);
}
