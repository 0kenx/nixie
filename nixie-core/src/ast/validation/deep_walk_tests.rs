//! `deep_walk_tests`: tests for `validation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::{Model, TermManager};

#[test]
fn test_eval_term_shared_dag_is_fast() {
    // 55 levels of a two-strand DAG: each level has two nodes, each
    // referencing both nodes of the level below, so an evaluator without
    // a cache performs 2^55 evaluations.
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

    let mut model = Model::new();
    model.assign_bool(p, true);
    model.assign_bool(q, false);
    assert!(matches!(
        eval_term(a, &manager, &model),
        Some(ModelValue::Bool(_))
    ));
}

#[test]
fn test_eval_term_short_circuits_conjunction() {
    // `false ∧ unassigned` is `false`, not "unknown": the recursive
    // evaluator short-circuited and so must the iterative one.
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let unassigned = manager.mk_var("q", bool_sort);
    let f = manager.mk_bool(false);
    let conj = manager.mk_and([f, unassigned]);

    let model = Model::new();
    assert_eq!(
        eval_term(conj, &manager, &model),
        Some(ModelValue::Bool(false))
    );

    let t = manager.mk_bool(true);
    let disj = manager.mk_or([t, unassigned]);
    assert_eq!(
        eval_term(disj, &manager, &model),
        Some(ModelValue::Bool(true))
    );
}

#[test]
fn test_eval_term_ite_only_takes_selected_branch() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let cond = manager.mk_var("c", bool_sort);
    let unassigned = manager.mk_var("q", bool_sort);
    let t = manager.mk_bool(true);
    let ite = manager.mk_ite(cond, t, unassigned);

    let mut model = Model::new();
    model.assign_bool(cond, true);
    assert_eq!(
        eval_term(ite, &manager, &model),
        Some(ModelValue::Bool(true))
    );

    model.assign_bool(cond, false);
    assert_eq!(eval_term(ite, &manager, &model), None);
}

#[test]
fn test_eval_term_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let bool_sort = manager.sorts.bool_sort;
            let p = manager.mk_var("p", bool_sort);
            let mut term = p;
            for _ in 0..60_000 {
                term = manager.mk_not(term);
            }

            let mut model = Model::new();
            model.assign_bool(p, true);
            eval_term(term, &manager, &model)
        })
        .expect("thread spawn should succeed");

    // An even number of negations of `true`.
    assert_eq!(
        handle.join().expect("deep evaluation must not overflow"),
        Some(ModelValue::Bool(true))
    );
}
