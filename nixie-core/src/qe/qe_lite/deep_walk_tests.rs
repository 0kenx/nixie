//! `deep_walk_tests`: tests for `qe_lite`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

/// Build `x = k ∧ p_1 ∧ ... ∧ p_n` nested so that each level of
/// [`QeLiteSolver::try_eliminate_one_exists`]'s distribution rule peels
/// off exactly one `x`-free conjunct.
fn nested_conjunction(manager: &mut TermManager, levels: usize) -> (TermId, TermId) {
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let x = manager.mk_var("x", int_sort);
    let k = manager.mk_int(7);
    let mut body = manager.mk_eq(x, k);
    for i in 0..levels {
        let free = manager.mk_var(&format!("p{i}"), bool_sort);
        body = manager.mk_and([free, body]);
    }
    (x, body)
}

#[test]
fn test_nested_distribution_pin() {
    let mut manager = TermManager::new();
    let (x, body) = nested_conjunction(&mut manager, 3);
    let mut solver = QeLiteSolver::new();
    let eliminated = solver
        .try_eliminate_one_exists(x, body, &mut manager)
        .expect("the variable is definitionally determined");
    assert!(
        !contains_var(eliminated, x, &manager),
        "the eliminated variable must be gone"
    );
}

#[test]
fn test_nested_distribution_deep_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let (x, body) = nested_conjunction(&mut manager, 20_000);
            let mut solver = QeLiteSolver::new();
            let eliminated = solver.try_eliminate_one_exists(x, body, &mut manager);
            eliminated.map(|t| contains_var(t, x, &manager))
        })
        .expect("thread spawn should succeed");

    assert_eq!(
        handle.join().expect("deep elimination must not overflow"),
        Some(false)
    );
}
