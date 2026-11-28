//! `tests`: tests for `promise_wrapper`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_async_solver_creation() {
    let solver = AsyncSolver::new();
    assert!(!*solver.cancelled.borrow());
}

#[test]
fn test_promise_batch() {
    let batch = PromiseBatch::new();
    assert_eq!(batch.length(), 0);
}

#[test]
fn test_cancellation() {
    let solver = AsyncSolver::new();
    assert!(!*solver.cancelled.borrow());

    solver.cancel();
    assert!(*solver.cancelled.borrow());

    solver.reset_cancellation();
    assert!(!*solver.cancelled.borrow());
}
