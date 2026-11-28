//! `tests`: tests for `invariants`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn fresh_solver_satisfies_all_invariants() {
    let solver = Solver::new();
    assert_eq!(check_all_invariants(&solver), Ok(()));
    solver.debug_check_invariants("fresh");
}
