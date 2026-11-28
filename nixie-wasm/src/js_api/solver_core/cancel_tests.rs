//! `cancel_tests`: tests for `solver_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use crate::WasmSolver;

#[test]
fn check_sat_honors_a_pending_cancellation() {
    let mut solver = WasmSolver::new();
    solver.set_logic("QF_UF");
    solver
        .declare_const("p", "Bool")
        .expect("declare_const should succeed");
    solver
        .assert_formula("p")
        .expect("assert_formula should succeed");

    // Without cancellation, this trivially satisfiable problem reports sat.
    assert_eq!(solver.check_sat(), "sat");

    solver.cancel();
    assert!(solver.is_cancelled());
    // A cancelled solver must not silently report "sat"/"unsat" for a
    // check it was asked not to perform.
    assert_eq!(solver.check_sat(), "unknown");
    // The cancellation is sticky across repeated checkSat() calls...
    assert_eq!(solver.check_sat(), "unknown");
}

#[test]
fn reset_clears_a_pending_cancellation() {
    let mut solver = WasmSolver::new();
    solver.set_logic("QF_UF");
    solver.declare_const("p", "Bool").unwrap();
    solver.assert_formula("p").unwrap();

    solver.cancel();
    assert_eq!(solver.check_sat(), "unknown");

    // ...until an explicit reset() clears it, matching `cancelled`'s
    // existing documented reset-clears-it contract.
    solver.reset();
    assert!(!solver.is_cancelled());
    solver.set_logic("QF_UF");
    solver.declare_const("p", "Bool").unwrap();
    solver.assert_formula("p").unwrap();
    assert_eq!(solver.check_sat(), "sat");
}
