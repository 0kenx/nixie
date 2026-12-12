//! Integration coverage for `invariants` (structural self-checks), a module
//! that was physically present in `nixie-solver/src` but never declared in
//! `lib.rs`, and therefore never compiled, until these tests exercised it
//! through the crate's *public* surface.
//!
//! The file once covered two more modules the same way: a model minimizer,
//! deleted as unreached by the first #129 sweep, and `debug/` (state
//! visualization, event tracing, conflict explanation), which the items
//! half deleted for the same reason: nothing in the solving path invoked
//! it, and tests that exist only to keep dead code compiled are not a use.

use nixie_core::ast::TermManager;
use nixie_solver::invariants::check_all_invariants;
use nixie_solver::{Solver, SolverResult};
use num_bigint::BigInt;

#[test]
fn invariants_hold_across_a_mixed_theory_session() {
    let mut solver = Solver::new();
    let mut tm = TermManager::new();
    solver.set_logic("QF_LIA");

    let x = tm.mk_var("x", tm.sorts.int_sort);
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let p = tm.mk_var("p", tm.sorts.bool_sort);

    let zero = tm.mk_int(BigInt::from(0));
    let ten = tm.mk_int(BigInt::from(10));

    let x_ge_zero = tm.mk_ge(x, zero);
    let x_le_ten = tm.mk_le(x, ten);
    let y_gt_x = tm.mk_gt(y, x);
    let guard = tm.mk_or(vec![p, y_gt_x]);

    solver.assert(x_ge_zero, &mut tm);
    assert_eq!(check_all_invariants(&solver), Ok(()));

    solver.assert(x_le_ten, &mut tm);
    solver.assert(guard, &mut tm);
    assert_eq!(solver.check(&mut tm), SolverResult::Sat);
    assert_eq!(check_all_invariants(&solver), Ok(()));

    solver.push();
    let not_p = tm.mk_not(p);
    solver.assert(not_p, &mut tm);
    assert_eq!(solver.check(&mut tm), SolverResult::Sat);
    assert_eq!(check_all_invariants(&solver), Ok(()));

    solver.pop();
    assert_eq!(check_all_invariants(&solver), Ok(()));
    assert_eq!(solver.check(&mut tm), SolverResult::Sat);
    assert_eq!(check_all_invariants(&solver), Ok(()));
}

#[test]
fn invariants_hold_after_an_unsat_result_with_cores() {
    let mut solver = Solver::new();
    solver.set_produce_unsat_cores(true);
    let mut tm = TermManager::new();
    solver.set_logic("QF_LIA");

    let x = tm.mk_var("x", tm.sorts.int_sort);
    let one = tm.mk_int(BigInt::from(1));
    let two = tm.mk_int(BigInt::from(2));
    let x_eq_one = tm.mk_eq(x, one);
    let x_eq_two = tm.mk_eq(x, two);

    solver.assert(x_eq_one, &mut tm);
    solver.assert(x_eq_two, &mut tm);

    assert_eq!(solver.check(&mut tm), SolverResult::Unsat);
    assert_eq!(check_all_invariants(&solver), Ok(()));
}
