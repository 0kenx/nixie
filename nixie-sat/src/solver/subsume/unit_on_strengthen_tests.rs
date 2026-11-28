//! `unit_on_strengthen_tests`: tests for `subsume`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::Solver;
use crate::literal::{LBool, Lit, Var};

#[test]
fn binary_ssr_forces_unit_immediately() {
    let mut s = Solver::new();
    for _ in 0..2 {
        s.new_var();
    }
    s.add_clause_dimacs(&[1, 2]);
    s.add_clause_dimacs(&[1, -2]);
    assert!(s.propagate().is_none());
    let (sub, stren) = s.backward_subsume_round();
    assert!(stren >= 1 || sub >= 1, "sub={sub} stren={stren}");
    assert_eq!(s.trail.lit_value(Lit::pos(Var::new(0))), LBool::True);
}
