//! `tests`: tests for `probe`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::Solver;
use crate::literal::{LBool, Lit, Var};

fn solver_with(n: usize, clauses: &[&[i32]]) -> Solver {
    let mut s = Solver::new();
    for _ in 0..n {
        s.new_var();
    }
    for c in clauses {
        s.add_clause_dimacs(c);
    }
    s
}

#[test]
fn both_polarities_force_common_implication() {
    let mut s = solver_with(4, &[&[-1, 2], &[-2, 4], &[1, 3], &[-3, 4]]);
    assert!(s.propagate().is_none());
    let n = s.probe_both_polarities();
    assert!(n >= 1, "expected at least the intersection unit, got {n}");
    let q = Lit::pos(Var::new(3));
    assert_eq!(s.trail.lit_value(q), LBool::True);
}

#[test]
fn failed_literal_forced() {
    let mut s = solver_with(2, &[&[-1, 2], &[-1, -2]]);
    assert!(s.propagate().is_none());
    let n = s.probe_both_polarities();
    assert!(n >= 1, "expected failed literal, got {n}");
    let v = Var::new(0);
    assert!(s.trail.is_assigned(v));
    assert_eq!(s.trail.lit_value(Lit::pos(v)), LBool::False);
}
