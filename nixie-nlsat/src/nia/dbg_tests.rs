//! `dbg_tests`: tests for `nia`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::solver::NlsatSolver;
use crate::types::AtomKind;

/// Regression for the product-vs-bounds conflict certifier: the VeryMax
/// monomial shape `x ≥ 1 ∧ y ≥ 1 ∧ x·y < 1` is infeasible (x·y ≥ 1), and
/// the theory must learn the lemma instead of reporting Unknown.
#[test]
fn dbg_xy_lt1_with_lower_bounds_unsat() {
    let mut s = NlsatSolver::new();
    let x = s.new_arith_var();
    let y = s.new_arith_var();
    // atom: x - 1 < 0, asserted FALSE  ⇒  x >= 1
    let a0 = s.new_ineq_atom(
        Polynomial::sub(
            &Polynomial::from_var(x),
            &Polynomial::constant(BigRational::from_integer(1.into())),
        ),
        AtomKind::Lt,
    );
    s.add_clause(vec![s.atom_literal(a0, false)]);
    // atom: y - 1 < 0, asserted FALSE  ⇒  y >= 1
    let a1 = s.new_ineq_atom(
        Polynomial::sub(
            &Polynomial::from_var(y),
            &Polynomial::constant(BigRational::from_integer(1.into())),
        ),
        AtomKind::Lt,
    );
    s.add_clause(vec![s.atom_literal(a1, false)]);
    // atom: x*y - 1 < 0, asserted TRUE  ⇒  x*y < 1
    let xy = Polynomial::mul(&Polynomial::from_var(x), &Polynomial::from_var(y));
    let a2 = s.new_ineq_atom(
        Polynomial::sub(
            &xy,
            &Polynomial::constant(BigRational::from_integer(1.into())),
        ),
        AtomKind::Lt,
    );
    s.add_clause(vec![s.atom_literal(a2, true)]);
    let r = s.solve();
    assert_eq!(
        r,
        crate::solver::SolverResult::Unsat,
        "x,y>=1 with x*y<1 is UNSAT"
    );
}
