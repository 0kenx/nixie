//! `d15_probe`: tests for `trans`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;
use num_traits::Zero;
use rustc_hash::FxHashMap;

#[test]
fn delta_weakening_widens_the_admissible_window() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.real_sort);
    let sin_t = m.mk_sin(x);
    let lo32 = m.mk_real(Rational64::new(32, 10));
    let hi33 = m.mk_real(Rational64::new(33, 10));
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let sx = prob.intern_term(sin_t, &m, &mut cache).unwrap();
    let xv = prob.intern_term(x, &m, &mut cache).unwrap();
    prob.add_constraint(sx, Rational64::zero(), Cmp::Eq, 0.15);
    prob.add_constraint(xv, Rational64::new(32, 10), Cmp::Ge, 0.15);
    prob.add_constraint(xv, Rational64::new(33, 10), Cmp::Le, 0.15);
    let _ = (lo32, hi33);
    let out = solve_conjunction(&mut prob, &TransOptions::default());
    tracing::debug!("[d15] {out:?}");
    assert!(matches!(out, TransOutcome::DeltaSat { .. }), "got {out:?}");
}
