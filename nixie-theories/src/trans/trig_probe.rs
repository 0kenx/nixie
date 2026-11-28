//! `trig_probe`: tests for `trans`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;
use num_traits::Zero;
use rustc_hash::FxHashMap;

/// sin²(x) + cos²(x) = 0 through the purified form (s = sin x, c = cos
/// x), x bounded to [0, 6]: bisection covers a bounded domain, so the
/// refutation completes.
#[test]
fn probe_pythagorean_zero_bounded() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.real_sort);
    let s = m.mk_var("s", m.sorts.real_sort);
    let c = m.mk_var("c", m.sorts.real_sort);
    let six = m.mk_real(Rational64::from_integer(6));
    let sin_t = m.mk_sin(x);
    let cos_t = m.mk_cos(x);
    let sub1 = m.mk_sub(s, sin_t);
    let sub2 = m.mk_sub(c, cos_t);
    let s2 = m.mk_mul([s, s]);
    let c2 = m.mk_mul([c, c]);
    let sum_term = m.mk_add([s2, c2]);
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let d1 = prob.intern_term(sub1, &m, &mut cache).unwrap();
    let d2 = prob.intern_term(sub2, &m, &mut cache).unwrap();
    let sum = prob.intern_term(sum_term, &m, &mut cache).unwrap();
    let z = Rational64::zero();
    prob.add_constraint(d1, z, Cmp::Eq, 0.001);
    prob.add_constraint(d2, z, Cmp::Eq, 0.001);
    prob.add_constraint(sum, z, Cmp::Eq, 0.001);
    // x ∈ [0, 6].
    let xv = prob.intern_term(x, &m, &mut cache).unwrap();
    let sixv = prob.intern_term(six, &m, &mut cache).unwrap();
    let _ = sixv;
    prob.add_constraint(xv, Rational64::zero(), Cmp::Ge, 0.001);
    prob.add_constraint(xv, Rational64::from_integer(6), Cmp::Le, 0.001);
    let out = solve_conjunction(&mut prob, &TransOptions::default());
    assert!(
        matches!(out, TransOutcome::Unsat { .. }),
        "bounded sin^2 + cos^2 = 0 is refutable, got {out:?}"
    );
}

/// The UNBOUNDED form: pure bisection cannot exhaust ℝ for a periodic
/// identity – the honest verdict is `Unknown` (dReal shares this
/// limitation; refuting it needs periodicity reasoning ICP does not
/// carry).  This test pins that we never GUESS either direction.
#[test]
fn probe_pythagorean_zero_unbounded_is_unknown() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.real_sort);
    let s = m.mk_var("s", m.sorts.real_sort);
    let c = m.mk_var("c", m.sorts.real_sort);
    let sin_t = m.mk_sin(x);
    let cos_t = m.mk_cos(x);
    let sub1 = m.mk_sub(s, sin_t);
    let sub2 = m.mk_sub(c, cos_t);
    let s2 = m.mk_mul([s, s]);
    let c2 = m.mk_mul([c, c]);
    let sum_term = m.mk_add([s2, c2]);
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let d1 = prob.intern_term(sub1, &m, &mut cache).unwrap();
    let d2 = prob.intern_term(sub2, &m, &mut cache).unwrap();
    let sum = prob.intern_term(sum_term, &m, &mut cache).unwrap();
    let z = Rational64::zero();
    prob.add_constraint(d1, z, Cmp::Eq, 0.001);
    prob.add_constraint(d2, z, Cmp::Eq, 0.001);
    prob.add_constraint(sum, z, Cmp::Eq, 0.001);
    let out = solve_conjunction(&mut prob, &TransOptions::default());
    assert!(
        matches!(out, TransOutcome::Unknown),
        "unbounded periodic identity must stay Unknown, got {out:?}"
    );
}
