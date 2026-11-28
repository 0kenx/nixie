//! `tests`: tests for `trans`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermId;
use nixie_core::ast::TermManager;

fn manager() -> TermManager {
    TermManager::new()
}

/// Build a one-variable problem from the expression term `e` (which
/// mentions `x`): used to test the engine without the solver-side
/// collector.
fn one_var_problem(
    m: &mut TermManager,
    x: TermId,
    e: TermId,
    cmp: Cmp,
    rhs: Rational64,
) -> (TransProblem, TermId) {
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let root = prob.intern_term(e, m, &mut cache).expect("in fragment");
    prob.add_constraint(root, rhs, cmp, 0.001);
    (prob, x)
}

#[test]
fn exp_eq_two_is_delta_sat_near_ln2() {
    let mut m = manager();
    let x = m.mk_var("x", m.sorts.real_sort);
    let e = m.mk_exp(x);
    let (mut prob, x) = one_var_problem(&mut m, x, e, Cmp::Eq, Rational64::from_integer(2));
    let out = solve_conjunction(&mut prob, &TransOptions::default());
    match out {
        TransOutcome::DeltaSat { values } => {
            assert_eq!(values.len(), 1);
            let v = values[0].to_f64().unwrap();
            assert!((v - core::f64::consts::LN_2).abs() < 1e-3, "got {v}");
        }
        other => panic!("expected DeltaSat, got {other:?}"),
    }
    let _ = x;
}

#[test]
fn exp_upper_bound_unsat() {
    // x ≥ 1 ∧ exp(x) ≤ 1: exp(1) = e ≈ 2.718 > 1 + δ.
    let mut m = manager();
    let x = m.mk_var("x", m.sorts.real_sort);
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let xv = prob.intern_term(x, &m, &mut cache).unwrap();
    let ex = prob.intern_term(m.mk_exp(x), &m, &mut cache).unwrap();
    prob.add_constraint(xv, Rational64::from_integer(1), Cmp::Ge, 0.001);
    prob.add_constraint(ex, Rational64::from_integer(1), Cmp::Le, 0.001);
    match solve_conjunction(&mut prob, &TransOptions::default()) {
        TransOutcome::Unsat { culprits } => {
            assert!(!culprits.is_empty());
        }
        other => panic!("expected Unsat, got {other:?}"),
    }
}

#[test]
fn sin_root_in_interval() {
    // sin(x) = 0 ∧ x ≥ 3 ∧ x ≤ 3.5: root at π ≈ 3.14159.
    let mut m = manager();
    let x = m.mk_var("x", m.sorts.real_sort);
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let xv = prob.intern_term(x, &m, &mut cache).unwrap();
    let sx = prob.intern_term(m.mk_sin(x), &m, &mut cache).unwrap();
    prob.add_constraint(sx, Rational64::from_integer(0), Cmp::Eq, 0.001);
    prob.add_constraint(xv, Rational64::new(3, 1), Cmp::Ge, 0.001);
    prob.add_constraint(xv, Rational64::new(35, 10), Cmp::Le, 0.001);
    match solve_conjunction(&mut prob, &TransOptions::default()) {
        TransOutcome::DeltaSat { values } => {
            let v = values[0].to_f64().unwrap();
            assert!((v - core::f64::consts::PI).abs() < 1e-2, "got {v}");
        }
        other => panic!("expected DeltaSat, got {other:?}"),
    }
}

#[test]
fn log_domain_and_unsat() {
    // log(x) ≥ 1 ∧ x ≤ 2: log(2) ≈ 0.693 < 1 − δ.
    let mut m = manager();
    let x = m.mk_var("x", m.sorts.real_sort);
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let xv = prob.intern_term(x, &m, &mut cache).unwrap();
    let lx = prob.intern_term(m.mk_log(x), &m, &mut cache).unwrap();
    prob.add_constraint(lx, Rational64::from_integer(1), Cmp::Ge, 0.001);
    prob.add_constraint(xv, Rational64::from_integer(2), Cmp::Le, 0.001);
    match solve_conjunction(&mut prob, &TransOptions::default()) {
        TransOutcome::Unsat { .. } => {}
        other => panic!("expected Unsat, got {other:?}"),
    }
}

#[test]
fn sqrt_witness_and_atan() {
    // sqrt(x) = 2 ⇒ x = 4.
    let mut m = manager();
    let x = m.mk_var("x", m.sorts.real_sort);
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let xv = prob.intern_term(x, &m, &mut cache).unwrap();
    let sx = prob.intern_term(m.mk_sqrt(x), &m, &mut cache).unwrap();
    prob.add_constraint(sx, Rational64::from_integer(2), Cmp::Eq, 0.001);
    let out = solve_conjunction(&mut prob, &TransOptions::default());
    match out {
        TransOutcome::DeltaSat { values } => {
            let v = values[0].to_f64().unwrap();
            assert!((v - 4.0).abs() < 1e-3, "got {v}");
        }
        other => panic!("expected DeltaSat, got {other:?}"),
    }
    // atan(x) = π/4-ish: atan(1) = 0.7853981…
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let ax = prob.intern_term(m.mk_atan(x), &m, &mut cache).unwrap();
    prob.add_constraint(
        ax,
        Rational64::new(7853981633974483, 10_000_000_000_000_000),
        Cmp::Eq,
        0.001,
    );
    match solve_conjunction(&mut prob, &TransOptions::default()) {
        TransOutcome::DeltaSat { values } => {
            let v = values[0].to_f64().unwrap();
            assert!((v - 1.0).abs() < 1e-2, "got {v}");
        }
        other => panic!("expected DeltaSat, got {other:?}"),
    }
    let _ = xv;
}

#[test]
fn unbounded_sum_is_sat_by_point_witness() {
    // x + y ≤ 5 with both free: the midpoint (0, 0) verifies.
    let mut m = manager();
    let x = m.mk_var("x", m.sorts.real_sort);
    let y = m.mk_var("y", m.sorts.real_sort);
    let mut prob = TransProblem::default();
    let mut cache = FxHashMap::default();
    let sum = prob.intern_term(m.mk_add([x, y]), &m, &mut cache).unwrap();
    prob.add_constraint(sum, Rational64::from_integer(5), Cmp::Le, 0.001);
    match solve_conjunction(&mut prob, &TransOptions::default()) {
        TransOutcome::DeltaSat { .. } => {}
        other => panic!("expected DeltaSat, got {other:?}"),
    }
}
