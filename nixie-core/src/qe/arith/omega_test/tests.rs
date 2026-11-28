//! `tests`: tests for `omega_test`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tester_creation() {
    let tester = OmegaTester::default_config();
    assert_eq!(tester.stats().vars_eliminated, 0);
}

#[test]
fn test_add_constraint() {
    let mut tester = OmegaTester::default_config();
    let mut coeffs = FxHashMap::default();
    coeffs.insert(0, 1);

    tester.add_constraint(LinearConstraint::new(coeffs, 10));
    assert_eq!(tester.constraints.len(), 1);
}

#[test]
fn test_extract_bounds() {
    let mut tester = OmegaTester::default_config();

    // x ≥ 5 (equivalently -x ≤ -5, so coeff of x is -1)
    let mut coeffs1 = FxHashMap::default();
    coeffs1.insert(0, -1);
    tester.add_constraint(LinearConstraint::new(coeffs1, -5));

    // x ≤ 10 (coeff of x is 1)
    let mut coeffs2 = FxHashMap::default();
    coeffs2.insert(0, 1);
    tester.add_constraint(LinearConstraint::new(coeffs2, 10));

    let (lower, upper) = tester.extract_bound_indices(0);
    assert_eq!(lower.len(), 1); // x ≤ 10
    assert_eq!(upper.len(), 1); // -x ≤ -5 (upper bound)
}

#[test]
fn test_eliminate() {
    let mut tester = OmegaTester::default_config();
    let mut coeffs = FxHashMap::default();
    coeffs.insert(0, 1);

    tester.add_constraint(LinearConstraint::new(coeffs, 10));

    let result = tester.eliminate(0);
    assert!(matches!(
        result,
        OmegaResult::Satisfiable | OmegaResult::Unknown
    ));
    assert_eq!(tester.stats().vars_eliminated, 1);
}

#[test]
fn test_stats() {
    let mut tester = OmegaTester::default_config();
    tester.stats.vars_eliminated = 5;

    assert_eq!(tester.stats().vars_eliminated, 5);

    tester.reset_stats();
    assert_eq!(tester.stats().vars_eliminated, 0);
}

/// Helper: `Σ coeffs ≤ rhs` from `(var, coeff)` pairs.
fn constraint(pairs: &[(VarId, i64)], rhs: i64) -> LinearConstraint {
    let mut coeffs = FxHashMap::default();
    for &(v, c) in pairs {
        coeffs.insert(v, c);
    }
    LinearConstraint::new(coeffs, rhs)
}

#[test]
fn test_real_shadow_detects_unsat() {
    // x ≤ 3  ∧  x ≥ 5  (i.e. -x ≤ -5) – empty interval.
    let mut tester = OmegaTester::default_config();
    tester.add_constraint(constraint(&[(0, 1)], 3));
    tester.add_constraint(constraint(&[(0, -1)], -5));

    assert_eq!(tester.eliminate(0), OmegaResult::Unsatisfiable);
    assert!(tester.stats().real_shadow_checks >= 1);
}

#[test]
fn test_dark_shadow_detects_sat() {
    // 2x ≤ 7  ∧  2x ≥ 3 (i.e. -2x ≤ -3): integers 2, 3 lie in [1.5, 3.5].
    let mut tester = OmegaTester::default_config();
    tester.add_constraint(constraint(&[(0, 2)], 7));
    tester.add_constraint(constraint(&[(0, -2)], -3));

    assert_eq!(tester.eliminate(0), OmegaResult::Satisfiable);
    assert!(tester.stats().dark_shadow_checks >= 1);
}

#[test]
fn test_gray_shadow_is_unknown() {
    // 3x ≤ 4 ∧ 3x ≥ 3: real shadow feasible but dark shadow fails, so the
    // Omega test (without the splitting recursion) honestly reports Unknown
    // rather than fabricating an answer.
    let mut tester = OmegaTester::default_config();
    tester.add_constraint(constraint(&[(0, 3)], 4));
    tester.add_constraint(constraint(&[(0, -3)], -3));

    assert_eq!(tester.eliminate(0), OmegaResult::Unknown);
}

#[test]
fn test_other_variables_are_unknown() {
    // x ≤ y ∧ x ≥ 0 – projection still depends on y → Unknown.
    let mut tester = OmegaTester::default_config();
    tester.add_constraint(constraint(&[(0, 1), (1, -1)], 0)); // x - y ≤ 0
    tester.add_constraint(constraint(&[(0, -1)], 0)); // -x ≤ 0

    assert_eq!(tester.eliminate(0), OmegaResult::Unknown);
}

#[test]
fn test_constant_contradiction_is_unsat() {
    // A variable-free contradictory constraint 0 ≤ -1.
    let mut tester = OmegaTester::default_config();
    tester.add_constraint(constraint(&[(0, 1)], 10));
    tester.add_constraint(constraint(&[], -1));

    assert_eq!(tester.eliminate(0), OmegaResult::Unsatisfiable);
}
