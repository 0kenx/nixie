//! `tests`: tests for `fm_advanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_creation() {
    let tactic = FmAdvancedTactic::new();
    assert_eq!(tactic.stats().vars_eliminated, 0);
}

#[test]
fn test_inequality_trivial() {
    // 0 ≤ -1 (trivially true)
    let ineq = LinearInequality::new(vec![], BigRational::from_integer(BigInt::from(-1)));

    assert!(ineq.is_trivial());
}

#[test]
fn test_inequality_contradictory() {
    // 0 ≤ 1 (contradiction)
    let ineq = LinearInequality::new(vec![], BigRational::from_integer(BigInt::from(1)));

    assert!(ineq.is_contradictory());
}

#[test]
fn test_normalize_gcd() {
    // 2x + 4y + 6 ≤ 0  =>  x + 2y + 3 ≤ 0
    let ineq = LinearInequality::new(
        vec![
            BigRational::from_integer(BigInt::from(2)),
            BigRational::from_integer(BigInt::from(4)),
        ],
        BigRational::from_integer(BigInt::from(6)),
    );

    let normalized = ineq.normalize_gcd();

    assert_eq!(
        normalized.coeffs[0],
        BigRational::from_integer(BigInt::from(1))
    );
    assert_eq!(
        normalized.coeffs[1],
        BigRational::from_integer(BigInt::from(2))
    );
    assert_eq!(
        normalized.constant,
        BigRational::from_integer(BigInt::from(3))
    );
}

#[test]
fn test_partition_constraints() {
    let tactic = FmAdvancedTactic::new();

    let ineq1 = LinearInequality::new(
        vec![BigRational::from_integer(BigInt::from(1))],
        BigRational::zero(),
    ); // x ≤ 0

    let ineq2 = LinearInequality::new(
        vec![BigRational::from_integer(BigInt::from(-1))],
        BigRational::zero(),
    ); // -x ≤ 0 (x ≥ 0)

    let (lower, upper, _other) = tactic.partition_constraints(0, &[ineq1, ineq2]);

    assert_eq!(upper.len(), 1);
    assert_eq!(lower.len(), 1);
}

#[test]
fn test_eliminate_variable() {
    let mut tactic = FmAdvancedTactic::new();

    let mut system = ConstraintSystem::new(2);

    // x ≤ 5
    system.add(LinearInequality::new(
        vec![
            BigRational::from_integer(BigInt::from(1)),
            BigRational::zero(),
        ],
        BigRational::from_integer(BigInt::from(-5)),
    ));

    // -x ≤ -2 (x ≥ 2)
    system.add(LinearInequality::new(
        vec![
            BigRational::from_integer(BigInt::from(-1)),
            BigRational::zero(),
        ],
        BigRational::from_integer(BigInt::from(2)),
    ));

    let _result = tactic.eliminate_variable(0, &system);

    // Should generate constraint: 2 ≤ 5 (or equivalent)
    // May be empty after simplification if trivial
    assert_eq!(tactic.stats().vars_eliminated, 1);
}

#[test]
fn test_constraint_system() {
    let mut system = ConstraintSystem::new(2);

    assert!(system.is_empty());

    system.add(LinearInequality::new(
        vec![BigRational::one(), BigRational::zero()],
        BigRational::zero(),
    ));

    assert!(!system.is_empty());
}

#[test]
fn test_remove_subsumed() {
    let mut tactic = FmAdvancedTactic::new();

    let ineq = LinearInequality::new(vec![BigRational::one()], BigRational::zero());

    // Add duplicate
    let constraints = vec![ineq.clone(), ineq];

    let result = tactic.remove_subsumed(constraints);

    // Should remove one duplicate
    assert_eq!(result.len(), 1);
}

#[test]
fn test_apply() {
    let mut tactic = FmAdvancedTactic::new();

    let mut system = ConstraintSystem::new(1);
    system.add(LinearInequality::new(
        vec![BigRational::one()],
        BigRational::from_integer(BigInt::from(-5)),
    ));

    let _result = tactic.apply(system);

    assert_eq!(tactic.stats().vars_eliminated, 1);
}
