//! `tests`: tests for `arith`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_arith_checker_creation() {
    let checker = ArithChecker::new();
    assert_eq!(checker.name(), "arithmetic");
}

#[test]
fn test_arith_config_default() {
    let config = ArithCheckConfig::default();
    assert!(config.check_overflow);
    assert!(config.exact_arithmetic);
}

#[test]
fn test_arith_conflict_tautology_is_valid() {
    // A clause containing p and ¬p is a sound theory-independent conflict.
    let checker = ArithChecker::new();
    let t1 = TermId::from(1u32);
    let clause = vec![Literal::pos(t1), Literal::neg(t1)];
    assert!(checker.check_conflict(&clause).is_valid());
}

#[test]
fn test_arith_conflict_empty_is_invalid() {
    let checker = ArithChecker::new();
    assert!(checker.check_conflict(&[]).is_invalid());
}

#[test]
fn test_arith_conflict_non_tautology_is_unknown_not_valid() {
    // Regression: an uncertifiable conflict must NOT be rubber-stamped Valid.
    let checker = ArithChecker::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);
    let clause = vec![Literal::pos(t1), Literal::neg(t2)];
    let result = checker.check_conflict(&clause);
    assert!(!result.is_valid());
    assert!(!result.is_invalid());
}

#[test]
fn test_arith_propagation_check() {
    let checker = ArithChecker::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);

    // Explanation contains the propagated literal -> entailed -> Valid.
    assert!(
        checker
            .check_propagation(Literal::pos(t1), &[Literal::pos(t1), Literal::pos(t2)])
            .is_valid()
    );
    // Explanation does not entail the literal -> Unknown, never Valid.
    let result = checker.check_propagation(Literal::pos(t1), &[Literal::pos(t2)]);
    assert!(!result.is_valid() && !result.is_invalid());
}

#[test]
fn test_arith_model_check() {
    let checker = ArithChecker::new();
    let t1 = TermId::from(1u32);
    // Empty model is vacuously consistent.
    assert!(checker.check_model(&[]).is_valid());
    // A non-empty model cannot be certified without term evaluation.
    let result = checker.check_model(&[(t1, true)]);
    assert!(!result.is_valid() && !result.is_invalid());
}

#[test]
fn test_arith_stats() {
    let mut checker = ArithChecker::new();
    let stats = checker.stats();
    assert_eq!(stats.conflict_checks, 0);

    checker.reset_stats();
    let stats = checker.stats();
    assert_eq!(stats.conflict_checks, 0);
}
