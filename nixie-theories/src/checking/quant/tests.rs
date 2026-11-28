//! `tests`: tests for `quant`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_quant_checker_creation() {
    let checker = QuantChecker::new();
    assert_eq!(checker.name(), "quantifier");
    assert_eq!(checker.max_depth, 10);
    assert!(checker.check_skolem);
}

#[test]
fn test_quant_with_max_depth() {
    let checker = QuantChecker::with_max_depth(5);
    assert_eq!(checker.max_depth, 5);
}

#[test]
fn test_quant_conflict_empty() {
    let checker = QuantChecker::new();
    let result = checker.check_conflict(&[]);
    assert!(result.is_invalid());
}

#[test]
fn test_quant_conflict_tautology_valid_but_plain_unknown() {
    let checker = QuantChecker::new();
    let t1 = TermId::from(1u32);
    assert!(
        checker
            .check_conflict(&[Literal::pos(t1), Literal::neg(t1)])
            .is_valid()
    );
    let result = checker.check_conflict(&[Literal::pos(t1)]);
    assert!(!result.is_valid() && !result.is_invalid());
}

#[test]
fn test_quant_propagation() {
    let checker = QuantChecker::new();
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);

    assert!(
        checker
            .check_propagation(Literal::pos(t1), &[Literal::pos(t1)])
            .is_valid()
    );
    let result = checker.check_propagation(Literal::pos(t1), &[Literal::pos(t2)]);
    assert!(!result.is_valid() && !result.is_invalid());
}

#[test]
fn test_quant_model_check() {
    let checker = QuantChecker::new();
    let t1 = TermId::from(1u32);
    assert!(checker.check_model(&[]).is_valid());
    let result = checker.check_model(&[(t1, true)]);
    assert!(!result.is_valid() && !result.is_invalid());
}

#[test]
fn test_set_max_depth() {
    let mut checker = QuantChecker::new();
    assert_eq!(checker.max_depth, 10);

    checker.set_max_depth(20);
    assert_eq!(checker.max_depth, 20);
}

#[test]
fn test_set_check_skolem() {
    let mut checker = QuantChecker::new();
    assert!(checker.check_skolem);

    checker.set_check_skolem(false);
    assert!(!checker.check_skolem);
}

#[test]
fn test_quant_stats() {
    let mut checker = QuantChecker::new();
    let stats = checker.stats();
    assert_eq!(stats.conflict_checks, 0);

    checker.reset_stats();
    let stats = checker.stats();
    assert_eq!(stats.propagation_checks, 0);
}
