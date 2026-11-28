//! `tests`: tests for `array`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_array_checker_creation() {
    let checker = ArrayChecker::new();
    assert_eq!(checker.name(), "array");
    assert!(checker.check_extensionality);
}

#[test]
fn test_array_without_extensionality() {
    let checker = ArrayChecker::without_extensionality();
    assert!(!checker.check_extensionality);
}

#[test]
fn test_array_conflict_empty() {
    let checker = ArrayChecker::new();
    let result = checker.check_conflict(&[]);
    assert!(result.is_invalid());
}

#[test]
fn test_array_conflict_tautology_valid_but_plain_unknown() {
    let checker = ArrayChecker::new();
    let t1 = TermId::from(1u32);
    // Tautology conflict is soundly valid.
    assert!(
        checker
            .check_conflict(&[Literal::pos(t1), Literal::neg(t1)])
            .is_valid()
    );
    // A single opaque literal cannot be certified -> Unknown, not Valid.
    let result = checker.check_conflict(&[Literal::pos(t1)]);
    assert!(!result.is_valid() && !result.is_invalid());
}

#[test]
fn test_array_propagation() {
    let checker = ArrayChecker::new();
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
fn test_array_model_check() {
    let checker = ArrayChecker::new();
    let t1 = TermId::from(1u32);
    assert!(checker.check_model(&[]).is_valid());
    let result = checker.check_model(&[(t1, true)]);
    assert!(!result.is_valid() && !result.is_invalid());
}

#[test]
fn test_set_extensionality() {
    let mut checker = ArrayChecker::new();
    assert!(checker.check_extensionality);

    checker.set_extensionality(false);
    assert!(!checker.check_extensionality);

    checker.set_extensionality(true);
    assert!(checker.check_extensionality);
}

#[test]
fn test_array_stats() {
    let mut checker = ArrayChecker::new();
    let stats = checker.stats();
    assert_eq!(stats.conflict_checks, 0);

    checker.reset_stats();
    let stats = checker.stats();
    assert_eq!(stats.propagation_checks, 0);
}
