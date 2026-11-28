//! `tests`: tests for `checking`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_check_result() {
    let valid = CheckResult::Valid;
    assert!(valid.is_valid());
    assert!(!valid.is_invalid());
    assert_eq!(valid.error_message(), None);

    let invalid = CheckResult::Invalid("test error".to_string());
    assert!(!invalid.is_valid());
    assert!(invalid.is_invalid());
    assert_eq!(invalid.error_message(), Some("test error"));
}

#[test]
fn test_literal() {
    let t = TermId::from(1u32);
    let pos = Literal::pos(t);
    let neg = Literal::neg(t);

    assert!(pos.positive);
    assert!(!neg.positive);
    assert_eq!(pos.negate(), neg);
    assert_eq!(neg.negate(), pos);
}

#[test]
fn test_checker_stats() {
    let mut stats1 = CheckerStats {
        conflict_checks: 10,
        valid_conflicts: 8,
        ..Default::default()
    };

    let stats2 = CheckerStats {
        conflict_checks: 5,
        valid_conflicts: 5,
        ..Default::default()
    };

    stats1.merge(&stats2);
    assert_eq!(stats1.conflict_checks, 15);
    assert_eq!(stats1.valid_conflicts, 13);
}

#[test]
fn test_success_rate() {
    let mut stats = CheckerStats::default();
    assert_eq!(stats.success_rate(), 1.0);

    stats.conflict_checks = 10;
    stats.valid_conflicts = 8;
    assert!((stats.success_rate() - 0.8).abs() < 0.001);
}

#[test]
fn test_combined_checker() {
    let mut checker = CombinedChecker::new();
    let t = TermId::from(1u32);

    checker.register_term(t, TheoryKind::Arith);
    assert_eq!(checker.get_theory(t), Some(TheoryKind::Arith));
}
