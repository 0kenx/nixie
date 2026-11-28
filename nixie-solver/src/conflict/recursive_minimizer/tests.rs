//! `tests`: tests for `recursive_minimizer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_minimizer_creation() {
    let config = RecursiveMinConfig::default();
    let minimizer = RecursiveMinimizer::new(config);
    assert_eq!(minimizer.stats.clauses_minimized, 0);
}

#[test]
fn test_empty_clause() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    let mut clause = vec![];
    let result = minimizer.minimize(&mut clause);

    assert!(result.is_ok());
    assert_eq!(clause.len(), 0);
}

#[test]
fn test_unit_clause() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    let mut clause = vec![1];
    let result = minimizer.minimize(&mut clause);

    assert!(result.is_ok());
    assert_eq!(clause.len(), 1);
}

#[test]
fn test_set_lit_info() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    minimizer.set_lit_info(1, 5, Reason::Decision);
    assert_eq!(minimizer.get_level(1), 5);
    assert!(minimizer.is_decision(1));
}

#[test]
fn test_binary_reason() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    minimizer.set_lit_info(1, 3, Reason::Binary(2));
    assert_eq!(minimizer.get_level(1), 3);
    assert!(!minimizer.is_decision(1));
}

#[test]
fn test_theory_reason() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    minimizer.set_lit_info(1, 4, Reason::Theory(vec![2, 3, 4]));
    assert_eq!(minimizer.get_level(1), 4);
}

#[test]
fn test_conflict_level_computation() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    minimizer.set_lit_info(1, 3, Reason::Decision);
    minimizer.set_lit_info(2, 5, Reason::Decision);
    minimizer.set_lit_info(3, 4, Reason::Decision);

    let mut clause = vec![1, 2, 3];
    let _ = minimizer.minimize(&mut clause);

    assert_eq!(minimizer.conflict_level, 5);
}

#[test]
fn test_recursive_minimization_disabled() {
    let config = RecursiveMinConfig {
        enable_recursive: false,
        ..Default::default()
    };
    let mut minimizer = RecursiveMinimizer::new(config);

    minimizer.set_lit_info(1, 3, Reason::Decision);
    minimizer.set_lit_info(2, 3, Reason::Binary(1));

    let mut clause = vec![1, 2];
    let _ = minimizer.minimize(&mut clause);

    // Should not remove anything since recursive minimization is disabled
    assert!(clause.contains(&1) || clause.contains(&2));
}

#[test]
fn test_stats_tracking() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    minimizer.set_lit_info(1, 3, Reason::Decision);
    minimizer.set_lit_info(2, 3, Reason::Decision);

    let mut clause = vec![1, 2];
    let _ = minimizer.minimize(&mut clause);

    assert_eq!(minimizer.stats.clauses_minimized, 1);
}

#[test]
fn test_reset() {
    let config = RecursiveMinConfig::default();
    let mut minimizer = RecursiveMinimizer::new(config);

    minimizer.set_lit_info(1, 3, Reason::Decision);
    minimizer.conflict_level = 5;

    minimizer.reset();

    assert!(minimizer.lit_info.is_empty());
    assert_eq!(minimizer.conflict_level, 0);
}

#[test]
fn test_max_recursion_depth() {
    let config = RecursiveMinConfig {
        max_recursion_depth: 2,
        ..Default::default()
    };
    let mut minimizer = RecursiveMinimizer::new(config);

    // Create deep reason chain
    minimizer.set_lit_info(1, 5, Reason::Binary(2));
    minimizer.set_lit_info(2, 5, Reason::Binary(3));
    minimizer.set_lit_info(3, 5, Reason::Binary(4));
    minimizer.set_lit_info(4, 5, Reason::Binary(5));
    minimizer.set_lit_info(5, 5, Reason::Decision);

    let result = minimizer.can_remove_recursive(1, 0);
    assert!(result.is_ok());
}
