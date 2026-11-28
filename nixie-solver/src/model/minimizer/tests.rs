//! `tests`: tests for `minimizer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_minimizer_creation() {
    let minimizer = ModelMinimizer::default_config();
    assert_eq!(minimizer.stats().assignments_removed, 0);
}

#[test]
fn test_add_assignment() {
    let mut minimizer = ModelMinimizer::default_config();

    let term = TermId::new(0);
    let value = TermId::new(1);

    minimizer.add_assignment(term, value);

    assert_eq!(minimizer.assignments().len(), 1);
}

#[test]
fn test_mark_essential() {
    let mut minimizer = ModelMinimizer::default_config();

    let term = TermId::new(0);
    minimizer.mark_essential(term);

    assert!(minimizer.essential.contains(&term));
}

#[test]
fn test_minimize_removes_unconstrained() {
    let mut minimizer = ModelMinimizer::default_config();

    let term1 = TermId::new(0);
    let term2 = TermId::new(1);
    let value = TermId::new(10);

    minimizer.add_assignment(term1, value);
    minimizer.add_assignment(term2, value);

    // Mark term1 as essential
    minimizer.mark_essential(term1);

    let minimized = minimizer.minimize();

    // Should keep only essential assignment
    assert_eq!(minimized.len(), 1);
    assert_eq!(minimized[0].term, term1);
    assert_eq!(minimizer.stats().assignments_removed, 1);
}

#[test]
fn test_stats() {
    let mut minimizer = ModelMinimizer::default_config();
    minimizer.stats.iterations = 5;

    assert_eq!(minimizer.stats().iterations, 5);

    minimizer.reset_stats();
    assert_eq!(minimizer.stats().iterations, 0);
}
