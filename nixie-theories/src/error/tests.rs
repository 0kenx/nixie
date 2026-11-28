//! `tests`: tests for `error`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_error_display() {
    let err = TheoryError::ResourceLimitExceeded(ResourceLimit::MaxPivots);
    assert!(err.to_string().contains("Resource limit exceeded"));

    let err = TheoryError::NumericalIssue("overflow".to_string());
    assert!(err.to_string().contains("Numerical issue"));

    let err = TheoryError::Timeout;
    assert_eq!(err.to_string(), "Solver timeout");
}

#[test]
fn test_conflict_info() {
    let mut conflict = ConflictInfo::new("EUF", "incompatible equalities");
    conflict.add_term(TermId::new(1));
    conflict.add_term(TermId::new(2));
    conflict.set_clause(vec![TermId::new(3), TermId::new(4)]);

    assert_eq!(conflict.theory, "EUF");
    assert_eq!(conflict.terms.len(), 2);
    assert_eq!(conflict.clause.len(), 2);
}

#[test]
fn test_solver_stats() {
    let mut stats = SolverStats::new();
    assert_eq!(stats.constraints_asserted, 0);
    assert_eq!(stats.cache_hit_rate(), 0.0);

    stats.cache_hits = 80;
    stats.cache_misses = 20;
    assert!((stats.cache_hit_rate() - 0.8).abs() < 0.001);

    stats.propagations = 100;
    stats.conflicts = 10;
    assert!((stats.avg_propagations_per_conflict() - 10.0).abs() < 0.001);
}

#[test]
fn test_stats_reset() {
    let mut stats = SolverStats::new();
    stats.conflicts = 10;
    stats.propagations = 100;
    stats.reset();
    assert_eq!(stats.conflicts, 0);
    assert_eq!(stats.propagations, 0);
}

#[test]
fn test_stats_display() {
    let mut stats = SolverStats::new();
    stats.constraints_asserted = 10;
    stats.conflicts = 5;
    let display = format!("{stats}");
    assert!(display.contains("Solver Statistics"));
    assert!(display.contains("Constraints: 10"));
}
