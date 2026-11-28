//! `tests`: tests for `resource_limits`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use core::time::Duration;

#[test]
fn test_resource_limits_default() {
    let limits = ResourceLimits::new();
    assert!(limits.timeout.is_none());
    assert!(limits.max_conflicts.is_none());
    assert!(limits.max_memory_mb.is_none());
    assert!(limits.max_decisions.is_none());
    assert!(limits.max_restarts.is_none());
    assert!(limits.max_theory_checks.is_none());
    assert!(!limits.has_any_limit());
}

#[test]
fn test_resource_limits_builder() {
    let limits = ResourceLimits::new()
        .with_timeout(Duration::from_secs(30))
        .with_max_conflicts(10_000)
        .with_max_decisions(100_000)
        .with_max_restarts(500)
        .with_max_theory_checks(50_000)
        .with_max_memory_mb(1024);

    assert_eq!(limits.timeout, Some(Duration::from_secs(30)));
    assert_eq!(limits.max_conflicts, Some(10_000));
    assert_eq!(limits.max_decisions, Some(100_000));
    assert_eq!(limits.max_restarts, Some(500));
    assert_eq!(limits.max_theory_checks, Some(50_000));
    assert_eq!(limits.max_memory_mb, Some(1024));
    assert!(limits.has_any_limit());
}

#[test]
fn test_monitor_no_limits() {
    let monitor = ResourceMonitor::new(ResourceLimits::new());
    assert!(monitor.check().is_none());
}

#[test]
fn test_monitor_conflict_limit() {
    let limits = ResourceLimits::new().with_max_conflicts(5);
    let mut monitor = ResourceMonitor::new(limits);

    for _ in 0..4 {
        monitor.record_conflict();
        assert!(monitor.check().is_none());
    }
    monitor.record_conflict();
    assert_eq!(monitor.check(), Some(ResourceExhausted::MaxConflicts));
}

#[test]
fn test_monitor_decision_limit() {
    let limits = ResourceLimits::new().with_max_decisions(3);
    let mut monitor = ResourceMonitor::new(limits);

    monitor.record_decision();
    monitor.record_decision();
    assert!(monitor.check().is_none());
    monitor.record_decision();
    assert_eq!(monitor.check(), Some(ResourceExhausted::MaxDecisions));
}

#[test]
fn test_monitor_restart_limit() {
    let limits = ResourceLimits::new().with_max_restarts(2);
    let mut monitor = ResourceMonitor::new(limits);

    monitor.record_restart();
    assert!(monitor.check().is_none());
    monitor.record_restart();
    assert_eq!(monitor.check(), Some(ResourceExhausted::MaxRestarts));
}

#[test]
fn test_monitor_theory_check_limit() {
    let limits = ResourceLimits::new().with_max_theory_checks(10);
    let mut monitor = ResourceMonitor::new(limits);

    for _ in 0..9 {
        monitor.record_theory_check();
    }
    assert!(monitor.check().is_none());
    monitor.record_theory_check();
    assert_eq!(monitor.check(), Some(ResourceExhausted::MaxTheoryChecks));
}

#[test]
fn test_monitor_reset() {
    let limits = ResourceLimits::new().with_max_conflicts(5);
    let mut monitor = ResourceMonitor::new(limits);

    for _ in 0..5 {
        monitor.record_conflict();
    }
    assert!(monitor.check().is_some());

    monitor.reset();
    assert!(monitor.check().is_none());
    assert_eq!(monitor.conflicts, 0);
}

#[test]
fn test_monitor_check_result() {
    let limits = ResourceLimits::new().with_max_conflicts(1);
    let mut monitor = ResourceMonitor::new(limits);

    assert!(monitor.check_result().is_ok());
    monitor.record_conflict();
    assert!(monitor.check_result().is_err());
}

#[test]
fn test_resource_exhausted_display() {
    assert_eq!(ResourceExhausted::Timeout.to_string(), "timeout");
    assert_eq!(
        ResourceExhausted::MaxConflicts.to_string(),
        "max conflicts reached"
    );
    assert_eq!(
        ResourceExhausted::MaxMemory.to_string(),
        "max memory reached"
    );
    assert_eq!(
        ResourceExhausted::MaxDecisions.to_string(),
        "max decisions reached"
    );
    assert_eq!(
        ResourceExhausted::MaxRestarts.to_string(),
        "max restarts reached"
    );
    assert_eq!(
        ResourceExhausted::MaxTheoryChecks.to_string(),
        "max theory checks reached"
    );
}

#[cfg(feature = "std")]
#[test]
fn test_monitor_timeout_not_hit_immediately() {
    let limits = ResourceLimits::new().with_timeout(Duration::from_secs(60));
    let monitor = ResourceMonitor::new(limits);
    // A 60-second timeout should definitely not be hit immediately
    assert!(monitor.check().is_none());
}

#[cfg(feature = "std")]
#[test]
fn test_monitor_elapsed() {
    let limits = ResourceLimits::new().with_timeout(Duration::from_secs(60));
    let monitor = ResourceMonitor::new(limits);
    let elapsed = monitor.elapsed();
    assert!(elapsed.is_some());
    // Should be very small since we just created it
    assert!(elapsed.is_some_and(|e| e < Duration::from_secs(1)));
}
