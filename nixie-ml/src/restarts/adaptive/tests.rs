//! `tests`: tests for `adaptive`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_adaptive_restart_creation() {
    let restart = AdaptiveRestart::default_config();
    assert_eq!(restart.total_restarts, 0);
    assert_eq!(restart.current_interval, 100);
}

#[test]
fn test_adaptive_restart_min_conflicts() {
    let mut restart = AdaptiveRestart::default_config();

    // Should not restart if below minimum conflicts
    let decision = restart.should_restart(0.5, 0.5, 50, 20);
    assert!(!decision.should_restart);
}

#[test]
fn test_adaptive_restart_schedule() {
    let mut restart = AdaptiveRestart::default_config();

    // Record enough conflicts
    for _ in 0..100 {
        restart.record_conflict(3.0);
    }

    // Should consider restarting
    let _decision = restart.should_restart(0.5, 0.5, 50, 20);
    // Decision depends on ML or schedule
}

#[test]
fn test_adaptive_restart_do_restart() {
    let mut restart = AdaptiveRestart::default_config();

    restart.do_restart();

    assert_eq!(restart.total_restarts, 1);
    assert_eq!(restart.conflicts_since_restart, 0);
    assert!(restart.current_interval > 100); // Increased by multiplier
}

#[test]
fn test_adaptive_restart_record_conflict() {
    let mut restart = AdaptiveRestart::default_config();

    restart.record_conflict(3.0);
    restart.record_conflict(5.0);

    assert_eq!(restart.conflicts_since_restart, 2);
    assert_eq!(restart.lbd_count, 2);
}

#[test]
fn test_adaptive_restart_reset() {
    let mut restart = AdaptiveRestart::default_config();

    restart.record_conflict(3.0);
    restart.do_restart();

    restart.reset();

    assert_eq!(restart.total_restarts, 0);
    assert_eq!(restart.conflicts_since_restart, 0);
    assert_eq!(restart.current_interval, 100);
}
