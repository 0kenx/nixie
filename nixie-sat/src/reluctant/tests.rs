//! `tests`: tests for `reluctant`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_reluctant_creation() {
    let reluctant = ReluctantDoubling::new(100, 10000, 3.0);
    assert_eq!(reluctant.current_interval(), 100);
    assert_eq!(reluctant.base_interval, 100);
    assert_eq!(reluctant.max_interval, 10000);
}

#[test]
fn test_should_restart() {
    let mut reluctant = ReluctantDoubling::new(10, 1000, 3.0);

    assert!(!reluctant.should_restart());

    for _ in 0..9 {
        reluctant.on_conflict(2);
        assert!(!reluctant.should_restart());
    }

    reluctant.on_conflict(2);
    assert!(reluctant.should_restart());
}

#[test]
fn test_restart_with_progress() {
    let mut reluctant = ReluctantDoubling::new(100, 10000, 5.0);

    // Make some conflicts with good LBD (making progress)
    for _ in 0..100 {
        reluctant.on_conflict(2);
    }

    // Should restart and reset interval (not double)
    assert!(reluctant.should_restart());
    let doubled = reluctant.on_restart();
    assert!(!doubled); // Should not double because making progress
    assert_eq!(reluctant.current_interval(), 100); // Reset to base
}

#[test]
fn test_restart_without_progress() {
    let mut reluctant = ReluctantDoubling::new(100, 10000, 3.0);

    // Make some conflicts with poor LBD (not making progress)
    for _ in 0..100 {
        reluctant.on_conflict(10);
    }

    // Should restart and double interval
    assert!(reluctant.should_restart());
    let doubled = reluctant.on_restart();
    assert!(doubled); // Should double because not making progress
    assert_eq!(reluctant.current_interval(), 200); // Doubled
}

#[test]
fn test_max_interval_cap() {
    let mut reluctant = ReluctantDoubling::new(100, 500, 3.0);

    // Force multiple doublings with poor LBD
    for _ in 0..10 {
        for _ in 0..reluctant.current_interval() {
            reluctant.on_conflict(10);
        }
        reluctant.on_restart();
    }

    // Should cap at max_interval
    assert!(reluctant.current_interval() <= 500);
}

#[test]
fn test_reset() {
    let mut reluctant = ReluctantDoubling::new(100, 10000, 3.0);

    for _ in 0..100 {
        reluctant.on_conflict(10);
    }
    reluctant.on_restart();

    assert_eq!(reluctant.current_interval(), 200); // Should have doubled

    reluctant.reset();
    assert_eq!(reluctant.current_interval(), 100); // Reset to base
    assert_eq!(reluctant.conflicts_since_restart, 0);
}

#[test]
fn test_stats() {
    let mut reluctant = ReluctantDoubling::new(100, 10000, 3.0);

    for _ in 0..100 {
        reluctant.on_conflict(10);
    }
    reluctant.on_restart();

    let stats = reluctant.stats();
    assert_eq!(stats.restarts, 1);
    assert_eq!(stats.doublings, 1);
}

#[test]
fn test_lbd_averaging() {
    let mut reluctant = ReluctantDoubling::new(100, 10000, 3.0);

    reluctant.on_conflict(10);
    reluctant.on_conflict(10);
    reluctant.on_conflict(10);

    // Should be close to 10 after several conflicts with LBD=10
    assert!(reluctant.recent_avg_lbd() < 100.0);
    assert!(reluctant.recent_avg_lbd() > 5.0);
}
