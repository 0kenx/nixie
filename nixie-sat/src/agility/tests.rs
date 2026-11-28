//! `tests`: tests for `agility`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_agility_tracker_creation() {
    let tracker = AgilityTracker::new();
    assert_eq!(tracker.agility(), 0.0);
    assert_eq!(tracker.decay, 0.9999);
}

#[test]
fn test_custom_decay() {
    let tracker = AgilityTracker::with_decay(0.95);
    assert_eq!(tracker.decay, 0.95);
}

#[test]
fn test_no_flips() {
    let mut tracker = AgilityTracker::with_decay(0.9);
    tracker.resize(2);

    // Assign same values repeatedly
    for _ in 0..10 {
        tracker.record_assignment(0, true);
        tracker.record_assignment(1, false);
    }

    // Agility should be very low (no flips after first assignments)
    assert!(tracker.agility() < 0.2);
    assert_eq!(tracker.stats().total_flips, 0);
}

#[test]
fn test_all_flips() {
    let mut tracker = AgilityTracker::with_decay(0.5);
    tracker.resize(1);

    // First assignment (not a flip)
    tracker.record_assignment(0, true);
    assert_eq!(tracker.stats().total_flips, 0);

    // All subsequent assignments flip
    for i in 0..10 {
        let value = i % 2 == 0;
        tracker.record_assignment(0, value);
    }

    // Should have high agility due to flips
    assert!(tracker.agility() > 0.3);
    // First assignment is not a flip, so 10 assignments = 9 flips
    assert_eq!(tracker.stats().total_flips, 9);
}

#[test]
fn test_mixed_flips() {
    let mut tracker = AgilityTracker::with_decay(0.8);
    tracker.resize(2);

    // var 0: flips frequently
    tracker.record_assignment(0, true);
    tracker.record_assignment(0, false);
    tracker.record_assignment(0, true);
    tracker.record_assignment(0, false);

    // var 1: stable
    tracker.record_assignment(1, true);
    tracker.record_assignment(1, true);
    tracker.record_assignment(1, true);

    // Should have moderate agility
    let agility = tracker.agility();
    assert!(agility > 0.0);
    assert!(agility < 1.0);
}

#[test]
fn test_is_high_is_low() {
    let mut tracker = AgilityTracker::with_decay(0.9);
    tracker.resize(1);

    // Start with stable assignments
    tracker.record_assignment(0, true);
    for _ in 0..5 {
        tracker.record_assignment(0, true);
    }
    assert!(tracker.is_low(0.1));
    assert!(!tracker.is_high(0.1));
}

#[test]
fn test_reset() {
    let mut tracker = AgilityTracker::new();
    tracker.resize(2);
    tracker.record_assignment(0, true);
    tracker.record_assignment(1, false);

    tracker.reset();

    assert_eq!(tracker.agility(), 0.0);
    assert_eq!(tracker.stats().total_assignments, 0);
    assert_eq!(tracker.last_assignment.len(), 0);
}

#[test]
fn test_clear_assignments() {
    let mut tracker = AgilityTracker::new();
    tracker.resize(2);
    tracker.record_assignment(0, true);

    let agility_before = tracker.agility();
    tracker.clear_assignments();

    // Agility value preserved
    assert_eq!(tracker.agility(), agility_before);
    // But assignments cleared
    assert!(tracker.last_assignment.iter().all(|a| a.is_none()));
}

#[test]
fn test_stats_display() {
    let mut tracker = AgilityTracker::new();
    tracker.resize(1);
    tracker.record_assignment(0, true);
    tracker.record_assignment(0, false);

    let stats = tracker.stats();
    assert_eq!(stats.total_assignments, 2);
    assert_eq!(stats.total_flips, 1);
}
