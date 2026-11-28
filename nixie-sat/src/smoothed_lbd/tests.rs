//! `tests`: tests for `smoothed_lbd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_smoothed_lbd_tracker_creation() {
    let tracker = SmoothedLbdTracker::new();
    assert_eq!(tracker.fast_ema(), 0.0);
    assert_eq!(tracker.slow_ema(), 0.0);
}

#[test]
fn test_custom_decay() {
    let tracker = SmoothedLbdTracker::with_decay(0.8, 0.95);
    assert_eq!(tracker.fast_decay, 0.8);
    assert_eq!(tracker.slow_decay, 0.95);
}

#[test]
fn test_first_value_initialization() {
    let mut tracker = SmoothedLbdTracker::new();
    tracker.record_lbd(5);

    assert_eq!(tracker.fast_ema(), 5.0);
    assert_eq!(tracker.slow_ema(), 5.0);
    assert_eq!(tracker.stats().min_lbd, 5);
    assert_eq!(tracker.stats().max_lbd, 5);
}

#[test]
fn test_ema_updates() {
    let mut tracker = SmoothedLbdTracker::with_decay(0.5, 0.8);

    tracker.record_lbd(10);
    assert_eq!(tracker.fast_ema(), 10.0);

    tracker.record_lbd(20);
    // Fast EMA: 0.5 * 10 + 0.5 * 20 = 15
    assert_eq!(tracker.fast_ema(), 15.0);
    // Slow EMA: 0.8 * 10 + 0.2 * 20 = 12
    assert_eq!(tracker.slow_ema(), 12.0);
}

#[test]
fn test_improving_trend() {
    let mut tracker = SmoothedLbdTracker::with_decay(0.5, 0.9);

    // Start with high LBD
    tracker.record_lbd(20);
    tracker.record_lbd(20);

    // Then improve (lower LBD)
    for _ in 0..5 {
        tracker.record_lbd(5);
    }

    // Fast EMA should be significantly lower than slow EMA
    assert!(tracker.is_improving());
    assert!(!tracker.is_degrading());
}

#[test]
fn test_degrading_trend() {
    let mut tracker = SmoothedLbdTracker::with_decay(0.5, 0.9);

    // Start with low LBD
    tracker.record_lbd(5);
    tracker.record_lbd(5);

    // Then degrade (higher LBD)
    for _ in 0..5 {
        tracker.record_lbd(20);
    }

    // Fast EMA should be significantly higher than slow EMA
    assert!(tracker.is_degrading());
    assert!(!tracker.is_improving());
}

#[test]
fn test_stable_trend() {
    let mut tracker = SmoothedLbdTracker::new();

    // Record same value multiple times
    for _ in 0..10 {
        tracker.record_lbd(10);
    }

    // Should be stable
    assert!(tracker.is_stable());
}

#[test]
fn test_divergence() {
    let mut tracker = SmoothedLbdTracker::with_decay(0.3, 0.9);

    tracker.record_lbd(10);
    for _ in 0..5 {
        tracker.record_lbd(20);
    }

    // Fast should be higher than slow (degrading)
    assert!(tracker.divergence() > 0.0);
}

#[test]
fn test_is_above_average() {
    let mut tracker = SmoothedLbdTracker::new();

    tracker.record_lbd(10);
    tracker.record_lbd(10);

    // LBD of 5 is better than average (10)
    assert!(tracker.is_above_average(5));
    assert!(!tracker.is_above_average(15));
}

#[test]
fn test_is_below_average() {
    let mut tracker = SmoothedLbdTracker::new();

    tracker.record_lbd(10);
    tracker.record_lbd(10);

    // LBD of 15 is worse than average (10)
    assert!(tracker.is_below_average(15));
    assert!(!tracker.is_below_average(5));
}

#[test]
fn test_min_max_tracking() {
    let mut tracker = SmoothedLbdTracker::new();

    tracker.record_lbd(10);
    tracker.record_lbd(5);
    tracker.record_lbd(20);
    tracker.record_lbd(15);

    assert_eq!(tracker.stats().min_lbd, 5);
    assert_eq!(tracker.stats().max_lbd, 20);
}

#[test]
fn test_reset() {
    let mut tracker = SmoothedLbdTracker::new();

    tracker.record_lbd(10);
    tracker.record_lbd(20);

    tracker.reset();

    assert_eq!(tracker.fast_ema(), 0.0);
    assert_eq!(tracker.slow_ema(), 0.0);
    assert_eq!(tracker.stats().total_clauses, 0);
}

#[test]
fn test_trend_change_detection() {
    let mut tracker = SmoothedLbdTracker::with_decay(0.3, 0.9);

    // Start low
    for _ in 0..3 {
        tracker.record_lbd(5);
    }

    // Go high (trend change to degrading)
    for _ in 0..5 {
        tracker.record_lbd(20);
    }

    // Go low again (trend change to improving)
    for _ in 0..5 {
        tracker.record_lbd(5);
    }

    // Should have detected at least one trend change
    assert!(tracker.stats().trend_changes > 0);
}
