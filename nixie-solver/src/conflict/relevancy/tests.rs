//! `tests`: tests for `relevancy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tracker_creation() {
    let tracker = RelevancyTracker::new();
    assert_eq!(tracker.num_relevant(), 0);
    assert_eq!(tracker.num_edges(), 0);
}

#[test]
fn test_mark_relevant() {
    let mut tracker = RelevancyTracker::new();

    tracker.mark_relevant(1);
    tracker.mark_relevant(-2);

    assert!(tracker.is_relevant(1));
    assert!(tracker.is_relevant(-2));
    assert!(!tracker.is_relevant(3));
}

#[test]
fn test_filter_relevant() {
    let mut tracker = RelevancyTracker::new();

    tracker.mark_relevant(1);
    tracker.mark_relevant(3);

    let lits = vec![1, 2, 3, 4];
    let filtered = tracker.filter_relevant(&lits);

    assert_eq!(filtered, vec![1, 3]);
}

#[test]
fn test_coi_simple() {
    let mut tracker = RelevancyTracker::new();

    // Build implication chain: 1 -> 2 -> 3
    tracker.add_edge(ImplicationEdge {
        antecedent: 1,
        consequent: 2,
        reason: None,
    });
    tracker.add_edge(ImplicationEdge {
        antecedent: 2,
        consequent: 3,
        reason: None,
    });

    let coi = tracker.compute_coi(&[3]);

    assert!(coi.contains(&3));
    assert!(coi.contains(&2));
    assert!(coi.contains(&1));
}

#[test]
fn test_minimize_clause() {
    let mut tracker = RelevancyTracker::new();

    // Build implication: 1 -> 2
    tracker.add_edge(ImplicationEdge {
        antecedent: 1,
        consequent: 2,
        reason: None,
    });

    // Clause: [2, 1, 3]
    // COI from 2 includes {2, 1}, so 3 is irrelevant
    let clause = vec![2, 1, 3];
    let minimized = tracker.minimize_clause(&clause);

    assert!(minimized.contains(&2));
    assert!(minimized.contains(&1));
    assert!(!minimized.contains(&3));
}

#[test]
fn test_backtrack() {
    let mut tracker = RelevancyTracker::new();

    tracker.mark_relevant(1);
    tracker.mark_relevant(2);

    tracker.backtrack(0);

    // Incremental mode preserves marks
    assert!(tracker.is_relevant(1));
}

#[test]
fn test_coi_depth_limit() {
    let config = RelevancyConfig {
        enable_coi: true,
        max_depth: 2,
        incremental: true,
    };
    let mut tracker = RelevancyTracker::with_config(config);

    // Build long chain: 1 -> 2 -> 3 -> 4 -> 5
    for i in 1..5 {
        tracker.add_edge(ImplicationEdge {
            antecedent: i,
            consequent: i + 1,
            reason: None,
        });
    }

    let coi = tracker.compute_coi(&[5]);

    // With max_depth=2, should reach: 5, 4, 3
    assert!(coi.contains(&5));
    assert!(coi.contains(&4));
    assert!(coi.contains(&3));
    // May or may not reach 2, 1 depending on frontier processing
}

#[test]
fn test_stats() {
    let mut tracker = RelevancyTracker::new();

    tracker.mark_relevant(1);
    tracker.compute_coi(&[1]);

    let stats = tracker.stats();
    assert_eq!(stats.coi_computed, 1);
    assert!(stats.relevant_lits > 0);
}
