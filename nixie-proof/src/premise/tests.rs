//! `tests`: tests for `premise`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_premise_tracker_basic() {
    let mut tracker = PremiseTracker::new();

    let p1 = tracker.add_assertion("(> x 5)");
    let p2 = tracker.add_assertion("(< x 10)");
    let p3 = tracker.add_assumption("(= y 7)");

    assert_eq!(tracker.len(), 3);
    assert!(tracker.is_active(p1));
    assert!(tracker.is_active(p2));
    assert!(tracker.is_active(p3));

    let premise = tracker
        .get_premise(p1)
        .expect("test operation should succeed");
    assert_eq!(premise.term, "(> x 5)");
    assert!(!premise.is_assumption);

    let assumption = tracker
        .get_premise(p3)
        .expect("test operation should succeed");
    assert!(assumption.is_assumption);
}

#[test]
fn test_premise_deduplication() {
    let mut tracker = PremiseTracker::new();

    let p1 = tracker.add_assertion("(> x 5)");
    let p2 = tracker.add_assertion("(> x 5)");

    assert_eq!(p1, p2);
    assert_eq!(tracker.len(), 1);
}

#[test]
fn test_premise_activation() {
    let mut tracker = PremiseTracker::new();

    let p1 = tracker.add_assertion("(> x 5)");
    assert!(tracker.is_active(p1));

    tracker.deactivate(p1);
    assert!(!tracker.is_active(p1));

    tracker.activate(p1);
    assert!(tracker.is_active(p1));
}

#[test]
fn test_premise_scope() {
    let mut tracker = PremiseTracker::new();

    let p1 = tracker.add_assertion("(> x 5)");
    let saved = tracker.push_scope();

    let p2 = tracker.add_assertion("(< x 10)");
    assert!(tracker.is_active(p1));
    assert!(tracker.is_active(p2));

    tracker.pop_scope(saved);
    assert!(tracker.is_active(p1));
    // p2 is still in the tracker but we restored the active set
    assert!(!tracker.is_active(p2));
}

#[test]
fn test_premise_get_id() {
    let mut tracker = PremiseTracker::new();

    let p1 = tracker.add_assertion("(> x 5)");
    let found = tracker.get_id("(> x 5)");

    assert_eq!(found, Some(p1));
    assert_eq!(tracker.get_id("(< x 10)"), None);
}

#[test]
fn test_premise_clear() {
    let mut tracker = PremiseTracker::new();

    tracker.add_assertion("(> x 5)");
    tracker.add_assertion("(< x 10)");

    assert_eq!(tracker.len(), 2);
    tracker.clear();
    assert_eq!(tracker.len(), 0);
    assert!(tracker.is_empty());
}

#[test]
fn test_premise_dependency_basic() {
    let mut dep = PremiseDependency::new();

    let p1 = PremiseId(0);
    let p2 = PremiseId(1);

    let d1 = dep.add_derived(vec![p1, p2]);

    let deps = dep
        .get_dependencies(d1)
        .expect("test operation should succeed");
    assert_eq!(deps.len(), 2);
    assert!(deps.contains(&p1));
    assert!(deps.contains(&p2));
}

#[test]
fn test_premise_dependency_merge() {
    let mut dep = PremiseDependency::new();

    let p1 = PremiseId(0);
    let p2 = PremiseId(1);
    let p3 = PremiseId(2);

    let d1 = dep.add_derived(vec![p1, p2]);
    let d2 = dep.add_derived(vec![p2, p3]);

    let merged = dep.merge_dependencies(&[d1, d2]);
    assert_eq!(merged.len(), 3);
    assert!(merged.contains(&p1));
    assert!(merged.contains(&p2));
    assert!(merged.contains(&p3));
}

#[test]
fn test_premise_dependency_empty() {
    let dep = PremiseDependency::new();

    let merged = dep.merge_dependencies(&[0, 1, 2]);
    assert!(merged.is_empty());
}

#[test]
fn test_premise_dependency_clear() {
    let mut dep = PremiseDependency::new();

    dep.add_derived(vec![PremiseId(0)]);
    dep.add_derived(vec![PremiseId(1)]);

    assert_eq!(dep.len(), 2);
    dep.clear();
    assert_eq!(dep.len(), 0);
    assert!(dep.is_empty());
}

#[test]
fn test_premise_id_display() {
    let id = PremiseId(42);
    assert_eq!(format!("{}", id), "p42");
}

#[test]
fn test_premise_id_ordering() {
    let p1 = PremiseId(1);
    let p2 = PremiseId(2);
    let p3 = PremiseId(3);

    assert!(p1 < p2);
    assert!(p2 < p3);
    assert!(p1 < p3);
}

#[test]
fn test_active_premises_iterator() {
    let mut tracker = PremiseTracker::new();

    let p1 = tracker.add_assertion("(> x 5)");
    let p2 = tracker.add_assertion("(< x 10)");
    let _p3 = tracker.add_assertion("(= y 7)");

    tracker.deactivate(p2);

    let active: Vec<PremiseId> = tracker.active_premises().collect();
    assert_eq!(active.len(), 2);
    assert!(active.contains(&p1));
    assert!(!active.contains(&p2));
}
