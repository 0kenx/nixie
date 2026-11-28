//! `tests`: tests for `relevancy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_relevancy_score() {
    let score = RelevancyScore::new(0.8);
    assert_eq!(score.value(), 0.8);
}

#[test]
fn test_score_combine() {
    let s1 = RelevancyScore::new(0.8);
    let s2 = RelevancyScore::new(0.6);
    let combined = s1.combine(s2);
    assert_eq!(combined.value(), 0.7);
}

#[test]
fn test_relevancy_tracker() {
    let tracker = RelevancyTracker::new_default();
    assert_eq!(tracker.stats.terms_tracked, 0);
}

#[test]
fn test_set_score() {
    let mut tracker = RelevancyTracker::new_default();
    let term = TermId(1);

    tracker.set_score(term, RelevancyScore::new(0.9));
    assert_eq!(tracker.get_score(term).value(), 0.9);
}

#[test]
fn test_is_relevant() {
    let mut tracker = RelevancyTracker::new_default();
    let term = TermId(1);

    tracker.mark_relevant(term);
    assert!(tracker.is_relevant(term));
}
