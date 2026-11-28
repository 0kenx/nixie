//! `tests`: tests for `branching`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_branching_decision() {
    let decision = BranchingDecision::new(5, true, 0.8);
    assert_eq!(decision.variable, 5);
    assert!(decision.polarity);
    assert!(decision.is_confident(0.7));
    assert!(!decision.is_confident(0.9));
}

#[test]
fn test_branching_feedback_reward() {
    let good_feedback = BranchingFeedback {
        was_good: true,
        conflicts_after: 1,
        propagations_after: 100,
        time_to_conflict_us: 1000,
    };
    assert!(good_feedback.reward_score() > 0.0);

    let bad_feedback = BranchingFeedback {
        was_good: false,
        conflicts_after: 10,
        propagations_after: 5,
        time_to_conflict_us: 100,
    };
    assert_eq!(bad_feedback.reward_score(), 0.0);
}
