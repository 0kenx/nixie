//! `tests`: tests for `learner`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_branching_learner_creation() {
    let learner = BranchingLearner::default_config().expect("test operation should succeed");
    assert!(learner.stats().ml_stats.predictions == 0);
}

#[test]
fn test_branching_learner_predict() {
    let mut learner = BranchingLearner::default_config().expect("test operation should succeed");
    let candidates = vec![0, 1, 2];

    let decision = learner.predict_branch(&candidates);
    assert!(decision.is_some());

    let decision = decision.expect("test operation should succeed");
    assert!(candidates.contains(&decision.variable));
}

#[test]
fn test_branching_learner_learn() {
    let mut learner = BranchingLearner::default_config().expect("test operation should succeed");

    let feedback = BranchingFeedback {
        was_good: true,
        conflicts_after: 1,
        propagations_after: 50,
        time_to_conflict_us: 1000,
    };

    learner.learn_from_feedback(0, feedback);
    assert!(learner.stats().total_reward > 0.0);
}

#[test]
fn test_branching_learner_updates() {
    let mut learner = BranchingLearner::default_config().expect("test operation should succeed");

    learner.update_conflict(0, 3.0);
    learner.update_propagation(0);
    learner.update_decision(0, true, 5);

    assert!(learner.feature_extractor.num_variables() > 0);
}

#[test]
fn test_branching_learner_save_load() {
    let learner = BranchingLearner::default_config().expect("test operation should succeed");

    let saved = learner.save_model().expect("test operation should succeed");
    assert!(!saved.is_empty());

    let mut learner2 = BranchingLearner::default_config().expect("test operation should succeed");
    learner2
        .load_model(&saved)
        .expect("test operation should succeed");
}
