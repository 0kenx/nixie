//! `tests`: tests for `policy_learner`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_restart_features_extract() {
    let features = RestartFeatures::extract(
        100, // conflicts
        3.5, // avg_lbd
        0.3, // conflict_rate
        0.7, // propagation_rate
        50,  // trail_size
        20,  // decision_level
        5,   // restarts_so_far
    );

    assert_eq!(features.features.len(), RESTART_FEATURE_SIZE);
    assert!(features.features.iter().all(|&f| f.is_finite()));
}

#[test]
fn test_restart_policy_learner_creation() {
    let learner = RestartPolicyLearner::default_config();
    assert_eq!(learner.stats.predictions, 0);
}

#[test]
fn test_restart_policy_learner_predict() {
    let mut learner = RestartPolicyLearner::default_config();
    let features = RestartFeatures::extract(100, 5.0, 0.5, 0.5, 50, 20, 5);

    let decision = learner.predict_restart(&features);
    assert!(decision.confidence >= 0.0 && decision.confidence <= 1.0);
}

#[test]
fn test_restart_policy_learner_learn() {
    let mut learner = RestartPolicyLearner::default_config();
    let features = RestartFeatures::extract(100, 5.0, 0.5, 0.5, 50, 20, 5);

    let feedback = RestartFeedback {
        was_beneficial: true,
        conflicts_before: 100,
        conflicts_saved: 20,
        time_saved_us: 1000,
    };

    learner.learn_from_feedback(&features, feedback);
    assert_eq!(learner.stats.correct, 1);
}
