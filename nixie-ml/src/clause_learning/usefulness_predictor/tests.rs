//! `tests`: tests for `usefulness_predictor`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_clause_features_extract() {
    let features = ClauseFeatures::extract(
        3,   // lbd
        10,  // size
        0.5, // activity
        100, // age
        5,   // usage_count
        2,   // glue_count
        20,  // decision_level
        15,  // backtrack_level
    );

    assert_eq!(features.features.len(), CLAUSE_FEATURE_SIZE);
    assert!(features.features.iter().all(|&f| f.is_finite()));
}

#[test]
fn test_usefulness_predictor_creation() {
    let predictor = UsefulnessPredictor::default_config();
    assert_eq!(predictor.stats.predictions, 0);
}

#[test]
fn test_usefulness_predictor_predict() {
    let mut predictor = UsefulnessPredictor::default_config();
    let features = ClauseFeatures::extract(3, 10, 0.5, 100, 5, 2, 20, 15);

    let prediction = predictor.predict_usefulness(&features);
    assert!(prediction.score >= 0.0 && prediction.score <= 1.0);
    assert!(prediction.confidence >= 0.0 && prediction.confidence <= 1.0);
}

#[test]
fn test_usefulness_predictor_learn() {
    let mut predictor = UsefulnessPredictor::default_config();
    let features = ClauseFeatures::extract(3, 10, 0.5, 100, 5, 2, 20, 15);

    let feedback = ClauseFeedback {
        was_useful: true,
        usage_count: 10,
        age: 100,
    };

    predictor.learn_from_feedback(&features, feedback);
    assert_eq!(predictor.stats.correct, 1);
}
