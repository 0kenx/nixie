//! `tests`: tests for `report`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_predictor_stats_empty() {
    let stats = PredictorStats::from_predictions(&[]);
    assert_eq!(stats.count, 0);
    assert_eq!(stats.mae_seconds, 0.0);
}

#[test]
fn test_predictor_stats_perfect_prediction() {
    // If we predict the class midpoint perfectly for trivial...
    let predictions = vec![(0.05, DifficultyClass::Trivial)];
    let stats = PredictorStats::from_predictions(&predictions);
    assert_eq!(stats.count, 1);
    assert_eq!(stats.class_accuracy, 1.0);
    assert!((stats.mae_seconds).abs() < 1e-9);
}

#[test]
fn test_training_config_defaults() {
    let cfg = TrainingConfig::default();
    assert_eq!(cfg.max_epochs, 1000);
    assert!((cfg.learning_rate - 0.01).abs() < 1e-12);
    assert_eq!(cfg.convergence_patience, 3);
}
