//! `tests`: tests for `lib`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_prediction_creation() {
    let pred = Prediction::new(42, 0.85);
    assert_eq!(pred.value, 42);
    assert_eq!(pred.confidence, 0.85);
}

#[test]
fn test_prediction_confidence_clamping() {
    let pred1 = Prediction::new(1, 1.5);
    assert_eq!(pred1.confidence, 1.0);

    let pred2 = Prediction::new(2, -0.5);
    assert_eq!(pred2.confidence, 0.0);
}

#[test]
fn test_prediction_is_confident() {
    let pred = Prediction::new(42, 0.75);
    assert!(pred.is_confident(0.6));
    assert!(!pred.is_confident(0.8));
}

#[test]
fn test_prediction_map() {
    let pred = Prediction::new(10, 0.9);
    let mapped = pred.map(|x| x * 2);
    assert_eq!(mapped.value, 20);
    assert_eq!(mapped.confidence, 0.9);
}

#[test]
fn test_ml_stats_accuracy() {
    let mut stats = MLStats::default();
    assert_eq!(stats.accuracy(), 0.0);

    stats.correct = 7;
    stats.incorrect = 3;
    assert_eq!(stats.accuracy(), 0.7);
}

#[test]
fn test_ml_stats_overhead() {
    let stats = MLStats {
        total_inference_time_us: 1000,
        total_training_time_us: 500,
        ..Default::default()
    };

    let overhead = stats.overhead_percentage(100_000);
    assert!((overhead - 1.5).abs() < 0.01);
}

#[test]
fn test_ml_stats_record_times() {
    let mut stats = MLStats::default();

    stats.record_prediction_time(100);
    stats.record_prediction_time(200);

    assert_eq!(stats.predictions, 2);
    assert_eq!(stats.avg_prediction_time_us, 150.0);

    stats.record_training_time(500);
    stats.record_training_time(300);

    assert_eq!(stats.training_updates, 2);
    assert_eq!(stats.avg_training_time_us, 400.0);
}
