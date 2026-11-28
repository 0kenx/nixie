//! `tests`: tests for `autotuning`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parameter_creation() {
    let param = Parameter::new("test".to_string(), 0.5, 0.0, 1.0, 0.1);
    assert_eq!(param.name, "test");
    assert_eq!(param.value, 0.5);
}

#[test]
fn test_parameter_increase_decrease() {
    let mut param = Parameter::new("test".to_string(), 0.5, 0.0, 1.0, 0.1);

    param.increase();
    assert_eq!(param.value, 0.6);

    param.decrease();
    assert_eq!(param.value, 0.5);
}

#[test]
fn test_parameter_bounds() {
    let mut param = Parameter::new("test".to_string(), 0.9, 0.0, 1.0, 0.2);

    param.increase();
    assert_eq!(param.value, 1.0); // Clamped to max

    param.decrease();
    param.decrease();
    param.decrease();
    param.decrease();
    param.decrease();
    param.decrease();
    assert_eq!(param.value, 0.0); // Clamped to min
}

#[test]
fn test_autotuner_creation() {
    let tuner = Autotuner::new(TuningStrategy::HillClimbing);
    assert_eq!(tuner.stats().configurations_tried, 0);
}

#[test]
fn test_add_parameter() {
    let mut tuner = Autotuner::new(TuningStrategy::HillClimbing);
    let param = Parameter::new("test".to_string(), 0.5, 0.0, 1.0, 0.1);

    tuner.add_parameter(param);
    let params = tuner.get_parameters();

    assert_eq!(params.get("test"), Some(&0.5));
}

#[test]
fn test_record_performance() {
    let mut tuner = Autotuner::new(TuningStrategy::HillClimbing);
    let param = Parameter::new("test".to_string(), 0.5, 0.0, 1.0, 0.1);
    tuner.add_parameter(param);

    let metrics = PerformanceMetrics {
        conflicts: 100,
        decisions: 200,
        propagations: 1000,
        time_ms: 50,
        solved: true,
        satisfiable: Some(true),
    };

    tuner.record_performance(metrics);
    assert_eq!(tuner.stats().configurations_tried, 1);
}

#[test]
fn test_best_configuration() {
    let mut tuner = Autotuner::new(TuningStrategy::HillClimbing);
    let param = Parameter::new("test".to_string(), 0.5, 0.0, 1.0, 0.1);
    tuner.add_parameter(param);

    let metrics1 = PerformanceMetrics {
        conflicts: 100,
        decisions: 200,
        propagations: 1000,
        time_ms: 100,
        solved: true,
        satisfiable: Some(true),
    };

    tuner.record_performance(metrics1);

    let metrics2 = PerformanceMetrics {
        conflicts: 50,
        decisions: 100,
        propagations: 500,
        time_ms: 50,
        solved: true,
        satisfiable: Some(true),
    };

    tuner.record_performance(metrics2);

    assert_eq!(tuner.stats().improvements, 2);
    assert!(tuner.best_configuration().is_some());
}

#[test]
fn test_performance_score() {
    let metrics = PerformanceMetrics {
        conflicts: 100,
        decisions: 200,
        propagations: 1000,
        time_ms: 50,
        solved: true,
        satisfiable: Some(true),
    };

    let score = metrics.score();
    assert!(score > 0.0);
    assert!(score < f64::MAX);
}

#[test]
fn test_unsolved_score() {
    let metrics = PerformanceMetrics {
        conflicts: 100,
        decisions: 200,
        propagations: 1000,
        time_ms: 50,
        solved: false,
        satisfiable: None,
    };

    let score = metrics.score();
    assert_eq!(score, f64::MAX);
}

#[test]
fn test_apply_best() {
    let mut tuner = Autotuner::new(TuningStrategy::HillClimbing);
    let param = Parameter::new("test".to_string(), 0.5, 0.0, 1.0, 0.1);
    tuner.add_parameter(param);

    let metrics = PerformanceMetrics {
        conflicts: 100,
        decisions: 200,
        propagations: 1000,
        time_ms: 50,
        solved: true,
        satisfiable: Some(true),
    };

    tuner.record_performance(metrics);

    // Manually change parameter
    if let Some(param) = tuner.parameters.get_mut("test") {
        param.set(0.8);
    }

    // Apply best should revert to best configuration
    tuner.apply_best();
    let params = tuner.get_parameters();
    assert_eq!(params.get("test"), Some(&0.5));
}

#[test]
fn test_different_strategies() {
    let strategies = vec![
        TuningStrategy::GridSearch,
        TuningStrategy::RandomSearch,
        TuningStrategy::HillClimbing,
        TuningStrategy::Adaptive,
    ];

    for strategy in strategies {
        let tuner = Autotuner::new(strategy);
        assert_eq!(tuner.strategy, strategy);
    }
}
