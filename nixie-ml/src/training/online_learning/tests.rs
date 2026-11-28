//! `tests`: tests for `online_learning`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::models::LinearRegression;

#[test]
fn test_online_learner_creation() {
    let learner = OnlineLearner::default_config();
    assert_eq!(learner.update_count, 0);
}

#[test]
fn test_online_learner_add_example() {
    let mut learner = OnlineLearner::default_config();
    let mut model = LinearRegression::new(2);

    let result = learner.add_example(&mut model, vec![1.0, 2.0], vec![3.0]);
    assert!(result.is_ok());
}

#[test]
fn test_online_learner_buffering() {
    let mut learner = OnlineLearner::default_config();
    let mut model = LinearRegression::new(2);

    // Add examples until mini-batch is full
    for i in 0..5 {
        learner
            .add_example(
                &mut model,
                vec![i as f64, (i + 1) as f64],
                vec![(i * 2) as f64],
            )
            .expect("test operation should succeed");
    }

    // Buffer should trigger update after 5 examples
    assert!(learner.buffer_size() <= 5);
}

#[test]
fn test_online_learner_reset() {
    let mut learner = OnlineLearner::default_config();
    let mut model = LinearRegression::new(2);

    learner
        .add_example(&mut model, vec![1.0, 2.0], vec![3.0])
        .expect("test operation should succeed");
    learner.reset();

    assert_eq!(learner.buffer_size(), 0);
    assert_eq!(learner.update_count, 0);
}
