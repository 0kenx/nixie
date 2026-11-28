//! `tests`: tests for `linear_model`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::optimizer::SGD;
use super::*;

#[test]
fn test_linear_regression_creation() {
    let model = LinearRegression::new(5);
    assert_eq!(model.input_dim(), 5);
    assert_eq!(model.num_parameters(), 6);
}

#[test]
fn test_linear_regression_predict() {
    let mut model = LinearRegression::new(2);
    model.weights.data = vec![2.0, 3.0];
    model.bias = 1.0;

    let pred = model.predict(&[1.0, 1.0]);
    assert_eq!(pred[0], 6.0); // 2*1 + 3*1 + 1 = 6
}

#[test]
fn test_linear_regression_fit_simple() {
    let mut model = LinearRegression::new(1);

    let features = vec![vec![1.0], vec![2.0], vec![3.0]];
    let targets = vec![2.0, 4.0, 6.0]; // y = 2*x

    model
        .fit_closed_form(&features, &targets)
        .expect("test operation should succeed");

    // Check if learned approximately y = 2*x
    let pred = model.predict(&[4.0]);
    assert!((pred[0] - 8.0).abs() < 0.1);
}

#[test]
fn test_linear_regression_gradient_descent() {
    let mut model = LinearRegression::new(1);
    let mut optimizer = SGD::new(0.01);

    let features = vec![vec![1.0], vec![2.0], vec![3.0]];
    let targets = vec![2.0, 4.0, 6.0];

    let losses = model
        .fit_gradient_descent(&features, &targets, &mut optimizer, 100)
        .expect("test operation should succeed");

    // Loss should decrease
    assert!(
        losses.last().expect("collection should not be empty")
            < losses.first().expect("collection should not be empty")
    );
}

#[test]
fn test_logistic_regression_creation() {
    let model = LogisticRegression::new(5);
    assert_eq!(model.input_dim(), 5);
}

#[test]
fn test_logistic_regression_sigmoid() {
    let model = LogisticRegression::new(1);
    assert_eq!(model.sigmoid(0.0), 0.5);
    assert!(model.sigmoid(10.0) > 0.99);
    assert!(model.sigmoid(-10.0) < 0.01);
}

#[test]
fn test_logistic_regression_predict() {
    let mut model = LogisticRegression::new(2);
    model.weights.data = vec![1.0, 1.0];
    model.bias = 0.0;

    let prob = model.predict_proba(&[1.0, 1.0]);
    assert!(prob > 0.5); // Positive weights -> high probability
}

#[test]
fn test_logistic_regression_fit() {
    let mut model = LogisticRegression::new(2);
    let mut optimizer = SGD::new(0.1);

    // Simple linearly separable data
    let features = vec![
        vec![1.0, 1.0],
        vec![2.0, 2.0],
        vec![-1.0, -1.0],
        vec![-2.0, -2.0],
    ];
    let targets = vec![1.0, 1.0, 0.0, 0.0];

    let losses = model
        .fit(&features, &targets, &mut optimizer, 50)
        .expect("test operation should succeed");

    // Loss should decrease
    assert!(
        losses.last().expect("collection should not be empty")
            < losses.first().expect("collection should not be empty")
    );
}

#[test]
fn test_linear_regression_save_load() {
    let mut model = LinearRegression::new(2);
    model.weights.data = vec![1.0, 2.0];
    model.bias = 3.0;

    let saved = model.save().expect("test operation should succeed");

    let mut model2 = LinearRegression::new(2);
    model2.load(&saved).expect("test operation should succeed");

    assert_eq!(model2.weights.data, vec![1.0, 2.0]);
    assert_eq!(model2.bias, 3.0);
}
