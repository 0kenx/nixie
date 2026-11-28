//! `tests`: tests for `loss`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_mse() {
    let loss = Loss::MSE;

    // Perfect prediction
    assert_eq!(loss.compute(5.0, 5.0), 0.0);

    // Error of 2
    assert_eq!(loss.compute(5.0, 3.0), 2.0); // 0.5 * (2^2) = 2.0

    // Gradient
    assert_eq!(loss.gradient(5.0, 3.0), 2.0);
    assert_eq!(loss.gradient(3.0, 5.0), -2.0);
}

#[test]
fn test_mae() {
    let loss = Loss::MAE;

    assert_eq!(loss.compute(5.0, 5.0), 0.0);
    assert_eq!(loss.compute(5.0, 3.0), 2.0);
    assert_eq!(loss.compute(3.0, 5.0), 2.0);

    assert_eq!(loss.gradient(5.0, 3.0), 1.0);
    assert_eq!(loss.gradient(3.0, 5.0), -1.0);
    assert_eq!(loss.gradient(5.0, 5.0), 0.0);
}

#[test]
fn test_binary_cross_entropy() {
    let loss = Loss::BinaryCrossEntropy;

    // Perfect prediction
    let l1 = loss.compute(1.0, 1.0);
    assert!(l1 < 1e-10);

    let l2 = loss.compute(0.0, 0.0);
    assert!(l2 < 1e-10);

    // Moderate error
    let l3 = loss.compute(0.5, 1.0);
    assert!(l3 > 0.0);
}

#[test]
fn test_huber() {
    let loss = Loss::Huber;

    // Small error (quadratic)
    let l1 = loss.compute(0.5, 0.0);
    assert_eq!(l1, 0.125); // 0.5 * 0.5^2

    // Large error (linear)
    let l2 = loss.compute(5.0, 0.0);
    assert_eq!(l2, 4.5); // 1.0 * (5.0 - 0.5)
}

#[test]
fn test_compute_vec() {
    let loss = Loss::MSE;
    let predictions = vec![1.0, 2.0, 3.0];
    let targets = vec![1.0, 2.0, 3.0];

    let result = loss.compute_vec(&predictions, &targets);
    assert_eq!(result, 0.0);
}

#[test]
fn test_gradient_vec() {
    let loss = Loss::MSE;
    let predictions = vec![3.0, 5.0, 7.0];
    let targets = vec![2.0, 4.0, 6.0];

    let grads = loss.gradient_vec(&predictions, &targets);
    assert_eq!(grads, vec![1.0, 1.0, 1.0]);
}

#[test]
fn test_mse_symmetry() {
    let loss = Loss::MSE;
    let l1 = loss.compute(5.0, 3.0);
    let l2 = loss.compute(3.0, 5.0);
    assert_eq!(l1, l2); // MSE is symmetric in error magnitude
}

#[test]
fn test_gradient_at_zero() {
    let loss = Loss::MSE;
    assert_eq!(loss.gradient(5.0, 5.0), 0.0);
}
