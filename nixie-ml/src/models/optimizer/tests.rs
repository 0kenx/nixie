//! `tests`: tests for `optimizer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_sgd_basic() {
    let mut opt = SGD::new(0.1);
    let mut param = Tensor::from_slice(&[1.0, 2.0, 3.0]);
    let gradient = Tensor::from_slice(&[0.1, 0.2, 0.3]);

    opt.step(0, &mut param, &gradient);

    // param = param - lr * gradient
    // [1.0, 2.0, 3.0] - 0.1 * [0.1, 0.2, 0.3] = [0.99, 1.98, 2.97]
    assert!((param.data[0] - 0.99).abs() < 1e-10);
    assert!((param.data[1] - 1.98).abs() < 1e-10);
    assert!((param.data[2] - 2.97).abs() < 1e-10);

    assert_eq!(opt.num_steps(), 1);
}

#[test]
fn test_sgd_momentum() {
    let mut opt = SGD::with_momentum(0.1, 0.9);
    let mut param = Tensor::from_slice(&[1.0]);
    let gradient = Tensor::from_slice(&[0.1]);

    opt.step(0, &mut param, &gradient);
    let first_param = param.data[0];

    opt.step(0, &mut param, &gradient);
    let second_param = param.data[0];

    // With momentum, second step should move further
    assert!(first_param < 1.0);
    assert!(second_param < first_param);
}

#[test]
fn test_sgd_learning_rate() {
    let mut opt = SGD::new(0.1);
    assert_eq!(opt.learning_rate(), 0.1);

    opt.set_learning_rate(0.01);
    assert_eq!(opt.learning_rate(), 0.01);
}

#[test]
fn test_sgd_reset() {
    let mut opt = SGD::with_momentum(0.1, 0.9);
    let mut param = Tensor::from_slice(&[1.0]);
    let gradient = Tensor::from_slice(&[0.1]);

    opt.step(0, &mut param, &gradient);
    assert_eq!(opt.num_steps(), 1);

    opt.reset();
    assert_eq!(opt.num_steps(), 0);
    assert!(opt.velocity.is_empty());
}

#[test]
fn test_adam_basic() {
    let mut opt = Adam::new(0.01);
    let mut param = Tensor::from_slice(&[1.0, 2.0]);
    let gradient = Tensor::from_slice(&[0.1, 0.2]);

    let initial = param.clone();
    opt.step(0, &mut param, &gradient);

    // Parameters should move in opposite direction of gradient
    assert!(param.data[0] < initial.data[0]);
    assert!(param.data[1] < initial.data[1]);

    assert_eq!(opt.num_steps(), 1);
}

#[test]
fn test_adam_multiple_steps() {
    let mut opt = Adam::new(0.01);
    let mut param = Tensor::from_slice(&[1.0]);
    let gradient = Tensor::from_slice(&[0.1]);

    for _ in 0..10 {
        opt.step(0, &mut param, &gradient);
    }

    assert_eq!(opt.num_steps(), 10);
    assert!(param.data[0] < 1.0); // Should have decreased
}

#[test]
fn test_adam_betas() {
    let opt = Adam::with_betas(0.01, 0.9, 0.999);
    assert_eq!(opt.beta1, 0.9);
    assert_eq!(opt.beta2, 0.999);
}

#[test]
fn test_adamw() {
    let opt = Adam::adamw(0.01, 0.01);
    assert_eq!(opt.weight_decay, 0.01);
}

#[test]
fn test_adagrad_basic() {
    let mut opt = AdaGrad::new(0.1);
    let mut param = Tensor::from_slice(&[1.0, 2.0]);
    let gradient = Tensor::from_slice(&[0.1, 0.2]);

    let initial = param.clone();
    opt.step(0, &mut param, &gradient);

    // Parameters should move in opposite direction of gradient
    assert!(param.data[0] < initial.data[0]);
    assert!(param.data[1] < initial.data[1]);

    assert_eq!(opt.num_steps(), 1);
}

#[test]
fn test_adagrad_adaptive() {
    let mut opt = AdaGrad::new(0.1);
    let mut param = Tensor::from_slice(&[1.0]);
    let gradient = Tensor::from_slice(&[0.1]);

    opt.step(0, &mut param, &gradient);
    let first_change = 1.0 - param.data[0];

    opt.step(0, &mut param, &gradient);
    let second_param = param.data[0];
    let second_change = (1.0 - first_change) - second_param;

    // AdaGrad should adapt: second step should be smaller
    assert!(second_change < first_change);
}

#[test]
fn test_optimizer_trait() {
    fn test_optimizer<O: Optimizer>(mut opt: O) {
        let mut param = Tensor::from_slice(&[1.0]);
        let gradient = Tensor::from_slice(&[0.1]);

        opt.step(0, &mut param, &gradient);
        assert!(param.data[0] < 1.0);
    }

    test_optimizer(SGD::new(0.1));
    test_optimizer(Adam::new(0.01));
    test_optimizer(AdaGrad::new(0.1));
}
