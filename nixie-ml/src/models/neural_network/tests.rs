//! `tests`: tests for `neural_network`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_layer_creation() {
    let layer = Layer::new(10, 5, Activation::ReLU);
    // Weights are [output_dim, input_dim] = [5, 10]
    assert_eq!(layer.weights.shape(), &[5, 10]);
    assert_eq!(layer.bias.shape(), &[5]);
    assert_eq!(layer.num_parameters(), 55); // 10*5 + 5
}

#[test]
fn test_layer_forward() {
    let mut layer = Layer::new(3, 2, Activation::ReLU);
    let input = Tensor::from_slice(&[1.0, 2.0, 3.0]);

    let output = layer
        .forward(&input, false)
        .expect("test operation should succeed");
    assert_eq!(output.shape(), &[2]);
}

#[test]
fn test_network_creation() {
    let config = NetworkConfig {
        layer_sizes: vec![10, 8, 4, 1],
        activations: vec![Activation::ReLU, Activation::ReLU, Activation::Linear],
        loss: Loss::MSE,
        learning_rate: 0.01,
        batch_norm: false,
        dropout_rate: 0.0,
    };

    let network = NeuralNetwork::new(config).expect("test operation should succeed");
    assert_eq!(network.input_dim(), 10);
    assert_eq!(network.output_dim(), 1);
    assert_eq!(network.layers.len(), 3);
}

#[test]
fn test_network_simple() {
    let network = NeuralNetwork::simple(vec![5, 3, 1]).expect("test operation should succeed");
    assert_eq!(network.input_dim(), 5);
    assert_eq!(network.output_dim(), 1);
}

#[test]
fn test_network_invalid_config() {
    let config = NetworkConfig {
        layer_sizes: vec![10],
        activations: vec![],
        loss: Loss::MSE,
        learning_rate: 0.01,
        batch_norm: false,
        dropout_rate: 0.0,
    };

    let result = NeuralNetwork::new(config);
    assert!(result.is_err());
}

#[test]
fn test_network_forward() {
    let network = NeuralNetwork::simple(vec![3, 2, 1]).expect("test operation should succeed");
    let input = vec![1.0, 2.0, 3.0];

    let output = network.predict(&input);
    assert_eq!(output.len(), 1);
}

#[test]
fn test_network_training() {
    let mut network = NeuralNetwork::simple(vec![2, 3, 1]).expect("test operation should succeed");
    let input = vec![1.0, 2.0];
    let target = vec![3.0];

    let loss = network
        .train(&input, &target)
        .expect("test operation should succeed");
    assert!(loss >= 0.0);
    assert_eq!(network.num_training_steps(), 1);
}

#[test]
fn test_network_training_convergence() {
    let mut network = NeuralNetwork::simple(vec![2, 4, 1]).expect("test operation should succeed");
    let mut optimizer = crate::models::optimizer::Adam::new(0.01);

    // Train on simple pattern: output = 2*x1 + 3*x2
    let data = vec![
        (vec![1.0, 0.0], vec![2.0]),
        (vec![0.0, 1.0], vec![3.0]),
        (vec![1.0, 1.0], vec![5.0]),
        (vec![2.0, 1.0], vec![7.0]),
    ];

    let mut initial_loss = 0.0;
    let mut final_loss = 0.0;

    for epoch in 0..100 {
        for (input, target) in &data {
            let loss = network
                .train_step(input, target, &mut optimizer)
                .expect("test operation should succeed");

            if epoch == 0 {
                initial_loss = loss;
            }
            if epoch == 99 {
                final_loss = loss;
            }
        }
    }

    // Loss should decrease
    assert!(final_loss < initial_loss);
}

#[test]
fn test_network_num_parameters() {
    let network = NeuralNetwork::simple(vec![10, 5, 1]).expect("test operation should succeed");
    // (10*5 + 5) + (5*1 + 1) = 55 + 6 = 61
    assert_eq!(network.num_parameters(), 61);
}

#[test]
fn test_network_save_load() {
    let mut network = NeuralNetwork::simple(vec![3, 2, 1]).expect("test operation should succeed");

    // Train a bit to have some non-random weights
    let input = vec![1.0, 2.0, 3.0];
    let target = vec![5.0];
    network
        .train(&input, &target)
        .expect("test operation should succeed");

    // Save
    let saved = network.save().expect("test operation should succeed");
    assert!(!saved.is_empty());

    // Create new network and load
    let mut network2 = NeuralNetwork::simple(vec![3, 2, 1]).expect("test operation should succeed");
    network2
        .load(&saved)
        .expect("test operation should succeed");

    // Predictions should be the same
    let pred1 = network.predict(&input);
    let pred2 = network2.predict(&input);

    for (p1, p2) in pred1.iter().zip(pred2.iter()) {
        assert!((p1 - p2).abs() < 1e-10);
    }
}

#[test]
fn test_network_dimension_mismatch() {
    let mut network = NeuralNetwork::simple(vec![3, 2, 1]).expect("test operation should succeed");
    let wrong_input = vec![1.0, 2.0]; // Should be 3

    let result = network.forward(&wrong_input, false);
    assert!(result.is_err());
}
