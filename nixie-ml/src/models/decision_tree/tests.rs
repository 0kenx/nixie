//! `tests`: tests for `decision_tree`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_split_criterion_gini() {
    let criterion = SplitCriterion::Gini;
    let pure = vec![1.0, 1.0, 1.0];
    assert_eq!(criterion.compute(&pure), 0.0);

    let mixed = vec![0.0, 1.0];
    assert!(criterion.compute(&mixed) > 0.0);
}

#[test]
fn test_split_criterion_mse() {
    let criterion = SplitCriterion::MSE;
    let uniform = vec![2.0, 2.0, 2.0];
    assert_eq!(criterion.compute(&uniform), 0.0);

    let varied = vec![1.0, 2.0, 3.0];
    assert!(criterion.compute(&varied) > 0.0);
}

#[test]
fn test_decision_node_predict() {
    let leaf = DecisionNode::Leaf {
        value: 5.0,
        num_samples: 10,
    };
    assert_eq!(leaf.predict(&[1.0, 2.0]), 5.0);
}

#[test]
fn test_decision_tree_creation() {
    let tree = DecisionTree::default_config(5);
    assert_eq!(tree.input_dim(), 5);
    assert_eq!(tree.output_dim(), 1);
}

#[test]
fn test_decision_tree_fit_simple() {
    let mut tree = DecisionTree::default_config(1);

    let features = vec![vec![1.0], vec![2.0], vec![3.0], vec![4.0]];
    let targets = vec![1.0, 2.0, 3.0, 4.0];

    tree.fit(&features, &targets)
        .expect("test operation should succeed");

    assert!(tree.root.is_some());
}

#[test]
fn test_decision_tree_predict() {
    let mut tree = DecisionTree::default_config(1);

    let features = vec![vec![1.0], vec![2.0], vec![3.0]];
    let targets = vec![10.0, 20.0, 30.0];

    tree.fit(&features, &targets)
        .expect("test operation should succeed");

    let pred = tree.predict(&[1.5]);
    assert!(pred[0] >= 10.0 && pred[0] <= 20.0);
}

#[test]
fn test_decision_tree_info() {
    let mut tree = DecisionTree::default_config(2);

    let features = vec![
        vec![1.0, 1.0],
        vec![1.0, 2.0],
        vec![2.0, 1.0],
        vec![2.0, 2.0],
    ];
    let targets = vec![1.0, 2.0, 3.0, 4.0];

    tree.fit(&features, &targets)
        .expect("test operation should succeed");

    let info = tree.info();
    assert!(info.num_nodes > 0);
    assert!(info.num_leaves > 0);
}

/// A decision tree must reach high *training* accuracy on a cleanly
/// separable synthetic dataset when driven through the online
/// `train_batch` interface – the previous `train` impl refit on only the
/// last sample, so it could never learn a multi-sample rule.
#[test]
fn test_decision_tree_batch_train_reaches_high_accuracy() {
    let tree_config = TreeConfig {
        max_depth: 6,
        min_samples_split: 2,
        min_samples_leaf: 1,
        criterion: SplitCriterion::Gini,
        max_features: 0,
    };
    let mut tree = DecisionTree::new(2, tree_config);

    // 20-sample linearly separable set: label 1.0 iff x0 + x1 > 10.
    let mut inputs: Vec<Vec<f64>> = Vec::new();
    let mut targets: Vec<Vec<f64>> = Vec::new();
    for i in 0..20 {
        let x0 = (i % 5) as f64 * 2.0; // 0,2,4,6,8
        let x1 = (i / 5) as f64 * 3.0; // 0,3,6,9
        let label = if x0 + x1 > 10.0 { 1.0 } else { 0.0 };
        inputs.push(vec![x0, x1]);
        targets.push(vec![label]);
    }

    let loss = tree
        .train_batch(&inputs, &targets)
        .expect("batch training should succeed");
    assert!(loss.is_finite(), "loss must be a real number, got {loss}");

    let mut correct = 0usize;
    for (input, target) in inputs.iter().zip(targets.iter()) {
        let predicted = tree.predict(input)[0];
        // Threshold the regression output at 0.5 to recover the class.
        let predicted_label = if predicted >= 0.5 { 1.0 } else { 0.0 };
        if (predicted_label - target[0]).abs() < 1e-9 {
            correct += 1;
        }
    }
    let accuracy = correct as f64 / inputs.len() as f64;
    assert!(
        accuracy > 0.9,
        "expected >90% train accuracy on separable data, got {accuracy}"
    );
    assert_eq!(tree.training_buffer_len(), 20);
}

/// Online `train` must *accumulate* samples and refit from all of them,
/// not clobber the tree with only the most recent sample.
#[test]
fn test_decision_tree_online_train_accumulates_samples() {
    let mut tree = DecisionTree::default_config(1);

    // Two clearly different (x -> y) samples. If `train` kept only the
    // last one (the old bug), the tree would be a single leaf predicting
    // the last target for every input.
    tree.train(&[0.0], &[0.0]).expect("train sample 1");
    tree.train(&[10.0], &[100.0]).expect("train sample 2");
    tree.train(&[0.0], &[0.0]).expect("train sample 3");
    tree.train(&[10.0], &[100.0]).expect("train sample 4");

    assert_eq!(tree.training_buffer_len(), 4);

    // A tree that only remembered the last sample would predict ~100 here.
    let low = tree.predict(&[0.0])[0];
    let high = tree.predict(&[10.0])[0];
    assert!(
        low < 50.0 && high > 50.0,
        "tree should separate the two accumulated classes: low={low}, high={high}"
    );

    tree.clear_training_buffer();
    assert_eq!(tree.training_buffer_len(), 0);
}

/// The reported training loss must be a genuine metric, not a hardcoded
/// `0.0`: a dataset with two contradictory targets for the same input
/// cannot be fit exactly, so the loss is strictly positive.
#[test]
fn test_decision_tree_train_loss_is_real() {
    let mut tree = DecisionTree::default_config(1);
    let inputs = vec![vec![1.0], vec![1.0]];
    let targets = vec![vec![0.0], vec![10.0]];
    let loss = tree
        .train_batch(&inputs, &targets)
        .expect("training should succeed");
    assert!(
        loss > 0.0,
        "contradictory targets must yield a positive loss, got {loss}"
    );
}

#[test]
fn test_decision_tree_save_load() {
    let mut tree = DecisionTree::default_config(2);

    let features = vec![vec![1.0, 1.0], vec![2.0, 2.0]];
    let targets = vec![1.0, 2.0];

    tree.fit(&features, &targets)
        .expect("test operation should succeed");

    let saved = tree.save().expect("test operation should succeed");

    let mut tree2 = DecisionTree::default_config(2);
    tree2.load(&saved).expect("test operation should succeed");

    let pred1 = tree.predict(&[1.5, 1.5]);
    let pred2 = tree2.predict(&[1.5, 1.5]);

    assert_eq!(pred1, pred2);
}

/// Stack size for the deep-tree regression tests. A stack overflow aborts
/// the process rather than failing a test, so *returning at all* is the
/// assertion; the small stack makes a surviving recursion detectable.
const DEEP_TREE_STACK: usize = 1 << 20;

/// Build a right-leaning chain of `depth` internal nodes.
fn deep_chain(depth: usize) -> DecisionNode {
    let mut node = DecisionNode::Leaf {
        value: 42.0,
        num_samples: 1,
    };
    for _ in 0..depth {
        node = DecisionNode::Internal {
            feature_idx: 0,
            threshold: 0.5,
            left: Box::new(DecisionNode::Leaf {
                value: -1.0,
                num_samples: 1,
            }),
            right: Box::new(node),
        };
    }
    node
}

#[test]
fn deep_tree_walks_and_drop_survive_a_small_stack() {
    std::thread::Builder::new()
        .name("ml_deep_tree".to_string())
        .stack_size(DEEP_TREE_STACK)
        .spawn(|| {
            let depth = 100_000;
            let tree = deep_chain(depth);

            // Semantic pins: the same values the recursive versions produced.
            assert_eq!(tree.count_nodes(), 2 * depth + 1);
            assert_eq!(tree.max_depth(), depth);
            // features[0] > threshold at every level, so we walk to the
            // bottom-right leaf.
            assert!((tree.predict(&[1.0]) - 42.0).abs() < f64::EPSILON);
            // ... and left at the first level.
            assert!((tree.predict(&[0.0]) + 1.0).abs() < f64::EPSILON);
            // Dimension mismatch is still reported as 0.0.
            assert!(tree.predict(&[]).abs() < f64::EPSILON);

            // `tree` is dropped here: iterative Drop, not 100k drop frames.
        })
        .expect("test thread should spawn")
        .join()
        .expect("test thread should not panic");
}

#[test]
fn shallow_tree_walk_values_are_unchanged() {
    let tree = DecisionNode::Internal {
        feature_idx: 1,
        threshold: 2.0,
        left: Box::new(DecisionNode::Leaf {
            value: 10.0,
            num_samples: 3,
        }),
        right: Box::new(DecisionNode::Internal {
            feature_idx: 0,
            threshold: 1.0,
            left: Box::new(DecisionNode::Leaf {
                value: 20.0,
                num_samples: 2,
            }),
            right: Box::new(DecisionNode::Leaf {
                value: 30.0,
                num_samples: 1,
            }),
        }),
    };
    assert_eq!(tree.count_nodes(), 5);
    assert_eq!(tree.max_depth(), 2);
    assert!((tree.predict(&[0.0, 1.0]) - 10.0).abs() < f64::EPSILON);
    assert!((tree.predict(&[0.5, 3.0]) - 20.0).abs() < f64::EPSILON);
    assert!((tree.predict(&[5.0, 3.0]) - 30.0).abs() < f64::EPSILON);
}
