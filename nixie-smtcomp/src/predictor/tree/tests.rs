//! `tests`: tests for `tree`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::BenchmarkStatus;
use crate::predictor::dataset::{Dataset, Sample};
use rand::SeedableRng;

fn make_sample(atom: f64, rt: f64) -> Sample {
    Sample {
        features: Features {
            atom_count: atom,
            ..Default::default()
        },
        runtime_seconds: rt,
        status: BenchmarkStatus::Sat,
    }
}

#[test]
fn test_tree_fits_pure_split() {
    // Two perfectly separable groups
    let mut ds = Dataset::new();
    for _ in 0..10 {
        ds.push(make_sample(0.0, 0.05)); // trivial
        ds.push(make_sample(100.0, 30.0)); // hard
    }
    let mut model = RegressionTree::new(4, 2);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);
    assert!(model.is_fitted);
    assert!(model.root.is_some());

    let q_trivial = Features {
        atom_count: 0.0,
        ..Default::default()
    };
    let rt_trivial = model.predict_runtime(&q_trivial);
    assert!(rt_trivial < 1.0, "Expected trivial pred, got {rt_trivial}");

    let q_hard = Features {
        atom_count: 100.0,
        ..Default::default()
    };
    let rt_hard = model.predict_runtime(&q_hard);
    assert!(rt_hard > 1.0, "Expected hard pred, got {rt_hard}");
}

#[test]
fn test_tree_max_depth_respected() {
    let mut ds = Dataset::new();
    for i in 0..30 {
        ds.push(make_sample(i as f64, i as f64 * 0.5));
    }
    let max_d = 3usize;
    let mut model = RegressionTree::new(max_d, 2);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);
    if let Some(ref root) = model.root {
        assert!(
            RegressionTree::tree_depth(root) <= max_d,
            "Tree depth {} exceeds max {}",
            RegressionTree::tree_depth(root),
            max_d,
        );
    }
}

#[test]
fn test_tree_min_samples_split_respected() {
    // Only 3 samples with min_samples_split = 4 → should produce a leaf at root
    let mut ds = Dataset::new();
    ds.push(make_sample(0.0, 0.05));
    ds.push(make_sample(50.0, 5.0));
    ds.push(make_sample(100.0, 30.0));

    let mut model = RegressionTree::new(10, 4);
    let config = TrainingConfig::default();
    let mut rng = rand::rngs::StdRng::seed_from_u64(0);
    model.fit(&ds, &config, &mut rng);
    assert!(model.is_fitted);
    // With 3 samples and min_split=4, root should be a leaf
    assert!(
        matches!(model.root, Some(TreeNode::Leaf { .. })),
        "Expected leaf at root with n < min_samples_split"
    );
}

/// Stack size for the deep-tree regression test. A stack overflow aborts
/// the process rather than failing a test, so *returning at all* is the
/// assertion; the small stack makes a surviving recursion detectable.
const DEEP_TREE_STACK: usize = 1 << 20;

/// Build a right-leaning chain of `depth` split nodes.
fn deep_chain(depth: usize) -> TreeNode {
    let mut node = TreeNode::Leaf { value: 7.0 };
    for _ in 0..depth {
        node = TreeNode::Split {
            feature_idx: 0,
            threshold: 0.5,
            left: Box::new(TreeNode::Leaf { value: -1.0 }),
            right: Box::new(node),
        };
    }
    node
}

#[test]
fn deep_tree_walk_and_drop_survive_a_small_stack() {
    std::thread::Builder::new()
        .name("smtcomp_deep_tree".to_string())
        .stack_size(DEEP_TREE_STACK)
        .spawn(|| {
            let depth = 100_000;
            let tree = deep_chain(depth);

            // Semantic pin: the same value the recursive version produced.
            assert_eq!(RegressionTree::tree_depth(&tree), depth);

            let mut features = vec![0.0; FEATURE_DIM];
            features[0] = 1.0;
            assert!((RegressionTree::predict_node(&tree, &features) - 7.0).abs() < f64::EPSILON);

            features[0] = 0.0;
            assert!((RegressionTree::predict_node(&tree, &features) + 1.0).abs() < f64::EPSILON);

            // `tree` is dropped here: iterative Drop, not 100k drop frames.
        })
        .expect("test thread should spawn")
        .join()
        .expect("test thread should not panic");
}

#[test]
fn shallow_tree_depth_and_prediction_are_unchanged() {
    let tree = TreeNode::Split {
        feature_idx: 0,
        threshold: 1.0,
        left: Box::new(TreeNode::Leaf { value: 2.0 }),
        right: Box::new(TreeNode::Split {
            feature_idx: 1,
            threshold: 3.0,
            left: Box::new(TreeNode::Leaf { value: 4.0 }),
            right: Box::new(TreeNode::Leaf { value: 6.0 }),
        }),
    };
    assert_eq!(RegressionTree::tree_depth(&tree), 2);

    let mut features = vec![0.0; FEATURE_DIM];
    assert!((RegressionTree::predict_node(&tree, &features) - 2.0).abs() < f64::EPSILON);
    features[0] = 5.0;
    assert!((RegressionTree::predict_node(&tree, &features) - 4.0).abs() < f64::EPSILON);
    features[1] = 5.0;
    assert!((RegressionTree::predict_node(&tree, &features) - 6.0).abs() < f64::EPSILON);
}
