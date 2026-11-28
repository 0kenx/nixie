//! Regression tree difficulty model.
//!
//! Builds a CART-style regression tree using variance reduction as the
//! splitting criterion.  Predictions are the mean `log1p(runtime)` of the
//! leaf partition, inverse-transformed via `exp_m1`.

use nixie_time::Instant;

use super::class::DifficultyClass;
use super::dataset::Dataset;
use super::features::{FEATURE_DIM, FeatureNormalizer, Features};
use super::models::DifficultyModel;
use super::report::{TrainingConfig, TrainingReport};

/// A single node in the regression tree.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub enum TreeNode {
    /// Terminal node – stores the mean `log1p(runtime)` of all training
    /// samples that fell into this partition.
    Leaf {
        /// Mean target value (in log1p-space).
        value: f64,
    },
    /// Internal split node.
    Split {
        /// Index into the normalised feature vector (0 .. `FEATURE_DIM`).
        feature_idx: usize,
        /// Split threshold; samples with `x[feature_idx] <= threshold` go left.
        threshold: f64,
        /// Left subtree (≤ threshold).
        left: Box<TreeNode>,
        /// Right subtree (> threshold).
        right: Box<TreeNode>,
    },
}

impl Drop for TreeNode {
    /// Iterative drop.
    ///
    /// `build_node` is iterative and `max_depth == 0` disables the depth cutoff
    /// entirely, so a tree can be arbitrarily unbalanced; the compiler-generated
    /// recursive `drop_in_place` would then abort the process at scope exit,
    /// after the model has already been used, with no diagnostic. Each node is
    /// dismantled into a shallow shell before being released.
    fn drop(&mut self) {
        /// Detach a node's children, leaving a shell that drops trivially.
        fn dismantle(node: &mut TreeNode, out: &mut Vec<TreeNode>) {
            /// Replace a boxed child with a leaf and hand the child over.
            fn take(slot: &mut Box<TreeNode>, out: &mut Vec<TreeNode>) {
                out.push(std::mem::replace(
                    slot.as_mut(),
                    TreeNode::Leaf { value: 0.0 },
                ));
            }

            match node {
                TreeNode::Leaf { .. } => {}
                TreeNode::Split { left, right, .. } => {
                    take(left, out);
                    take(right, out);
                }
            }
        }

        let mut pending = Vec::new();
        dismantle(self, &mut pending);
        while let Some(mut node) = pending.pop() {
            dismantle(&mut node, &mut pending);
        }
    }
}

/// What a single node of the regression tree turns out to be, as decided by
/// `RegressionTree::build_one_node`.
enum NodeStep {
    /// A terminal node, complete as-is.
    Leaf(TreeNode),
    /// A split whose children still have to be built.
    Split {
        /// Feature the node splits on.
        feature_idx: usize,
        /// Split threshold.
        threshold: f64,
        /// Mean target of this partition (leaf value if a child is unavailable).
        mean_y: f64,
        /// Samples with `x[feature_idx] <= threshold`.
        left_samples: Vec<(Vec<f64>, f64)>,
        /// Samples with `x[feature_idx] > threshold`.
        right_samples: Vec<(Vec<f64>, f64)>,
    },
}

/// Regression tree trained with variance-reduction splitting.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct RegressionTree {
    /// Root node (None before fitting).
    pub root: Option<TreeNode>,
    /// Maximum tree depth (0 = unlimited; practical default 8).
    pub max_depth: usize,
    /// Minimum samples required at a node to attempt a split.
    pub min_samples_split: usize,
    /// Feature normalizer fitted on training data.
    pub normalizer: FeatureNormalizer,
    /// Whether `fit` has been called.
    pub is_fitted: bool,
}

impl RegressionTree {
    /// Create an unfitted regression tree with the given depth limit and
    /// minimum-samples-to-split constraint.
    #[must_use]
    pub fn new(max_depth: usize, min_samples_split: usize) -> Self {
        Self {
            root: None,
            max_depth,
            min_samples_split: min_samples_split.max(2),
            normalizer: FeatureNormalizer::default(),
            is_fitted: false,
        }
    }

    /// Deserialise from a JSON string.
    ///
    /// # Errors
    ///
    /// Returns a [`serde_json::Error`] on malformed JSON or schema mismatch.
    pub fn from_json(s: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(s)
    }

    /// Build a tree node from `samples`.
    ///
    /// `samples[i] = (normalised_features, log1p_runtime)`.
    ///
    /// Iterative (explicit heap stack): `max_depth == 0` disables the depth
    /// cutoff entirely, leaving only `min_samples_split` to bound the recursion,
    /// so a pathological split sequence produces a chain one sample deep per
    /// level. `-> TreeNode` has no error channel through which a depth cap could
    /// report a truncated tree.
    fn build_node(
        samples: &[(Vec<f64>, f64)],
        depth: usize,
        max_depth: usize,
        min_samples_split: usize,
    ) -> TreeNode {
        /// Work item for the iterative tree builder.
        enum BuildTask {
            /// Build the subtree for this sample set.
            Split {
                /// Samples reaching this node.
                samples: Vec<(Vec<f64>, f64)>,
                /// Depth of this node below the root.
                depth: usize,
            },
            /// Join the two most recently built subtrees under a split node.
            Join {
                /// Feature the node splits on.
                feature_idx: usize,
                /// Split threshold.
                threshold: f64,
                /// Leaf value to fall back to if a subtree is unavailable.
                mean_y: f64,
            },
        }

        let mut tasks = vec![BuildTask::Split {
            samples: samples.to_vec(),
            depth,
        }];
        let mut built: Vec<TreeNode> = Vec::new();

        while let Some(task) = tasks.pop() {
            let (samples, depth) = match task {
                BuildTask::Join {
                    feature_idx,
                    threshold,
                    mean_y,
                } => {
                    let right = built.pop();
                    let left = built.pop();
                    match (left, right) {
                        (Some(left), Some(right)) => built.push(TreeNode::Split {
                            feature_idx,
                            threshold,
                            left: Box::new(left),
                            right: Box::new(right),
                        }),
                        _ => built.push(TreeNode::Leaf { value: mean_y }),
                    }
                    continue;
                }
                BuildTask::Split { samples, depth } => (samples, depth),
            };
            let samples = samples.as_slice();

            let node = Self::build_one_node(samples, depth, max_depth, min_samples_split);
            match node {
                NodeStep::Leaf(leaf) => built.push(leaf),
                NodeStep::Split {
                    feature_idx,
                    threshold,
                    mean_y,
                    left_samples,
                    right_samples,
                } => {
                    tasks.push(BuildTask::Join {
                        feature_idx,
                        threshold,
                        mean_y,
                    });
                    tasks.push(BuildTask::Split {
                        samples: right_samples,
                        depth: depth + 1,
                    });
                    tasks.push(BuildTask::Split {
                        samples: left_samples,
                        depth: depth + 1,
                    });
                }
            }
        }

        built.pop().unwrap_or(TreeNode::Leaf { value: 0.0 })
    }

    /// Decide what a single node becomes: a leaf, or a split plus the two
    /// sample partitions its children must be built from.
    fn build_one_node(
        samples: &[(Vec<f64>, f64)],
        depth: usize,
        max_depth: usize,
        min_samples_split: usize,
    ) -> NodeStep {
        let n = samples.len();
        let mean_y = samples.iter().map(|(_, y)| y).sum::<f64>() / n as f64;

        // Base cases: too few samples, depth exceeded, or zero variance
        if n < min_samples_split
            || (max_depth > 0 && depth >= max_depth)
            || variance(samples) < f64::EPSILON
        {
            return NodeStep::Leaf(TreeNode::Leaf { value: mean_y });
        }

        let mut best_reduction = 0.0f64;
        let mut best_feature = 0usize;
        let mut best_threshold = 0.0f64;
        let parent_var = variance(samples) * n as f64;

        for feat_idx in 0..FEATURE_DIM {
            // Collect sorted unique values for candidate threshold midpoints
            let mut vals: Vec<f64> = samples.iter().map(|(x, _)| x[feat_idx]).collect();
            vals.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
            // Remove near-duplicate values to reduce redundant splits
            vals.dedup_by(|a, b| (*a - *b).abs() < f64::EPSILON);

            for window in vals.windows(2) {
                let threshold = (window[0] + window[1]) / 2.0;
                let left: Vec<_> = samples
                    .iter()
                    .filter(|(x, _)| x[feat_idx] <= threshold)
                    .cloned()
                    .collect();
                let right: Vec<_> = samples
                    .iter()
                    .filter(|(x, _)| x[feat_idx] > threshold)
                    .cloned()
                    .collect();

                if left.is_empty() || right.is_empty() {
                    continue;
                }

                let reduction = parent_var
                    - variance(&left) * left.len() as f64
                    - variance(&right) * right.len() as f64;

                if reduction > best_reduction {
                    best_reduction = reduction;
                    best_feature = feat_idx;
                    best_threshold = threshold;
                }
            }
        }

        // No beneficial split found → leaf
        if best_reduction <= 0.0 {
            return NodeStep::Leaf(TreeNode::Leaf { value: mean_y });
        }

        let left_samples: Vec<_> = samples
            .iter()
            .filter(|(x, _)| x[best_feature] <= best_threshold)
            .cloned()
            .collect();
        let right_samples: Vec<_> = samples
            .iter()
            .filter(|(x, _)| x[best_feature] > best_threshold)
            .cloned()
            .collect();

        NodeStep::Split {
            feature_idx: best_feature,
            threshold: best_threshold,
            mean_y,
            left_samples,
            right_samples,
        }
    }

    /// Traverse the tree to predict a value for `features`.
    ///
    /// Iterative: prediction follows a single root-to-leaf path, and a tree
    /// loaded via [`RegressionTree::from_json`] or trained with `max_depth == 0`
    /// (which disables the depth cutoff entirely) can be arbitrarily unbalanced.
    /// `-> f64` has no error channel, so a depth cap could only return a wrong
    /// prediction.
    fn predict_node(node: &TreeNode, features: &[f64]) -> f64 {
        let mut current = node;
        loop {
            match current {
                TreeNode::Leaf { value } => return *value,
                TreeNode::Split {
                    feature_idx,
                    threshold,
                    left,
                    right,
                } => {
                    current = if features[*feature_idx] <= *threshold {
                        left
                    } else {
                        right
                    };
                }
            }
        }
    }

    /// Compute the depth of the tree rooted at `node`.
    ///
    /// Iterative (explicit heap stack): the depth of the deepest leaf, which is
    /// exactly what `1 + max(left, right)` computed recursively.
    #[must_use]
    pub fn tree_depth(node: &TreeNode) -> usize {
        let mut stack: Vec<(&TreeNode, usize)> = vec![(node, 0)];
        let mut deepest = 0usize;

        while let Some((current, depth)) = stack.pop() {
            match current {
                TreeNode::Leaf { .. } => deepest = deepest.max(depth),
                TreeNode::Split { left, right, .. } => {
                    let child_depth = depth.saturating_add(1);
                    stack.push((left, child_depth));
                    stack.push((right, child_depth));
                }
            }
        }

        deepest
    }
}

/// Population variance of the `y` values in `samples`.
fn variance(samples: &[(Vec<f64>, f64)]) -> f64 {
    let n = samples.len();
    if n == 0 {
        return 0.0;
    }
    let mean = samples.iter().map(|(_, y)| y).sum::<f64>() / n as f64;
    samples
        .iter()
        .map(|(_, y)| {
            let diff = y - mean;
            diff * diff
        })
        .sum::<f64>()
        / n as f64
}

impl DifficultyModel for RegressionTree {
    fn name(&self) -> &'static str {
        "tree"
    }

    fn predict_runtime(&self, features: &Features) -> f64 {
        let root = match &self.root {
            Some(r) => r,
            None => return 0.0,
        };
        let norm = self.normalizer.normalize(features);
        let log_rt = Self::predict_node(root, &norm);
        log_rt.exp_m1().max(0.0)
    }

    fn fit(
        &mut self,
        dataset: &Dataset,
        _config: &TrainingConfig,
        _rng: &mut dyn rand::Rng,
    ) -> TrainingReport {
        let start = Instant::now();
        let n = dataset.samples.len();

        if n == 0 {
            self.is_fitted = true;
            return TrainingReport {
                final_loss: 0.0,
                epochs: 0,
                mae_seconds: 0.0,
                class_accuracy: 0.0,
                k_fold_mean_mae: None,
                time_to_train: start.elapsed(),
            };
        }

        // Fit normalizer
        let all_features: Vec<Features> =
            dataset.samples.iter().map(|s| s.features.clone()).collect();
        self.normalizer = FeatureNormalizer::fit(&all_features);

        // Build training samples in normalised space
        let training: Vec<(Vec<f64>, f64)> = dataset
            .samples
            .iter()
            .map(|s| {
                let x = self.normalizer.normalize(&s.features);
                let y = s.runtime_seconds.ln_1p();
                (x, y)
            })
            .collect();

        self.root = Some(Self::build_node(
            &training,
            0,
            self.max_depth,
            self.min_samples_split,
        ));

        // Evaluate on training set
        let mut total_ae = 0.0f64;
        let mut correct = 0usize;
        let nf = n as f64;

        for s in &dataset.samples {
            let predicted_rt = self.predict_runtime(&s.features);
            total_ae += (predicted_rt - s.runtime_seconds).abs();
            let pred_class = DifficultyClass::from_runtime_seconds(predicted_rt);
            let actual_class = DifficultyClass::from_runtime_seconds(s.runtime_seconds);
            if pred_class == actual_class {
                correct += 1;
            }
        }

        self.is_fitted = true;

        TrainingReport {
            final_loss: 0.0,
            epochs: 1,
            mae_seconds: total_ae / nf,
            class_accuracy: correct as f64 / nf,
            k_fold_mean_mae: None,
            time_to_train: start.elapsed(),
        }
    }

    fn to_json(&self) -> String {
        serde_json::to_string(self).expect("serialization infallible for RegressionTree")
    }
}

#[cfg(test)]
mod tests;
