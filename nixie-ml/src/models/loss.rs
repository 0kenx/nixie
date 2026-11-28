//! Loss Functions for Training

/// Loss function types
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Loss {
    /// Mean Squared Error (for regression)
    MSE,
    /// Mean Absolute Error
    MAE,
    /// Binary Cross-Entropy (for binary classification)
    BinaryCrossEntropy,
    /// Categorical Cross-Entropy (for multi-class classification)
    CategoricalCrossEntropy,
    /// Huber loss (robust to outliers)
    Huber,
}

impl Loss {
    /// Compute loss value
    pub fn compute(&self, prediction: f64, target: f64) -> f64 {
        match self {
            Loss::MSE => {
                let diff = prediction - target;
                0.5 * diff * diff
            }
            Loss::MAE => (prediction - target).abs(),
            Loss::BinaryCrossEntropy => {
                // Clip to avoid log(0)
                let pred = prediction.clamp(1e-15, 1.0 - 1e-15);
                -(target * pred.ln() + (1.0 - target) * (1.0 - pred).ln())
            }
            Loss::CategoricalCrossEntropy => {
                // For single prediction (softmax not needed here)
                let pred = prediction.clamp(1e-15, 1.0);
                -target * pred.ln()
            }
            Loss::Huber => {
                let delta = 1.0;
                let diff = (prediction - target).abs();
                if diff <= delta {
                    0.5 * diff * diff
                } else {
                    delta * (diff - 0.5 * delta)
                }
            }
        }
    }

    /// Compute gradient (derivative with respect to prediction)
    pub fn gradient(&self, prediction: f64, target: f64) -> f64 {
        match self {
            Loss::MSE => prediction - target,
            Loss::MAE => {
                if prediction > target {
                    1.0
                } else if prediction < target {
                    -1.0
                } else {
                    0.0
                }
            }
            Loss::BinaryCrossEntropy => {
                let pred = prediction.clamp(1e-15, 1.0 - 1e-15);
                -(target / pred) + (1.0 - target) / (1.0 - pred)
            }
            Loss::CategoricalCrossEntropy => {
                let pred = prediction.clamp(1e-15, 1.0);
                -target / pred
            }
            Loss::Huber => {
                let delta = 1.0;
                let diff = prediction - target;
                if diff.abs() <= delta {
                    diff
                } else if diff > 0.0 {
                    delta
                } else {
                    -delta
                }
            }
        }
    }

    /// Compute loss for vectors
    pub fn compute_vec(&self, predictions: &[f64], targets: &[f64]) -> f64 {
        assert_eq!(predictions.len(), targets.len());
        let sum: f64 = predictions
            .iter()
            .zip(targets.iter())
            .map(|(&pred, &targ)| self.compute(pred, targ))
            .sum();

        sum / predictions.len() as f64
    }

    /// Compute gradient for vectors
    pub fn gradient_vec(&self, predictions: &[f64], targets: &[f64]) -> Vec<f64> {
        assert_eq!(predictions.len(), targets.len());
        predictions
            .iter()
            .zip(targets.iter())
            .map(|(&pred, &targ)| self.gradient(pred, targ))
            .collect()
    }
}

/// Trait for loss functions
pub trait LossFn: Send + Sync {
    /// Compute loss
    fn compute(&self, prediction: f64, target: f64) -> f64;

    /// Compute gradient
    fn gradient(&self, prediction: f64, target: f64) -> f64;

    /// Compute loss for batch
    fn compute_batch(&self, predictions: &[f64], targets: &[f64]) -> f64 {
        assert_eq!(predictions.len(), targets.len());
        let sum: f64 = predictions
            .iter()
            .zip(targets.iter())
            .map(|(&pred, &targ)| self.compute(pred, targ))
            .sum();

        sum / predictions.len() as f64
    }
}

impl LossFn for Loss {
    fn compute(&self, prediction: f64, target: f64) -> f64 {
        Loss::compute(self, prediction, target)
    }

    fn gradient(&self, prediction: f64, target: f64) -> f64 {
        Loss::gradient(self, prediction, target)
    }
}

#[cfg(test)]
mod tests;
