//! Activation Functions for Neural Networks

/// Activation function types
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Activation {
    /// Rectified Linear Unit
    ReLU,
    /// Leaky ReLU
    LeakyReLU,
    /// Sigmoid
    Sigmoid,
    /// Hyperbolic tangent
    Tanh,
    /// Linear (identity)
    Linear,
    /// Exponential Linear Unit
    ELU,
    /// Softplus
    Softplus,
}

impl Activation {
    /// Apply activation function
    pub fn apply(&self, x: f64) -> f64 {
        match self {
            Activation::ReLU => x.max(0.0),
            Activation::LeakyReLU => {
                if x > 0.0 {
                    x
                } else {
                    0.01 * x
                }
            }
            Activation::Sigmoid => 1.0 / (1.0 + (-x).exp()),
            Activation::Tanh => x.tanh(),
            Activation::Linear => x,
            Activation::ELU => {
                if x > 0.0 {
                    x
                } else {
                    x.exp() - 1.0
                }
            }
            Activation::Softplus => (1.0 + x.exp()).ln(),
        }
    }

    /// Compute derivative of activation function
    pub fn derivative(&self, x: f64) -> f64 {
        match self {
            Activation::ReLU => {
                if x > 0.0 {
                    1.0
                } else {
                    0.0
                }
            }
            Activation::LeakyReLU => {
                if x > 0.0 {
                    1.0
                } else {
                    0.01
                }
            }
            Activation::Sigmoid => {
                let s = self.apply(x);
                s * (1.0 - s)
            }
            Activation::Tanh => {
                let t = x.tanh();
                1.0 - t * t
            }
            Activation::Linear => 1.0,
            Activation::ELU => {
                if x > 0.0 {
                    1.0
                } else {
                    x.exp()
                }
            }
            Activation::Softplus => 1.0 / (1.0 + (-x).exp()),
        }
    }

    /// Apply activation to vector in-place
    pub fn apply_vec_inplace(&self, v: &mut [f64]) {
        for x in v {
            *x = self.apply(*x);
        }
    }

    /// Compute derivative for vector
    pub fn derivative_vec(&self, v: &[f64]) -> Vec<f64> {
        v.iter().map(|&x| self.derivative(x)).collect()
    }
}

/// Trait for activation functions
pub trait ActivationFn: Send + Sync {
    /// Apply activation
    fn apply(&self, x: f64) -> f64;

    /// Compute derivative
    fn derivative(&self, x: f64) -> f64;

    /// Apply to vector
    fn apply_vec(&self, v: &[f64]) -> Vec<f64> {
        v.iter().map(|&x| self.apply(x)).collect()
    }

    /// Apply to vector in-place
    fn apply_vec_inplace(&self, v: &mut [f64]) {
        for x in v {
            *x = self.apply(*x);
        }
    }
}

impl ActivationFn for Activation {
    fn apply(&self, x: f64) -> f64 {
        Activation::apply(self, x)
    }

    fn derivative(&self, x: f64) -> f64 {
        Activation::derivative(self, x)
    }

    fn apply_vec_inplace(&self, v: &mut [f64]) {
        Activation::apply_vec_inplace(self, v)
    }
}

#[cfg(test)]
mod tests;
