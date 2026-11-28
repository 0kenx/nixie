//! Lightweight Tensor Operations
#![allow(clippy::needless_range_loop)] // Tensor indexing
//!
//! Provides basic tensor operations needed for neural networks.
//! Optimized for small tensors (typical feature sizes: 10-50 dimensions).

use serde::{Deserialize, Serialize};

use super::{ModelError, ModelResult};
use smallvec::SmallVec;

/// A simple tensor type backed by a flat vector
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Tensor {
    /// Flat data storage
    pub data: Vec<f64>,
    /// Shape of the tensor
    pub shape: SmallVec<[usize; 4]>,
}

impl Tensor {
    /// Create a new tensor with given shape, initialized to zero
    pub fn zeros(shape: &[usize]) -> Self {
        let size = shape.iter().product();
        Self {
            data: vec![0.0; size],
            shape: SmallVec::from_slice(shape),
        }
    }

    /// Create a new tensor with given shape, initialized to ones
    pub fn ones(shape: &[usize]) -> Self {
        let size = shape.iter().product();
        Self {
            data: vec![1.0; size],
            shape: SmallVec::from_slice(shape),
        }
    }

    /// Create a tensor from data and shape
    pub fn from_vec(data: Vec<f64>, shape: &[usize]) -> ModelResult<Self> {
        let expected_size: usize = shape.iter().product();
        if data.len() != expected_size {
            return Err(ModelError::DimensionMismatch {
                expected: expected_size,
                got: data.len(),
            });
        }

        Ok(Self {
            data,
            shape: SmallVec::from_slice(shape),
        })
    }

    /// Create a 1D tensor from a slice
    pub fn from_slice(data: &[f64]) -> Self {
        Self {
            data: data.to_vec(),
            shape: SmallVec::from_slice(&[data.len()]),
        }
    }

    /// Create a random tensor with uniform distribution [min, max]
    pub fn random_uniform(shape: &[usize], min: f64, max: f64) -> Self {
        use rand::RngExt;
        let mut rng = rand::rng();
        let size = shape.iter().product();
        let data: Vec<f64> = (0..size).map(|_| rng.random_range(min..max)).collect();

        Self {
            data,
            shape: SmallVec::from_slice(shape),
        }
    }

    /// Create a random tensor with normal distribution (mean=0, std=1)
    pub fn random_normal(shape: &[usize], mean: f64, std: f64) -> Self {
        use rand::RngExt;

        let mut rng = rand::rng();
        let size = shape.iter().product();

        // Box-Muller transform for normal distribution
        let data: Vec<f64> = (0..size)
            .map(|_| {
                let u1: f64 = rng.random();
                let u2: f64 = rng.random();
                let z = (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos();
                mean + std * z
            })
            .collect();

        Self {
            data,
            shape: SmallVec::from_slice(shape),
        }
    }

    /// He initialization (for ReLU networks)
    pub fn he_init(shape: &[usize]) -> Self {
        if shape.len() < 2 {
            return Self::random_normal(shape, 0.0, 0.01);
        }

        let fan_in = shape[0];
        let std = (2.0 / fan_in as f64).sqrt();
        Self::random_normal(shape, 0.0, std)
    }

    /// Xavier/Glorot initialization (for tanh/sigmoid networks)
    pub fn xavier_init(shape: &[usize]) -> Self {
        if shape.len() < 2 {
            return Self::random_uniform(shape, -0.1, 0.1);
        }

        let fan_in = shape[0];
        let fan_out = shape[1];
        let limit = (6.0 / (fan_in + fan_out) as f64).sqrt();
        Self::random_uniform(shape, -limit, limit)
    }

    /// Get total number of elements
    pub fn size(&self) -> usize {
        self.data.len()
    }

    /// Get shape
    pub fn shape(&self) -> &[usize] {
        &self.shape
    }

    /// Reshape tensor (must preserve total size)
    pub fn reshape(&mut self, new_shape: &[usize]) -> ModelResult<()> {
        let new_size: usize = new_shape.iter().product();
        if new_size != self.data.len() {
            return Err(ModelError::DimensionMismatch {
                expected: self.data.len(),
                got: new_size,
            });
        }
        self.shape = SmallVec::from_slice(new_shape);
        Ok(())
    }

    /// Get element at index (flat indexing)
    pub fn get(&self, idx: usize) -> Option<f64> {
        self.data.get(idx).copied()
    }

    /// Set element at index (flat indexing)
    pub fn set(&mut self, idx: usize, value: f64) -> ModelResult<()> {
        if idx >= self.data.len() {
            return Err(ModelError::DimensionMismatch {
                expected: self.data.len(),
                got: idx,
            });
        }
        self.data[idx] = value;
        Ok(())
    }

    /// Fill tensor with a constant value
    pub fn fill(&mut self, value: f64) {
        self.data.fill(value);
    }

    /// Apply function element-wise
    pub fn map<F>(&self, f: F) -> Self
    where
        F: Fn(f64) -> f64,
    {
        let data = self.data.iter().map(|&x| f(x)).collect();
        Self {
            data,
            shape: self.shape.clone(),
        }
    }

    /// Apply function element-wise in-place
    pub fn map_inplace<F>(&mut self, f: F)
    where
        F: Fn(f64) -> f64,
    {
        for x in &mut self.data {
            *x = f(*x);
        }
    }

    /// Check for NaN or Inf values
    pub fn has_nan_or_inf(&self) -> bool {
        self.data.iter().any(|&x| x.is_nan() || x.is_infinite())
    }

    /// Clip values to range [min, max]
    pub fn clip(&mut self, min: f64, max: f64) {
        for x in &mut self.data {
            *x = x.clamp(min, max);
        }
    }
}

/// Tensor operations trait
pub trait TensorOps {
    /// Element-wise addition
    fn add(&self, other: &Self) -> ModelResult<Self>
    where
        Self: Sized;

    /// Element-wise subtraction
    fn sub(&self, other: &Self) -> ModelResult<Self>
    where
        Self: Sized;

    /// Element-wise multiplication
    fn mul(&self, other: &Self) -> ModelResult<Self>
    where
        Self: Sized;

    /// Scalar multiplication
    fn scale(&self, scalar: f64) -> Self
    where
        Self: Sized;

    /// Dot product (1D tensors)
    fn dot(&self, other: &Self) -> ModelResult<f64>;

    /// Matrix-vector multiplication
    fn matmul_vec(&self, vec: &Self) -> ModelResult<Self>
    where
        Self: Sized;

    /// Sum all elements
    fn sum(&self) -> f64;

    /// Mean of all elements
    fn mean(&self) -> f64;

    /// Standard deviation
    fn std(&self) -> f64;

    /// L2 norm
    fn norm(&self) -> f64;
}

impl TensorOps for Tensor {
    fn add(&self, other: &Self) -> ModelResult<Self> {
        if self.data.len() != other.data.len() {
            return Err(ModelError::DimensionMismatch {
                expected: self.data.len(),
                got: other.data.len(),
            });
        }

        let data: Vec<f64> = self
            .data
            .iter()
            .zip(&other.data)
            .map(|(&a, &b)| a + b)
            .collect();

        Ok(Self {
            data,
            shape: self.shape.clone(),
        })
    }

    fn sub(&self, other: &Self) -> ModelResult<Self> {
        if self.data.len() != other.data.len() {
            return Err(ModelError::DimensionMismatch {
                expected: self.data.len(),
                got: other.data.len(),
            });
        }

        let data: Vec<f64> = self
            .data
            .iter()
            .zip(&other.data)
            .map(|(&a, &b)| a - b)
            .collect();

        Ok(Self {
            data,
            shape: self.shape.clone(),
        })
    }

    fn mul(&self, other: &Self) -> ModelResult<Self> {
        if self.data.len() != other.data.len() {
            return Err(ModelError::DimensionMismatch {
                expected: self.data.len(),
                got: other.data.len(),
            });
        }

        let data: Vec<f64> = self
            .data
            .iter()
            .zip(&other.data)
            .map(|(&a, &b)| a * b)
            .collect();

        Ok(Self {
            data,
            shape: self.shape.clone(),
        })
    }

    fn scale(&self, scalar: f64) -> Self {
        let data = self.data.iter().map(|&x| x * scalar).collect();
        Self {
            data,
            shape: self.shape.clone(),
        }
    }

    fn dot(&self, other: &Self) -> ModelResult<f64> {
        if self.data.len() != other.data.len() {
            return Err(ModelError::DimensionMismatch {
                expected: self.data.len(),
                got: other.data.len(),
            });
        }

        Ok(self
            .data
            .iter()
            .zip(&other.data)
            .map(|(&a, &b)| a * b)
            .sum())
    }

    fn matmul_vec(&self, vec: &Self) -> ModelResult<Self> {
        // Assume self is [m, n] and vec is [n]
        if self.shape.len() != 2 {
            return Err(ModelError::InvalidConfig(
                "Matrix must be 2D for matmul_vec".to_string(),
            ));
        }

        if vec.shape.len() != 1 {
            return Err(ModelError::InvalidConfig(
                "Vector must be 1D for matmul_vec".to_string(),
            ));
        }

        let m = self.shape[0];
        let n = self.shape[1];

        if n != vec.data.len() {
            return Err(ModelError::DimensionMismatch {
                expected: n,
                got: vec.data.len(),
            });
        }

        let mut result = vec![0.0; m];
        for i in 0..m {
            for j in 0..n {
                result[i] += self.data[i * n + j] * vec.data[j];
            }
        }

        Ok(Tensor::from_slice(&result))
    }

    fn sum(&self) -> f64 {
        self.data.iter().sum()
    }

    fn mean(&self) -> f64 {
        if self.data.is_empty() {
            0.0
        } else {
            self.sum() / self.data.len() as f64
        }
    }

    fn std(&self) -> f64 {
        if self.data.is_empty() {
            return 0.0;
        }

        let mean = self.mean();
        let variance: f64 =
            self.data.iter().map(|&x| (x - mean).powi(2)).sum::<f64>() / self.data.len() as f64;

        variance.sqrt()
    }

    fn norm(&self) -> f64 {
        self.data.iter().map(|&x| x * x).sum::<f64>().sqrt()
    }
}

#[cfg(test)]
mod tests;
