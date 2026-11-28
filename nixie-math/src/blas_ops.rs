//! BLAS abstraction layer for large-scale linear programming.
//!
//! This module provides a trait-based abstraction for matrix operations commonly
//! used in linear programming solvers. It includes:
//!
//! - A `BlasOps` trait defining core matrix operations (gemm, gemv, trsm)
//! - A pure Rust implementation (`RustBlas`) for correctness with exact arithmetic
//! - Configurable thresholds for choosing between inline and BLAS operations
//! - Feature-flagged support for external BLAS libraries (placeholder for future)
//!
//! # Example
//!
//! ```
//! use nixie_math::blas_ops::{BlasOps, RustBlas, BlasConfig};
//! use nixie_math::matrix::Matrix;
//! use num_rational::Rational64;
//!
//! // Create matrices
//! let a = Matrix::from_rows(vec![
//!     vec![Rational64::from(1), Rational64::from(2)],
//!     vec![Rational64::from(3), Rational64::from(4)],
//! ]);
//! let b = Matrix::from_rows(vec![
//!     vec![Rational64::from(5), Rational64::from(6)],
//!     vec![Rational64::from(7), Rational64::from(8)],
//! ]);
//!
//! // Use BLAS operations
//! let blas = RustBlas::new();
//! let c = blas.gemm(&a, &b);
//! ```

use crate::matrix::Matrix;
use crate::prelude::*;
use num_rational::Rational64;
use num_traits::{One, Zero};

/// Configuration for BLAS operation thresholds.
///
/// Controls when to use optimized BLAS routines vs. inline operations.
/// For small matrices, inline operations may be faster due to reduced overhead.
#[derive(Debug, Clone)]
pub struct BlasConfig {
    /// Threshold for matrix-matrix multiplication (gemm).
    /// Use BLAS when m * n * k > this threshold.
    pub gemm_threshold: usize,

    /// Threshold for matrix-vector multiplication (gemv).
    /// Use BLAS when m * n > this threshold.
    pub gemv_threshold: usize,

    /// Threshold for triangular solve (trsm).
    /// Use BLAS when n * nrhs > this threshold.
    pub trsm_threshold: usize,

    /// Block size for blocked operations.
    pub block_size: usize,
}

impl Default for BlasConfig {
    fn default() -> Self {
        Self {
            gemm_threshold: 64 * 64 * 64, // 262144
            gemv_threshold: 256 * 256,    // 65536
            trsm_threshold: 128 * 128,    // 16384
            block_size: 64,
        }
    }
}

impl BlasConfig {
    /// Creates a new configuration with custom thresholds.
    pub fn new(gemm_threshold: usize, gemv_threshold: usize, trsm_threshold: usize) -> Self {
        Self {
            gemm_threshold,
            gemv_threshold,
            trsm_threshold,
            block_size: 64,
        }
    }

    /// Configuration optimized for small matrices (always use inline).
    pub fn small_matrix() -> Self {
        Self {
            gemm_threshold: usize::MAX,
            gemv_threshold: usize::MAX,
            trsm_threshold: usize::MAX,
            block_size: 32,
        }
    }

    /// Configuration optimized for large matrices (always use BLAS when available).
    pub fn large_matrix() -> Self {
        Self {
            gemm_threshold: 0,
            gemv_threshold: 0,
            trsm_threshold: 0,
            block_size: 128,
        }
    }
}

/// Transpose option for BLAS operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Transpose {
    /// No transpose.
    NoTrans,
    /// Transpose the matrix.
    Trans,
}

/// Side option for triangular solve.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
    /// Solve AX = B (A is on the left).
    Left,
    /// Solve XA = B (A is on the right).
    Right,
}

/// Upper/Lower triangular indicator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UpLo {
    /// Upper triangular matrix.
    Upper,
    /// Lower triangular matrix.
    Lower,
}

/// Diagonal type indicator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Diag {
    /// Non-unit diagonal (use actual diagonal elements).
    NonUnit,
    /// Unit diagonal (diagonal elements are assumed to be 1).
    Unit,
}

/// Trait for BLAS-like operations on rational matrices.
///
/// This trait abstracts matrix operations commonly needed in linear programming:
/// - `gemm`: General matrix-matrix multiplication (C = alpha * A * B + beta * C)
/// - `gemv`: General matrix-vector multiplication (y = alpha * A * x + beta * y)
/// - `trsm`: Triangular solve with multiple right-hand sides
///
/// Implementations maintain exact rational arithmetic for correctness in LP solvers.
pub trait BlasOps {
    /// General matrix-matrix multiplication.
    ///
    /// Computes C = alpha * op(A) * op(B) + beta * C
    ///
    /// # Arguments
    /// * `trans_a` - Whether to transpose A
    /// * `trans_b` - Whether to transpose B
    /// * `alpha` - Scalar multiplier for A*B
    /// * `a` - Matrix A
    /// * `b` - Matrix B
    /// * `beta` - Scalar multiplier for C
    /// * `c` - Output matrix C (modified in place)
    fn gemm_into(
        &self,
        trans_a: Transpose,
        trans_b: Transpose,
        alpha: &Rational64,
        a: &Matrix,
        b: &Matrix,
        beta: &Rational64,
        c: &mut Matrix,
    );

    /// General matrix-matrix multiplication (convenience method).
    ///
    /// Computes C = A * B
    fn gemm(&self, a: &Matrix, b: &Matrix) -> Matrix {
        let m = a.nrows();
        let n = b.ncols();
        let mut c = Matrix::zeros(m, n);
        self.gemm_into(
            Transpose::NoTrans,
            Transpose::NoTrans,
            &Rational64::from(1),
            a,
            b,
            &Rational64::zero(),
            &mut c,
        );
        c
    }

    /// General matrix-vector multiplication.
    ///
    /// Computes y = alpha * op(A) * x + beta * y
    ///
    /// # Arguments
    /// * `trans` - Whether to transpose A
    /// * `alpha` - Scalar multiplier for A*x
    /// * `a` - Matrix A
    /// * `x` - Input vector x
    /// * `beta` - Scalar multiplier for y
    /// * `y` - Output vector y (modified in place)
    fn gemv_into(
        &self,
        trans: Transpose,
        alpha: &Rational64,
        a: &Matrix,
        x: &[Rational64],
        beta: &Rational64,
        y: &mut [Rational64],
    );

    /// General matrix-vector multiplication (convenience method).
    ///
    /// Computes y = A * x
    fn gemv(&self, a: &Matrix, x: &[Rational64]) -> Vec<Rational64> {
        let m = a.nrows();
        let mut y = vec![Rational64::zero(); m];
        self.gemv_into(
            Transpose::NoTrans,
            &Rational64::from(1),
            a,
            x,
            &Rational64::zero(),
            &mut y,
        );
        y
    }

    /// Triangular solve with multiple right-hand sides.
    ///
    /// Solves op(A) * X = alpha * B (Side::Left) or X * op(A) = alpha * B (Side::Right)
    /// where A is triangular.
    ///
    /// # Arguments
    /// * `side` - Whether A is on the left or right
    /// * `uplo` - Whether A is upper or lower triangular
    /// * `trans` - Whether to transpose A
    /// * `diag` - Whether A has unit diagonal
    /// * `alpha` - Scalar multiplier
    /// * `a` - Triangular matrix A
    /// * `b` - Right-hand side B (modified in place to contain solution X)
    fn trsm(
        &self,
        side: Side,
        uplo: UpLo,
        trans: Transpose,
        diag: Diag,
        alpha: &Rational64,
        a: &Matrix,
        b: &mut Matrix,
    );

    /// Triangular solve for a single vector.
    ///
    /// Solves op(A) * x = b where A is triangular.
    ///
    /// # Arguments
    /// * `uplo` - Whether A is upper or lower triangular
    /// * `trans` - Whether to transpose A
    /// * `diag` - Whether A has unit diagonal
    /// * `a` - Triangular matrix A
    /// * `b` - Right-hand side b (modified in place to contain solution x)
    fn trsv(&self, uplo: UpLo, trans: Transpose, diag: Diag, a: &Matrix, b: &mut [Rational64]);

    /// Returns the configuration for this BLAS implementation.
    fn config(&self) -> &BlasConfig;

    /// Checks if BLAS should be used for gemm based on matrix dimensions.
    fn should_use_blas_gemm(&self, m: usize, n: usize, k: usize) -> bool {
        m * n * k >= self.config().gemm_threshold
    }

    /// Checks if BLAS should be used for gemv based on matrix dimensions.
    fn should_use_blas_gemv(&self, m: usize, n: usize) -> bool {
        m * n >= self.config().gemv_threshold
    }

    /// Checks if BLAS should be used for trsm based on matrix dimensions.
    fn should_use_blas_trsm(&self, n: usize, nrhs: usize) -> bool {
        n * nrhs >= self.config().trsm_threshold
    }
}

/// Pure Rust implementation of BLAS operations.
///
/// This implementation provides exact rational arithmetic operations,
/// ensuring correctness for linear programming solvers that require
/// exact solutions.
#[derive(Debug, Clone)]
pub struct RustBlas {
    config: BlasConfig,
}

impl Default for RustBlas {
    fn default() -> Self {
        Self::new()
    }
}

impl RustBlas {
    /// Creates a new RustBlas instance with default configuration.
    pub fn new() -> Self {
        Self {
            config: BlasConfig::default(),
        }
    }

    /// Creates a new RustBlas instance with custom configuration.
    pub fn with_config(config: BlasConfig) -> Self {
        Self { config }
    }

    /// Internal helper for matrix dimensions after transpose.
    fn get_dims(m: &Matrix, trans: Transpose) -> (usize, usize) {
        match trans {
            Transpose::NoTrans => (m.nrows(), m.ncols()),
            Transpose::Trans => (m.ncols(), m.nrows()),
        }
    }

    /// Internal helper for accessing matrix element with transpose.
    fn get_elem(m: &Matrix, i: usize, j: usize, trans: Transpose) -> Rational64 {
        match trans {
            Transpose::NoTrans => m.get(i, j),
            Transpose::Trans => m.get(j, i),
        }
    }
}

#[allow(
    clippy::needless_range_loop,
    reason = "the body indexes several parallel slices by the same `i`; an iterator chain would need to `zip` them and still borrow one mutably"
)]
impl BlasOps for RustBlas {
    fn gemm_into(
        &self,
        trans_a: Transpose,
        trans_b: Transpose,
        alpha: &Rational64,
        a: &Matrix,
        b: &Matrix,
        beta: &Rational64,
        c: &mut Matrix,
    ) {
        let (m, k_a) = Self::get_dims(a, trans_a);
        let (k_b, n) = Self::get_dims(b, trans_b);

        assert_eq!(
            k_a, k_b,
            "Inner dimensions must match for matrix multiplication"
        );
        assert_eq!(c.nrows(), m, "Output matrix row dimension mismatch");
        assert_eq!(c.ncols(), n, "Output matrix column dimension mismatch");

        let k = k_a;

        // C = alpha * op(A) * op(B) + beta * C
        for i in 0..m {
            for j in 0..n {
                let mut sum = Rational64::zero();
                for l in 0..k {
                    let a_il = Self::get_elem(a, i, l, trans_a);
                    let b_lj = Self::get_elem(b, l, j, trans_b);
                    sum += a_il * b_lj;
                }
                let c_ij = c.get(i, j);
                c.set(i, j, alpha * sum + beta * c_ij);
            }
        }
    }

    fn gemv_into(
        &self,
        trans: Transpose,
        alpha: &Rational64,
        a: &Matrix,
        x: &[Rational64],
        beta: &Rational64,
        y: &mut [Rational64],
    ) {
        let (m, n) = Self::get_dims(a, trans);

        assert_eq!(x.len(), n, "Vector x dimension must match matrix columns");
        assert_eq!(y.len(), m, "Vector y dimension must match matrix rows");

        // y = alpha * op(A) * x + beta * y
        for i in 0..m {
            let mut sum = Rational64::zero();
            for j in 0..n {
                let a_ij = Self::get_elem(a, i, j, trans);
                sum += a_ij * x[j];
            }
            y[i] = alpha * sum + beta * y[i];
        }
    }

    fn trsm(
        &self,
        side: Side,
        uplo: UpLo,
        trans: Transpose,
        diag: Diag,
        alpha: &Rational64,
        a: &Matrix,
        b: &mut Matrix,
    ) {
        let n = a.nrows();
        assert_eq!(a.nrows(), a.ncols(), "Triangular matrix must be square");

        match side {
            Side::Left => {
                assert_eq!(b.nrows(), n, "B row dimension must match A");
                self.trsm_left(uplo, trans, diag, alpha, a, b);
            }
            Side::Right => {
                assert_eq!(b.ncols(), n, "B column dimension must match A");
                self.trsm_right(uplo, trans, diag, alpha, a, b);
            }
        }
    }

    fn trsv(&self, uplo: UpLo, trans: Transpose, diag: Diag, a: &Matrix, b: &mut [Rational64]) {
        let n = a.nrows();
        assert_eq!(a.nrows(), a.ncols(), "Triangular matrix must be square");
        assert_eq!(b.len(), n, "Vector dimension must match matrix");

        match (uplo, trans) {
            (UpLo::Lower, Transpose::NoTrans) | (UpLo::Upper, Transpose::Trans) => {
                // Forward substitution
                for i in 0..n {
                    let mut sum = b[i];
                    for j in 0..i {
                        let a_ij = Self::get_elem(a, i, j, trans);
                        sum -= a_ij * b[j];
                    }
                    if diag == Diag::NonUnit {
                        let a_ii = Self::get_elem(a, i, i, trans);
                        b[i] = sum / a_ii;
                    } else {
                        b[i] = sum;
                    }
                }
            }
            (UpLo::Upper, Transpose::NoTrans) | (UpLo::Lower, Transpose::Trans) => {
                // Backward substitution
                for i in (0..n).rev() {
                    let mut sum = b[i];
                    for j in (i + 1)..n {
                        let a_ij = Self::get_elem(a, i, j, trans);
                        sum -= a_ij * b[j];
                    }
                    if diag == Diag::NonUnit {
                        let a_ii = Self::get_elem(a, i, i, trans);
                        b[i] = sum / a_ii;
                    } else {
                        b[i] = sum;
                    }
                }
            }
        }
    }

    fn config(&self) -> &BlasConfig {
        &self.config
    }
}

impl RustBlas {
    /// Triangular solve with B on the left: op(A) * X = alpha * B
    fn trsm_left(
        &self,
        uplo: UpLo,
        trans: Transpose,
        diag: Diag,
        alpha: &Rational64,
        a: &Matrix,
        b: &mut Matrix,
    ) {
        let n = a.nrows();
        let nrhs = b.ncols();

        // Scale B by alpha first
        if !alpha.is_one() {
            for i in 0..n {
                for j in 0..nrhs {
                    let val = b.get(i, j) * alpha;
                    b.set(i, j, val);
                }
            }
        }

        // Solve column by column
        for col in 0..nrhs {
            match (uplo, trans) {
                (UpLo::Lower, Transpose::NoTrans) | (UpLo::Upper, Transpose::Trans) => {
                    // Forward substitution
                    for i in 0..n {
                        let mut sum = b.get(i, col);
                        for j in 0..i {
                            let a_ij = Self::get_elem(a, i, j, trans);
                            sum -= a_ij * b.get(j, col);
                        }
                        if diag == Diag::NonUnit {
                            let a_ii = Self::get_elem(a, i, i, trans);
                            b.set(i, col, sum / a_ii);
                        } else {
                            b.set(i, col, sum);
                        }
                    }
                }
                (UpLo::Upper, Transpose::NoTrans) | (UpLo::Lower, Transpose::Trans) => {
                    // Backward substitution
                    for i in (0..n).rev() {
                        let mut sum = b.get(i, col);
                        for j in (i + 1)..n {
                            let a_ij = Self::get_elem(a, i, j, trans);
                            sum -= a_ij * b.get(j, col);
                        }
                        if diag == Diag::NonUnit {
                            let a_ii = Self::get_elem(a, i, i, trans);
                            b.set(i, col, sum / a_ii);
                        } else {
                            b.set(i, col, sum);
                        }
                    }
                }
            }
        }
    }

    /// Triangular solve with B on the right: X * op(A) = alpha * B
    fn trsm_right(
        &self,
        uplo: UpLo,
        trans: Transpose,
        diag: Diag,
        alpha: &Rational64,
        a: &Matrix,
        b: &mut Matrix,
    ) {
        let n = a.nrows();
        let m = b.nrows();

        // Scale B by alpha first
        if !alpha.is_one() {
            for i in 0..m {
                for j in 0..n {
                    let val = b.get(i, j) * alpha;
                    b.set(i, j, val);
                }
            }
        }

        // Solve row by row
        for row in 0..m {
            match (uplo, trans) {
                (UpLo::Upper, Transpose::NoTrans) | (UpLo::Lower, Transpose::Trans) => {
                    // Forward substitution on columns
                    for j in 0..n {
                        let mut sum = b.get(row, j);
                        for k in 0..j {
                            let a_kj = Self::get_elem(a, k, j, trans);
                            sum -= b.get(row, k) * a_kj;
                        }
                        if diag == Diag::NonUnit {
                            let a_jj = Self::get_elem(a, j, j, trans);
                            b.set(row, j, sum / a_jj);
                        } else {
                            b.set(row, j, sum);
                        }
                    }
                }
                (UpLo::Lower, Transpose::NoTrans) | (UpLo::Upper, Transpose::Trans) => {
                    // Backward substitution on columns
                    for j in (0..n).rev() {
                        let mut sum = b.get(row, j);
                        for k in (j + 1)..n {
                            let a_kj = Self::get_elem(a, k, j, trans);
                            sum -= b.get(row, k) * a_kj;
                        }
                        if diag == Diag::NonUnit {
                            let a_jj = Self::get_elem(a, j, j, trans);
                            b.set(row, j, sum / a_jj);
                        } else {
                            b.set(row, j, sum);
                        }
                    }
                }
            }
        }
    }
}

/// Global BLAS instance for convenient access.
///
/// This provides a thread-local instance of `RustBlas` for cases where
/// you don't want to manage the BLAS instance explicitly.
pub fn get_blas() -> RustBlas {
    RustBlas::new()
}

/// Configurable BLAS instance with custom settings.
pub fn get_blas_with_config(config: BlasConfig) -> RustBlas {
    RustBlas::with_config(config)
}

// Placeholder for feature-gated external BLAS support
// #[cfg(feature = "external-blas")]
// pub struct ExternalBlas {
//     config: BlasConfig,
// }
//
// #[cfg(feature = "external-blas")]
// impl BlasOps for ExternalBlas {
//     // Implementation would delegate to external BLAS library
//     // while converting between Rational64 and f64 for the BLAS calls
// }

#[cfg(test)]
mod tests;
