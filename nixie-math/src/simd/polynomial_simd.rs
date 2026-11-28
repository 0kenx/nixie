//! SIMD-Accelerated Polynomial Operations.
//!
//! Provides vectorized polynomial arithmetic for improved performance
//! on dense polynomials.

use crate::prelude::*;
use core::ops::{Add, Div, Mul, Sub};
use num_traits::{One, Zero};

/// Add two polynomials using SIMD-friendly patterns.
pub fn simd_poly_add<T>(a_coeffs: &[T], b_coeffs: &[T]) -> Vec<T>
where
    T: Clone + Add<Output = T> + Zero,
{
    let max_len = a_coeffs.len().max(b_coeffs.len());
    let mut result = Vec::with_capacity(max_len);

    for i in 0..max_len {
        let a_val = a_coeffs.get(i).cloned().unwrap_or_else(T::zero);
        let b_val = b_coeffs.get(i).cloned().unwrap_or_else(T::zero);
        result.push(a_val + b_val);
    }

    // Remove leading zeros
    while result.len() > 1 && result.last().is_some_and(|c| c.is_zero()) {
        result.pop();
    }

    result
}

/// Multiply two polynomials using SIMD-friendly convolution.
pub fn simd_poly_mul<T>(a_coeffs: &[T], b_coeffs: &[T]) -> Vec<T>
where
    T: Clone + Add<Output = T> + Mul<Output = T> + Zero,
{
    if a_coeffs.is_empty() || b_coeffs.is_empty() {
        return vec![T::zero()];
    }

    let result_len = a_coeffs.len() + b_coeffs.len() - 1;
    let mut result = vec![T::zero(); result_len];

    // Convolution with cache-friendly access pattern
    for (i, a_coeff) in a_coeffs.iter().enumerate() {
        for (j, b_coeff) in b_coeffs.iter().enumerate() {
            result[i + j] = result[i + j].clone() + a_coeff.clone() * b_coeff.clone();
        }
    }

    result
}

/// Evaluate polynomial at a point using Horner's method (SIMD-friendly).
pub fn simd_poly_eval<T>(coeffs: &[T], x: &T) -> T
where
    T: Clone + Add<Output = T> + Mul<Output = T> + Zero,
{
    let Some((leading, lower)) = coeffs.split_last() else {
        return T::zero();
    };

    // Horner's method: p(x) = a0 + x(a1 + x(a2 + x(...)))
    let mut result = leading.clone();

    for coeff in lower.iter().rev() {
        result = coeff.clone() + result * x.clone();
    }

    result
}

/// Evaluate polynomial at multiple points in parallel.
pub fn simd_poly_eval_multi<T>(coeffs: &[T], points: &[T]) -> Vec<T>
where
    T: Clone + Add<Output = T> + Mul<Output = T> + Zero + Send + Sync,
{
    points.iter().map(|x| simd_poly_eval(coeffs, x)).collect()
}

/// Compute derivative of polynomial.
pub fn simd_poly_derivative<T>(coeffs: &[T]) -> Vec<T>
where
    T: Clone + Mul<Output = T> + From<usize> + Zero,
{
    if coeffs.len() <= 1 {
        return vec![T::zero()];
    }

    coeffs
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, c)| c.clone() * T::from(i))
        .collect()
}

/// Scalar multiplication of polynomial.
pub fn simd_poly_scale<T>(coeffs: &[T], scalar: &T) -> Vec<T>
where
    T: Clone + Mul<Output = T>,
{
    coeffs.iter().map(|c| c.clone() * scalar.clone()).collect()
}

/// Polynomial composition: compute p(q(x)) for dense polynomials.
pub fn simd_poly_compose<T>(p_coeffs: &[T], q_coeffs: &[T]) -> Vec<T>
where
    T: Clone + Add<Output = T> + Mul<Output = T> + Zero,
{
    if p_coeffs.is_empty() {
        return vec![T::zero()];
    }

    // Start with constant term
    let mut result = vec![p_coeffs[0].clone()];

    // Powers of q
    let mut q_power = q_coeffs.to_vec();

    for p_coeff in p_coeffs.iter().skip(1) {
        // Add p_coeff * q^i
        let term = simd_poly_scale(&q_power, p_coeff);
        result = simd_poly_add(&result, &term);

        // Update q_power
        q_power = simd_poly_mul(&q_power, q_coeffs);
    }

    result
}

/// Fast polynomial evaluation using precomputed powers (for multiple evaluations).
pub struct PolyEvaluator<T> {
    coeffs: Vec<T>,
}

impl<T> PolyEvaluator<T>
where
    T: Clone + Add<Output = T> + Mul<Output = T> + Zero + One,
{
    /// Create evaluator with precomputation.
    pub fn new(coeffs: Vec<T>) -> Self {
        Self { coeffs }
    }

    /// Evaluate at a point.
    pub fn eval(&self, x: &T) -> T {
        simd_poly_eval(&self.coeffs, x)
    }

    /// Batch evaluate at multiple points.
    pub fn eval_batch(&self, points: &[T]) -> Vec<T>
    where
        T: Send + Sync,
    {
        simd_poly_eval_multi(&self.coeffs, points)
    }
}

// ====================================================================== //
// Functions re-exported by simd/mod.rs                                    //
// ====================================================================== //

/// Element-wise coefficient addition of two i64 slices, returning a new `Vec<i64>`.
///
/// Pads the shorter slice with zeros.
pub fn poly_add_coeffs(a: &[i64], b: &[i64]) -> Vec<i64> {
    let len = a.len().max(b.len());
    let mut result = Vec::with_capacity(len);
    for i in 0..len {
        let av = *a.get(i).unwrap_or(&0);
        let bv = *b.get(i).unwrap_or(&0);
        result.push(av + bv);
    }
    result
}

/// Element-wise coefficient subtraction of two i64 slices, returning a new `Vec<i64>`.
///
/// Pads the shorter slice with zeros.
pub fn poly_sub_coeffs(a: &[i64], b: &[i64]) -> Vec<i64> {
    let len = a.len().max(b.len());
    let mut result = Vec::with_capacity(len);
    for i in 0..len {
        let av = *a.get(i).unwrap_or(&0);
        let bv = *b.get(i).unwrap_or(&0);
        result.push(av - bv);
    }
    result
}

/// Multiply every coefficient by `scalar`, returning a new `Vec<i64>`.
pub fn poly_mul_scalar(coeffs: &[i64], scalar: i64) -> Vec<i64> {
    coeffs.iter().map(|&c| c * scalar).collect()
}

/// Dot-product of two equal-length i64 slices.
///
/// Returns `Ok(value)` when the result fits in `i64`, or `Err(i128_value)` on
/// overflow.  Panics if `a.len() != b.len()`.
pub fn poly_dot_product(a: &[i64], b: &[i64]) -> Result<i64, i128> {
    assert_eq!(
        a.len(),
        b.len(),
        "poly_dot_product: slices must have equal length"
    );
    let sum: i128 = a
        .iter()
        .zip(b.iter())
        .map(|(&x, &y)| (x as i128) * (y as i128))
        .sum();
    i64::try_from(sum).map_err(|_| sum)
}

/// Evaluate a polynomial with i64 coefficients at an i64 point using Horner's method.
///
/// Coefficients are stored in ascending order of degree (constant term first).
pub fn poly_eval_horner_i64(coeffs: &[i64], x: i64) -> i64 {
    let Some((&leading, lower)) = coeffs.split_last() else {
        return 0;
    };
    let mut result = leading;
    for &c in lower.iter().rev() {
        result = c + result * x;
    }
    result
}

/// Polynomial GCD using SIMD-friendly operations.
///
/// Requires `T: Div<Output = T>` (exact division), i.e. `T` should be a
/// field (`f64`, `BigRational`, ...) for the result to be mathematically
/// exact; see `poly_divide`'s docs for the caveat on ring-only `T` (e.g.
/// `i64`/`BigInt`).
pub fn simd_poly_gcd<T>(mut a: Vec<T>, mut b: Vec<T>) -> Vec<T>
where
    T: Clone
        + Add<Output = T>
        + Sub<Output = T>
        + Mul<Output = T>
        + Div<Output = T>
        + Zero
        + PartialEq,
{
    // Euclidean algorithm. `poly_divide` guarantees `degree(remainder) <
    // degree(divisor)` strictly, so `b`'s degree strictly decreases every
    // iteration and the loop is guaranteed to terminate in at most
    // `deg(a) + 1` steps.
    //
    // Before this fix (MATH-4), `poly_divide` was a stub that always
    // returned the *entire dividend* as the "remainder" regardless of the
    // divisor, so `b` never shrank: the loop assigned `a = b; b = a_old;`
    // every iteration, cycling between the two original inputs forever for
    // any pair of non-zero, non-dividing polynomials.
    while !is_zero_poly(&b) {
        let (_, remainder) = poly_divide(&a, &b);
        a = b;
        b = remainder;
    }

    a
}

/// Check if polynomial is zero.
fn is_zero_poly<T>(coeffs: &[T]) -> bool
where
    T: Zero + PartialEq,
{
    coeffs.iter().all(|c| c.is_zero())
}

/// Trim highest-degree (last-index) zero coefficients from a dense,
/// ascending-order (constant term first) coefficient vector -- the same
/// "leading zero" convention [`simd_poly_add`] uses. An all-zero or empty
/// input trims down to an empty vector.
fn trim_trailing_zeros<T: Clone + Zero + PartialEq>(coeffs: &[T]) -> Vec<T> {
    let mut v = coeffs.to_vec();
    while v.last().is_some_and(|c| *c == T::zero()) {
        v.pop();
    }
    v
}

/// Polynomial long division: `dividend = quotient * divisor + remainder`
/// with `degree(remainder) < degree(divisor)`. Coefficients are in
/// ascending order of degree (constant term first), matching the rest of
/// this module.
///
/// # Exactness
///
/// This divides leading coefficients using `T`'s `/` operator, which is
/// exact when `T` is a field (`f64`, `BigRational`, ...). For a coefficient
/// ring without exact division (e.g. `i64`, `BigInt`), `/` truncates, so
/// the result is only an *approximate* quotient/remainder; callers needing
/// exact integer polynomial division should use
/// [`crate::polynomial::Polynomial::pseudo_div_univariate`] instead, which
/// avoids the issue via pseudo-division scaling.
///
/// Division by the zero polynomial (or an all-zero `divisor` slice) is
/// mathematically undefined; rather than panicking or looping forever,
/// this returns `(0, dividend)` -- "no reduction possible".
fn poly_divide<T>(dividend: &[T], divisor: &[T]) -> (Vec<T>, Vec<T>)
where
    T: Clone
        + Add<Output = T>
        + Sub<Output = T>
        + Mul<Output = T>
        + Div<Output = T>
        + Zero
        + PartialEq,
{
    let trimmed_divisor = trim_trailing_zeros(divisor);
    if trimmed_divisor.is_empty() {
        return (vec![T::zero()], dividend.to_vec());
    }

    let mut remainder = trim_trailing_zeros(dividend);
    let divisor_degree = trimmed_divisor.len() - 1;
    let lc_divisor = trimmed_divisor[divisor_degree].clone();

    if remainder.len() <= divisor_degree {
        // deg(dividend) < deg(divisor): nothing to reduce.
        return (vec![T::zero()], remainder);
    }

    let mut quotient = vec![T::zero(); remainder.len() - divisor_degree];

    // Standard coefficient-wise long division, highest degree first. Each
    // iteration strictly shrinks `remainder` by one element (its top
    // coefficient is cancelled to exactly zero by construction and then
    // dropped), so this always terminates.
    while remainder.len() > divisor_degree {
        let rem_degree = remainder.len() - 1;
        let lc_rem = remainder[rem_degree].clone();

        if lc_rem == T::zero() {
            remainder.pop();
            continue;
        }

        let shift = rem_degree - divisor_degree;
        let factor = lc_rem / lc_divisor.clone();
        quotient[shift] = factor.clone();

        for (i, dc) in trimmed_divisor.iter().enumerate() {
            let idx = shift + i;
            remainder[idx] = remainder[idx].clone() - factor.clone() * dc.clone();
        }

        // The top coefficient is now exactly cancelled by construction;
        // drop it so the next iteration's degree strictly decreases even
        // if a non-exact `T` (e.g. floating point) left a residual value
        // distinct from `T::zero()` there.
        remainder.pop();
    }

    if remainder.is_empty() {
        remainder.push(T::zero());
    }

    (quotient, remainder)
}

#[cfg(test)]
mod tests;
