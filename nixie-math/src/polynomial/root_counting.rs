//! Polynomial Root Counting.
//!
//! Efficient algorithms for counting real roots of polynomials in intervals,
//! using Descartes' rule of signs, Sturm sequences, and Budan's theorem.
//!
//! ## Algorithms
//!
//! - **Descartes' Rule**: Count sign variations in coefficients
//! - **Sturm Sequence**: Exact root counting with polynomial remainder sequence
//! - **Budan's Theorem**: Efficient root counting via derivative evaluations
//!
//! ## References
//!
//! - "Algorithms in Real Algebraic Geometry" (Basu, Pollack, Roy, 2006)
//! - Z3's `math/polynomial/polynomial.cpp`

use crate::prelude::*;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

/// A univariate polynomial over Q.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Polynomial {
    /// Coefficients in increasing degree order: a_0 + a_1*x + a_2*x^2 + ...
    pub coeffs: Vec<BigRational>,
}

impl Polynomial {
    /// Create a polynomial from coefficients.
    pub fn new(coeffs: Vec<BigRational>) -> Self {
        let mut poly = Self { coeffs };
        poly.normalize();
        poly
    }

    /// Remove trailing zeros.
    fn normalize(&mut self) {
        // Safety: len() > 1 ensures last() is Some, but use map_or for no-unwrap policy
        while self.coeffs.len() > 1 && self.coeffs.last().is_some_and(|c| c.is_zero()) {
            self.coeffs.pop();
        }
        if self.coeffs.is_empty() {
            self.coeffs.push(BigRational::zero());
        }
    }

    /// Get the degree of the polynomial.
    pub fn degree(&self) -> usize {
        if self.coeffs.len() == 1 && self.coeffs[0].is_zero() {
            0
        } else {
            self.coeffs.len() - 1
        }
    }

    /// Evaluate the polynomial at a point.
    pub fn eval(&self, x: &BigRational) -> BigRational {
        // Horner's method
        let mut result = BigRational::zero();
        for coeff in self.coeffs.iter().rev() {
            result = result * x + coeff;
        }
        result
    }

    /// Compute the derivative.
    pub fn derivative(&self) -> Polynomial {
        if self.degree() == 0 {
            return Polynomial::new(vec![BigRational::zero()]);
        }

        let coeffs: Vec<_> = self
            .coeffs
            .iter()
            .enumerate()
            .skip(1)
            .map(|(i, c)| c * BigRational::from_integer(BigInt::from(i)))
            .collect();

        Polynomial::new(coeffs)
    }

    /// Compute polynomial remainder: self mod other.
    pub fn remainder(&self, other: &Polynomial) -> Polynomial {
        let mut rem = self.clone();
        let divisor_deg = other.degree();
        let divisor_lead = &other.coeffs[divisor_deg];

        loop {
            // Terminate when rem is the zero polynomial or degree drops below divisor.
            // degree() returns 0 for both the zero polynomial and non-zero constants, so we
            // must check for zero explicitly to avoid an infinite loop when divisor_deg == 0.
            if rem.coeffs.len() == 1 && rem.coeffs[0].is_zero() {
                break;
            }
            if rem.degree() < divisor_deg || rem.coeffs.is_empty() {
                break;
            }

            let rem_deg = rem.degree();
            let rem_lead = &rem.coeffs[rem_deg];
            let factor = rem_lead / divisor_lead;

            // Subtract factor * other from rem
            for i in 0..=divisor_deg {
                rem.coeffs[rem_deg - divisor_deg + i] =
                    &rem.coeffs[rem_deg - divisor_deg + i] - &factor * &other.coeffs[i];
            }

            rem.normalize();
        }

        rem
    }
}

#[cfg(test)]
mod tests;
