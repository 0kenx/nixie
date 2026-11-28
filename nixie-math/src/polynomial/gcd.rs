//! Polynomial GCD Algorithms.
//!
//! This module implements efficient algorithms for computing the greatest
//! common divisor (GCD) of multivariate polynomials.
//!
//! ## Algorithms
//!
//! 1. **Euclidean Algorithm**: Classic algorithm for univariate polynomials
//! 2. **Subresultant PRS**: Polynomial remainder sequences avoiding coefficient growth
//! 3. **Modular GCD**: Compute GCD mod p, then lift to full precision
//! 4. **Sparse GCD**: Optimized for sparse polynomials
//!
//! ## Applications
//!
//! - Simplification of rational functions
//! - Factorization preprocessing
//! - Solving polynomial systems
//! - Gröbner basis computation
//!
//! ## References
//!
//! - Knuth: "The Art of Computer Programming Vol. 2" (GCD algorithms)
//! - Geddes et al.: "Algorithms for Computer Algebra" (1992)
//! - Z3's `math/polynomial/polynomial_gcd.cpp`

use super::{NULL_VAR, Polynomial, Var};
use num_rational::BigRational;
use num_traits::{One, Zero};

/// Combine two "maximum variable" values (as returned by
/// [`Polynomial::max_var`], where [`NULL_VAR`] means "no variables /
/// constant") the way a remainder/division computation needs: the shared
/// reduction variable is the higher-indexed *actual* variable appearing in
/// either operand, and is `NULL_VAR` only when *both* operands are
/// constant.
///
/// A naive `a.max(b)` is wrong here: `NULL_VAR == u32::MAX`, so it would
/// always "win" over any real variable index, e.g. `combined_var(0,
/// NULL_VAR)` would incorrectly report "no shared variable" even though one
/// operand has variable 0. (`Polynomial::gcd_univariate`'s use of a plain
/// `.max()` is safe only because *its* early-return for `NULL_VAR` --
/// "either operand is a nonzero constant, so GCD is 1" -- happens to be
/// correct regardless of which operand was constant; a remainder/quotient
/// computation is not symmetric like that, so it needs this precise
/// version.)
fn combined_var(a: Var, b: Var) -> Var {
    match (a, b) {
        (NULL_VAR, NULL_VAR) => NULL_VAR,
        (NULL_VAR, v) | (v, NULL_VAR) => v,
        (va, vb) => va.max(vb),
    }
}

/// Configuration for GCD computation.
#[derive(Debug, Clone)]
pub struct GcdConfig {
    /// Use modular GCD algorithm.
    pub use_modular: bool,
    /// Use subresultant PRS.
    pub use_subresultant: bool,
    /// Modulus for modular algorithm.
    pub modulus: u64,
    /// Maximum degree to attempt.
    pub max_degree: u32,
}

impl Default for GcdConfig {
    fn default() -> Self {
        Self {
            use_modular: true,
            use_subresultant: true,
            modulus: 2147483647, // Large prime
            max_degree: 1000,
        }
    }
}

/// Statistics for GCD computation.
#[derive(Debug, Clone, Default)]
pub struct GcdStats {
    /// GCDs computed.
    pub gcds_computed: u64,
    /// Euclidean steps performed.
    pub euclidean_steps: u64,
    /// Modular reductions performed.
    pub modular_reductions: u64,
    /// Time (microseconds).
    pub time_us: u64,
}

/// Polynomial GCD engine.
pub struct PolynomialGcd {
    config: GcdConfig,
    stats: GcdStats,
}

impl PolynomialGcd {
    /// Create new GCD engine.
    pub fn new() -> Self {
        Self::with_config(GcdConfig::default())
    }

    /// Create with configuration.
    pub fn with_config(config: GcdConfig) -> Self {
        Self {
            config,
            stats: GcdStats::default(),
        }
    }

    /// Get statistics.
    pub fn stats(&self) -> &GcdStats {
        &self.stats
    }

    /// Compute GCD of two polynomials.
    pub fn gcd(&mut self, a: &Polynomial, b: &Polynomial) -> Polynomial {
        #[cfg(feature = "std")]
        let start = nixie_time::Instant::now();

        // Handle special cases
        if a.is_zero() {
            self.stats.gcds_computed += 1;
            return b.clone();
        }
        if b.is_zero() {
            self.stats.gcds_computed += 1;
            return a.clone();
        }

        // Check degrees
        if a.total_degree() > self.config.max_degree || b.total_degree() > self.config.max_degree {
            // Too large - return trivial GCD
            self.stats.gcds_computed += 1;
            return Polynomial::constant(BigRational::one());
        }

        // Use Euclidean algorithm for simple cases
        let result = if a.total_degree() < 10 && b.total_degree() < 10 {
            self.euclidean_gcd(a, b)
        } else if self.config.use_modular {
            self.modular_gcd(a, b)
        } else {
            self.euclidean_gcd(a, b)
        };

        self.stats.gcds_computed += 1;
        #[cfg(feature = "std")]
        {
            self.stats.time_us += start.elapsed().as_micros() as u64;
        }

        result
    }

    /// Euclidean algorithm for polynomial GCD.
    ///
    /// Based on repeated polynomial division until remainder is zero.
    fn euclidean_gcd(&mut self, a: &Polynomial, b: &Polynomial) -> Polynomial {
        let mut r0 = a.clone();
        let mut r1 = b.clone();

        // Bound iterations for safety. For genuinely univariate inputs each
        // step strictly reduces the degree in the shared variable, so this
        // bound is never the limiting factor there. For inputs that mix
        // multiple distinct variables -- where `polynomial_remainder`'s
        // "univariate in one designated variable" approach (see its docs)
        // cannot always make progress -- the sequence can settle into a
        // fixed 2-cycle instead of shrinking toward zero; this bound
        // guarantees the loop still terminates rather than hanging.
        let max_iters = a.total_degree() as usize + b.total_degree() as usize + 16;
        let mut iters = 0;

        while !r1.is_zero() && iters < max_iters {
            iters += 1;
            self.stats.euclidean_steps += 1;

            // Compute r0 mod r1 (polynomial remainder)
            let remainder = self.polynomial_remainder(&r0, &r1);

            r0 = r1;
            r1 = remainder;
        }

        // Normalize by making leading coefficient positive
        self.normalize_polynomial(r0)
    }

    /// Modular GCD algorithm.
    ///
    /// 1. Compute GCD mod p for a prime p
    /// 2. Lift to full precision
    fn modular_gcd(&mut self, a: &Polynomial, b: &Polynomial) -> Polynomial {
        self.stats.modular_reductions += 1;

        // Simplified implementation - full version would:
        // 1. Reduce polynomials modulo p
        // 2. Compute GCD in Z_p[x]
        // 3. Lift using Hensel lifting or Chinese remainder theorem

        // For now, fall back to Euclidean
        self.euclidean_gcd(a, b)
    }

    /// Compute polynomial remainder: a mod b (exact rational polynomial long
    /// division, not the placeholder that used to always return zero).
    ///
    /// Division by the zero polynomial is mathematically undefined; rather
    /// than panicking on a crafted degenerate `b` (see finding R3), this
    /// treats it as "no reduction possible" and returns `a` unchanged.
    ///
    /// # Multivariate limitation
    ///
    /// This performs *univariate* long division in the highest-indexed
    /// variable appearing in either operand, reusing
    /// [`Polynomial::exact_div_rem_univariate`]. It is exact when `a` and
    /// `b` are both univariate in that variable. For genuinely multivariate
    /// polynomials (terms mixing two or more distinct variables), the
    /// result is not guaranteed to be the true multivariate remainder --
    /// see [`Polynomial::exact_div_rem_univariate`]'s docs for why. Callers
    /// that need an exact n-variate remainder should use
    /// [`super::gcd_multivariate`] / [`super::gcd_multivariate_advanced`]
    /// instead.
    fn polynomial_remainder(&self, a: &Polynomial, b: &Polynomial) -> Polynomial {
        if b.is_zero() {
            return a.clone();
        }
        if a.is_zero() {
            return Polynomial::zero();
        }

        let var = combined_var(a.max_var(), b.max_var());
        if var == NULL_VAR {
            // Both operands are non-zero constants: over a field, a mod b
            // is always exactly 0.
            return Polynomial::zero();
        }

        a.exact_div_rem_univariate(b, var).1
    }

    /// Normalize polynomial (make leading coefficient = 1, i.e. monic).
    fn normalize_polynomial(&self, poly: Polynomial) -> Polynomial {
        if poly.is_zero() {
            return poly;
        }

        let leading_coeff = poly.leading_coeff();
        if leading_coeff.is_one() || leading_coeff.is_zero() {
            return poly;
        }

        // Divide every coefficient by the leading coefficient (exact over
        // BigRational) so the result is monic, the standard GCD
        // normalization convention.
        poly.scale(&leading_coeff.recip())
    }

    /// Compute GCD of multiple polynomials.
    pub fn gcd_multiple(&mut self, polys: &[Polynomial]) -> Polynomial {
        if polys.is_empty() {
            return Polynomial::zero();
        }

        let mut result = polys[0].clone();

        for poly in &polys[1..] {
            result = self.gcd(&result, poly);

            // Early termination if GCD becomes 1
            if result.total_degree() == 0 && !result.is_zero() {
                break;
            }
        }

        result
    }

    /// Compute LCM (least common multiple) of two polynomials.
    ///
    /// LCM(a,b) = (a * b) / GCD(a,b), computed via exact polynomial
    /// division (previously this omitted the division entirely and
    /// returned the plain product `a * b`).
    pub fn lcm(&mut self, a: &Polynomial, b: &Polynomial) -> Polynomial {
        if a.is_zero() || b.is_zero() {
            return Polynomial::zero();
        }

        let gcd = self.gcd(a, b);

        if gcd.is_zero() {
            return Polynomial::zero();
        }

        let product = a.mul(b);
        let var = combined_var(product.max_var(), gcd.max_var());
        if var == NULL_VAR {
            // Both product and gcd are constants: LCM of nonzero constants
            // is conventionally 1 (any nonzero constant divides any other).
            return Polynomial::one();
        }

        let (quotient, _remainder) = product.exact_div_rem_univariate(&gcd, var);
        quotient
    }
}

impl Default for PolynomialGcd {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
