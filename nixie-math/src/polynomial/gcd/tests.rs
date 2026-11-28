//! `tests`: tests for `gcd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;
use num_rational::BigRational;

#[test]
fn test_gcd_creation() {
    let gcd_engine = PolynomialGcd::new();
    assert_eq!(gcd_engine.stats().gcds_computed, 0);
}

#[test]
fn test_gcd_zero() {
    let mut gcd_engine = PolynomialGcd::new();

    let a = Polynomial::constant(BigRational::from(BigInt::from(42)));
    let b = Polynomial::zero();

    let result = gcd_engine.gcd(&a, &b);

    // GCD of a polynomial with zero is the non-zero polynomial
    assert!(!result.is_zero());
    assert_eq!(gcd_engine.stats().gcds_computed, 1);
}

#[test]
fn test_gcd_constants() {
    let mut gcd_engine = PolynomialGcd::new();

    let a = Polynomial::constant(BigRational::from(BigInt::from(12)));
    let b = Polynomial::constant(BigRational::from(BigInt::from(18)));

    let result = gcd_engine.gcd(&a, &b);

    assert!(!result.is_zero());
}

#[test]
fn test_gcd_config() {
    let config = GcdConfig {
        use_modular: false,
        use_subresultant: false,
        ..Default::default()
    };

    let gcd_engine = PolynomialGcd::with_config(config);
    assert!(!gcd_engine.config.use_modular);
}

#[test]
fn test_gcd_multiple() {
    let mut gcd_engine = PolynomialGcd::new();

    let polys = vec![
        Polynomial::constant(BigRational::from(BigInt::from(12))),
        Polynomial::constant(BigRational::from(BigInt::from(18))),
        Polynomial::constant(BigRational::from(BigInt::from(24))),
    ];

    let result = gcd_engine.gcd_multiple(&polys);

    assert!(!result.is_zero());
}

#[test]
fn test_lcm() {
    let mut gcd_engine = PolynomialGcd::new();

    let a = Polynomial::constant(BigRational::from(BigInt::from(4)));
    let b = Polynomial::constant(BigRational::from(BigInt::from(6)));

    let result = gcd_engine.lcm(&a, &b);

    assert!(!result.is_zero());
}

// ======== Regression tests for MATH-2 (PolynomialGcd was a broken stub) ========

/// Build the univariate polynomial `x^2` (variable 0).
fn poly_x_squared() -> Polynomial {
    Polynomial::from_coeffs_int(&[(1, &[(0, 2)])])
}

/// Build the univariate polynomial `x + 1` (variable 0).
fn poly_x_plus_1() -> Polynomial {
    Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[])])
}

/// Build the univariate polynomial `x - 1` (variable 0).
fn poly_x_minus_1() -> Polynomial {
    Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (-1, &[])])
}

#[test]
fn test_polynomial_remainder_is_real_division_not_stub() {
    // Regression test for MATH-2: `polynomial_remainder` used to
    // unconditionally return `Polynomial::zero()` whenever
    // `deg(a) >= deg(b)`. x^2 mod (x+1) is the constant 1 (long
    // division: x^2 = (x-1)(x+1) + 1), never 0.
    let gcd_engine = PolynomialGcd::new();
    let a = poly_x_squared();
    let b = poly_x_plus_1();

    let remainder = gcd_engine.polynomial_remainder(&a, &b);

    assert!(!remainder.is_zero(), "stub would wrongly return zero here");
    assert!(remainder.is_constant());
    assert_eq!(remainder.constant_value(), BigRational::one());
}

#[test]
fn test_gcd_coprime_polynomials_is_a_unit() {
    // Regression test for MATH-2: gcd(x^2, x+1) must be a nonzero
    // constant (they are coprime). The old stub's broken
    // `polynomial_remainder` made `euclidean_gcd` terminate after one
    // step and return `x+1` -- a non-unit -- as if it were the GCD.
    let mut gcd_engine = PolynomialGcd::new();
    let a = poly_x_squared();
    let b = poly_x_plus_1();

    let result = gcd_engine.gcd(&a, &b);

    assert!(!result.is_zero());
    assert_eq!(
        result.total_degree(),
        0,
        "gcd of coprime polynomials must be a nonzero constant, got {result:?}"
    );
}

#[test]
fn test_gcd_shared_linear_factor() {
    // gcd((x-1)(x+1), (x-1)(x+2)) == (a unit multiple of) x-1.
    let mut gcd_engine = PolynomialGcd::new();
    let a = poly_x_minus_1().mul(&poly_x_plus_1()); // x^2 - 1
    let b = poly_x_minus_1().mul(&Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (2, &[])])); // x^2 + x - 2

    let result = gcd_engine.gcd(&a, &b);

    assert_eq!(result.total_degree(), 1, "expected a linear common factor");
    // The result must exactly divide both inputs (remainder zero).
    assert!(gcd_engine.polynomial_remainder(&a, &result).is_zero());
    assert!(gcd_engine.polynomial_remainder(&b, &result).is_zero());
    // Normalization makes it monic: leading coefficient exactly 1.
    assert_eq!(result.leading_coeff(), BigRational::one());
}

#[test]
fn test_normalize_polynomial_makes_monic() {
    // Regression test for MATH-2: `normalize_polynomial`'s coefficient
    // loop used to be an empty no-op, so `2x + 4` stayed `2x + 4`
    // instead of becoming monic `x + 2`.
    let gcd_engine = PolynomialGcd::new();
    let poly = Polynomial::from_coeffs_int(&[(2, &[(0, 1)]), (4, &[])]); // 2x + 4

    let normalized = gcd_engine.normalize_polynomial(poly);

    assert_eq!(normalized.leading_coeff(), BigRational::one());
    assert_eq!(
        normalized,
        Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (2, &[])]) // x + 2
    );
}

#[test]
fn test_normalize_polynomial_zero_and_already_monic_unchanged() {
    let gcd_engine = PolynomialGcd::new();

    let zero = Polynomial::zero();
    assert!(gcd_engine.normalize_polynomial(zero).is_zero());

    let monic = poly_x_plus_1();
    assert_eq!(gcd_engine.normalize_polynomial(monic.clone()), monic);
}

#[test]
fn test_lcm_of_coprime_polynomials_equals_product() {
    // Regression test for MATH-2: `lcm` used to just return `a * b`
    // unconditionally (never dividing by the GCD). For coprime a, b
    // this happens to coincide with the correct answer, so exercise it
    // to confirm the *new* division-based implementation still gets
    // the right answer here too.
    let mut gcd_engine = PolynomialGcd::new();
    let a = poly_x_minus_1(); // x - 1
    let b = poly_x_plus_1(); // x + 1

    let result = gcd_engine.lcm(&a, &b);

    assert_eq!(
        result,
        Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-1, &[])])
    ); // x^2 - 1
}

#[test]
fn test_lcm_divides_product_by_true_gcd() {
    // lcm(a, b) * gcd(a, b) must equal a * b up to a unit factor; check
    // this via exact divisibility instead of a hard-coded polynomial,
    // to catch a regression to the old "just multiply" stub for an
    // input with a nontrivial common factor.
    let mut gcd_engine = PolynomialGcd::new();
    let a = poly_x_minus_1().mul(&poly_x_plus_1()); // x^2 - 1
    let b = poly_x_minus_1().mul(&Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (2, &[])])); // x^2 + x - 2

    let lcm = gcd_engine.lcm(&a, &b);
    let product = a.mul(&b);

    // lcm must be strictly smaller-degree than the naive product
    // whenever a, b share a nontrivial factor (product has degree 4,
    // lcm should have degree 3: (x-1)(x+1)(x+2)).
    assert_eq!(lcm.total_degree(), 3);
    assert!(gcd_engine.polynomial_remainder(&product, &lcm).is_zero());
}

#[test]
fn test_polynomial_remainder_zero_divisor_no_panic() {
    // Regression test for R3: division by the zero polynomial must not
    // panic; `polynomial_remainder` treats it as "no reduction
    // possible" and returns the dividend unchanged.
    let gcd_engine = PolynomialGcd::new();
    let a = poly_x_plus_1();
    let zero = Polynomial::zero();

    let remainder = gcd_engine.polynomial_remainder(&a, &zero);
    assert_eq!(remainder, a);
}

#[test]
fn test_gcd_disjoint_variables_terminates() {
    // Regression test: `euclidean_gcd` must terminate (not hang) even
    // for polynomials in entirely different variables, where the
    // univariate-in-one-variable remainder computation cannot always
    // reduce the degree (see `polynomial_remainder`'s documented
    // multivariate limitation). This is guarded by an iteration bound;
    // this test simply confirms the call returns instead of looping
    // forever.
    let mut gcd_engine = PolynomialGcd::new();
    let a = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[])]); // x0 + 1
    let b = Polynomial::from_coeffs_int(&[(1, &[(1, 1)]), (1, &[])]); // x1 + 1

    let _ = gcd_engine.gcd(&a, &b); // must return, not hang
}

#[test]
fn test_gcd_constant_dividend_nonconstant_divisor_remainder() {
    // Regression test for the `combined_var` fix: when the *dividend*
    // is a nonzero constant and the divisor is non-constant, the
    // remainder must be the dividend itself (deg(dividend) <
    // deg(divisor)), not incorrectly forced to zero by treating a
    // one-sided constant as "both operands are constant".
    let gcd_engine = PolynomialGcd::new();
    let five = Polynomial::constant(BigRational::from(BigInt::from(5)));
    let b = poly_x_plus_1();

    let remainder = gcd_engine.polynomial_remainder(&five, &b);
    assert_eq!(remainder, five);
}
