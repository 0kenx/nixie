//! `tests`: tests for `number`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from(BigInt::from(n))
}

#[test]
fn test_from_rational() {
    let alg = AlgebraicNumber::from_rational(rat(42));
    assert!(alg.is_rational());
    assert_eq!(alg.to_rational(), Some(rat(42)));
}

#[test]
fn test_rational_arithmetic() {
    let a = AlgebraicNumber::from_rational(rat(3));
    let b = AlgebraicNumber::from_rational(rat(5));

    let sum = a.add(&b).expect("test operation should succeed");
    assert!(sum.is_rational());
    assert_eq!(sum.to_rational(), Some(rat(8)));

    let prod = a.mul(&b).expect("test operation should succeed");
    assert!(prod.is_rational());
    assert_eq!(prod.to_rational(), Some(rat(15)));
}

#[test]
fn test_negate() {
    let a = AlgebraicNumber::from_rational(rat(5));
    let neg_a = a.negate();

    assert!(neg_a.is_rational());
    assert_eq!(neg_a.to_rational(), Some(rat(-5)));
}

#[test]
fn test_compare() {
    let a = AlgebraicNumber::from_rational(rat(3));
    let b = AlgebraicNumber::from_rational(rat(5));

    assert!(a < b);
    assert!(b > a);
    assert_eq!(a, a.clone());
}

#[test]
fn test_signum() {
    let pos = AlgebraicNumber::from_rational(rat(5));
    let neg = AlgebraicNumber::from_rational(rat(-3));
    let zero = AlgebraicNumber::from_rational(rat(0));

    assert_eq!(pos.signum(), 1);
    assert_eq!(neg.signum(), -1);
    assert_eq!(zero.signum(), 0);
}

#[test]
fn test_refine() {
    // x^2 - 2, root in [1, 2]
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]);
    let mut alg =
        AlgebraicNumber::new(poly, rat(1), rat(2)).expect("test operation should succeed");

    let initial_width = alg.interval_width();
    alg.refine();
    let refined_width = alg.interval_width();

    assert!(refined_width < initial_width);
}

#[test]
fn test_interval_width() {
    let alg = AlgebraicNumber::from_rational(rat(5));
    assert_eq!(alg.interval_width(), rat(0));
}

#[test]
fn test_new_rejects_non_isolating_interval() {
    // x^2 - 1 has two roots in [-2, 2]
    let poly = Polynomial::new(vec![rat(-1), rat(0), rat(1)]);
    let result = AlgebraicNumber::new(poly, rat(-2), rat(2));
    assert!(result.is_err());
}

#[test]
fn test_new_accepts_isolating_interval() {
    // x^2 - 2 has exactly one root in [1, 2]
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]);
    let result = AlgebraicNumber::new(poly, rat(1), rat(2));
    assert!(result.is_ok());
}

#[test]
fn test_sturm_root_count() {
    // x^2 - 2: one positive root between 1 and 2
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]);
    let count = sturm_root_count(&poly, &rat(1), &rat(2));
    assert_eq!(count, 1);
}

#[test]
fn test_poly_substitute_neg_x() {
    // p(x) = x^2 - 2 → p(-x) = x^2 - 2 (even polynomial, unchanged)
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]);
    let neg = poly_substitute_neg_x(&poly);
    assert_eq!(neg.eval(&rat(2)), poly.eval(&rat(2)));

    // p(x) = x^3 → p(-x) = -x^3
    let poly2 = Polynomial::new(vec![rat(0), rat(0), rat(0), rat(1)]);
    let neg2 = poly_substitute_neg_x(&poly2);
    assert_eq!(neg2.eval(&rat(2)), -poly2.eval(&rat(2)));
}

// ======== helpers ========

/// Construct √2 as an `AlgebraicNumber` (root of x²−2 in [1,2]).
fn sqrt2() -> AlgebraicNumber {
    let poly = Polynomial::new(vec![rat(-2), rat(0), rat(1)]);
    AlgebraicNumber::new(poly, rat(1), rat(2)).expect("√2 construction")
}

/// Construct √3 as an `AlgebraicNumber` (root of x²−3 in [1,2]).
fn sqrt3() -> AlgebraicNumber {
    let poly = Polynomial::new(vec![rat(-3), rat(0), rat(1)]);
    AlgebraicNumber::new(poly, rat(1), rat(2)).expect("√3 construction")
}

// ======== new tests for non-rational add / mul ========

/// √2 + √3 ≈ 3.1462…
/// Verify the sum isolates exactly one root and the minimal poly
/// x⁴ − 10x² + 1 has opposite signs at the interval endpoints.
#[test]
fn test_add_irrational_sum_polynomial_root() {
    let a = sqrt2();
    let b = sqrt3();
    let mut sum = a.add(&b).expect("√2 + √3 should succeed");

    // The minimal polynomial of √2+√3 is p(x) = x⁴−10x²+1.
    // By construction the isolating interval contains exactly one root.
    // Verify: p changes sign across the interval.
    let p = |x: &num_rational::BigRational| {
        x.clone() * x.clone() * x.clone() * x.clone() - rat(10) * x.clone() * x.clone() + rat(1)
    };

    // Refine until the interval is very tight (width < 2^{-20}).
    let tight = num_rational::BigRational::new(BigInt::from(1), BigInt::from(1 << 20));
    sum.refine_to_precision(&tight);

    let val_lo = p(&sum.lower);
    let val_hi = p(&sum.upper);

    // Sign must differ (Intermediate Value Theorem guarantees a root).
    assert!(
        val_lo.is_negative() != val_hi.is_negative() || val_lo.is_zero() || val_hi.is_zero(),
        "expected sign change: p(lo)={:?}, p(hi)={:?}",
        val_lo,
        val_hi
    );

    // The interval must straddle √2+√3 ≈ 3.146 (in (3, 4)).
    assert!(
        sum.lower < rat(4) && sum.upper > rat(3),
        "interval [{:?}, {:?}] should contain 3.146",
        sum.lower,
        sum.upper
    );
}

/// √2 * √3 = √6 ≈ 2.449…
/// Verify it is a root of x²−6 and the interval contains √6.
#[test]
fn test_mul_irrational_product_polynomial_root() {
    let a = sqrt2();
    let b = sqrt3();
    let mut prod = a.mul(&b).expect("√2 * √3 should succeed");

    // Verify the product is in (2, 3) – the correct isolating interval for √6.
    assert!(
        prod.lower < num_rational::BigRational::new(BigInt::from(3), BigInt::from(1)),
        "lower bound should be < 3"
    );
    assert!(
        prod.upper > num_rational::BigRational::new(BigInt::from(2), BigInt::from(1)),
        "upper bound should be > 2"
    );

    // The minimal poly of √6 is x² − 6; verify it changes sign across the interval.
    let p = |x: &num_rational::BigRational| x.clone() * x.clone() - rat(6);

    let tight = num_rational::BigRational::new(BigInt::from(1), BigInt::from(1 << 20));
    prod.refine_to_precision(&tight);

    let val_lo = p(&prod.lower);
    let val_hi = p(&prod.upper);
    assert!(
        val_lo.is_negative() != val_hi.is_negative() || val_lo.is_zero() || val_hi.is_zero(),
        "expected sign change for √6: p(lo)={:?}, p(hi)={:?}",
        val_lo,
        val_hi
    );
}

/// Rational + irrational: 1 + √2 should succeed and equal (√2+1).
#[test]
fn test_add_rational_plus_irrational() {
    let one = AlgebraicNumber::from_rational(rat(1));
    let s2 = sqrt2();
    let result = one.add(&s2).expect("1 + √2 should succeed");
    // 1 + √2 ≈ 2.414; should be in (2, 3).
    assert!(
        result.lower < rat(3) && result.upper > rat(2),
        "1 + √2 expected in (2,3), got [{:?}, {:?}]",
        result.lower,
        result.upper
    );
}

/// Helpers: poly_substitute_affine_t and univariate_resultant.
#[test]
fn test_poly_substitute_affine_t() {
    // q(t) = t − 1 (coeffs = [-1, 1]);  q(3 − t) should be (3-t) - 1 = 2 - t
    // = coeffs [2, -1]
    let q = Polynomial::new(vec![rat(-1), rat(1)]);
    let shifted = poly_substitute_affine_t(&q, &rat(3));
    assert_eq!(shifted.eval(&rat(0)), rat(2), "q(3-0) = 2");
    assert_eq!(shifted.eval(&rat(1)), rat(1), "q(3-1) = 2 - 1 = 1");
}

#[test]
fn test_univariate_resultant_linear() {
    // Res(t - a, t - b) = b - a.
    let p = Polynomial::new(vec![rat(-3), rat(1)]); // t - 3
    let q = Polynomial::new(vec![rat(-5), rat(1)]); // t - 5
    let res = univariate_resultant(&p, &q);
    // Res(t-3, t-5) = 5 - 3 = 2 (or -2 depending on sign convention; nonzero)
    assert!(
        !res.is_zero(),
        "resultant of coprime linear polys should be nonzero"
    );
}

#[test]
fn test_lagrange_interpolate_linear() {
    use num_bigint::BigInt;
    let points = vec![
        num_rational::BigRational::from(BigInt::from(0)),
        num_rational::BigRational::from(BigInt::from(1)),
    ];
    let values = vec![
        num_rational::BigRational::from(BigInt::from(3)),
        num_rational::BigRational::from(BigInt::from(5)),
    ];
    // Line through (0,3) and (1,5): p(x) = 3 + 2x
    let poly = lagrange_interpolate(&points, &values);
    assert_eq!(poly.eval(&points[0]), values[0]);
    assert_eq!(poly.eval(&points[1]), values[1]);
}
