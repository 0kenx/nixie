//! `tests`: tests for `realclosure`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_algebraic_from_rational() {
    let a = AlgebraicNumber::from_rational(rat(3));
    assert!(a.is_positive());
    assert_eq!(a.approximate(), rat(3));
}

#[test]
fn test_algebraic_sqrt() {
    // √4 = 2 (rational) - should be detected as a perfect square
    if let Some(a) = AlgebraicNumber::sqrt(&rat(4)) {
        assert_eq!(a.approximate(), rat(2));
    } else {
        // If not detected as perfect square, still should work
        panic!("√4 should return a value");
    }

    // √2 (irrational) - test proper root isolation
    if let Some(mut b) = AlgebraicNumber::sqrt(&rat(2)) {
        // Refine to get better approximation
        for _ in 0..20 {
            b.refine();
        }

        // After refinement, check the approximation is reasonable
        let approx = b.approximate();
        // √2 ≈ 1.414, so should be positive and less than 2
        assert!(approx.is_positive(), "√2 approximation should be positive");
        assert!(
            approx < BigRational::new(BigInt::from(2), BigInt::from(1)),
            "√2 approximation should be less than 2"
        );

        // Verify √2 is indeed close to a root of x^2 - 2
        let poly = b.polynomial();
        let val = poly.eval_at(b.var(), &approx);
        // After sufficient refinement, evaluation should be close to zero
        let constant = val.constant_term().abs();
        assert!(
            constant < BigRational::from_integer(BigInt::from(1)),
            "Polynomial evaluation at approximation should be small, got {}",
            constant
        );
    } else {
        panic!("√2 should return a value");
    }
}

#[test]
fn test_algebraic_negate() {
    let a = AlgebraicNumber::from_rational(rat(3));
    let neg_a = a.negate();
    assert_eq!(neg_a.approximate(), rat(-3));
}

#[test]
fn test_algebraic_add_rational() {
    let a = AlgebraicNumber::from_rational(rat(3));
    let b = a.add_rational(&rat(5));
    assert_eq!(b.approximate(), rat(8));
}

#[test]
fn test_algebraic_mul_rational() {
    let a = AlgebraicNumber::from_rational(rat(3));
    let b = a.mul_rational(&rat(4));
    assert_eq!(b.approximate(), rat(12));
}

#[test]
fn test_algebraic_cmp_rational() {
    let mut a = AlgebraicNumber::from_rational(rat(3));
    assert_eq!(a.cmp_rational(&rat(2)), Ordering::Greater);
    assert_eq!(a.cmp_rational(&rat(3)), Ordering::Equal);
    assert_eq!(a.cmp_rational(&rat(4)), Ordering::Less);
}

#[test]
fn test_algebraic_cmp() {
    let mut a = AlgebraicNumber::from_rational(rat(2));
    let mut b = AlgebraicNumber::from_rational(rat(3));
    assert_eq!(a.cmp_algebraic(&mut b), Ordering::Less);
}

#[test]
fn test_algebraic_sign() {
    let a = AlgebraicNumber::from_rational(rat(5));
    assert_eq!(a.sign(), Some(1));

    let b = AlgebraicNumber::from_rational(rat(-3));
    assert_eq!(b.sign(), Some(-1));

    let c = AlgebraicNumber::from_rational(rat(0));
    assert_eq!(c.sign(), Some(0));
}

#[test]
fn test_algebraic_sub_rational() {
    let a = AlgebraicNumber::from_rational(rat(10));
    let b = a.sub_rational(&rat(3));
    assert_eq!(b.approximate(), rat(7));

    let c = AlgebraicNumber::from_rational(rat(5));
    let d = c.sub_rational(&rat(8));
    assert_eq!(d.approximate(), rat(-3));
}

#[test]
fn test_algebraic_inverse() {
    // Inverse of 4 is 1/4
    let a = AlgebraicNumber::from_rational(rat(4));
    let inv_a = a.inverse().expect("test operation should succeed");
    assert_eq!(
        inv_a.approximate(),
        BigRational::new(BigInt::from(1), BigInt::from(4))
    );

    // Inverse of -2 is -1/2
    let b = AlgebraicNumber::from_rational(rat(-2));
    let inv_b = b.inverse().expect("test operation should succeed");
    assert_eq!(
        inv_b.approximate(),
        BigRational::new(BigInt::from(-1), BigInt::from(2))
    );

    // Inverse of 0 should be None
    let c = AlgebraicNumber::from_rational(rat(0));
    assert!(c.inverse().is_none());
}

#[test]
fn test_algebraic_div_rational() {
    // 10 / 2 = 5
    let a = AlgebraicNumber::from_rational(rat(10));
    let b = a
        .div_rational(&rat(2))
        .expect("test operation should succeed");
    assert_eq!(b.approximate(), rat(5));

    // 6 / 4 = 3/2
    let c = AlgebraicNumber::from_rational(rat(6));
    let d = c
        .div_rational(&rat(4))
        .expect("test operation should succeed");
    assert_eq!(
        d.approximate(),
        BigRational::new(BigInt::from(3), BigInt::from(2))
    );

    // Division by zero should be None
    let e = AlgebraicNumber::from_rational(rat(5));
    assert!(e.div_rational(&rat(0)).is_none());
}

#[test]
fn test_algebraic_pow() {
    // 2^3 = 8
    let a = AlgebraicNumber::from_rational(rat(2));
    let b = a.pow(3).expect("test operation should succeed");
    assert_eq!(b.approximate(), rat(8));

    // 3^0 = 1
    let c = AlgebraicNumber::from_rational(rat(3));
    let d = c.pow(0).expect("test operation should succeed");
    assert_eq!(d.approximate(), rat(1));

    // 2^(-1) = 1/2
    let e = AlgebraicNumber::from_rational(rat(2));
    let f = e.pow(-1).expect("test operation should succeed");
    assert_eq!(
        f.approximate(),
        BigRational::new(BigInt::from(1), BigInt::from(2))
    );

    // 0^(-1) should be None (division by zero)
    let g = AlgebraicNumber::from_rational(rat(0));
    assert!(g.pow(-1).is_none());
}

#[test]
fn test_algebraic_refine() {
    let a = AlgebraicNumber::from_rational(rat(5));
    let (lo1, hi1) = a.interval();
    assert_eq!(lo1, hi1); // Exact rational

    // Test with an irrational number
    if let Some(mut sqrt2) = AlgebraicNumber::sqrt(&rat(2)) {
        let (lo1, hi1) = sqrt2.interval();
        let width1 = hi1 - lo1;

        sqrt2.refine();
        let (lo2, hi2) = sqrt2.interval();
        let width2 = hi2 - lo2;

        // After refinement, interval should be smaller
        assert!(width2 < width1);
    }
}

#[test]
fn test_algebraic_approximate_with_precision() {
    if let Some(mut sqrt2) = AlgebraicNumber::sqrt(&rat(2)) {
        let epsilon = BigRational::new(BigInt::from(1), BigInt::from(100));
        let approx = sqrt2.approximate_with_precision(&epsilon);

        // Check that the interval width is now less than epsilon
        let (lo, hi) = sqrt2.interval();
        assert!(
            hi - lo < epsilon,
            "Interval width {} should be less than {}",
            hi - lo,
            epsilon
        );

        // Check approximation is reasonable - should be positive and less than 2
        assert!(approx.is_positive(), "√2 approximation should be positive");
        assert!(
            approx < BigRational::new(BigInt::from(2), BigInt::from(1)),
            "√2 approximation should be less than 2"
        );
    }
}

#[test]
fn test_algebraic_add_algebraic() {
    // Test addition of two algebraic numbers (rational case)
    // 2 + 3 = 5
    let mut a = AlgebraicNumber::from_rational(rat(2));
    let mut b = AlgebraicNumber::from_rational(rat(3));
    let c = a.add_algebraic(&mut b);
    assert_eq!(c.approximate(), rat(5));
}

#[test]
fn test_algebraic_mul_algebraic() {
    // Test multiplication of two algebraic numbers (rational case)
    // 2 * 3 = 6
    let mut a = AlgebraicNumber::from_rational(rat(2));
    let mut b = AlgebraicNumber::from_rational(rat(3));
    let c = a.mul_algebraic(&mut b);
    assert_eq!(c.approximate(), rat(6));
}

#[test]
fn test_algebraic_add_irrational() {
    // √2 + √2 = 2√2 = √8 (root of x² - 8). The sum is a genuine algebraic
    // number whose defining polynomial vanishes at 2√2, not a rational
    // approximation.
    let mut sqrt2_a = AlgebraicNumber::sqrt(&rat(2)).expect("test operation should succeed");
    let mut sqrt2_b = AlgebraicNumber::sqrt(&rat(2)).expect("test operation should succeed");

    let mut sum = sqrt2_a.add_algebraic(&mut sqrt2_b);

    // The result must be irrational (2√2), i.e. not a rational collapse.
    assert!(!sum.is_rational(), "√2 + √2 = 2√2 is irrational");

    // Its defining polynomial shares the factor x² - 8 (roots ±2√2).
    let x2_minus_8 = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-8, &[])]);
    let g = sum.polynomial().gcd_univariate(&x2_minus_8);
    assert!(
        g.degree(sum.var()) >= 1,
        "sum's polynomial must share the root 2√2 (root of x²-8)"
    );

    // And its interval brackets 2√2 ≈ 2.8284 after refinement.
    for _ in 0..40 {
        sum.refine();
    }
    let approx = sum.approximate();
    assert!(
        approx > rat(2) && approx < rat(3),
        "2√2 ≈ 2.83, got {approx}"
    );
}

#[test]
fn test_algebraic_mul_irrational() {
    // √2 · √3 = √6 (root of x² - 6): an exact algebraic number, not an
    // approximation.
    let mut sqrt2 = AlgebraicNumber::sqrt(&rat(2)).expect("test operation should succeed");
    let mut sqrt3 = AlgebraicNumber::sqrt(&rat(3)).expect("test operation should succeed");

    let mut product = sqrt2.mul_algebraic(&mut sqrt3);

    assert!(!product.is_rational(), "√2 · √3 = √6 is irrational");

    let x2_minus_6 = Polynomial::from_coeffs_int(&[(1, &[(0, 2)]), (-6, &[])]);
    let g = product.polynomial().gcd_univariate(&x2_minus_6);
    assert!(
        g.degree(product.var()) >= 1,
        "product's polynomial must share the root √6 (root of x²-6)"
    );

    for _ in 0..40 {
        product.refine();
    }
    let approx = product.approximate();
    assert!(
        approx > rat(2) && approx < rat(3),
        "√6 ≈ 2.45, got {approx}"
    );
}

#[test]
fn test_algebraic_add_mixed() {
    // Test 1 + √2 using add_rational (exact operation)
    let sqrt2 = AlgebraicNumber::sqrt(&rat(2)).expect("test operation should succeed");

    // Use add_rational directly for exact computation
    let sum = sqrt2.add_rational(&rat(1));

    // Verify the result is positive and reasonable
    assert!(sum.is_positive());

    // The sum should be > 2 (since √2 > 1.4 and 1 + 1.4 = 2.4 > 2)
    let approx = sum.approximate();
    assert!(approx > rat(2), "1 + √2 should be > 2, got {}", approx);
}

#[test]
fn test_algebraic_mul_by_rational() {
    // Test 2 * √3 using mul_rational (exact operation)
    let sqrt3 = AlgebraicNumber::sqrt(&rat(3)).expect("test operation should succeed");

    // Verify sqrt3 is not negative (it may have lower bound = 0)
    assert!(!sqrt3.is_negative(), "√3 should not be negative");

    // Use mul_rational directly for exact computation
    let product = sqrt3.mul_rational(&rat(2));

    // Check the interval - should be non-negative
    let (lo, hi) = product.interval();
    assert!(
        !lo.is_negative(),
        "Lower bound should be non-negative, got {}",
        lo
    );
    assert!(
        hi.is_positive(),
        "Upper bound should be positive, got {}",
        hi
    );

    // The product should be > 3 (since √3 > 1.7 and 2 * 1.7 = 3.4 > 3)
    let approx = product.approximate();
    assert!(approx > rat(3), "2 * √3 should be > 3, got {}", approx);
}
