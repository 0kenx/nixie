//! `tests`: tests for `polynomial_simd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simd_poly_add() {
    let a = vec![1.0, 2.0, 3.0]; // 1 + 2x + 3x^2
    let b = vec![4.0, 5.0]; // 4 + 5x
    let result = simd_poly_add(&a, &b);
    assert_eq!(result, vec![5.0, 7.0, 3.0]);
}

#[test]
fn test_simd_poly_mul() {
    let a = vec![1.0, 2.0]; // 1 + 2x
    let b = vec![3.0, 4.0]; // 3 + 4x
    let result = simd_poly_mul(&a, &b);
    // (1 + 2x)(3 + 4x) = 3 + 4x + 6x + 8x^2 = 3 + 10x + 8x^2
    assert_eq!(result, vec![3.0, 10.0, 8.0]);
}

#[test]
fn test_simd_poly_eval() {
    let coeffs = vec![1.0, 2.0, 3.0]; // 1 + 2x + 3x^2
    let result = simd_poly_eval(&coeffs, &2.0);
    // 1 + 2*2 + 3*4 = 1 + 4 + 12 = 17
    assert_eq!(result, 17.0);
}

#[test]
fn test_simd_poly_derivative() {
    use num_bigint::BigInt;
    // Use BigInt which implements From<usize>
    let coeffs: Vec<BigInt> = vec![
        BigInt::from(1),
        BigInt::from(2),
        BigInt::from(3),
        BigInt::from(4),
    ]; // 1 + 2x + 3x^2 + 4x^3
    let deriv = simd_poly_derivative(&coeffs);
    // derivative: 2 + 6x + 12x^2
    assert_eq!(
        deriv,
        vec![BigInt::from(2), BigInt::from(6), BigInt::from(12)]
    );
}

#[test]
fn test_simd_poly_scale() {
    let coeffs = vec![1.0, 2.0, 3.0];
    let result = simd_poly_scale(&coeffs, &2.0);
    assert_eq!(result, vec![2.0, 4.0, 6.0]);
}

#[test]
fn test_poly_evaluator() {
    let coeffs = vec![1.0, 2.0, 3.0];
    let evaluator = PolyEvaluator::new(coeffs);

    let result = evaluator.eval(&2.0);
    assert_eq!(result, 17.0);

    let batch = evaluator.eval_batch(&[1.0, 2.0, 3.0]);
    assert_eq!(batch, vec![6.0, 17.0, 34.0]);
}

#[test]
fn test_simd_poly_compose() {
    let p = vec![1.0, 0.0, 1.0]; // 1 + x^2
    let q = vec![0.0, 2.0]; // 2x
    let result = simd_poly_compose(&p, &q);
    // p(q(x)) = 1 + (2x)^2 = 1 + 4x^2
    assert_eq!(result, vec![1.0, 0.0, 4.0]);
}

// ======== Regression tests for MATH-4 (poly_divide / simd_poly_gcd stub) ========

#[test]
fn test_poly_divide_exact() {
    // x^2 / (x+1) = (x-1) remainder 1: x^2 = (x-1)(x+1) + 1.
    let dividend = vec![0.0, 0.0, 1.0]; // x^2
    let divisor = vec![1.0, 1.0]; // 1 + x
    let (quotient, remainder) = poly_divide(&dividend, &divisor);
    assert_eq!(quotient, vec![-1.0, 1.0]); // x - 1
    assert_eq!(remainder, vec![1.0]); // 1
}

#[test]
fn test_poly_divide_exact_no_remainder() {
    // x^2 - 1 = (x-1)(x+1), so dividing by (x-1) leaves remainder 0.
    let dividend = vec![-1.0, 0.0, 1.0]; // x^2 - 1
    let divisor = vec![-1.0, 1.0]; // x - 1
    let (quotient, remainder) = poly_divide(&dividend, &divisor);
    assert_eq!(quotient, vec![1.0, 1.0]); // x + 1
    assert!(
        is_zero_poly(&remainder),
        "expected exact division, got {remainder:?}"
    );
}

#[test]
fn test_poly_divide_degree_less_than_divisor_is_noop() {
    let dividend = vec![5.0]; // constant 5
    let divisor = vec![1.0, 1.0]; // x + 1 (higher degree)
    let (quotient, remainder) = poly_divide(&dividend, &divisor);
    assert!(is_zero_poly(&quotient));
    assert_eq!(remainder, vec![5.0]);
}

#[test]
fn test_poly_divide_by_zero_polynomial_no_panic() {
    // Regression test for R3-adjacent robustness: division by the zero
    // polynomial must not panic.
    let dividend = vec![1.0, 2.0, 3.0];
    let zero_divisor = vec![0.0, 0.0];
    let (quotient, remainder) = poly_divide(&dividend, &zero_divisor);
    assert!(is_zero_poly(&quotient));
    assert_eq!(remainder, dividend);
}

#[test]
fn test_simd_poly_gcd_terminates_and_finds_common_factor() {
    // Regression test for MATH-4: `simd_poly_gcd` used to infinite-loop
    // because `poly_divide` was a stub that never reduced the
    // remainder (it always returned the full dividend back), so `b`
    // cycled between the two original inputs forever. With real
    // division this must terminate promptly and find the shared
    // factor.
    //
    // gcd(x^2 - 1, x - 1) = x - 1 (x-1 exactly divides x^2-1).
    let a = vec![-1.0, 0.0, 1.0]; // x^2 - 1
    let b = vec![-1.0, 1.0]; // x - 1

    let gcd = simd_poly_gcd(a, b);
    assert_eq!(gcd, vec![-1.0, 1.0]);
}

#[test]
fn test_simd_poly_gcd_coprime_is_nonzero() {
    // x - 1 and x - 2 are coprime; their GCD is a nonzero constant.
    let a = vec![-1.0, 1.0]; // x - 1
    let b = vec![-2.0, 1.0]; // x - 2

    let gcd = simd_poly_gcd(a, b);
    assert!(
        !is_zero_poly(&gcd),
        "coprime polynomials must have a non-zero GCD"
    );
}

#[test]
fn test_simd_poly_gcd_with_zero_input_terminates() {
    let a = vec![-1.0, 1.0]; // x - 1
    let b = vec![0.0];

    let gcd = simd_poly_gcd(a.clone(), b);
    assert_eq!(gcd, a);
}
