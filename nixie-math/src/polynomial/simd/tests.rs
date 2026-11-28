//! `tests`: tests for `simd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simd_add_i64_same_len() {
    let a = vec![1, 2, 3, 4, 5, 6, 7, 8];
    let b = vec![10, 20, 30, 40, 50, 60, 70, 80];
    let r = simd_add_i64(&a, &b);
    assert_eq!(r, vec![11, 22, 33, 44, 55, 66, 77, 88]);
}

#[test]
fn test_simd_add_i64_different_len() {
    let a = vec![1, 2, 3];
    let b = vec![10, 20, 30, 40, 50];
    let r = simd_add_i64(&a, &b);
    assert_eq!(r, vec![11, 22, 33, 40, 50]);
}

#[test]
fn test_simd_sub_i64() {
    let a = vec![10, 20, 30, 40];
    let b = vec![1, 2, 3, 4];
    let r = simd_sub_i64(&a, &b);
    assert_eq!(r, vec![9, 18, 27, 36]);
}

#[test]
fn test_simd_sub_i64_shorter_a() {
    let a = vec![10, 20];
    let b = vec![1, 2, 3, 4];
    let r = simd_sub_i64(&a, &b);
    assert_eq!(r, vec![9, 18, -3, -4]);
}

#[test]
fn test_simd_scalar_mul_i64() {
    let coeffs = vec![1, 2, 3, 4, 5];
    let r = simd_scalar_mul_i64(&coeffs, 3);
    assert_eq!(r, vec![3, 6, 9, 12, 15]);
}

#[test]
fn test_simd_coeffs_equal_same() {
    let a = vec![1, 2, 3, 4];
    let b = vec![1, 2, 3, 4];
    assert!(simd_coeffs_equal(&a, &b));
}

#[test]
fn test_simd_coeffs_equal_trailing_zeros() {
    let a = vec![1, 2, 3];
    let b = vec![1, 2, 3, 0, 0];
    assert!(simd_coeffs_equal(&a, &b));
}

#[test]
fn test_simd_coeffs_equal_different() {
    let a = vec![1, 2, 3, 4];
    let b = vec![1, 2, 3, 5];
    assert!(!simd_coeffs_equal(&a, &b));
}

#[test]
fn test_simd_eval_horner() {
    // p(x) = 1 + 2x + 3x^2, evaluate at x=2
    // = 1 + 4 + 12 = 17
    let coeffs = vec![1, 2, 3];
    assert_eq!(simd_eval_horner(&coeffs, 2), 17);
}

#[test]
fn test_simd_eval_horner_empty() {
    assert_eq!(simd_eval_horner(&[], 42), 0);
}

#[test]
fn test_simd_dot_product_i64() {
    let a = vec![1, 2, 3, 4];
    let b = vec![5, 6, 7, 8];
    // 5 + 12 + 21 + 32 = 70
    assert_eq!(simd_dot_product_i64(&a, &b), Some(70));
}

#[test]
fn test_simd_dot_product_mismatched() {
    let a = vec![1, 2];
    let b = vec![1, 2, 3];
    assert_eq!(simd_dot_product_i64(&a, &b), None);
}

#[test]
fn test_simd_convolve_i64() {
    // (1 + 2x)(3 + 4x) = 3 + 10x + 8x^2
    let a = vec![1, 2];
    let b = vec![3, 4];
    let r = simd_convolve_i64(&a, &b);
    assert_eq!(r, vec![3, 10, 8]);
}

#[test]
fn test_simd_convolve_larger() {
    // (1 + x + x^2)(1 + x) = 1 + 2x + 2x^2 + x^3
    let a = vec![1, 1, 1];
    let b = vec![1, 1];
    let r = simd_convolve_i64(&a, &b);
    assert_eq!(r, vec![1, 2, 2, 1]);
}

#[test]
fn test_simd_convolve_empty() {
    assert!(simd_convolve_i64(&[], &[1, 2]).is_empty());
    assert!(simd_convolve_i64(&[1], &[]).is_empty());
}

#[test]
fn test_simd_negate_i64() {
    let coeffs = vec![1, -2, 3, -4, 5];
    let r = simd_negate_i64(&coeffs);
    assert_eq!(r, vec![-1, 2, -3, 4, -5]);
}

#[test]
fn test_simd_linf_norm() {
    let coeffs = vec![1, -7, 3, -4, 5];
    assert_eq!(simd_linf_norm(&coeffs), 7);
}

#[test]
fn test_simd_linf_norm_empty() {
    assert_eq!(simd_linf_norm(&[]), 0);
}

#[test]
fn test_large_add() {
    // Test with a vector larger than CHUNK to exercise both paths
    let a: Vec<i64> = (0..100).collect();
    let b: Vec<i64> = (100..200).collect();
    let r = simd_add_i64(&a, &b);
    for (i, &item) in r.iter().enumerate() {
        assert_eq!(item, (i as i64) + (100 + i as i64));
    }
}

#[test]
fn test_large_scalar_mul() {
    let coeffs: Vec<i64> = (1..=50).collect();
    let r = simd_scalar_mul_i64(&coeffs, -2);
    for (i, &v) in r.iter().enumerate() {
        assert_eq!(v, -2 * (i as i64 + 1));
    }
}
