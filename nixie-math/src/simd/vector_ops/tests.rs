//! `tests`: tests for `vector_ops`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simd_sum() {
    let values = vec![1.0, 2.0, 3.0, 4.0, 5.0];
    let sum = simd_sum(&values);
    assert_eq!(sum, 15.0);
}

#[test]
fn test_simd_dot_product() {
    let a = vec![1.0, 2.0, 3.0, 4.0];
    let b = vec![5.0, 6.0, 7.0, 8.0];
    let dot = simd_dot_product(&a, &b);
    assert_eq!(dot, 1.0 * 5.0 + 2.0 * 6.0 + 3.0 * 7.0 + 4.0 * 8.0);
}

#[test]
fn test_simd_norm_squared() {
    let values = vec![3.0, 4.0];
    let norm_sq = simd_norm_squared(&values);
    assert_eq!(norm_sq, 25.0);
}

#[test]
fn test_simd_matrix_vec_mul() {
    let matrix = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
    let vec = vec![5.0, 6.0];
    let result = simd_matrix_vec_mul(&matrix, &vec);
    assert_eq!(result, vec![17.0, 39.0]);
}

#[test]
fn test_simd_vec_add() {
    let a = vec![1.0, 2.0, 3.0];
    let b = vec![4.0, 5.0, 6.0];
    let result = simd_vec_add(&a, &b);
    assert_eq!(result, vec![5.0, 7.0, 9.0]);
}

#[test]
fn test_simd_max() {
    let values = vec![3.0, 1.0, 4.0, 1.0, 5.0];
    let max = simd_max(&values);
    assert_eq!(max, Some(5.0));
}

#[test]
fn test_simd_min() {
    let values = vec![3.0, 1.0, 4.0, 1.0, 5.0];
    let min = simd_min(&values);
    assert_eq!(min, Some(1.0));
}

#[test]
fn test_simd_reduce() {
    let values = vec![1, 2, 3, 4, 5];
    let sum = simd_reduce(&values, 0, |a, b| a + b);
    assert_eq!(sum, 15);
}
