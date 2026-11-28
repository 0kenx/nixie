//! `tests`: tests for `matrix_simd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_transpose() {
    let matrix = vec![vec![1, 2, 3], vec![4, 5, 6]];

    let transposed = transpose(&matrix);

    assert_eq!(transposed.len(), 3);
    assert_eq!(transposed[0], vec![1, 4]);
    assert_eq!(transposed[1], vec![2, 5]);
    assert_eq!(transposed[2], vec![3, 6]);
}

#[test]
fn test_matrix_vec_mul() {
    let matrix = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
    let vec = vec![2.0, 3.0];

    let result = simd_matrix_vec_mul(&matrix, &vec);

    assert_eq!(result.len(), 2);
    assert!((result[0] - 8.0).abs() < 1e-10);
    assert!((result[1] - 18.0).abs() < 1e-10);
}

#[test]
fn test_matrix_mul() {
    let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
    let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

    let result = simd_matrix_mul(&a, &b);

    assert_eq!(result.len(), 2);
    assert!((result[0][0] - 19.0).abs() < 1e-10);
    assert!((result[0][1] - 22.0).abs() < 1e-10);
    assert!((result[1][0] - 43.0).abs() < 1e-10);
    assert!((result[1][1] - 50.0).abs() < 1e-10);
}

#[test]
fn test_lu_decomposition() {
    let matrix = vec![vec![4.0, 3.0], vec![6.0, 3.0]];

    let (l, u, _perm) = simd_lu_decomposition(&matrix).expect("LU decomposition failed");

    assert_eq!(l.len(), 2);
    assert_eq!(u.len(), 2);
}

#[test]
fn test_determinant() {
    let matrix = vec![vec![1.0, 2.0], vec![3.0, 4.0]];

    let det = simd_determinant(&matrix).expect("determinant computation failed");

    assert!((det - (-2.0)).abs() < 1e-10);
}
