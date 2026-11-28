//! `tests`: tests for `blas`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

const EPSILON: f64 = 1e-10;

fn approx_eq(a: f64, b: f64) -> bool {
    (a - b).abs() < EPSILON
}

fn approx_eq_vec(a: &[f64], b: &[f64]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(&ai, &bi)| approx_eq(ai, bi))
}

// ======== Level 1 BLAS Tests ========

#[test]
fn test_ddot() {
    let x = vec![1.0, 2.0, 3.0, 4.0];
    let y = vec![5.0, 6.0, 7.0, 8.0];
    let result = ddot(&x, &y);
    assert!(approx_eq(result, 70.0)); // 5 + 12 + 21 + 32
}

#[test]
fn test_ddot_empty() {
    let x: Vec<f64> = vec![];
    let y: Vec<f64> = vec![];
    assert!(approx_eq(ddot(&x, &y), 0.0));
}

#[test]
fn test_dnrm2() {
    let x = vec![3.0, 4.0];
    assert!(approx_eq(dnrm2(&x), 5.0));
}

#[test]
fn test_dnrm2_large_values() {
    // Test numerical stability with large values
    let scale = 1e150;
    let x = vec![3.0 * scale, 4.0 * scale];
    assert!(approx_eq(dnrm2(&x), 5.0 * scale));
}

#[test]
fn test_dnrm2_small_values() {
    // Test numerical stability with small values
    let scale = 1e-150;
    let x = vec![3.0 * scale, 4.0 * scale];
    assert!(approx_eq(dnrm2(&x), 5.0 * scale));
}

#[test]
fn test_dscal() {
    let mut x = vec![1.0, 2.0, 3.0, 4.0, 5.0];
    dscal(2.0, &mut x);
    assert!(approx_eq_vec(&x, &[2.0, 4.0, 6.0, 8.0, 10.0]));
}

#[test]
fn test_dscal_zero() {
    let mut x = vec![1.0, 2.0, 3.0];
    dscal(0.0, &mut x);
    assert!(approx_eq_vec(&x, &[0.0, 0.0, 0.0]));
}

#[test]
fn test_dscal_one() {
    let mut x = vec![1.0, 2.0, 3.0];
    let original = x.clone();
    dscal(1.0, &mut x);
    assert!(approx_eq_vec(&x, &original));
}

#[test]
fn test_daxpy() {
    let x = vec![1.0, 2.0, 3.0, 4.0, 5.0];
    let mut y = vec![10.0, 20.0, 30.0, 40.0, 50.0];
    daxpy(2.0, &x, &mut y);
    assert!(approx_eq_vec(&y, &[12.0, 24.0, 36.0, 48.0, 60.0]));
}

#[test]
fn test_daxpy_zero_alpha() {
    let x = vec![1.0, 2.0, 3.0];
    let mut y = vec![10.0, 20.0, 30.0];
    let original_y = y.clone();
    daxpy(0.0, &x, &mut y);
    assert!(approx_eq_vec(&y, &original_y));
}

#[test]
fn test_dcopy() {
    let x = vec![1.0, 2.0, 3.0];
    let mut y = vec![0.0, 0.0, 0.0];
    dcopy(&x, &mut y);
    assert!(approx_eq_vec(&y, &x));
}

#[test]
fn test_dswap() {
    let mut x = vec![1.0, 2.0, 3.0];
    let mut y = vec![4.0, 5.0, 6.0];
    dswap(&mut x, &mut y);
    assert!(approx_eq_vec(&x, &[4.0, 5.0, 6.0]));
    assert!(approx_eq_vec(&y, &[1.0, 2.0, 3.0]));
}

#[test]
fn test_idamax() {
    let x = vec![1.0, -5.0, 3.0, -2.0];
    assert_eq!(idamax(&x), 1);
}

#[test]
fn test_idamax_empty() {
    let x: Vec<f64> = vec![];
    assert_eq!(idamax(&x), 0);
}

#[test]
fn test_dasum() {
    let x = vec![1.0, -2.0, 3.0, -4.0, 5.0];
    assert!(approx_eq(dasum(&x), 15.0));
}

// ======== Level 2 BLAS Tests ========

#[test]
fn test_dgemv_notrans() {
    // A = [[1, 2], [3, 4]], x = [5, 6]
    // y = A * x = [1*5+2*6, 3*5+4*6] = [17, 39]
    let a = vec![1.0, 2.0, 3.0, 4.0];
    let x = vec![5.0, 6.0];
    let mut y = vec![0.0, 0.0];
    dgemv(Transpose::NoTrans, 2, 2, 1.0, &a, &x, 0.0, &mut y);
    assert!(approx_eq_vec(&y, &[17.0, 39.0]));
}

#[test]
fn test_dgemv_trans() {
    // A = [[1, 2], [3, 4]], x = [5, 6]
    // y = A^T * x = [1*5+3*6, 2*5+4*6] = [23, 34]
    let a = vec![1.0, 2.0, 3.0, 4.0];
    let x = vec![5.0, 6.0];
    let mut y = vec![0.0, 0.0];
    dgemv(Transpose::Trans, 2, 2, 1.0, &a, &x, 0.0, &mut y);
    assert!(approx_eq_vec(&y, &[23.0, 34.0]));
}

#[test]
fn test_dgemv_with_beta() {
    let a = vec![1.0, 2.0, 3.0, 4.0];
    let x = vec![1.0, 1.0];
    let mut y = vec![10.0, 10.0];
    // y = 2 * A * x + 3 * y = 2 * [3, 7] + 3 * [10, 10] = [36, 44]
    dgemv(Transpose::NoTrans, 2, 2, 2.0, &a, &x, 3.0, &mut y);
    assert!(approx_eq_vec(&y, &[36.0, 44.0]));
}

#[test]
fn test_dtrsv_lower() {
    // L = [[2, 0], [1, 3]]
    // Solve L * x = [4, 5]
    // x[0] = 4/2 = 2
    // x[1] = (5 - 1*2)/3 = 1
    let l = vec![2.0, 0.0, 1.0, 3.0];
    let mut b = vec![4.0, 5.0];
    dtrsv(
        UpLo::Lower,
        Transpose::NoTrans,
        Diag::NonUnit,
        2,
        &l,
        &mut b,
    );
    assert!(approx_eq_vec(&b, &[2.0, 1.0]));
}

#[test]
fn test_dtrsv_upper() {
    // U = [[2, 1], [0, 3]]
    // Solve U * x = [5, 6]
    // x[1] = 6/3 = 2
    // x[0] = (5 - 1*2)/2 = 1.5
    let u = vec![2.0, 1.0, 0.0, 3.0];
    let mut b = vec![5.0, 6.0];
    dtrsv(
        UpLo::Upper,
        Transpose::NoTrans,
        Diag::NonUnit,
        2,
        &u,
        &mut b,
    );
    assert!(approx_eq_vec(&b, &[1.5, 2.0]));
}

#[test]
fn test_dtrsv_unit_diagonal() {
    // L = [[1, 0], [2, 1]] (unit diagonal)
    // Solve L * x = [3, 8]
    // x[0] = 3
    // x[1] = 8 - 2*3 = 2
    let l = vec![1.0, 0.0, 2.0, 1.0];
    let mut b = vec![3.0, 8.0];
    dtrsv(UpLo::Lower, Transpose::NoTrans, Diag::Unit, 2, &l, &mut b);
    assert!(approx_eq_vec(&b, &[3.0, 2.0]));
}

// ======== Level 3 BLAS Tests ========

#[test]
fn test_dgemm_basic() {
    // A = [[1, 2], [3, 4]], B = [[5, 6], [7, 8]]
    // C = A * B = [[19, 22], [43, 50]]
    let a = vec![1.0, 2.0, 3.0, 4.0];
    let b = vec![5.0, 6.0, 7.0, 8.0];
    let mut c = vec![0.0; 4];
    dgemm(
        Transpose::NoTrans,
        Transpose::NoTrans,
        2,
        2,
        2,
        1.0,
        &a,
        &b,
        0.0,
        &mut c,
    );
    assert!(approx_eq_vec(&c, &[19.0, 22.0, 43.0, 50.0]));
}

#[test]
fn test_dgemm_with_transpose_a() {
    // A = [[1, 3], [2, 4]] (will be transposed to [[1, 2], [3, 4]])
    // B = [[5, 6], [7, 8]]
    // C = A^T * B = [[19, 22], [43, 50]]
    let a = vec![1.0, 3.0, 2.0, 4.0];
    let b = vec![5.0, 6.0, 7.0, 8.0];
    let mut c = vec![0.0; 4];
    dgemm(
        Transpose::Trans,
        Transpose::NoTrans,
        2,
        2,
        2,
        1.0,
        &a,
        &b,
        0.0,
        &mut c,
    );
    assert!(approx_eq_vec(&c, &[19.0, 22.0, 43.0, 50.0]));
}

#[test]
fn test_dgemm_with_transpose_b() {
    // A = [[1, 2], [3, 4]]
    // B = [[5, 7], [6, 8]] (will be transposed to [[5, 6], [7, 8]])
    // C = A * B^T = [[19, 22], [43, 50]]
    let a = vec![1.0, 2.0, 3.0, 4.0];
    let b = vec![5.0, 7.0, 6.0, 8.0];
    let mut c = vec![0.0; 4];
    dgemm(
        Transpose::NoTrans,
        Transpose::Trans,
        2,
        2,
        2,
        1.0,
        &a,
        &b,
        0.0,
        &mut c,
    );
    assert!(approx_eq_vec(&c, &[19.0, 22.0, 43.0, 50.0]));
}

#[test]
fn test_dgemm_with_alpha_beta() {
    let a = vec![1.0, 0.0, 0.0, 1.0]; // Identity
    let b = vec![1.0, 2.0, 3.0, 4.0];
    let mut c = vec![10.0, 20.0, 30.0, 40.0];
    // C = 2 * I * B + 3 * C = 2 * B + 3 * C
    // = [2*1+3*10, 2*2+3*20, 2*3+3*30, 2*4+3*40] = [32, 64, 96, 128]
    dgemm(
        Transpose::NoTrans,
        Transpose::NoTrans,
        2,
        2,
        2,
        2.0,
        &a,
        &b,
        3.0,
        &mut c,
    );
    assert!(approx_eq_vec(&c, &[32.0, 64.0, 96.0, 128.0]));
}

#[test]
fn test_dgemm_non_square() {
    // A = [[1, 2, 3], [4, 5, 6]] (2x3)
    // B = [[7, 8], [9, 10], [11, 12]] (3x2)
    // C = A * B (2x2)
    let a = vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    let b = vec![7.0, 8.0, 9.0, 10.0, 11.0, 12.0];
    let mut c = vec![0.0; 4];
    dgemm(
        Transpose::NoTrans,
        Transpose::NoTrans,
        2,
        2,
        3,
        1.0,
        &a,
        &b,
        0.0,
        &mut c,
    );
    // c[0,0] = 1*7 + 2*9 + 3*11 = 58
    // c[0,1] = 1*8 + 2*10 + 3*12 = 64
    // c[1,0] = 4*7 + 5*9 + 6*11 = 139
    // c[1,1] = 4*8 + 5*10 + 6*12 = 154
    assert!(approx_eq_vec(&c, &[58.0, 64.0, 139.0, 154.0]));
}

#[test]
fn test_dtrsm_left_lower() {
    // L = [[2, 0], [1, 3]]
    // Solve L * X = [[4, 6], [5, 9]]
    // Column 0: [4, 5] -> [2, 1]
    // Column 1: [6, 9] -> [3, 2]
    let l = vec![2.0, 0.0, 1.0, 3.0];
    let mut b = vec![4.0, 6.0, 5.0, 9.0];
    dtrsm(
        Side::Left,
        UpLo::Lower,
        Transpose::NoTrans,
        Diag::NonUnit,
        2,
        2,
        1.0,
        &l,
        &mut b,
    );
    assert!(approx_eq_vec(&b, &[2.0, 3.0, 1.0, 2.0]));
}

#[test]
fn test_dtrsm_with_alpha() {
    // L = [[2, 0], [1, 3]]
    // Solve L * X = 2 * [[4, 6], [5, 9]] = [[8, 12], [10, 18]]
    let l = vec![2.0, 0.0, 1.0, 3.0];
    let mut b = vec![4.0, 6.0, 5.0, 9.0];
    dtrsm(
        Side::Left,
        UpLo::Lower,
        Transpose::NoTrans,
        Diag::NonUnit,
        2,
        2,
        2.0,
        &l,
        &mut b,
    );
    assert!(approx_eq_vec(&b, &[4.0, 6.0, 2.0, 4.0]));
}

// ======== LP Integration Tests ========

#[test]
fn test_blas_lp_config() {
    let config = BlasLPConfig::default();
    assert_eq!(config.block_size, BLOCK_SIZE);
    assert!(config.zero_tolerance > 0.0);
    assert!(config.use_pivoting);
}

#[test]
fn test_solve_basis_simple() {
    // B = [[2, 1], [1, 3]]
    // Solve B * x = [5, 7]
    // Expected: x = [8/5, 9/5] = [1.6, 1.8]
    let b = vec![2.0, 1.0, 1.0, 3.0];
    let mut rhs = vec![5.0, 7.0];
    let config = BlasLPConfig::default();
    let success = solve_basis(&b, 2, &mut rhs, &config);
    assert!(success);
    assert!(approx_eq(rhs[0], 1.6));
    assert!(approx_eq(rhs[1], 1.8));
}

#[test]
fn test_identity_operations() {
    // Test that I * x = x
    // Identity matrix in column-major order (BLAS convention)
    let i = vec![1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 1.0];
    let x = vec![1.0, 2.0, 3.0];
    let mut y = vec![0.0, 0.0, 0.0];
    dgemv(Transpose::NoTrans, 3, 3, 1.0, &i, &x, 0.0, &mut y);
    assert!(approx_eq_vec(&y, &x));
}

#[test]
fn test_large_matrix_blocked() {
    // Test blocked GEMM with a matrix larger than block size
    let n = 100;
    let a: Vec<f64> = (0..n * n).map(|i| (i % 7) as f64).collect();
    let b: Vec<f64> = (0..n * n).map(|i| ((i + 3) % 5) as f64).collect();
    let mut c = vec![0.0; n * n];

    dgemm(
        Transpose::NoTrans,
        Transpose::NoTrans,
        n,
        n,
        n,
        1.0,
        &a,
        &b,
        0.0,
        &mut c,
    );

    // Verify one element manually
    let mut expected = 0.0;
    for k in 0..n {
        expected += a[k] * b[k * n];
    }
    assert!(approx_eq(c[0], expected));
}
