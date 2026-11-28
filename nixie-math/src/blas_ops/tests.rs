//! `tests`: tests for `blas_ops`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> Rational64 {
    Rational64::from(n)
}

#[test]
fn test_gemm_basic() {
    let blas = RustBlas::new();

    let a = Matrix::from_rows(vec![vec![rat(1), rat(2)], vec![rat(3), rat(4)]]);
    let b = Matrix::from_rows(vec![vec![rat(5), rat(6)], vec![rat(7), rat(8)]]);

    let c = blas.gemm(&a, &b);

    // C = A * B
    // [1 2] * [5 6] = [1*5+2*7  1*6+2*8] = [19 22]
    // [3 4]   [7 8]   [3*5+4*7  3*6+4*8]   [43 50]
    assert_eq!(c.get(0, 0), rat(19));
    assert_eq!(c.get(0, 1), rat(22));
    assert_eq!(c.get(1, 0), rat(43));
    assert_eq!(c.get(1, 1), rat(50));
}

#[test]
fn test_gemm_with_transpose() {
    let blas = RustBlas::new();

    let a = Matrix::from_rows(vec![vec![rat(1), rat(3)], vec![rat(2), rat(4)]]);
    let b = Matrix::from_rows(vec![vec![rat(5), rat(7)], vec![rat(6), rat(8)]]);

    // C = A^T * B^T
    let mut c = Matrix::zeros(2, 2);
    blas.gemm_into(
        Transpose::Trans,
        Transpose::Trans,
        &rat(1),
        &a,
        &b,
        &rat(0),
        &mut c,
    );

    // A^T = [1 2]    B^T = [5 6]
    //       [3 4]          [7 8]
    // Same result as test_gemm_basic
    assert_eq!(c.get(0, 0), rat(19));
    assert_eq!(c.get(0, 1), rat(22));
    assert_eq!(c.get(1, 0), rat(43));
    assert_eq!(c.get(1, 1), rat(50));
}

#[test]
fn test_gemm_with_alpha_beta() {
    let blas = RustBlas::new();

    let a = Matrix::from_rows(vec![vec![rat(1), rat(2)], vec![rat(3), rat(4)]]);
    let b = Matrix::from_rows(vec![vec![rat(1), rat(0)], vec![rat(0), rat(1)]]);
    let mut c = Matrix::from_rows(vec![vec![rat(10), rat(20)], vec![rat(30), rat(40)]]);

    // C = 2 * A * B + 3 * C
    blas.gemm_into(
        Transpose::NoTrans,
        Transpose::NoTrans,
        &rat(2),
        &a,
        &b,
        &rat(3),
        &mut c,
    );

    // A * B = A (identity)
    // C = 2 * A + 3 * C_old
    // c[0,0] = 2*1 + 3*10 = 32
    // c[0,1] = 2*2 + 3*20 = 64
    // c[1,0] = 2*3 + 3*30 = 96
    // c[1,1] = 2*4 + 3*40 = 128
    assert_eq!(c.get(0, 0), rat(32));
    assert_eq!(c.get(0, 1), rat(64));
    assert_eq!(c.get(1, 0), rat(96));
    assert_eq!(c.get(1, 1), rat(128));
}

#[test]
fn test_gemv_basic() {
    let blas = RustBlas::new();

    let a = Matrix::from_rows(vec![vec![rat(1), rat(2)], vec![rat(3), rat(4)]]);
    let x = vec![rat(5), rat(6)];

    let y = blas.gemv(&a, &x);

    // y = A * x
    // [1 2] * [5] = [1*5+2*6] = [17]
    // [3 4]   [6]   [3*5+4*6]   [39]
    assert_eq!(y[0], rat(17));
    assert_eq!(y[1], rat(39));
}

#[test]
fn test_gemv_with_transpose() {
    let blas = RustBlas::new();

    let a = Matrix::from_rows(vec![vec![rat(1), rat(3)], vec![rat(2), rat(4)]]);
    let x = vec![rat(5), rat(6)];
    let mut y = vec![rat(0), rat(0)];

    // y = A^T * x
    blas.gemv_into(Transpose::Trans, &rat(1), &a, &x, &rat(0), &mut y);

    // A^T = [1 2]
    //       [3 4]
    // Same as test_gemv_basic
    assert_eq!(y[0], rat(17));
    assert_eq!(y[1], rat(39));
}

#[test]
fn test_trsv_lower() {
    let blas = RustBlas::new();

    // Lower triangular matrix
    let l = Matrix::from_rows(vec![
        vec![rat(2), rat(0), rat(0)],
        vec![rat(1), rat(3), rat(0)],
        vec![rat(1), rat(2), rat(4)],
    ]);

    // Solve L * x = b where b = [4, 10, 21]
    // Expected: x = [2, 2.67, 3] approximately, but let's compute exactly
    // x[0] = 4/2 = 2
    // x[1] = (10 - 1*2)/3 = 8/3
    // x[2] = (21 - 1*2 - 2*(8/3))/4 = (21 - 2 - 16/3)/4 = (57/3 - 16/3)/4 = (41/3)/4 = 41/12
    let mut b = vec![rat(4), rat(10), rat(21)];
    blas.trsv(UpLo::Lower, Transpose::NoTrans, Diag::NonUnit, &l, &mut b);

    assert_eq!(b[0], rat(2));
    assert_eq!(b[1], Rational64::new(8, 3));
    assert_eq!(b[2], Rational64::new(41, 12));
}

#[test]
fn test_trsv_upper() {
    let blas = RustBlas::new();

    // Upper triangular matrix
    let u = Matrix::from_rows(vec![
        vec![rat(2), rat(1), rat(1)],
        vec![rat(0), rat(3), rat(2)],
        vec![rat(0), rat(0), rat(4)],
    ]);

    // Solve U * x = b where b = [8, 14, 12]
    // x[2] = 12/4 = 3
    // x[1] = (14 - 2*3)/3 = 8/3
    // x[0] = (8 - 1*(8/3) - 1*3)/2 = (8 - 8/3 - 3)/2 = (24/3 - 8/3 - 9/3)/2 = (7/3)/2 = 7/6
    let mut b = vec![rat(8), rat(14), rat(12)];
    blas.trsv(UpLo::Upper, Transpose::NoTrans, Diag::NonUnit, &u, &mut b);

    assert_eq!(b[2], rat(3));
    assert_eq!(b[1], Rational64::new(8, 3));
    assert_eq!(b[0], Rational64::new(7, 6));
}

#[test]
fn test_trsv_unit_diagonal() {
    let blas = RustBlas::new();

    // Lower triangular with unit diagonal (diagonal values ignored)
    let l = Matrix::from_rows(vec![
        vec![rat(999), rat(0)], // 999 should be ignored
        vec![rat(2), rat(888)], // 888 should be ignored
    ]);

    // Solve L * x = b where L has unit diagonal
    // x[0] = b[0] = 4
    // x[1] = b[1] - 2*x[0] = 10 - 8 = 2
    let mut b = vec![rat(4), rat(10)];
    blas.trsv(UpLo::Lower, Transpose::NoTrans, Diag::Unit, &l, &mut b);

    assert_eq!(b[0], rat(4));
    assert_eq!(b[1], rat(2));
}

#[test]
fn test_trsm_left_lower() {
    let blas = RustBlas::new();

    // Lower triangular matrix
    let l = Matrix::from_rows(vec![vec![rat(2), rat(0)], vec![rat(1), rat(3)]]);

    // Solve L * X = B
    let mut b = Matrix::from_rows(vec![vec![rat(4), rat(6)], vec![rat(7), rat(12)]]);

    blas.trsm(
        Side::Left,
        UpLo::Lower,
        Transpose::NoTrans,
        Diag::NonUnit,
        &rat(1),
        &l,
        &mut b,
    );

    // Column 0: L * x = [4, 7]^T
    // x[0] = 4/2 = 2
    // x[1] = (7 - 1*2)/3 = 5/3
    assert_eq!(b.get(0, 0), rat(2));
    assert_eq!(b.get(1, 0), Rational64::new(5, 3));

    // Column 1: L * x = [6, 12]^T
    // x[0] = 6/2 = 3
    // x[1] = (12 - 1*3)/3 = 3
    assert_eq!(b.get(0, 1), rat(3));
    assert_eq!(b.get(1, 1), rat(3));
}

#[test]
fn test_config_thresholds() {
    let config = BlasConfig::new(100, 50, 25);
    let blas = RustBlas::with_config(config);

    // Test threshold checks
    assert!(!blas.should_use_blas_gemm(3, 3, 3)); // 27 < 100
    assert!(blas.should_use_blas_gemm(5, 5, 5)); // 125 >= 100

    assert!(!blas.should_use_blas_gemv(5, 5)); // 25 < 50
    assert!(blas.should_use_blas_gemv(8, 8)); // 64 >= 50

    assert!(!blas.should_use_blas_trsm(4, 4)); // 16 < 25
    assert!(blas.should_use_blas_trsm(5, 5)); // 25 >= 25
}

#[test]
fn test_config_presets() {
    let small = BlasConfig::small_matrix();
    assert_eq!(small.gemm_threshold, usize::MAX);

    let large = BlasConfig::large_matrix();
    assert_eq!(large.gemm_threshold, 0);
}

#[test]
fn test_identity_multiplication() {
    let blas = RustBlas::new();

    let a = Matrix::from_rows(vec![
        vec![rat(1), rat(2), rat(3)],
        vec![rat(4), rat(5), rat(6)],
        vec![rat(7), rat(8), rat(9)],
    ]);
    let i = Matrix::identity(3);

    // A * I = A
    let result = blas.gemm(&a, &i);
    for row in 0..3 {
        for col in 0..3 {
            assert_eq!(result.get(row, col), a.get(row, col));
        }
    }

    // I * A = A
    let result2 = blas.gemm(&i, &a);
    for row in 0..3 {
        for col in 0..3 {
            assert_eq!(result2.get(row, col), a.get(row, col));
        }
    }
}

#[test]
fn test_gemm_non_square() {
    let blas = RustBlas::new();

    // 2x3 * 3x2 = 2x2
    let a = Matrix::from_rows(vec![
        vec![rat(1), rat(2), rat(3)],
        vec![rat(4), rat(5), rat(6)],
    ]);
    let b = Matrix::from_rows(vec![
        vec![rat(7), rat(8)],
        vec![rat(9), rat(10)],
        vec![rat(11), rat(12)],
    ]);

    let c = blas.gemm(&a, &b);

    assert_eq!(c.nrows(), 2);
    assert_eq!(c.ncols(), 2);

    // c[0,0] = 1*7 + 2*9 + 3*11 = 7 + 18 + 33 = 58
    // c[0,1] = 1*8 + 2*10 + 3*12 = 8 + 20 + 36 = 64
    // c[1,0] = 4*7 + 5*9 + 6*11 = 28 + 45 + 66 = 139
    // c[1,1] = 4*8 + 5*10 + 6*12 = 32 + 50 + 72 = 154
    assert_eq!(c.get(0, 0), rat(58));
    assert_eq!(c.get(0, 1), rat(64));
    assert_eq!(c.get(1, 0), rat(139));
    assert_eq!(c.get(1, 1), rat(154));
}

#[test]
fn test_get_blas_functions() {
    let blas1 = get_blas();
    assert_eq!(
        blas1.config().gemm_threshold,
        BlasConfig::default().gemm_threshold
    );

    let config = BlasConfig::small_matrix();
    let blas2 = get_blas_with_config(config);
    assert_eq!(blas2.config().gemm_threshold, usize::MAX);
}
