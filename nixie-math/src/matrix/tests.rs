//! `tests`: tests for `matrix`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_matrix_zeros() {
    let m = Matrix::zeros(2, 3);
    assert_eq!(m.nrows(), 2);
    assert_eq!(m.ncols(), 3);
    assert_eq!(m.get(0, 0), Rational64::from(0));
    assert_eq!(m.get(1, 2), Rational64::from(0));
}

#[test]
fn test_matrix_identity() {
    let m = Matrix::identity(3);
    assert_eq!(m.get(0, 0), Rational64::from(1));
    assert_eq!(m.get(1, 1), Rational64::from(1));
    assert_eq!(m.get(2, 2), Rational64::from(1));
    assert_eq!(m.get(0, 1), Rational64::from(0));
    assert_eq!(m.get(1, 2), Rational64::from(0));
}

#[test]
fn test_matrix_from_rows() {
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);
    assert_eq!(m.get(0, 0), Rational64::from(1));
    assert_eq!(m.get(0, 1), Rational64::from(2));
    assert_eq!(m.get(1, 0), Rational64::from(3));
    assert_eq!(m.get(1, 1), Rational64::from(4));
}

#[test]
fn test_matrix_swap_rows() {
    let mut m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);
    m.swap_rows(0, 1);
    assert_eq!(m.get(0, 0), Rational64::from(3));
    assert_eq!(m.get(0, 1), Rational64::from(4));
    assert_eq!(m.get(1, 0), Rational64::from(1));
    assert_eq!(m.get(1, 1), Rational64::from(2));
}

#[test]
fn test_matrix_add_row_multiple() {
    let mut m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);
    m.add_row_multiple(1, 0, Rational64::from(2));
    assert_eq!(m.get(0, 0), Rational64::from(1));
    assert_eq!(m.get(0, 1), Rational64::from(2));
    assert_eq!(m.get(1, 0), Rational64::from(5)); // 3 + 2*1
    assert_eq!(m.get(1, 1), Rational64::from(8)); // 4 + 2*2
}

#[test]
fn test_matrix_mul_vec() {
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);
    let v = vec![Rational64::from(5), Rational64::from(6)];
    let result = m.mul_vec(&v);
    assert_eq!(result[0], Rational64::from(17)); // 1*5 + 2*6
    assert_eq!(result[1], Rational64::from(39)); // 3*5 + 4*6
}

#[test]
fn test_matrix_mul() {
    let a = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);
    let b = Matrix::from_rows(vec![
        vec![Rational64::from(5), Rational64::from(6)],
        vec![Rational64::from(7), Rational64::from(8)],
    ]);
    let c = a.mul(&b);
    assert_eq!(c.get(0, 0), Rational64::from(19)); // 1*5 + 2*7
    assert_eq!(c.get(0, 1), Rational64::from(22)); // 1*6 + 2*8
    assert_eq!(c.get(1, 0), Rational64::from(43)); // 3*5 + 4*7
    assert_eq!(c.get(1, 1), Rational64::from(50)); // 3*6 + 4*8
}

#[test]
fn test_matrix_transpose() {
    let m = Matrix::from_rows(vec![
        vec![
            Rational64::from(1),
            Rational64::from(2),
            Rational64::from(3),
        ],
        vec![
            Rational64::from(4),
            Rational64::from(5),
            Rational64::from(6),
        ],
    ]);
    let t = m.transpose();
    assert_eq!(t.nrows(), 3);
    assert_eq!(t.ncols(), 2);
    assert_eq!(t.get(0, 0), Rational64::from(1));
    assert_eq!(t.get(1, 0), Rational64::from(2));
    assert_eq!(t.get(2, 0), Rational64::from(3));
    assert_eq!(t.get(0, 1), Rational64::from(4));
    assert_eq!(t.get(1, 1), Rational64::from(5));
    assert_eq!(t.get(2, 1), Rational64::from(6));
}

#[test]
fn test_gaussian_elimination() {
    let m = Matrix::from_rows(vec![
        vec![
            Rational64::from(2),
            Rational64::from(1),
            Rational64::from(-1),
        ],
        vec![
            Rational64::from(-3),
            Rational64::from(-1),
            Rational64::from(2),
        ],
        vec![
            Rational64::from(-2),
            Rational64::from(1),
            Rational64::from(2),
        ],
    ]);
    let (ref_form, rank) = m.gaussian_elimination();
    assert_eq!(rank, 3);
    // Check that it's in row echelon form (upper triangular)
    assert_ne!(ref_form.get(0, 0), Rational64::from(0));
    assert_eq!(ref_form.get(1, 0), Rational64::from(0));
    assert_eq!(ref_form.get(2, 0), Rational64::from(0));
}

#[test]
fn test_solve_linear_system() {
    // Solve: 2x + y - z = 8
    //       -3x - y + 2z = -11
    //       -2x + y + 2z = -3
    let a = Matrix::from_rows(vec![
        vec![
            Rational64::from(2),
            Rational64::from(1),
            Rational64::from(-1),
        ],
        vec![
            Rational64::from(-3),
            Rational64::from(-1),
            Rational64::from(2),
        ],
        vec![
            Rational64::from(-2),
            Rational64::from(1),
            Rational64::from(2),
        ],
    ]);
    let b = vec![
        Rational64::from(8),
        Rational64::from(-11),
        Rational64::from(-3),
    ];
    let x = a.solve(&b).expect("test operation should succeed");
    assert_eq!(x[0], Rational64::from(2));
    assert_eq!(x[1], Rational64::from(3));
    assert_eq!(x[2], Rational64::from(-1));
}

#[test]
fn test_lu_decomposition() {
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(4), Rational64::from(3)],
        vec![Rational64::from(6), Rational64::from(3)],
    ]);
    let (l, u, _p) = m.lu_decomposition().expect("test operation should succeed");

    // L should be lower triangular with ones on diagonal
    assert_eq!(l.get(0, 0), Rational64::from(1));
    assert_eq!(l.get(1, 1), Rational64::from(1));
    assert_eq!(l.get(0, 1), Rational64::from(0));

    // U should be upper triangular
    assert_eq!(u.get(1, 0), Rational64::from(0));
}

#[test]
fn test_determinant() {
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);
    let det = m.determinant().expect("test operation should succeed");
    assert_eq!(det, Rational64::from(-2)); // 1*4 - 2*3 = -2
}

#[test]
fn test_determinant_3x3() {
    let m = Matrix::from_rows(vec![
        vec![
            Rational64::from(6),
            Rational64::from(1),
            Rational64::from(1),
        ],
        vec![
            Rational64::from(4),
            Rational64::from(-2),
            Rational64::from(5),
        ],
        vec![
            Rational64::from(2),
            Rational64::from(8),
            Rational64::from(7),
        ],
    ]);
    let det = m.determinant().expect("test operation should succeed");
    assert_eq!(det, Rational64::from(-306));
}

#[test]
fn test_sparse_matrix_identity() {
    let m = SparseMatrix::identity(3);
    assert_eq!(m.nrows(), 3);
    assert_eq!(m.ncols(), 3);
    assert_eq!(m.nnz(), 3);
    assert_eq!(m.get(0, 0), Rational64::from(1));
    assert_eq!(m.get(1, 1), Rational64::from(1));
    assert_eq!(m.get(2, 2), Rational64::from(1));
    assert_eq!(m.get(0, 1), Rational64::from(0));
    assert_eq!(m.get(1, 2), Rational64::from(0));
}

#[test]
fn test_sparse_from_dense() {
    let dense = Matrix::from_rows(vec![
        vec![
            Rational64::from(1),
            Rational64::from(0),
            Rational64::from(2),
        ],
        vec![
            Rational64::from(0),
            Rational64::from(3),
            Rational64::from(0),
        ],
        vec![
            Rational64::from(4),
            Rational64::from(0),
            Rational64::from(5),
        ],
    ]);
    let sparse = SparseMatrix::from_dense(&dense);
    assert_eq!(sparse.nnz(), 5); // Five non-zero elements
    assert_eq!(sparse.get(0, 0), Rational64::from(1));
    assert_eq!(sparse.get(0, 2), Rational64::from(2));
    assert_eq!(sparse.get(1, 1), Rational64::from(3));
    assert_eq!(sparse.get(2, 0), Rational64::from(4));
    assert_eq!(sparse.get(2, 2), Rational64::from(5));
    assert_eq!(sparse.get(0, 1), Rational64::from(0));
}

#[test]
fn test_sparse_to_dense() {
    let sparse = SparseMatrix::identity(3);
    let dense = sparse.to_dense();
    assert_eq!(dense.get(0, 0), Rational64::from(1));
    assert_eq!(dense.get(1, 1), Rational64::from(1));
    assert_eq!(dense.get(2, 2), Rational64::from(1));
    assert_eq!(dense.get(0, 1), Rational64::from(0));
}

#[test]
fn test_sparse_mul_vec() {
    let dense = Matrix::from_rows(vec![
        vec![
            Rational64::from(1),
            Rational64::from(0),
            Rational64::from(2),
        ],
        vec![
            Rational64::from(0),
            Rational64::from(3),
            Rational64::from(0),
        ],
    ]);
    let sparse = SparseMatrix::from_dense(&dense);
    let v = vec![
        Rational64::from(1),
        Rational64::from(2),
        Rational64::from(3),
    ];
    let result = sparse.mul_vec(&v);
    assert_eq!(result[0], Rational64::from(7)); // 1*1 + 0*2 + 2*3 = 7
    assert_eq!(result[1], Rational64::from(6)); // 0*1 + 3*2 + 0*3 = 6
}

#[test]
fn test_sparse_transpose() {
    let dense = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
        vec![Rational64::from(5), Rational64::from(6)],
    ]);
    let sparse = SparseMatrix::from_dense(&dense);
    let transposed = sparse.transpose();
    assert_eq!(transposed.nrows(), 2);
    assert_eq!(transposed.ncols(), 3);
    assert_eq!(transposed.get(0, 0), Rational64::from(1));
    assert_eq!(transposed.get(0, 1), Rational64::from(3));
    assert_eq!(transposed.get(0, 2), Rational64::from(5));
    assert_eq!(transposed.get(1, 0), Rational64::from(2));
    assert_eq!(transposed.get(1, 1), Rational64::from(4));
    assert_eq!(transposed.get(1, 2), Rational64::from(6));
}

#[test]
fn test_sparse_mul() {
    let a_dense = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);
    let b_dense = Matrix::from_rows(vec![
        vec![Rational64::from(5), Rational64::from(6)],
        vec![Rational64::from(7), Rational64::from(8)],
    ]);
    let a = SparseMatrix::from_dense(&a_dense);
    let b = SparseMatrix::from_dense(&b_dense);
    let c = a.mul(&b);
    let c_dense = c.to_dense();
    assert_eq!(c_dense.get(0, 0), Rational64::from(19)); // 1*5 + 2*7
    assert_eq!(c_dense.get(0, 1), Rational64::from(22)); // 1*6 + 2*8
    assert_eq!(c_dense.get(1, 0), Rational64::from(43)); // 3*5 + 4*7
    assert_eq!(c_dense.get(1, 1), Rational64::from(50)); // 3*6 + 4*8
}

#[test]
fn test_qr_decomposition_simple() {
    // Test QR decomposition with a simple 2x2 matrix
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(1)],
        vec![Rational64::from(0), Rational64::from(1)],
    ]);

    let (q, r) = m.qr_decomposition().expect("test operation should succeed");

    // Verify QR = A by multiplying Q and R
    let reconstructed = q.mul(&r);

    // Check that reconstructed matrix equals original
    for i in 0..m.nrows() {
        for j in 0..m.ncols() {
            assert_eq!(
                m.get(i, j),
                reconstructed.get(i, j),
                "QR reconstruction failed at ({}, {})",
                i,
                j
            );
        }
    }
}

#[test]
fn test_qr_decomposition_3x2() {
    // Test with a tall matrix (m > n)
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(0)],
        vec![Rational64::from(1), Rational64::from(1)],
        vec![Rational64::from(0), Rational64::from(1)],
    ]);

    let (q, r) = m.qr_decomposition().expect("test operation should succeed");

    // Verify dimensions
    assert_eq!(q.nrows(), 3);
    assert_eq!(q.ncols(), 2);
    assert_eq!(r.nrows(), 2);
    assert_eq!(r.ncols(), 2);

    // Verify QR = A
    let reconstructed = q.mul(&r);
    for i in 0..m.nrows() {
        for j in 0..m.ncols() {
            assert_eq!(m.get(i, j), reconstructed.get(i, j));
        }
    }
}

#[test]
fn test_cholesky_decomposition_simple() {
    // Test with a simple 2x2 positive definite matrix
    // A = [[4, 2],
    //      [2, 3]]
    // L = [[2, 0],
    //      [1, sqrt(2)]]
    // But sqrt(2) is not rational, so this matrix won't decompose exactly

    // Instead, use a matrix with rational square roots
    // A = [[4, 2],
    //      [2, 2]]
    // L = [[2, 0],
    //      [1, 1]]
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(4), Rational64::from(2)],
        vec![Rational64::from(2), Rational64::from(2)],
    ]);

    let l = m
        .cholesky_decomposition()
        .expect("test operation should succeed");

    // Verify L * L^T = A
    let lt = l.transpose();
    let reconstructed = l.mul(&lt);

    for i in 0..m.nrows() {
        for j in 0..m.ncols() {
            assert_eq!(m.get(i, j), reconstructed.get(i, j));
        }
    }

    // Verify L is lower triangular
    assert_eq!(l.get(0, 1), Rational64::from(0));
}

#[test]
fn test_cholesky_decomposition_identity() {
    // Identity matrix should have Cholesky decomposition = identity
    let m = Matrix::identity(3);
    let l = m
        .cholesky_decomposition()
        .expect("test operation should succeed");

    for i in 0..3 {
        for j in 0..3 {
            assert_eq!(l.get(i, j), m.get(i, j));
        }
    }
}

#[test]
fn test_cholesky_decomposition_3x3() {
    // Test with a 3x3 positive definite matrix
    // A = [[9, 3, 3],
    //      [3, 5, 1],
    //      [3, 1, 5]]
    // This has a rational Cholesky decomposition
    let m = Matrix::from_rows(vec![
        vec![
            Rational64::from(9),
            Rational64::from(3),
            Rational64::from(3),
        ],
        vec![
            Rational64::from(3),
            Rational64::from(5),
            Rational64::from(1),
        ],
        vec![
            Rational64::from(3),
            Rational64::from(1),
            Rational64::from(5),
        ],
    ]);

    let l = m
        .cholesky_decomposition()
        .expect("test operation should succeed");

    // Verify L * L^T = A
    let lt = l.transpose();
    let reconstructed = l.mul(&lt);

    for i in 0..m.nrows() {
        for j in 0..m.ncols() {
            assert_eq!(
                m.get(i, j),
                reconstructed.get(i, j),
                "Cholesky reconstruction failed at ({}, {})",
                i,
                j
            );
        }
    }

    // Verify L is lower triangular
    for i in 0..3 {
        for j in i + 1..3 {
            assert_eq!(l.get(i, j), Rational64::from(0));
        }
    }
}

#[test]
fn test_cholesky_decomposition_not_symmetric() {
    // Non-symmetric matrix should fail
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(4), Rational64::from(1)],
        vec![Rational64::from(2), Rational64::from(3)],
    ]);

    assert!(m.cholesky_decomposition().is_none());
}

#[test]
fn test_cholesky_decomposition_not_positive_definite() {
    // Symmetric but not positive definite matrix should fail
    let m = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(2), Rational64::from(1)],
    ]);

    // This matrix has eigenvalues 3 and -1, so it's not positive definite
    assert!(m.cholesky_decomposition().is_none());
}

#[test]
fn test_rational_sqrt_perfect_squares() {
    assert_eq!(
        rational_sqrt(Rational64::from(0)),
        Some(Rational64::from(0))
    );
    assert_eq!(
        rational_sqrt(Rational64::from(1)),
        Some(Rational64::from(1))
    );
    assert_eq!(
        rational_sqrt(Rational64::from(4)),
        Some(Rational64::from(2))
    );
    assert_eq!(
        rational_sqrt(Rational64::from(9)),
        Some(Rational64::from(3))
    );
    assert_eq!(
        rational_sqrt(Rational64::from(16)),
        Some(Rational64::from(4))
    );
    assert_eq!(
        rational_sqrt(Rational64::from(25)),
        Some(Rational64::from(5))
    );

    // Test rational perfect squares
    assert_eq!(
        rational_sqrt(Rational64::new(1, 4)),
        Some(Rational64::new(1, 2))
    );
    assert_eq!(
        rational_sqrt(Rational64::new(9, 16)),
        Some(Rational64::new(3, 4))
    );
}

#[test]
fn test_rational_sqrt_not_perfect_squares() {
    assert!(rational_sqrt(Rational64::from(2)).is_none());
    assert!(rational_sqrt(Rational64::from(3)).is_none());
    assert!(rational_sqrt(Rational64::from(5)).is_none());
    assert!(rational_sqrt(Rational64::new(1, 2)).is_none());
    assert!(rational_sqrt(Rational64::new(2, 3)).is_none());
    assert!(rational_sqrt(Rational64::from(-1)).is_none()); // Negative
}

#[test]
fn test_matrix_inverse_2x2() {
    // Test with a simple 2x2 matrix
    // A = [[1, 2],
    //      [3, 4]]
    // A^-1 = [[-2, 1],
    //         [3/2, -1/2]]
    let a = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(3), Rational64::from(4)],
    ]);

    let a_inv = a.inverse().expect("test operation should succeed");

    // Verify A * A^-1 = I
    let product = a.mul(&a_inv);
    assert!(product.is_identity(), "A * A^-1 should be identity");

    // Verify A^-1 * A = I
    let product2 = a_inv.mul(&a);
    assert!(product2.is_identity(), "A^-1 * A should be identity");
}

#[test]
fn test_matrix_inverse_identity() {
    // Identity matrix inverse should be itself
    let i = Matrix::identity(3);
    let i_inv = i.inverse().expect("test operation should succeed");
    assert!(i_inv.is_identity());
}

#[test]
fn test_matrix_inverse_3x3() {
    // Test with a 3x3 matrix
    let a = Matrix::from_rows(vec![
        vec![
            Rational64::from(2),
            Rational64::from(1),
            Rational64::from(1),
        ],
        vec![
            Rational64::from(1),
            Rational64::from(2),
            Rational64::from(1),
        ],
        vec![
            Rational64::from(1),
            Rational64::from(1),
            Rational64::from(2),
        ],
    ]);

    let a_inv = a.inverse().expect("test operation should succeed");

    // Verify A * A^-1 = I
    let product = a.mul(&a_inv);
    for i in 0..3 {
        for j in 0..3 {
            let expected = if i == j {
                Rational64::from(1)
            } else {
                Rational64::from(0)
            };
            assert_eq!(
                product.get(i, j),
                expected,
                "A * A^-1 failed at ({}, {})",
                i,
                j
            );
        }
    }
}

#[test]
fn test_matrix_inverse_singular() {
    // Singular matrix (determinant = 0) should not have an inverse
    let a = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(2)],
        vec![Rational64::from(2), Rational64::from(4)], // Second row is 2x first row
    ]);

    assert!(
        a.inverse().is_none(),
        "Singular matrix should not have inverse"
    );
}

#[test]
fn test_matrix_inverse_non_square() {
    // Non-square matrix should not have an inverse
    let a = Matrix::from_rows(vec![
        vec![
            Rational64::from(1),
            Rational64::from(2),
            Rational64::from(3),
        ],
        vec![
            Rational64::from(4),
            Rational64::from(5),
            Rational64::from(6),
        ],
    ]);

    assert!(
        a.inverse().is_none(),
        "Non-square matrix should not have inverse"
    );
}

#[test]
fn test_is_identity() {
    let i = Matrix::identity(3);
    assert!(i.is_identity());

    let not_i = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(0)],
        vec![Rational64::from(0), Rational64::from(2)],
    ]);
    assert!(!not_i.is_identity());

    let also_not_i = Matrix::from_rows(vec![
        vec![Rational64::from(1), Rational64::from(1)],
        vec![Rational64::from(0), Rational64::from(1)],
    ]);
    assert!(!also_not_i.is_identity());
}
