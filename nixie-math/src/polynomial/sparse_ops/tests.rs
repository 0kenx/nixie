//! `tests`: tests for `sparse_ops`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_sparse_ops_creation() {
    let ops = SparseOps::default_config();
    assert_eq!(ops.stats().fast_muls, 0);
}

#[test]
fn test_is_sparse() {
    let ops = SparseOps::default_config();

    // Sparse: x^5 + y^5 (2 terms in 2 variables, degree 5)
    // With degree 5 and 2 vars, approx_dense = 5^2 = 25, sparsity = 2/25 = 0.08 < 0.1
    let sparse = Polynomial::from_coeffs_int(&[(1, &[(0, 5)]), (1, &[(1, 5)])]);

    assert!(ops.is_sparse(&sparse));

    // Constant is not considered sparse (num_vars = 0)
    let constant = Polynomial::constant(BigRational::from_integer(BigInt::from(5)));
    assert!(!ops.is_sparse(&constant));
}

#[test]
fn test_sparse_mul() {
    let mut ops = SparseOps::default_config();

    // x * y
    let p = Polynomial::from_var(0);
    let q = Polynomial::from_var(1);

    let result = ops.sparse_mul(&p, &q);

    assert_eq!(result.total_degree(), 2);
    assert_eq!(ops.stats().fast_muls, 1);
}

#[test]
fn test_sparse_add() {
    let mut ops = SparseOps::default_config();

    // x + y
    let p = Polynomial::from_var(0);
    let q = Polynomial::from_var(1);

    let result = ops.sparse_add(&p, &q);

    assert_eq!(result.num_terms(), 2);
}

#[test]
fn test_sparse_eval() {
    let mut ops = SparseOps::default_config();

    // 2x + 3y
    let p = Polynomial::from_coeffs_int(&[(2, &[(0, 1)]), (3, &[(1, 1)])]);

    let mut point = FxHashMap::default();
    point.insert(0, rat(5)); // x = 5
    point.insert(1, rat(2)); // y = 2

    let result = ops.sparse_eval(&p, &point);

    // 2*5 + 3*2 = 16
    assert_eq!(result, rat(16));
}

#[test]
fn test_power_rational() {
    let ops = SparseOps::default_config();

    assert_eq!(ops.power_rational(&rat(2), 0), rat(1));
    assert_eq!(ops.power_rational(&rat(2), 1), rat(2));
    assert_eq!(ops.power_rational(&rat(2), 3), rat(8));
}

#[test]
fn test_estimate_memory() {
    let ops = SparseOps::default_config();

    let p = Polynomial::from_coeffs_int(&[(1, &[(0, 1)]), (1, &[(1, 1)])]);

    let memory = ops.estimate_memory(&p);
    assert!(memory > 0);
}

#[test]
fn test_estimate_savings() {
    let mut ops = SparseOps::default_config();

    // Very sparse polynomial
    let p = Polynomial::from_coeffs_int(&[
        (1, &[(0, 10)]), // x^10
        (1, &[]),        // constant
    ]);

    let savings = ops.estimate_savings(&p);
    assert!(savings > 0);
}
