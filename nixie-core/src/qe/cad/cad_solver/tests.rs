//! `tests`: tests for `cad_solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_rational::Rational64;
use std::collections::HashMap;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_solver_creation() {
    let solver = CadSolver::new();
    assert_eq!(solver.stats().total_eliminations, 0);
}

#[test]
fn test_constant_extraction() {
    let mut tm = TermManager::new();
    let solver = CadSolver::new();
    let five = tm.mk_int(5);
    let three = tm.mk_int(3);
    // lhs - rhs = 5 - 3 = 2
    let p = solver
        .term_to_polynomial(five, three, &tm)
        .expect("constant polynomial");
    assert_eq!(p.as_constant(), Some(rat(2)));
    assert_eq!(p.degree(), 0);
}

#[test]
fn test_linear_extraction_and_eval() {
    // Term: (2*x + 3*y) - (x - 1) = x + 3y + 1
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let two = tm.mk_int(2);
    let three = tm.mk_int(3);
    let one = tm.mk_int(1);
    let two_x = tm.mk_mul([two, x]);
    let three_y = tm.mk_mul([three, y]);
    let lhs = tm.mk_add([two_x, three_y]);
    let rhs = tm.mk_sub(x, one);

    let solver = CadSolver::new();
    let p = solver
        .term_to_polynomial(lhs, rhs, &tm)
        .expect("linear polynomial");
    assert_eq!(p.degree(), 1);

    // Equivalence check: evaluate the extracted polynomial at several
    // points and compare against lhs - rhs computed directly.
    for (xv, yv) in [(0i64, 0i64), (1, 2), (-3, 5), (7, -4)] {
        let mut point = HashMap::new();
        point.insert("x".to_string(), rat(xv));
        point.insert("y".to_string(), rat(yv));
        let expected = rat(xv) + rat(3) * rat(yv) + rat(1);
        assert_eq!(p.evaluate(&point), expected, "at x={xv}, y={yv}");
    }
}

#[test]
fn test_quadratic_extraction_and_eval() {
    // Term: (x * x) - (2 * x) = x^2 - 2x
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let two = tm.mk_int(2);
    let x_sq = tm.mk_mul([x, x]);
    let two_x = tm.mk_mul([two, x]);

    let solver = CadSolver::new();
    let p = solver
        .term_to_polynomial(x_sq, two_x, &tm)
        .expect("quadratic polynomial");
    assert_eq!(p.degree(), 2);

    for xv in [-2i64, 0, 1, 3, 10] {
        let mut point = HashMap::new();
        point.insert("x".to_string(), rat(xv));
        let expected = rat(xv) * rat(xv) - rat(2) * rat(xv);
        assert_eq!(p.evaluate(&point), expected, "at x={xv}");
    }
}

#[test]
fn test_real_constant_extraction() {
    let mut tm = TermManager::new();
    let real_sort = tm.sorts.real_sort;
    let x = tm.mk_var("x", real_sort);
    let half = tm.mk_real(Rational64::new(1, 2));
    // (x) - (1/2)
    let solver = CadSolver::new();
    let p = solver.term_to_polynomial(x, half, &tm).expect("polynomial");
    let mut point = HashMap::new();
    point.insert("x".to_string(), rat(3));
    // 3 - 1/2 = 5/2
    assert_eq!(
        p.evaluate(&point),
        BigRational::new(BigInt::from(5), BigInt::from(2))
    );
}

#[test]
fn test_division_by_constant_ok() {
    // (6 * x) / 2 = 3x
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let six = tm.mk_int(6);
    let two = tm.mk_int(2);
    let six_x = tm.mk_mul([six, x]);
    let div = tm.mk_div(six_x, two);
    let zero = tm.mk_int(0);

    let solver = CadSolver::new();
    let p = solver
        .term_to_polynomial(div, zero, &tm)
        .expect("polynomial");
    let mut point = HashMap::new();
    point.insert("x".to_string(), rat(4));
    assert_eq!(p.evaluate(&point), rat(12)); // 3 * 4
}

#[test]
fn test_division_by_variable_rejected() {
    // x / y is not a polynomial.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let div = tm.mk_div(x, y);
    let zero = tm.mk_int(0);

    let solver = CadSolver::new();
    assert_eq!(
        solver.term_to_polynomial(div, zero, &tm),
        Err(CadError::DivisionByNonConstant)
    );
}

#[test]
fn test_non_polynomial_rejected() {
    // mod is not polynomial.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let two = tm.mk_int(2);
    let m = tm.mk_mod(x, two);
    let zero = tm.mk_int(0);

    let solver = CadSolver::new();
    assert!(matches!(
        solver.term_to_polynomial(m, zero, &tm),
        Err(CadError::NonPolynomial(_))
    ));
}

#[test]
fn test_extract_polynomials_from_formula() {
    // (x >= 0) AND (x + y = 3)
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let y = tm.mk_var("y", int_sort);
    let zero = tm.mk_int(0);
    let three = tm.mk_int(3);
    let ge = tm.mk_ge(x, zero);
    let sum = tm.mk_add([x, y]);
    let eq = tm.mk_eq(sum, three);
    let formula = tm.mk_and([ge, eq]);

    let mut solver = CadSolver::new();
    let constraints = solver
        .extract_polynomials(formula, &tm)
        .expect("polynomial constraints");
    assert_eq!(constraints.len(), 2);
}

#[test]
fn test_eliminate_quantifiers_is_honest() {
    // Real polynomial input -> honest Unsupported, never a fabricated term.
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let zero = tm.mk_int(0);
    let ge = tm.mk_ge(x, zero);

    let mut solver = CadSolver::new();
    assert!(matches!(
        solver.eliminate_quantifiers(ge, &[0], &mut tm),
        Err(CadError::Unsupported(_))
    ));

    // Non-polynomial input -> the error is surfaced, not hidden.
    let two = tm.mk_int(2);
    let m = tm.mk_mod(x, two);
    let bad = tm.mk_eq(m, zero);
    assert!(matches!(
        solver.eliminate_quantifiers(bad, &[0], &mut tm),
        Err(CadError::NonPolynomial(_))
    ));
}

#[test]
fn test_polynomial_arithmetic_identities() {
    // (x + 1)(x - 1) = x^2 - 1
    let x_plus_1 = CadPolynomial::variable("x").add(&CadPolynomial::constant(rat(1)));
    let x_minus_1 = CadPolynomial::variable("x").sub(&CadPolynomial::constant(rat(1)));
    let product = x_plus_1.mul(&x_minus_1);

    let expected = CadPolynomial::variable("x")
        .mul(&CadPolynomial::variable("x"))
        .sub(&CadPolynomial::constant(rat(1)));
    assert_eq!(product, expected);
    assert_eq!(product.degree(), 2);
}
