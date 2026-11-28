//! `tests`: tests for `gaussian`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_linear_equation_normalize() {
    let mut eq = LinearEquation {
        terms: smallvec::smallvec![(0, Rational64::new(2, 1)), (1, Rational64::new(4, 1))],
        rhs: Rational64::new(6, 1),
    };
    eq.normalize();
    assert_eq!(eq.coef(0), Rational64::one());
    assert_eq!(eq.coef(1), Rational64::new(2, 1));
    assert_eq!(eq.rhs, Rational64::new(3, 1));
}

#[test]
fn test_linear_equation_eliminate() {
    // eq1: x + 2y = 5
    let mut eq1 = LinearEquation {
        terms: smallvec::smallvec![(0, Rational64::one()), (1, Rational64::new(2, 1))],
        rhs: Rational64::new(5, 1),
    };

    // eq2: x + y = 3
    let eq2 = LinearEquation {
        terms: smallvec::smallvec![(0, Rational64::one()), (1, Rational64::one())],
        rhs: Rational64::new(3, 1),
    };

    // Eliminate x from eq1 using eq2
    // Result: y = 2
    eq1.eliminate(0, &eq2);

    assert_eq!(eq1.coef(0), Rational64::zero());
    assert_eq!(eq1.coef(1), Rational64::one());
    assert_eq!(eq1.rhs, Rational64::new(2, 1));
}

#[test]
fn test_gaussian_elimination_simple() {
    let mut ge = GaussianElimination::new();

    // System:
    // x + y = 3
    // 2x + y = 5
    ge.add_equation(LinearEquation {
        terms: smallvec::smallvec![(0, Rational64::one()), (1, Rational64::one())],
        rhs: Rational64::new(3, 1),
    });
    ge.add_equation(LinearEquation {
        terms: smallvec::smallvec![(0, Rational64::new(2, 1)), (1, Rational64::one())],
        rhs: Rational64::new(5, 1),
    });

    let (simplified, _) = ge.eliminate();

    // After Gaussian elimination, we should have:
    // x + y = 3
    // y = -1 (or equivalent after back substitution)
    assert!(!simplified.is_empty());
}

#[test]
fn test_apply_substitutions() {
    let mut ge = GaussianElimination::new();

    // x = 2
    ge.add_equation(LinearEquation {
        terms: smallvec::smallvec![(0, Rational64::one())],
        rhs: Rational64::new(2, 1),
    });

    ge.eliminate();

    // Expression: 3x + 5
    let mut expr = LinExpr::new();
    expr.add_term(0, Rational64::new(3, 1));
    expr.add_constant(Rational64::new(5, 1));

    let result = ge.apply_substitutions(&expr);

    // Should become: 3*2 + 5 = 11
    assert_eq!(result.terms.len(), 0);
    assert_eq!(result.constant, Rational64::new(11, 1));
}
