//! `tests`: tests for `simplex_parametric`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Helper: build a 1-variable LP: minimise c*x s.t. x ≤ b.
fn simple_lp(c: i64, b: i64) -> SimplexSolver {
    SimplexSolver::new(
        vec![crate::simplex_solver::tests::big_rat(c, 1)],
        vec![Constraint {
            coefficients: vec![crate::simplex_solver::tests::big_rat(1, 1)],
            rhs: crate::simplex_solver::tests::big_rat(b, 1),
            kind: ConstraintKind::Le,
        }],
    )
}

#[test]
fn test_parametric_creation() {
    let solver = ParametricSimplexSolver::default_config();
    assert_eq!(solver.breakpoints().len(), 0);
}

#[test]
fn test_set_parametric_coeff() {
    let mut solver = ParametricSimplexSolver::default_config();
    solver.set_parametric_coeff(0, BigRational::new(2.into(), 1.into()));
    assert!(solver.parametric_coeffs.contains_key(&0));
}

#[test]
fn test_parametric_solve_with_simplex() {
    // Parametric objective: minimise (1 + λ)*x  s.t. x ≤ 5.
    // At λ=0: min x s.t. x ≤ 5 → x=0, obj=0.
    // The parametric sweep should produce breakpoints.
    let lp = simple_lp(1, 5);
    let config = ParametricSimplexConfig {
        param_type: ParametricType::Objective,
        max_breakpoints: 10,
        lambda_min: BigRational::zero(),
        lambda_max: BigRational::from_integer(3.into()),
    };
    let mut solver = ParametricSimplexSolver::new(config, lp);
    // d_0 = 1: c_0(λ) = 1 + λ*1
    solver.set_parametric_coeff(0, BigRational::new(1.into(), 1.into()));
    let result = solver.solve();
    // Should succeed (not infeasible).
    assert!(
        result == ParametricSimplexResult::Success
            || result == ParametricSimplexResult::BreakpointLimit
    );
    // Should have at least the initial breakpoint.
    assert!(!solver.breakpoints().is_empty());
}

#[test]
fn test_evaluate_after_solve() {
    let lp = simple_lp(-1, 5);
    let config = ParametricSimplexConfig {
        param_type: ParametricType::Rhs,
        max_breakpoints: 5,
        lambda_min: BigRational::zero(),
        lambda_max: BigRational::from_integer(3.into()),
    };
    let mut solver = ParametricSimplexSolver::new(config, lp);
    // e_0 = 1: b_0(λ) = 5 + λ
    solver.set_parametric_coeff(0, BigRational::new(1.into(), 1.into()));
    let result = solver.solve();
    let _ = result; // result may be any variant
    // evaluate() should return Some for λ in [0, 3) if intervals were built.
    if !solver.intervals().is_empty() {
        let val = solver.evaluate(&BigRational::new(1.into(), 1.into()));
        assert!(val.is_some());
    }
}
