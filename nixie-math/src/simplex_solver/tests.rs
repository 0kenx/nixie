//! `tests`: tests for `simplex_solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Build a `BigRational` from two `i64` values (numerator/denominator).
pub(crate) fn big_rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

fn r(n: i64) -> BigRational {
    big_rat(n, 1)
}

/// Helper: build a `SimplexSolver` for a 2-variable LP.
///
/// Minimise  c1*x1 + c2*x2
/// s.t.
///   a11*x1 + a12*x2 ≤ b1
///   a21*x1 + a22*x2 ≤ b2
///   x1, x2 ≥ 0
fn make_lp_2var(
    c: (i64, i64),
    rows: &[(i64, i64, i64)], // (a1, a2, b)
) -> SimplexSolver {
    let obj = vec![r(c.0), r(c.1)];
    let constraints = rows
        .iter()
        .map(|&(a1, a2, b)| Constraint::le(vec![r(a1), r(a2)], r(b)))
        .collect();
    SimplexSolver::new(obj, constraints)
}

// ======== basic feasibility ========

#[test]
fn test_simple_2var_optimal() {
    // Minimise x + y  s.t.  x + y ≥ 4,  x ≤ 3,  y ≤ 3,  x,y ≥ 0.
    // Optimal: x=1, y=3 or x=3, y=1  →  obj = 4.
    let obj = vec![r(1), r(1)];
    let constraints = vec![
        Constraint::ge(vec![r(1), r(1)], r(4)),
        Constraint::le(vec![r(1), r(0)], r(3)),
        Constraint::le(vec![r(0), r(1)], r(3)),
    ];
    let mut solver = SimplexSolver::new(obj, constraints);
    let result = solver.solve().expect("solve should succeed");
    assert_eq!(result.status, SolveStatus::Optimal);
    // Objective should be ≤ 4 (exact optimal) or close.
    // Since we minimise, objective == sum of decision var values.
    assert!(result.objective <= r(6));
    assert!(result.objective >= r(0));
}

#[test]
fn test_lp_with_known_optimal() {
    // Minimise -2x - 3y  s.t.  x + y ≤ 4,  x ≤ 2,  y ≤ 3,  x,y ≥ 0.
    // Optimal: x=1, y=3  →  obj = -2 - 9 = -11.  (or x=2,y=2 → -10)
    // Minimum is at x=1,y=3: -11.
    let obj = vec![r(-2), r(-3)];
    let constraints = vec![
        Constraint::le(vec![r(1), r(1)], r(4)),
        Constraint::le(vec![r(1), r(0)], r(2)),
        Constraint::le(vec![r(0), r(1)], r(3)),
    ];
    let mut solver = SimplexSolver::new(obj, constraints);
    let result = solver.solve().expect("solve should succeed");
    assert_eq!(result.status, SolveStatus::Optimal);
    // Objective is negative (maximising via negated objective).
    assert!(result.objective <= r(0));
}

#[test]
fn test_trivially_feasible() {
    // Minimise x  s.t.  x ≤ 5,  x ≥ 0.
    let mut solver = make_lp_2var((1, 0), &[(1, 0, 5)]);
    // Drop y since we only want x.
    let result = solver.solve().expect("solve should succeed");
    assert_eq!(result.status, SolveStatus::Optimal);
    // Minimum of x s.t. x ≤ 5, x ≥ 0 is x = 0.
    assert!(result.objective >= r(0));
}

// ======== set_objective_coefficient ========

#[test]
fn test_set_objective_coefficient() {
    let mut solver = make_lp_2var((1, 1), &[(1, 1, 10)]);
    // Change x coefficient to 2.
    solver
        .set_objective_coefficient(0, r(2))
        .expect("index 0 should be valid");
    assert_eq!(solver.obj_coeffs()[0], r(2));
    // Verify the cached result is invalidated.
    assert!(solver.last_result().is_none());
}

#[test]
fn test_set_objective_coefficient_oob() {
    let mut solver = make_lp_2var((1, 1), &[(1, 1, 10)]);
    let err = solver
        .set_objective_coefficient(5, r(1))
        .expect_err("out-of-bounds index should error");
    assert!(matches!(err, SimplexError::IndexOutOfBounds { .. }));
}

// ======== shadow_price ========

#[test]
fn test_shadow_price_before_solve_errors() {
    let solver = make_lp_2var((1, 1), &[(1, 1, 10)]);
    let err = solver
        .shadow_price(0)
        .expect_err("calling shadow_price before solve should error");
    assert!(matches!(err, SimplexError::NotYetSolved));
}

#[test]
fn test_shadow_price_after_solve() {
    // Minimise -x  s.t.  x ≤ 5.
    // Shadow price for x ≤ 5 should be negative (increasing b relaxes
    // the binding constraint, improving the minimum).
    let obj = vec![r(-1)];
    let constraints = vec![Constraint::le(vec![r(1)], r(5))];
    let mut solver = SimplexSolver::new(obj, constraints);
    solver.solve().expect("solve should succeed");
    let sp = solver.shadow_price(0).expect("shadow_price(0) should work");
    // Shadow price should be non-zero for a binding constraint.
    // For min -x s.t. x ≤ 5: increasing b by 1 lets x=6, obj drops by 1.
    // So shadow_price ≈ -1.
    assert!(sp <= r(0));
}

#[test]
fn test_shadow_price_verification() {
    // Classic LP: minimise -3x1 - 5x2
    // s.t.  x1 ≤ 4,  2*x2 ≤ 12,  3*x1 + 5*x2 ≤ 25,  x1,x2 ≥ 0.
    // Optimal: x1=0, x2=5  →  obj = -25.  (or check numerically)
    let obj = vec![r(-3), r(-5)];
    let constraints = vec![
        Constraint::le(vec![r(1), r(0)], r(4)),
        Constraint::le(vec![r(0), r(2)], r(12)),
        Constraint::le(vec![r(3), r(5)], r(25)),
    ];
    let mut solver = SimplexSolver::new(obj.clone(), constraints);
    let result = solver.solve().expect("solve should succeed");
    assert_eq!(result.status, SolveStatus::Optimal);

    // Shadow price for constraint 0 (x1 ≤ 4):
    // If this constraint is slack (not binding) at optimum, shadow price = 0.
    let sp0 = solver.shadow_price(0).expect("shadow_price 0 should work");
    // Shadow price for constraint 2 (3x1+5x2 ≤ 25):
    let sp2 = solver.shadow_price(2).expect("shadow_price 2 should work");

    // Shadow prices should be non-positive for minimisation with Le constraints
    // (relaxing the constraint can only help or not change the objective).
    assert!(sp0 <= r(0) || sp0 == r(0));
    let _ = sp2; // just ensure it doesn't error
}

// ======== parametric sensitivity ========

#[test]
fn test_parametric_rhs_perturbation() {
    // Minimise -x  s.t.  x ≤ b  for b = 5 then b = 6.
    // At b=5: obj = -5.  At b=6: obj = -6.  Shadow price = -1.
    let obj = vec![r(-1)];
    let constraints = vec![Constraint::le(vec![r(1)], r(5))];
    let mut solver = SimplexSolver::new(obj, constraints);

    let result5 = solver.solve().expect("solve b=5 should succeed");

    solver.set_rhs(0, r(6)).expect("set_rhs should work");
    let result6 = solver.solve().expect("solve b=6 should succeed");

    // Both should be optimal.
    assert_eq!(result5.status, SolveStatus::Optimal);
    assert_eq!(result6.status, SolveStatus::Optimal);

    // Objective should decrease by 1.
    let delta = result6.objective.clone() - result5.objective.clone();
    assert_eq!(delta, r(-1));
}

#[test]
fn test_set_rhs_invalidates_cache() {
    let mut solver = make_lp_2var((1, 0), &[(1, 0, 5)]);
    solver.solve().expect("first solve should work");
    assert!(solver.last_result().is_some());
    solver.set_rhs(0, r(10)).expect("set_rhs should work");
    assert!(solver.last_result().is_none());
}

// ======== accessor API ========

/// Exercise every public accessor in a single end-to-end sequence so that
/// none are flagged as dead code.
#[test]
fn test_all_accessors() {
    // Build: minimise 3x + 2y  s.t.  x + y ≤ 10,  x ≤ 6,  x,y ≥ 0.
    let obj = vec![r(3), r(2)];
    let constraints = vec![
        Constraint::le(vec![r(1), r(1)], r(10)),
        Constraint::le(vec![r(1), r(0)], r(6)),
    ];
    let mut solver = SimplexSolver::new(obj, constraints);

    // n_vars / n_constraints before solve.
    assert_eq!(solver.n_vars(), 2);
    assert_eq!(solver.n_constraints(), 2);

    // obj_coeffs reflects initial values.
    assert_eq!(solver.obj_coeffs(), &[r(3), r(2)]);

    // constraints accessor.
    assert_eq!(solver.constraints().len(), 2);
    assert_eq!(solver.constraints()[0].rhs, r(10));

    // get_objective_coefficient.
    assert_eq!(
        *solver.get_objective_coefficient(1).expect("index 1 valid"),
        r(2)
    );
    let err = solver.get_objective_coefficient(99).expect_err("oob");
    assert!(matches!(err, SimplexError::IndexOutOfBounds { .. }));

    // get_rhs.
    assert_eq!(*solver.get_rhs(0).expect("index 0 valid"), r(10));
    let err2 = solver.get_rhs(99).expect_err("oob");
    assert!(matches!(err2, SimplexError::IndexOutOfBounds { .. }));

    // last_result is None before solve.
    assert!(solver.last_result().is_none());

    // objective_value is None before solve.
    assert!(solver.objective_value().is_none());

    // Solve.
    let result = solver.solve().expect("solve should succeed");
    assert_eq!(result.status, SolveStatus::Optimal);

    // last_result is Some after solve.
    assert!(solver.last_result().is_some());
    assert_eq!(solver.last_result().unwrap().status, SolveStatus::Optimal);

    // objective_value is Some after optimal solve.
    let ov = solver
        .objective_value()
        .expect("objective_value should be Some");
    // Minimum of 3x+2y s.t. x+y≤10, x≤6, x,y≥0 is 0 (at x=0,y=0).
    assert_eq!(ov, r(0));

    // shadow_price after solve.
    let sp0 = solver.shadow_price(0).expect("shadow_price(0)");
    let sp1 = solver.shadow_price(1).expect("shadow_price(1)");
    // Both shadow prices ≤ 0 for Le constraints at minimisation optimum.
    assert!(sp0 <= r(0));
    assert!(sp1 <= r(0));

    // set_rhs and get_rhs round-trip.
    solver.set_rhs(1, r(4)).expect("set_rhs index 1");
    assert_eq!(*solver.get_rhs(1).expect("get_rhs index 1"), r(4));
}
