//! `tests`: tests for `simplex`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> FastRational {
    FastRational::from_integer(BigInt::from(n))
}

#[test]
fn test_row_eval() {
    let mut row = Row::new(0);
    row.constant = rat(5);
    row.coeffs.insert(1, rat(2));
    row.coeffs.insert(2, rat(3));

    let mut values = FxHashMap::default();
    values.insert(1, rat(1));
    values.insert(2, rat(2));

    // 5 + 2*1 + 3*2 = 5 + 2 + 6 = 13
    assert_eq!(row.eval(&values), rat(13));
}

#[test]
fn test_row_add() {
    let mut row1 = Row::new(0);
    row1.constant = rat(5);
    row1.coeffs.insert(1, rat(2));

    let mut row2 = Row::new(0);
    row2.constant = rat(3);
    row2.coeffs.insert(1, rat(1));
    row2.coeffs.insert(2, rat(4));

    // row1 += 2 * row2
    // row1 = 5 + 2*x1 + 2*(3 + x1 + 4*x2)
    // row1 = 5 + 2*x1 + 6 + 2*x1 + 8*x2
    // row1 = 11 + 4*x1 + 8*x2
    row1.add_row(&rat(2), &row2);
    assert_eq!(row1.constant, rat(11));
    assert_eq!(row1.coeffs.get(&1), Some(&rat(4)));
    assert_eq!(row1.coeffs.get(&2), Some(&rat(8)));
}

#[test]
fn test_simplex_basic() {
    let mut tableau = SimplexTableau::new();

    // Variables: x0, x1
    // Constraint: x0 + x1 <= 10
    // Introduce slack: x2 = 10 - x0 - x1

    let x0 = tableau.fresh_var();
    let x1 = tableau.fresh_var();
    let x2 = tableau.fresh_var();

    // x2 = 10 - x0 - x1
    let mut row = Row::new(x2);
    row.constant = rat(10);
    row.coeffs.insert(x0, rat(-1));
    row.coeffs.insert(x1, rat(-1));

    tableau.add_row(row).expect("test operation should succeed");

    // Bounds: x0 >= 0, x1 >= 0, x2 >= 0
    tableau
        .add_bound(x0, BoundType::Lower, rat(0), 0)
        .expect("test operation should succeed");
    tableau
        .add_bound(x1, BoundType::Lower, rat(0), 1)
        .expect("test operation should succeed");
    tableau
        .add_bound(x2, BoundType::Lower, rat(0), 2)
        .expect("test operation should succeed");

    let result = tableau.check().expect("test operation should succeed");
    assert_eq!(result, SimplexResult::Sat);
}

#[test]
fn test_simplex_infeasible() {
    let mut tableau = SimplexTableau::new();

    let x = tableau.fresh_var();

    // x >= 5 and x <= 3 (conflicting bounds)
    tableau
        .add_bound(x, BoundType::Lower, rat(5), 0)
        .expect("test operation should succeed");
    let result = tableau.add_bound(x, BoundType::Upper, rat(3), 1);

    assert!(result.is_err());
}

#[test]
fn test_simplex_pivot() {
    let mut tableau = SimplexTableau::new();

    let x0 = tableau.fresh_var();
    let x1 = tableau.fresh_var();
    let x2 = tableau.fresh_var();

    // x2 = 10 - 2*x0 - 3*x1
    let mut row = Row::new(x2);
    row.constant = rat(10);
    row.coeffs.insert(x0, rat(-2));
    row.coeffs.insert(x1, rat(-3));

    tableau.add_row(row).expect("test operation should succeed");

    // Pivot x2 and x0
    tableau
        .pivot(x2, x0)
        .expect("test operation should succeed");

    // After pivot: x0 = (10 - x2 - 3*x1) / 2 = 5 - x2/2 - 3*x1/2
    assert!(tableau.basic_vars.contains(&x0));
    assert!(tableau.non_basic_vars.contains(&x2));

    let new_row = tableau.rows.get(&x0).expect("key should exist in map");
    assert_eq!(new_row.constant, rat(5));
}

#[test]
fn test_simplex_dual() {
    let mut tableau = SimplexTableau::new();

    // Test dual simplex with a simple LP
    // Variables: x0, x1
    // Constraint: x0 + x1 <= 10
    // Bounds: x0 >= 0, x1 >= 0

    let x0 = tableau.fresh_var();
    let x1 = tableau.fresh_var();
    let x2 = tableau.fresh_var(); // slack variable

    // x2 = 10 - x0 - x1
    let mut row = Row::new(x2);
    row.constant = rat(10);
    row.coeffs.insert(x0, rat(-1));
    row.coeffs.insert(x1, rat(-1));

    tableau.add_row(row).expect("test operation should succeed");

    // Bounds: x0 >= 0, x1 >= 0, x2 >= 0
    tableau
        .add_bound(x0, BoundType::Lower, rat(0), 0)
        .expect("test operation should succeed");
    tableau
        .add_bound(x1, BoundType::Lower, rat(0), 1)
        .expect("test operation should succeed");
    tableau
        .add_bound(x2, BoundType::Lower, rat(0), 2)
        .expect("test operation should succeed");

    // Use dual simplex
    let result = tableau.check_dual().expect("test operation should succeed");
    assert_eq!(result, SimplexResult::Sat);

    // Verify the solution is feasible
    assert!(tableau.is_feasible());
}

#[test]
fn test_simplex_dual_with_bounds() {
    let mut tableau = SimplexTableau::new();

    // Test dual simplex with tighter bounds
    let x0 = tableau.fresh_var();
    let x1 = tableau.fresh_var();
    let x2 = tableau.fresh_var();

    // x2 = 10 - x0 - x1
    let mut row = Row::new(x2);
    row.constant = rat(10);
    row.coeffs.insert(x0, rat(-1));
    row.coeffs.insert(x1, rat(-1));

    tableau.add_row(row).expect("test operation should succeed");

    // Bounds: 0 <= x0 <= 5, 0 <= x1 <= 5, x2 >= 0
    tableau
        .add_bound(x0, BoundType::Lower, rat(0), 0)
        .expect("test operation should succeed");
    tableau
        .add_bound(x0, BoundType::Upper, rat(5), 1)
        .expect("test operation should succeed");
    tableau
        .add_bound(x1, BoundType::Lower, rat(0), 2)
        .expect("test operation should succeed");
    tableau
        .add_bound(x1, BoundType::Upper, rat(5), 3)
        .expect("test operation should succeed");
    tableau
        .add_bound(x2, BoundType::Lower, rat(0), 4)
        .expect("test operation should succeed");

    // Use dual simplex
    let result = tableau.check_dual().expect("test operation should succeed");
    assert_eq!(result, SimplexResult::Sat);

    // Verify the solution is feasible
    assert!(tableau.is_feasible());
}

/// Regression test for the audit finding: a non-basic variable whose
/// bound is tightened past its current assignment was never repaired,
/// so `check()` could report `Sat` for an infeasible system.
///
/// Row: y = x (x non-basic, y basic).
/// Bounds: x >= 5, then y <= 3.
/// x >= 5 forces x (and hence y, via the row) up to 5, so y <= 3 is now
/// unsatisfiable: `check()` must never report `Sat`.
#[test]
fn test_add_bound_repairs_non_basic_var_violating_own_bound() {
    let mut tableau = SimplexTableau::new();

    let x = tableau.fresh_var();
    let y = tableau.fresh_var();

    let mut row = Row::new(y);
    row.coeffs.insert(x, rat(1));
    tableau.add_row(row).expect("test operation should succeed");

    tableau
        .add_bound(x, BoundType::Lower, rat(5), 0)
        .expect("x >= 5 alone is not a direct conflict");

    // x's assignment must have been repaired to 5, and y (which depends
    // on x via the row) must have followed it to 5 -- this is the
    // Dutertre-de Moura "update" that was previously missing entirely.
    assert_eq!(tableau.get_value(x), Some(&rat(5)));
    assert_eq!(
        tableau.get_value(y),
        Some(&rat(5)),
        "basic variable y=x must be recomputed when non-basic x is repaired"
    );

    // y <= 3 does not directly conflict with any bound *recorded* on y
    // (y has no prior bound), so add_bound may return Ok -- but y's
    // *current* value (5, basic) now violates it.
    let result = tableau.add_bound(y, BoundType::Upper, rat(3), 1);

    match result {
        Err(_) => {
            // Immediate conflict detected at add_bound time is also
            // acceptable.
        }
        Ok(()) => {
            // Otherwise, check() must catch the bound-violating basic
            // variable and report the system as infeasible -- never Sat.
            let check_result = tableau.check();
            assert!(
                check_result.is_err(),
                "check() must not report the infeasible system \
                     (x>=5, y<=3, y=x) as satisfiable: {:?}",
                check_result
            );
        }
    }
}

/// A non-basic variable's bound tightening that does *not* conflict
/// with the rest of the system must still leave `check()` reporting
/// `Sat`, and the repaired value must be visible via `get_value`
/// immediately (not only after calling `check()`).
#[test]
fn test_add_bound_repairs_non_basic_var_stays_sat_when_consistent() {
    let mut tableau = SimplexTableau::new();

    let x = tableau.fresh_var();
    let y = tableau.fresh_var();

    let mut row = Row::new(y);
    row.coeffs.insert(x, rat(1));
    tableau.add_row(row).expect("test operation should succeed");

    // y <= 100 leaves plenty of room for x >= 5.
    tableau
        .add_bound(y, BoundType::Upper, rat(100), 0)
        .expect("test operation should succeed");
    tableau
        .add_bound(x, BoundType::Lower, rat(5), 1)
        .expect("test operation should succeed");

    assert_eq!(tableau.get_value(x), Some(&rat(5)));
    assert_eq!(tableau.get_value(y), Some(&rat(5)));

    let result = tableau.check().expect("test operation should succeed");
    assert_eq!(result, SimplexResult::Sat);
    assert!(tableau.is_feasible());
}
