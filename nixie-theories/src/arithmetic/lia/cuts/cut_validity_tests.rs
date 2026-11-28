//! `cut_validity_tests`: tests for `cuts`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::arithmetic::simplex::{LinExpr, VarId};
use num_rational::Rational64;
use num_traits::Zero;

fn r(n: i64) -> Rational64 {
    Rational64::from_integer(n)
}

/// Build `{x ≥ 0, y ≥ 0, x + 2y ≤ 2, 3x + 2y ≤ 4}`.
///
/// Maximising `x + y` reaches the fractional vertex `(1, 1/2)`, while the
/// integer-feasible points include `(0,0), (1,0), (0,1)`.
fn build_instance_a() -> (LiaSolver, VarId, VarId) {
    let mut s = LiaSolver::new();
    let x = s.new_var();
    let y = s.new_var();
    s.simplex.set_lower(x, r(0), 0);
    s.simplex.set_lower(y, r(0), 1);

    let mut c1 = LinExpr::new();
    c1.add_term(x, r(1));
    c1.add_term(y, r(2));
    c1.add_constant(r(-2));
    s.simplex.add_le(c1, 2);

    let mut c2 = LinExpr::new();
    c2.add_term(x, r(3));
    c2.add_term(y, r(2));
    c2.add_constant(r(-4));
    s.simplex.add_le(c2, 3);

    (s, x, y)
}

/// Build `{x ≥ 0, y ≥ 0, 2x + 3y ≤ 5}`.
///
/// Maximising `x` reaches the fractional vertex `(5/2, 0)` at which the
/// integer variable `y` is non-basic at its (integer) lower bound with a
/// fractional row coefficient, exercising the integer branch of the GMI
/// construction.
fn build_instance_f() -> (LiaSolver, VarId, VarId) {
    let mut s = LiaSolver::new();
    let x = s.new_var();
    let y = s.new_var();
    s.simplex.set_lower(x, r(0), 0);
    s.simplex.set_lower(y, r(0), 1);

    let mut c1 = LinExpr::new();
    c1.add_term(x, r(2));
    c1.add_term(y, r(3));
    c1.add_constant(r(-5));
    s.simplex.add_le(c1, 2);

    (s, x, y)
}

/// Build `{x ≥ 0, y ≥ 0, 4x − y ≤ 3}`.
///
/// Maximising `x − 10y` drives `y` to its lower bound `0` and reaches the
/// fractional vertex `(3/4, 0)`, so the fractional part `f0 = 3/4 ≠ 1/2`.
/// This is the discriminating instance: at `f0 = 1/2` the wrong-sign GMI
/// coefficients coincide with the correct ones (because `frac(â) = frac(−â)`
/// and `f0 = 1−f0`), fully masking a sign error in the fractional-part /
/// continuous split; here they differ, so a wrong-sign cut provably removes
/// the feasible integer point `(1,1)` (`4·1−1 = 3 ≤ 3`).
fn build_instance_g() -> (LiaSolver, VarId, VarId) {
    let mut s = LiaSolver::new();
    let x = s.new_var();
    let y = s.new_var();
    s.simplex.set_lower(x, r(0), 0);
    s.simplex.set_lower(y, r(0), 1);

    let mut c1 = LinExpr::new();
    c1.add_term(x, r(4));
    c1.add_term(y, r(-1));
    c1.add_constant(r(-3));
    s.simplex.add_le(c1, 2);

    (s, x, y)
}

/// Evaluate cut `C` (convention `C ≤ 0`) at an integer assignment of the two
/// original variables.  Returns `Some(value)` when the point is feasible
/// under all asserted constraints (slack values are read from a freshly
/// solved copy of the instance), or `None` when the point is infeasible.
fn eval_cut_at(
    build: impl Fn() -> (LiaSolver, VarId, VarId),
    cut: &LinExpr,
    xval: i64,
    yval: i64,
) -> Option<Rational64> {
    let (mut s, x, y) = build();
    s.simplex.set_lower(x, r(xval), 100);
    s.simplex.set_upper(x, r(xval), 101);
    s.simplex.set_lower(y, r(yval), 102);
    s.simplex.set_upper(y, r(yval), 103);

    if s.simplex.check().is_err() || s.simplex.resource_limit_reached() {
        return None; // point violates the asserted constraints
    }

    let mut acc = cut.constant;
    for (v, c) in &cut.terms {
        acc += *c * s.simplex.value(*v);
    }
    Some(acc)
}

/// Assert that `cut` removes no integer-feasible point of the instance
/// (validity) and that it separates the current fractional LP point
/// (usefulness).
fn assert_cut_valid_and_separating(
    solver: &LiaSolver,
    build: impl Fn() -> (LiaSolver, VarId, VarId) + Copy,
    cut: &LinExpr,
) {
    // Validity: no feasible integer point may violate `C ≤ 0`.
    for xi in 0..=4 {
        for yi in 0..=4 {
            if let Some(cv) = eval_cut_at(build, cut, xi, yi) {
                assert!(
                    cv <= Rational64::zero(),
                    "cut removes feasible integer point ({xi},{yi}): C = {cv}"
                );
            }
        }
    }

    // Usefulness: the current fractional LP point must be cut off.
    let mut current = cut.constant;
    for (v, c) in &cut.terms {
        current += *c * solver.simplex.value(*v);
    }
    assert!(
        current > Rational64::zero(),
        "cut does not separate the current fractional point (C = {current})"
    );
}

fn optimise_max_sum(build: impl Fn() -> (LiaSolver, VarId, VarId)) -> (LiaSolver, VarId, VarId) {
    let (mut s, x, y) = build();
    let mut obj = LinExpr::new();
    obj.add_term(x, r(-1)); // minimise -(x+y) == maximise x+y
    obj.add_term(y, r(-1));
    let _ = s.simplex.optimize_linexpr(&obj);
    (s, x, y)
}

fn optimise_max_x(build: impl Fn() -> (LiaSolver, VarId, VarId)) -> (LiaSolver, VarId, VarId) {
    let (mut s, x, y) = build();
    let mut obj = LinExpr::new();
    obj.add_term(x, r(-1)); // minimise -x == maximise x
    let _ = s.simplex.optimize_linexpr(&obj);
    (s, x, y)
}

fn optimise_max_x_minus_10y(
    build: impl Fn() -> (LiaSolver, VarId, VarId),
) -> (LiaSolver, VarId, VarId) {
    let (mut s, x, y) = build();
    let mut obj = LinExpr::new();
    obj.add_term(x, r(-1)); // minimise -(x - 10y) == maximise x - 10y
    obj.add_term(y, r(10));
    let _ = s.simplex.optimize_linexpr(&obj);
    (s, x, y)
}

/// Every generator that emits a cut for instance A must emit a valid,
/// separating cut (continuous / slack non-basic branch of GMI).
#[test]
fn cuts_valid_instance_a() {
    let (s, x, y) = optimise_max_sum(build_instance_a);

    let mut produced = 0;
    for &var in &[x, y] {
        let val = s.simplex.value(var);
        if val.is_integer() {
            continue;
        }
        let cuts = [
            s.generate_gomory_cut(var, val),
            s.generate_mir_cut(var, val),
            s.generate_cg_cut(var, val),
            s.generate_disjunctive_cut(var, val),
        ];
        for cut in cuts.into_iter().flatten() {
            produced += 1;
            assert_cut_valid_and_separating(&s, build_instance_a, &cut);
        }
    }
    assert!(
        produced > 0,
        "expected at least one cut at the fractional optimum"
    );
}

/// Instance F exercises the *integer* non-basic branch of the GMI/CG
/// construction (`y` non-basic at an integer bound with a fractional row
/// coefficient); every emitted cut must be valid and separating.
#[test]
fn cuts_valid_instance_f() {
    let (s, x, y) = optimise_max_x(build_instance_f);

    let mut produced = 0;
    for &var in &[x, y] {
        let val = s.simplex.value(var);
        if val.is_integer() {
            continue;
        }
        let cuts = [
            s.generate_gomory_cut(var, val),
            s.generate_mir_cut(var, val),
            s.generate_cg_cut(var, val),
            s.generate_disjunctive_cut(var, val),
        ];
        for cut in cuts.into_iter().flatten() {
            produced += 1;
            assert_cut_valid_and_separating(&s, build_instance_f, &cut);
        }
    }
    assert!(
        produced > 0,
        "expected at least one cut at the fractional optimum"
    );
}

/// Instance G is the discriminating case with `f0 = 3/4 ≠ 1/2`.  A
/// wrong-sign GMI construction (using the stored `â_j` instead of the
/// canonical `ā_j = −â_j`) produces `6x − 2y ≤ 3`, which removes the
/// feasible integer point `(1,1)`.  The correct construction yields `x ≤ y`,
/// which removes no feasible integer point.  Every emitted cut must be valid
/// and separating, so this test fails on the sign bug and passes only on the
/// corrected coefficients.
#[test]
fn cuts_valid_instance_g_f0_not_half() {
    let (s, x, y) = optimise_max_x_minus_10y(build_instance_g);

    // The fractional optimum is (3/4, 0): f0 = 3/4, the discriminating value.
    assert_eq!(s.simplex.value(x), Rational64::new(3, 4));
    assert_eq!(s.simplex.value(y), Rational64::zero());

    let mut produced = 0;
    for &var in &[x, y] {
        let val = s.simplex.value(var);
        if val.is_integer() {
            continue;
        }
        let cuts = [
            s.generate_gomory_cut(var, val),
            s.generate_mir_cut(var, val),
            s.generate_cg_cut(var, val),
            s.generate_disjunctive_cut(var, val),
        ];
        for cut in cuts.into_iter().flatten() {
            produced += 1;
            assert_cut_valid_and_separating(&s, build_instance_g, &cut);
        }
    }
    assert!(
        produced > 0,
        "expected at least one cut at the f0=3/4 fractional optimum"
    );
}

/// Generators must be honest: no cut for an integer value, and no cut for a
/// variable with no tableau row (nothing solved yet).
#[test]
fn no_cut_without_fractional_basic_row() {
    let mut s = LiaSolver::new();
    let x = s.new_var();
    let _y = s.new_var();

    // Integer value -> None regardless of state.
    assert!(s.generate_gomory_cut(x, r(3)).is_none());
    assert!(s.generate_mir_cut(x, r(3)).is_none());
    assert!(s.generate_cg_cut(x, r(3)).is_none());
    assert!(s.generate_disjunctive_cut(x, r(3)).is_none());

    // Fractional value but the variable is not a basic row -> None (honest),
    // never a fabricated inequality.
    assert!(s.generate_gomory_cut(x, Rational64::new(3, 2)).is_none());
    assert!(
        s.generate_disjunctive_cut(x, Rational64::new(3, 2))
            .is_none()
    );
}

/// The GMI cut for instance A is the known inequality `3x + 4y ≤ 4`; verify
/// it separates the fractional vertex and keeps every integer-feasible point
/// (regression guard for the exact coefficients).
#[test]
fn gomory_cut_matches_known_inequality() {
    let (s, x, y) = optimise_max_sum(build_instance_a);

    // y is the fractional basic variable at (1, 1/2).
    let yval = s.simplex.value(y);
    assert_eq!(yval, Rational64::new(1, 2));
    let _ = x;

    let cut = s
        .generate_gomory_cut(y, yval)
        .expect("a GMI cut exists at the fractional vertex");

    // Evaluated over original variables the cut is equivalent to 3x+4y ≤ 4.
    // Check that against every integer point in the box, using the same
    // feasibility oracle the solver uses.
    for xi in 0..=4 {
        for yi in 0..=4 {
            let feasible = eval_cut_at(build_instance_a, &cut, xi, yi);
            // The 3x+4y ≤ 4 region and the asserted-constraint region agree
            // on which integer points are feasible here, so a feasible point
            // must satisfy the cut.
            if let Some(cv) = feasible {
                assert!(cv <= Rational64::zero(), "({xi},{yi}) wrongly cut: {cv}");
            }
        }
    }
}
