//! `tests`: the test module of `solver`, in a file of its own so the
//! production file holds no test code (issue #64).

#![cfg(test)]

use super::*;
use num_traits::{One, Zero};

/// The model snapshot covers a term interned AFTER a row.  Variable ids are
/// one space with row slacks, so such a term sits beyond
/// `var_to_term.len()`; the snapshot's real pass once took that count for an
/// id range, read the term live, and – once a later scoped probe had moved
/// the point – published it unequal to the terms the tableau holds it equal
/// to (the fifteen `unknown`s of
/// `agent/memory/studies/2026-12-12-fifteen-unknowns.md`).
#[test]
fn model_snapshot_covers_a_term_interned_after_a_row() {
    use crate::theory::Theory as _;
    let mut s = ArithSolver::mixed();
    let t = |i: u32| TermId::new(i);
    let r = Rational64::from_integer;
    let (a, b, c) = (t(1), t(2), t(3));
    // A row first, then a term: `c` is interned after a slack exists.
    s.assert_eq(&[(a, r(1)), (b, r(-1))], r(0), t(100)); // a = b
    s.intern(c);
    s.assert_eq(&[(b, r(1)), (c, r(-1))], r(0), t(101)); // b = c
    assert!(s.check().is_ok());
    // The shape of an entailment probe: a strict bound in a scope, one
    // re-solve that moves the point, then the pop.
    s.simplex.push();
    let mut e = LinExpr::new();
    e.add_term(s.term_to_var[&c], -Rational64::one());
    s.simplex.add_strict_lt(e, 0); // -c < 0, i.e. c > 0: feasible, a = b = c = δ
    assert!(s.simplex.check().is_ok());
    s.simplex.pop();
    let (va, vb, vc) = (
        s.value(a).expect("a has a value"),
        s.value(b).expect("b has a value"),
        s.value(c).expect("c has a value"),
    );
    assert_eq!(va, vb);
    assert_eq!(
        vb, vc,
        "b = c is asserted; the model published a = {va}, b = {vb}, c = {vc}"
    );
}

/// Regression (2026-09-10): the Gomory mixed-integer cut's
/// continuous-variable branch had a sign error for `bar_a >= 0`
/// (`-bar_a / f0`, a negative γ where the GMI formula requires
/// `bar_a / f0`).  The invalid cut excluded genuine integer points and,
/// once a second cut round used the first round's continuous cut slacks,
/// refuted this satisfiable four-constraint system as `unsat` (found by
/// the `arith_incremental_matches_replay_fuzz` differential; witness
/// t1=0, t2=4, t3=7, t4=0, z3-certified `sat`).
#[test]
fn gomory_continuous_branch_sign_does_not_refute_satisfiable_system() {
    use crate::theory::Theory as _;
    let mut s = ArithSolver::lia();
    let t = |i: u32| TermId::new(i);
    let r = Rational64::from_integer;
    // >: t3 + 2*t1 - 3*t4 > -3
    s.assert_gt(&[(t(3), r(1)), (t(1), r(2)), (t(4), r(-3))], r(-3), t(100));
    // >: t2 - 2*t1 > 3
    s.assert_gt(&[(t(2), r(1)), (t(1), r(-2))], r(3), t(101));
    // =: -2*t3 + t3 - t4 = -7  (duplicate-term spelling of t3 + t4 = 7)
    s.assert_eq(&[(t(3), r(-2)), (t(3), r(1)), (t(4), r(-1))], r(-7), t(102));
    // >=: 2*t2 + 3*t4 >= 4
    s.assert_ge(&[(t(2), r(2)), (t(4), r(3))], r(4), t(103));
    assert!(
        matches!(s.check(), Ok(TheoryResult::Sat)),
        "satisfiable system refuted (GMI continuous-branch cut): {}",
        "witness t1=0 t2=4 t3=7 t4=0"
    );
}

/// The parity-shaped pure-equality class that stall(ed) branch-and-bound:
/// unbounded vertex equations with slack, even total charge.  The
/// Hermite fast path must decide it (see
/// `agent/memory/studies/2026-09-06-mixed-parity-lia-equality-gap.md`).
#[test]
fn pure_equality_parity_system_even_charge_is_sat() {
    let mut solver = ArithSolver::lia();
    let mut reason = 10_000u32;
    let term_id = |v: u32| TermId::new(v);
    // 12 vertices, spanning-star + ring edges (deterministic).
    let verts = 12usize;
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for v in 1..verts {
        edges.push((0, v));
    }
    for v in 0..verts {
        edges.push((v, (v + 1) % verts));
    }
    let charge = [1u8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]; // total 2: even
    // Columns: i_e (edges) then k_v (slack), moved to the left side:
    // sum_{e incident} i_e - 2*k_v = c_v.
    for (v, &ch) in charge.iter().enumerate() {
        let mut terms: Vec<(TermId, Rational64)> = Vec::new();
        for (e, &(a, b)) in edges.iter().enumerate() {
            if a == v || b == v {
                terms.push((term_id(e as u32), Rational64::from_integer(1)));
            }
        }
        terms.push((
            term_id((edges.len() + v) as u32),
            Rational64::from_integer(-2),
        ));
        reason += 1;
        solver.assert_eq(
            &terms,
            Rational64::from_integer(i64::from(ch)),
            TermId::new(reason),
        );
    }
    assert!(
        matches!(solver.check(), Ok(TheoryResult::Sat)),
        "even-charge parity system must be decided Sat by the Hermite fast path"
    );
}

#[test]
fn pure_equality_parity_system_odd_charge_is_unsat() {
    let mut solver = ArithSolver::lia();
    let mut reason = 20_000u32;
    let verts = 8usize;
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for v in 1..verts {
        edges.push((0, v));
    }
    for v in 0..verts {
        edges.push((v, (v + 1) % verts));
    }
    let charge = [1u8, 0, 0, 0, 0, 0, 0, 0]; // total 1: odd
    for (v, &ch) in charge.iter().enumerate() {
        let mut terms: Vec<(TermId, Rational64)> = Vec::new();
        for (e, &(a, b)) in edges.iter().enumerate() {
            if a == v || b == v {
                terms.push((TermId::new(e as u32), Rational64::from_integer(1)));
            }
        }
        terms.push((
            TermId::new((edges.len() + v) as u32),
            Rational64::from_integer(-2),
        ));
        reason += 1;
        solver.assert_eq(
            &terms,
            Rational64::from_integer(i64::from(ch)),
            TermId::new(reason),
        );
    }
    assert!(
        matches!(solver.check(), Ok(TheoryResult::Unsat(_))),
        "odd-charge parity system must be refuted"
    );
}

#[test]
fn test_arith_basic() {
    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let reason = TermId::new(100);

    // x >= 0
    solver.assert_ge(
        &[(x, Rational64::one())],
        Rational64::from_integer(0),
        reason,
    );

    // y >= 0
    solver.assert_ge(
        &[(y, Rational64::one())],
        Rational64::from_integer(0),
        reason,
    );

    // x + y <= 10
    solver.assert_le(
        &[(x, Rational64::one()), (y, Rational64::one())],
        Rational64::from_integer(10),
        reason,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_arith_unsat() {
    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let reason = TermId::new(100);

    // x >= 10
    solver.assert_ge(
        &[(x, Rational64::one())],
        Rational64::from_integer(10),
        reason,
    );

    // x <= 5
    solver.assert_le(
        &[(x, Rational64::one())],
        Rational64::from_integer(5),
        reason,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_arith_strict_inequality() {
    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let reason = TermId::new(100);

    // x > 0 (strict)
    solver.assert_gt(
        &[(x, Rational64::one())],
        Rational64::from_integer(0),
        reason,
    );

    // x < 10 (strict)
    solver.assert_lt(
        &[(x, Rational64::one())],
        Rational64::from_integer(10),
        reason,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_arith_strict_unsat() {
    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let reason = TermId::new(100);

    // x >= 5
    solver.assert_ge(
        &[(x, Rational64::one())],
        Rational64::from_integer(5),
        reason,
    );

    // x < 5 (strict) - should be unsatisfiable with x >= 5
    solver.assert_lt(
        &[(x, Rational64::one())],
        Rational64::from_integer(5),
        reason,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_coefficient_normalization_lia() {
    let mut solver = ArithSolver::lia();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let reason = TermId::new(100);

    // 2x + 4y <= 10 should be normalized to x + 2y <= 5 (GCD = 2)
    solver.assert_le(
        &[
            (x, Rational64::from_integer(2)),
            (y, Rational64::from_integer(4)),
        ],
        Rational64::from_integer(10),
        reason,
    );

    // The solver should handle this correctly
    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_coefficient_normalization_sign() {
    let solver = ArithSolver::lra();

    let _x = TermId::new(1);
    let _y = TermId::new(2);

    // Test normalization ensures first coefficient is positive
    let mut expr = LinExpr::new();
    expr.add_term(0, Rational64::from_integer(-3));
    expr.add_term(1, Rational64::from_integer(2));

    solver.normalize_expr(&mut expr);

    // After normalization, first coefficient should be positive
    if let Some((_, c)) = expr.terms.first() {
        assert!(c > &Rational64::zero());
    }
}

#[test]
fn test_gcd_computation() {
    assert_eq!(gcd_i64(12, 8), 4);
    assert_eq!(gcd_i64(15, 25), 5);
    assert_eq!(gcd_i64(7, 13), 1);
    assert_eq!(gcd_i64(0, 5), 5);
    assert_eq!(gcd_i64(5, 0), 5);
    assert_eq!(gcd_i64(-12, 8), 4);
    assert_eq!(gcd_i64(12, -8), 4);
}

// Audit regression (theories-arith): the GCD-infeasibility path in
// `assert_eq` used to fabricate its contradictory bounds with a
// hardcoded `reason` id of `0`, so the resulting UNSAT conflict always
// cited whatever the FIRST reason ever added happened to be, instead of
// the actual assertion that caused the contradiction. Assert an
// unrelated, satisfiable constraint first (populating reason id `0`
// with an unrelated term), then a GCD-infeasible equality with a
// DIFFERENT reason term, and confirm the conflict cites the real
// culprit.
#[test]
fn audit_gcd_infeasibility_conflict_cites_real_reason() {
    let mut solver = ArithSolver::lia();

    let x = TermId::new(10);
    let y = TermId::new(20);
    let unrelated_reason = TermId::new(1);
    let real_reason = TermId::new(2);

    // x >= 0: satisfiable, unrelated to the GCD conflict. If the old
    // hardcoded-reason-0 bug were still present, this becomes
    // `self.reasons[0]`, and the GCD conflict below would wrongly cite
    // it instead of `real_reason`.
    solver.assert_ge(
        &[(x, Rational64::one())],
        Rational64::zero(),
        unrelated_reason,
    );

    // 2y = 7 has no integer solution: gcd(2) = 2 does not divide 7.
    solver.assert_eq(
        &[(y, Rational64::from_integer(2))],
        Rational64::from_integer(7),
        real_reason,
    );

    let result = solver.check().expect("check should succeed");
    match result {
        TheoryResult::Unsat(conflict) => {
            assert!(
                conflict.contains(&real_reason),
                "GCD-infeasibility conflict must cite the actual violating \
                     assertion {real_reason:?}, got {conflict:?}"
            );
        }
        other => panic!("expected Unsat (2y=7 is GCD-infeasible over integers), got {other:?}"),
    }
}

/// Test that x > 5 AND x < 6 is SAT for reals (5.5 is a valid solution)
#[test]
fn test_lra_strict_inequality_has_solution() {
    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let reason = TermId::new(100);

    // x > 5
    solver.assert_gt(
        &[(x, Rational64::one())],
        Rational64::from_integer(5),
        reason,
    );

    // x < 6
    solver.assert_lt(
        &[(x, Rational64::one())],
        Rational64::from_integer(6),
        reason,
    );

    // Should be SAT for reals: x = 5.5 is a valid solution
    let result = solver.check().expect("test operation should succeed");
    assert!(
        matches!(result, TheoryResult::Sat),
        "Expected SAT for x > 5 AND x < 6 in LRA, got {:?}",
        result
    );
}

/// Test x >= 5 AND x <= 5 with strict bounds in LIA
#[test]
fn test_lia_strict_at_boundary() {
    let mut solver = ArithSolver::lia();

    let x = TermId::new(1);
    let reason = TermId::new(100);

    // x >= 5
    solver.assert_ge(
        &[(x, Rational64::one())],
        Rational64::from_integer(5),
        reason,
    );

    // x < 6 (becomes x <= 5)
    solver.assert_lt(
        &[(x, Rational64::one())],
        Rational64::from_integer(6),
        reason,
    );

    // Should be SAT: x = 5 is the only solution
    let result = solver.check().expect("test operation should succeed");
    assert!(
        matches!(result, TheoryResult::Sat),
        "Expected SAT for x >= 5 AND x < 6 in LIA, got {:?}",
        result
    );
}

// ======== Nelson-Oppen tests ========

/// x <= y AND y <= x should yield an entailed equality.
#[test]
fn test_no_entailed_equality_bidirectional() {
    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let reason = TermId::new(100);

    // Intern both so they appear in var_to_term.
    solver.intern(x);
    solver.intern(y);

    // x <= y
    solver.assert_le(
        &[(x, Rational64::one()), (y, -Rational64::one())],
        Rational64::from_integer(0),
        reason,
    );
    // y <= x
    solver.assert_le(
        &[(y, Rational64::one()), (x, -Rational64::one())],
        Rational64::from_integer(0),
        reason,
    );

    let sat = solver.check().expect("check should succeed");
    assert!(matches!(sat, TheoryResult::Sat), "Expected SAT");

    // Both x < y and x > y should be infeasible – equality is entailed.
    let eqs = solver.derive_shared_equalities();
    let has_xy = eqs
        .iter()
        .any(|e| (e.lhs == x && e.rhs == y) || (e.lhs == y && e.rhs == x));
    assert!(
        has_xy,
        "Expected entailed equality between x and y, got: {:?}",
        eqs
    );
}

/// x <= y alone should NOT yield an entailed equality (y could be > x).
#[test]
fn test_no_entailed_equality_one_direction_only() {
    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let reason = TermId::new(100);

    solver.intern(x);
    solver.intern(y);

    // x <= y only (one direction)
    solver.assert_le(
        &[(x, Rational64::one()), (y, -Rational64::one())],
        Rational64::from_integer(0),
        reason,
    );

    solver.check().expect("check should succeed");

    let eqs = solver.derive_shared_equalities();
    let has_xy = eqs
        .iter()
        .any(|e| (e.lhs == x && e.rhs == y) || (e.lhs == y && e.rhs == x));
    assert!(
        !has_xy,
        "Should NOT derive x=y from x<=y alone; got: {:?}",
        eqs
    );
}

/// notify_equality(x, y) followed by check should enforce x = y:
/// asserting x < y should then be UNSAT.
#[test]
fn test_notify_equality_enforces_equality() {
    use crate::theory::{EqualityNotification, TheoryCombination};

    let mut solver = ArithSolver::lra();

    let x = TermId::new(1);
    let y = TermId::new(2);
    let reason = TermId::new(100);

    solver.intern(x);
    solver.intern(y);

    // Notify x = y
    let eq = EqualityNotification {
        lhs: x,
        rhs: y,
        reason: Some(reason),
    };
    let accepted = solver.notify_equality(eq);
    assert!(accepted, "notify_equality should accept x=y");

    // After asserting x=y, adding x < y should yield UNSAT.
    solver.push();
    solver.assert_lt(
        &[(x, Rational64::one()), (y, -Rational64::one())],
        Rational64::from_integer(0),
        reason,
    );
    let result = solver.check().expect("check should not error");
    assert!(
        matches!(result, TheoryResult::Unsat(_)),
        "Expected UNSAT when x=y is enforced and x<y is added; got {:?}",
        result
    );
    solver.pop();
}

// ======== push/pop state-rollback regression (term_to_var / var_to_term) ========

/// `pop()` must roll back `term_to_var` in lockstep with `var_to_term`.
///
/// Before the fix, `pop()` truncated `var_to_term` but left stale
/// `term_to_var` entries behind. Because the simplex recycles VarIds across
/// a pop, those stale entries made `intern()` replay indices that now belong
/// to a different (or not-yet-created) variable. This test inspects the
/// internal maps directly to prove the two stay consistent.
#[test]
fn regression_pop_rolls_back_term_to_var() {
    let mut solver = ArithSolver::lra();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    // Intern `a` at the base level.
    let va = solver.intern(a);
    assert_eq!(va, 0);

    solver.push();
    // Intern two more terms inside the scope.
    let vb = solver.intern(b);
    let vc = solver.intern(c);
    assert_eq!(vb, 1);
    assert_eq!(vc, 2);
    assert_eq!(solver.var_to_term.len(), 3);
    assert_eq!(solver.term_to_var.len(), 3);

    solver.pop();

    // Term interning is search-global (VarIds are never recycled, see
    // `Simplex::register_var`): the scoped interning SURVIVES the pop and
    // re-interning returns the SAME VarIds.  This replaces the old
    // pop-truncates-interning contract, whose point was to stop
    // `term_to_var` from pointing at recycled VarIds – with permanent
    // VarIds that hazard no longer exists, and keeping the interning is
    // what lets interned rows serve every scope that asserts them.
    assert_eq!(solver.var_to_term.len(), 3);
    assert_eq!(solver.term_to_var.len(), 3);
    assert_eq!(solver.intern(b), vb);
    assert_eq!(solver.intern(c), vc);

    // The core invariant: NO surviving mapping points at a truncated
    // (out-of-range) variable index.
    let live = solver.var_to_term.len() as VarId;
    for (&term, &var) in &solver.term_to_var {
        assert!(
            var < live,
            "term {term:?} maps to stale var {var} >= live var count {live}"
        );
    }

    // Re-interning the truncated terms yields FRESH valid indices.
    let vb2 = solver.intern(b);
    assert_eq!(vb2, 1, "re-interned `b` should take the next fresh index");
    assert!((vb2 as usize) < solver.var_to_term.len());
    let vc2 = solver.intern(c);
    assert_eq!(vc2, 2, "re-interned `c` should take the next fresh index");
    assert_ne!(vb2, vc2);
}

/// A fresh term interned after a pop must NOT collide with a stale-but-since-
/// re-interned term that used to hold the recycled index.
///
/// This is the recycled-index hazard the fix removes, observable purely
/// through the public `intern()` API: intern `a`, push, intern `b`, pop –
/// then intern a brand-new `c` (which the simplex hands the index `b` used
/// to occupy) and finally re-intern `b`. With the stale mapping still
/// present, `intern(b)` would return the same index as `c`.
#[test]
fn regression_pop_no_recycled_index_collision() {
    let mut solver = ArithSolver::lra();
    let a = TermId::new(11);
    let b = TermId::new(22);
    let c = TermId::new(33);

    let _va = solver.intern(a);
    solver.push();
    let _vb = solver.intern(b);
    solver.pop();

    // `c` is new: the simplex hands it the index `b` used to occupy.
    let vc = solver.intern(c);
    // `b` was truncated: re-interning must allocate a *different* fresh index.
    let vb2 = solver.intern(b);
    assert_ne!(
        vc, vb2,
        "recycled var index {vc} collided with re-interned truncated term"
    );
}

/// Regression (GitHub issue #12): in LRA the assignment for a variable
/// pinned at a *strict* bound is a delta-rational `r ± δ`.  `value()` must
/// instantiate `δ` with a concrete positive rational, otherwise it reports
/// `x = 0` for `x > 0` – a witness that violates the asserted constraint.
#[test]
fn regression_lra_strict_bound_model_instantiates_delta() {
    let mut solver = ArithSolver::lra();
    let x = TermId::new(1);
    let reason = TermId::new(100);

    // x > 0
    solver.assert_gt(&[(x, Rational64::one())], Rational64::zero(), reason);
    assert!(matches!(solver.check(), Ok(TheoryResult::Sat)));

    let value = solver.value(x).expect("x must have a model value");
    assert!(
        value > Rational64::zero(),
        "model x = {value} violates x > 0"
    );
}

/// Both ends of a strict range must be respected simultaneously: the
/// instantiated delta has to keep `0 < x < 1/2` genuinely inside the range.
#[test]
fn regression_lra_strict_range_model_inside_bounds() {
    let mut solver = ArithSolver::lra();
    let x = TermId::new(1);
    let lo = TermId::new(100);
    let hi = TermId::new(101);
    let half = Rational64::new(1, 2);

    solver.assert_gt(&[(x, Rational64::one())], Rational64::zero(), lo);
    solver.assert_lt(&[(x, Rational64::one())], half, hi);
    assert!(matches!(solver.check(), Ok(TheoryResult::Sat)));

    let value = solver.value(x).expect("x must have a model value");
    assert!(
        value > Rational64::zero() && value < half,
        "model x = {value} is outside the strict range (0, 1/2)"
    );
}

#[test]
fn test_pr30_entailed_disequal_reason_declines_unknown_terms() {
    let x = TermId::new(1);
    let stranger = TermId::new(9_999);
    let bound = TermId::new(101);

    let mut solver = ArithSolver::lra();
    solver.intern(x);
    solver.assert_ge(
        &[(x, Rational64::one())],
        Rational64::from_integer(3),
        bound,
    );
    solver.assert_le(
        &[(x, Rational64::one())],
        Rational64::from_integer(3),
        bound,
    );
    solver.check().expect("check should succeed");

    assert!(
        solver.entailed_disequal_reason(x, stranger).is_none(),
        "an uninterned term must never yield an entailed disequality"
    );
}

#[test]
fn test_pr30_entailed_disequal_reason_fires_only_on_disjoint_bounds() {
    let x = TermId::new(1);
    let y = TermId::new(2);
    let x_lo = TermId::new(101);
    let x_hi = TermId::new(102);
    let y_lo = TermId::new(103);
    let y_hi = TermId::new(104);

    let mut solver = ArithSolver::lra();
    solver.intern(x);
    solver.intern(y);
    solver.assert_ge(&[(x, Rational64::one())], Rational64::from_integer(3), x_lo);
    solver.assert_le(&[(x, Rational64::one())], Rational64::from_integer(3), x_hi);
    solver.assert_ge(&[(y, Rational64::one())], Rational64::from_integer(5), y_lo);
    solver.assert_le(&[(y, Rational64::one())], Rational64::from_integer(5), y_hi);

    assert!(
        matches!(
            solver.check().expect("check should succeed"),
            TheoryResult::Sat
        ),
        "the bounds themselves are consistent; only x = y is not"
    );

    let reason = solver
        .entailed_disequal_reason(x, y)
        .expect("x in [3,3] and y in [5,5] entails x != y");
    assert!(
        !reason.is_empty(),
        "an entailed disequality must be justified by the bound atoms"
    );
    assert!(
        reason.iter().all(|t| [x_lo, x_hi, y_lo, y_hi].contains(t)),
        "the reason must name only the asserted bound atoms, got: {reason:?}"
    );
    assert!(
        reason.contains(&x_hi) || reason.contains(&x_lo),
        "the reason must cite a bound on x, got: {reason:?}"
    );
    assert!(
        reason.contains(&y_hi) || reason.contains(&y_lo),
        "the reason must cite a bound on y, got: {reason:?}"
    );

    // Overlapping ranges: y in [2, 5] admits y = 3 = x.
    let mut solver = ArithSolver::lra();
    solver.intern(x);
    solver.intern(y);
    solver.assert_ge(&[(x, Rational64::one())], Rational64::from_integer(3), x_lo);
    solver.assert_le(&[(x, Rational64::one())], Rational64::from_integer(3), x_hi);
    solver.assert_ge(&[(y, Rational64::one())], Rational64::from_integer(2), y_lo);
    solver.assert_le(&[(y, Rational64::one())], Rational64::from_integer(5), y_hi);
    assert!(matches!(
        solver.check().expect("check should succeed"),
        TheoryResult::Sat
    ));

    assert!(
        solver.entailed_disequal_reason(x, y).is_none(),
        "x = 3 lies inside y's range [2, 5], so x != y is NOT entailed"
    );
}

/// The narrow fast paths of the #102 study round as the exact paths do
/// (`narrow_leaf_integer`, `narrow_floor_ceil` against the `BigRational`
/// rounding `snapshot_lia_model` and `floor_ceil_big` apply), over a grid
/// of points: positive and negative, integral and fractional, under each
/// sign of the infinitesimal, at the `i64` walls, and in an unreduced or
/// sign-unnormalized spelling (`new_raw`), which the remainder test must
/// read the same.
#[test]
fn narrow_leaf_rounding_agrees_with_the_exact_rounding() {
    use super::lia::{narrow_floor_ceil, narrow_leaf_integer};
    use num_bigint::BigInt;
    use num_rational::BigRational as BR;
    use num_traits::ToPrimitive as _;

    let points: &[(i64, i64)] = &[
        (3, 1),
        (-3, 1),
        (5, 2),
        (-5, 2),
        (7, -4),
        (0, 1),
        (i64::MAX, 1),
        (i64::MAX - 1, 1),
        (i64::MAX - 2, 2),
        (i64::MIN, 1),
        (i64::MIN + 1, 1),
        (i64::MIN + 2, 2),
        (i64::MAX / 2, i64::MAX - 1),
        (10, 4),
        (-10, 4),
    ];
    let deltas: &[i64] = &[1, -1, 0, 2, -3];
    for &(n, d) in points {
        // The same number in a reduced, an unreduced and a sign-unnormalized
        // spelling (the last two only where they stay inside `i64`).
        let mut spellings = vec![(n, d)];
        if let (Some(n3), Some(d3)) = (n.checked_mul(3), d.checked_mul(3)) {
            spellings.push((n3, d3));
        }
        if n != i64::MIN && d != i64::MIN {
            spellings.push((-n, -d));
        }
        for (rn, rd) in spellings {
            for &dn in deltas {
                let real = Rational64::new_raw(rn, rd);
                let delta = Rational64::from_integer(dn);
                let exact_real = BR::new(BigInt::from(n), BigInt::from(d));

                // `snapshot_lia_model`'s exact branch, verbatim, then the
                // `i64` narrowing of what it publishes.
                let one = BR::from_integer(BigInt::from(1));
                let rounded = if delta.is_positive() {
                    if exact_real.fract().is_zero() {
                        exact_real.clone() + one.clone()
                    } else {
                        exact_real.ceil()
                    }
                } else if delta.is_negative() {
                    if exact_real.fract().is_zero() {
                        exact_real.clone() - one.clone()
                    } else {
                        exact_real.floor()
                    }
                } else {
                    exact_real.clone()
                };
                let want = rounded
                    .fract()
                    .is_zero()
                    .then(|| rounded.to_integer())
                    .and_then(|k| k.to_i64());
                // The narrow helper answers where the exact publication
                // narrows, and declines exactly where that is unresolved
                // or beyond `i64`.
                assert_eq!(
                    narrow_leaf_integer(&real, &delta),
                    want,
                    "leaf {real:?} + {delta:?}δ"
                );

                // `floor_ceil_big`, verbatim.
                let (mut floor, mut ceil) = (exact_real.floor(), exact_real.ceil());
                if exact_real.fract().is_zero() {
                    if delta < Rational64::zero() {
                        floor -= one.clone();
                    } else if delta > Rational64::zero() {
                        ceil += one.clone();
                    }
                }
                let resolved = exact_real.fract().is_zero() && delta.is_zero();
                let narrow = narrow_floor_ceil(&real, &delta);
                if resolved {
                    assert_eq!(narrow, Some(None), "bounds {real:?} + {delta:?}δ");
                } else if let Some(Some((nf, nc))) = narrow {
                    assert_eq!(
                        BR::from_integer(BigInt::from(nf)),
                        floor,
                        "{real:?} + {delta:?}δ"
                    );
                    assert_eq!(
                        BR::from_integer(BigInt::from(nc)),
                        ceil,
                        "{real:?} + {delta:?}δ"
                    );
                    assert!(nf < nc);
                } else {
                    // Declined: a bound left `i64`.
                    assert!(
                        floor.to_i64().is_none() || ceil.to_i64().is_none(),
                        "bounds {real:?} + {delta:?}δ declined inside width"
                    );
                }
            }
        }
    }
}

/// `big_from_narrow` widens in lowest terms whatever the narrow spelling.
#[test]
fn big_from_narrow_is_lowest_terms() {
    use super::lia::big_from_narrow;
    use num_rational::BigRational as BR;
    for (n, d) in [
        (6i64, 4i64),
        (-6, 4),
        (6, -4),
        (-6, -4),
        (0, 7),
        (i64::MIN, 1),
        (i64::MIN, 3),
        (i64::MAX, 2),
    ] {
        let wide = big_from_narrow(&Rational64::new_raw(n, d));
        let reference = BR::new(num_bigint::BigInt::from(n), num_bigint::BigInt::from(d));
        assert_eq!(wide, reference, "{n}/{d}");
        assert!(wide.denom().is_positive());
    }
}

/// The LIA check publishes, through the narrow fast paths, a leaf the
/// exact rounding gives: an integer strictly inside the asserted bounds at
/// a fractional strict bound, and the one integer a shift past `i64` leaves
/// (`x > i64::MAX`), published by the exact channel as the wide value.
#[test]
fn narrow_leaf_paths_publish_the_exact_leaf_values() {
    use crate::theory::Theory as _;
    use num_bigint::BigInt;
    use num_rational::BigRational as BR;
    let x = TermId::new(7);
    let reason = TermId::new(100);
    let big = |r: &Rational64| BR::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()));
    // `(strict lower bound, strict upper bound)`: the leaf is an integer
    // the bounds admit; where they admit one, it is that one.
    let cases: &[(Option<Rational64>, Option<Rational64>)] = &[
        (Some(Rational64::new(5, 2)), None),
        (Some(Rational64::new(-5, 2)), None),
        (None, Some(Rational64::new(5, 2))),
        (None, Some(Rational64::new(-5, 2))),
        (Some(Rational64::from_integer(i64::MAX - 1)), None),
        // `x > i64::MAX`: the + 1 tightening cannot run (it would wrap);
        // the leaf is `i64::MAX + δ`, beyond `i64` once rounded.
        (Some(Rational64::from_integer(i64::MAX)), None),
        (None, Some(Rational64::from_integer(i64::MIN + 1))),
        // Both bounds: one integer between them.
        (Some(Rational64::new(5, 2)), Some(Rational64::new(9, 2))),
        (Some(Rational64::new(-9, 2)), Some(Rational64::new(-5, 2))),
    ];
    for &(lo, hi) in cases {
        let mut s = ArithSolver::lia();
        s.intern(x);
        if let Some(lo) = lo {
            s.assert_gt(&[(x, Rational64::one())], lo, reason);
        }
        if let Some(hi) = hi {
            s.assert_lt(&[(x, Rational64::one())], hi, reason);
        }
        let result = s.check().expect("the LIA check decides");
        assert!(
            matches!(result, TheoryResult::Sat),
            "{lo:?} {hi:?}: {result:?}"
        );
        let value = s.value_exact(x).expect("an integral leaf publishes");
        assert!(value.is_integer(), "{lo:?} {hi:?}: {value}");
        if let Some(lo) = lo {
            assert!(big(&lo) < value, "{lo:?}: {value}");
        }
        if let Some(hi) = hi {
            assert!(big(&hi) > value, "{hi:?}: {value}");
        }
        if lo == Some(Rational64::from_integer(i64::MAX)) {
            assert_eq!(
                value,
                BR::from_integer(BigInt::from(i64::MAX)) + BR::from_integer(1.into())
            );
        }
        if hi == Some(Rational64::from_integer(i64::MIN + 1)) {
            assert_eq!(value, BR::from_integer(BigInt::from(i64::MIN)));
        }
    }
}

/// Dirty-variable tracking for atom bound propagation (issue #149):
/// - unarmed tracking records nothing;
/// - armed tracking reports terms whose simplex or prop-tracker bounds change
///   (including terms interned after row slacks, where `var_id > var_to_term.len()`),
///   skipping slack variables and clearing after each drain;
/// - `pop` restoring a bound marks the restored term dirty again;
/// - `reset` clears pending entries while keeping tracking armed for replay.
#[test]
fn bound_dirty_tracking_tracks_changes_pops_and_resets() {
    let mut s = ArithSolver::lia();
    let x = TermId::new(1);
    let y = TermId::new(2);
    let z = TermId::new(3);
    let r1 = TermId::new(100);
    let r2 = TermId::new(101);
    let r3 = TermId::new(102);
    let mut out = Vec::new();

    // Unarmed by default: asserting bounds queues nothing.
    s.assert_le(
        &[(x, Rational64::one()), (y, Rational64::one())],
        Rational64::from_integer(10),
        r1,
    );
    s.assert_le(&[(x, Rational64::one())], Rational64::from_integer(5), r2);
    s.drain_bound_dirty_terms(&mut out);
    assert!(out.is_empty(), "unarmed tracking must queue nothing");

    // Arm tracking and seed with already-bounded terms (`x` is bounded, `y` is not).
    s.set_bound_dirty_tracking(true);
    s.collect_bounded_and_drain_dirty_terms(&mut out);
    assert_eq!(out, vec![x]);
    s.drain_bound_dirty_terms(&mut out);
    assert!(out.is_empty(), "seed must drain both dirty queues");

    // Intern `z` AFTER the `x + y <= 10` slack row was created so `var(z)` sits
    // past `var_to_term.len()`, then tighten bounds on `z` inside a scope via
    // both the simplex bound path and the prop-tracker path.
    let vz = s.intern(z);
    assert!(
        (vz as usize) >= s.var_to_term.len(),
        "test setup expects `z`'s VarId ({vz}) to sit past var_to_term.len() ({})",
        s.var_to_term.len()
    );
    s.push();
    let r3_id = s.add_reason(r3);
    s.simplex.set_lower(vz, Rational64::from_integer(7), r3_id);
    s.drain_bound_dirty_terms(&mut out);
    assert_eq!(
        out,
        vec![z],
        "simplex bound write on a post-slack term must report `z` dirty"
    );
    s.note_fixed_var(z, Rational64::from_integer(7), r3);
    s.drain_bound_dirty_terms(&mut out);
    assert_eq!(
        out,
        vec![z],
        "prop-tracker write on `z` must report `z` dirty"
    );

    // Popping restores `z`'s bounds and must mark `z` dirty again.
    s.pop();
    s.drain_bound_dirty_terms(&mut out);
    assert!(
        out.contains(&z),
        "pop restoring a bound must re-mark the term dirty: {out:?}"
    );

    // Reset clears pending dirty vars while keeping tracking armed for replay.
    s.assert_le(&[(y, Rational64::one())], Rational64::from_integer(3), r2);
    s.reset();
    s.drain_bound_dirty_terms(&mut out);
    assert!(out.is_empty(), "reset must clear pre-reset dirty entries");
    s.assert_le(&[(y, Rational64::one())], Rational64::from_integer(4), r2);
    s.drain_bound_dirty_terms(&mut out);
    assert!(
        out.contains(&y),
        "tracking must stay armed across reset for replay: {out:?}"
    );
}
