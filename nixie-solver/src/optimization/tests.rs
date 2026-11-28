//! `tests`: tests for `optimization`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;
use num_traits::Zero;

#[test]
fn test_optimizer_basic() {
    let mut optimizer = Optimizer::new();
    let mut tm = TermManager::new();

    optimizer.set_logic("QF_LIA");

    // Create variable x
    let x = tm.mk_var("x", tm.sorts.int_sort);

    // Assert x >= 0
    let zero = tm.mk_int(BigInt::zero());
    let c1 = tm.mk_ge(x, zero);
    optimizer.assert(c1);

    // Assert x <= 10
    let ten = tm.mk_int(BigInt::from(10));
    let c2 = tm.mk_le(x, ten);
    optimizer.assert(c2);

    // Minimize x
    optimizer.minimize(x);

    let result = optimizer.optimize(&mut tm);
    match result {
        OptimizationResult::Optimal { value, .. } => {
            // Should be 0
            if let Some(t) = tm.get(value) {
                if let TermKind::IntConst(n) = &t.kind {
                    assert_eq!(*n, BigInt::zero());
                } else {
                    panic!("Expected integer constant");
                }
            }
        }
        OptimizationResult::Unsat => panic!("Unexpected unsat result"),
        OptimizationResult::Unbounded => panic!("Unexpected unbounded result"),
        OptimizationResult::Unknown => panic!("Got unknown result"),
    }
}

#[test]
fn test_optimizer_maximize() {
    let mut optimizer = Optimizer::new();
    let mut tm = TermManager::new();

    optimizer.set_logic("QF_LIA");

    let x = tm.mk_var("x", tm.sorts.int_sort);

    // Assert x >= 0
    let zero = tm.mk_int(BigInt::zero());
    let c1 = tm.mk_ge(x, zero);
    optimizer.assert(c1);

    // Assert x <= 10
    let ten = tm.mk_int(BigInt::from(10));
    let c2 = tm.mk_le(x, ten);
    optimizer.assert(c2);

    // Maximize x
    optimizer.maximize(x);

    let result = optimizer.optimize(&mut tm);
    match result {
        OptimizationResult::Optimal { value, .. } => {
            // Should be 10
            if let Some(t) = tm.get(value) {
                if let TermKind::IntConst(n) = &t.kind {
                    assert_eq!(*n, BigInt::from(10));
                } else {
                    panic!("Expected integer constant");
                }
            }
        }
        _ => panic!("Expected optimal result"),
    }
}

#[test]
fn test_optimizer_unsat() {
    let mut optimizer = Optimizer::new();
    let mut tm = TermManager::new();

    optimizer.set_logic("QF_LIA");

    // Create unsatisfiable formula using explicit contradiction
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let y = tm.mk_var("y", tm.sorts.int_sort);

    // x = y and x != y (unsatisfiable)
    let eq = tm.mk_eq(x, y);
    let neq = tm.mk_not(eq);
    optimizer.assert(eq);
    optimizer.assert(neq);

    optimizer.minimize(x);

    let result = optimizer.optimize(&mut tm);
    // Audit fix: `x = y AND x != y` is a direct propositional contradiction
    // on the equality atom -- it requires no arithmetic reasoning at all
    // (a CDCL SAT core alone must refute it). The solver now detects this
    // correctly, so accepting `Unknown`/`Optimal` here would silently mask
    // a real regression if theory combination ever dropped the conflict
    // again. Require the honest `Unsat` outright.
    match result {
        OptimizationResult::Unsat => {}
        other => panic!("expected Unsat for `x = y AND x != y`, got {other:?}"),
    }
}

// ======== Audit regression tests (solver-p3a) ========

/// `floor_half` must compute a true floor, including for negative inputs
/// (truncating integer division would round toward zero and break the
/// integer binary search in `optimize_int`).
#[test]
fn test_floor_half() {
    assert_eq!(floor_half(BigInt::from(4)), BigInt::from(2));
    assert_eq!(floor_half(BigInt::from(5)), BigInt::from(2));
    assert_eq!(floor_half(BigInt::zero()), BigInt::zero());
    assert_eq!(floor_half(BigInt::from(-1)), BigInt::from(-1));
    assert_eq!(floor_half(BigInt::from(-3)), BigInt::from(-2));
    assert_eq!(floor_half(BigInt::from(-4)), BigInt::from(-2));
}

/// Numeric comparison and Pareto dominance logic used to filter the front.
#[test]
fn test_numeric_cmp_and_dominates() {
    use core::cmp::Ordering;
    let mut tm = TermManager::new();
    let one = tm.mk_int(BigInt::from(1));
    let two = tm.mk_int(BigInt::from(2));
    let two_b = tm.mk_int(BigInt::from(2));

    assert_eq!(numeric_cmp(one, two, &tm), Some(Ordering::Less));
    assert_eq!(numeric_cmp(two, two_b, &tm), Some(Ordering::Equal));
    assert_eq!(numeric_cmp(two, one, &tm), Some(Ordering::Greater));

    let min_kinds = [ObjectiveKind::Minimize, ObjectiveKind::Minimize];
    let p = [one, one];
    let q = [two, two];
    // (1,1) dominates (2,2) when minimizing both.
    assert!(dominates(&p, &q, &min_kinds, &tm));
    assert!(!dominates(&q, &p, &min_kinds, &tm));
    // Equal points do not dominate (no strict improvement).
    assert!(!dominates(&p, &p, &min_kinds, &tm));
    // (1,2) and (2,1) are mutually non-dominated.
    let r = [one, two];
    let s = [two, one];
    assert!(!dominates(&r, &s, &min_kinds, &tm));
    assert!(!dominates(&s, &r, &min_kinds, &tm));

    // Maximization: (2,2) dominates (1,1).
    let max_kinds = [ObjectiveKind::Maximize, ObjectiveKind::Maximize];
    assert!(dominates(&q, &p, &max_kinds, &tm));
    assert!(!dominates(&p, &q, &max_kinds, &tm));
}

/// Regression (audit finding: Pareto front contained dominated points).
/// Whatever solutions are returned, the front must be an antichain – no point
/// may dominate another. Holds regardless of solver completeness.
#[test]
fn test_pareto_front_is_antichain() {
    let mut opt = Optimizer::new();
    let mut tm = TermManager::new();
    opt.set_logic("QF_LIA");

    let x = tm.mk_var("x", tm.sorts.int_sort);
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let zero = tm.mk_int(BigInt::zero());
    let zero_y = tm.mk_int(BigInt::zero());
    let five = tm.mk_int(BigInt::from(5));
    let five_y = tm.mk_int(BigInt::from(5));

    opt.assert(tm.mk_ge(x, zero));
    opt.assert(tm.mk_ge(y, zero_y));
    opt.assert(tm.mk_le(x, five));
    opt.assert(tm.mk_le(y, five_y));
    opt.minimize(x);
    opt.maximize(y);

    let front = opt.pareto_optimize(&mut tm);
    let kinds = [ObjectiveKind::Minimize, ObjectiveKind::Maximize];
    for i in 0..front.len() {
        for j in 0..front.len() {
            if i != j {
                assert!(
                    !dominates(&front[i].values, &front[j].values, &kinds, &tm),
                    "Pareto front contains a dominated point"
                );
            }
        }
    }
}

/// Regression (audit finding: unbounded objective reported as Optimal with an
/// arbitrary value). Minimizing an integer with no lower bound must never be
/// reported as a finite Optimal (nor as Unsat for a feasible problem).
#[test]
fn test_unbounded_minimize_not_fabricated() {
    let mut opt = Optimizer::new();
    let mut tm = TermManager::new();
    opt.set_logic("QF_LIA");

    let x = tm.mk_var("x", tm.sorts.int_sort);
    // Only an upper bound; x is unbounded below.
    let hundred = tm.mk_int(BigInt::from(100));
    opt.assert(tm.mk_le(x, hundred));
    opt.minimize(x);

    match opt.optimize(&mut tm) {
        OptimizationResult::Unbounded | OptimizationResult::Unknown => {}
        other => panic!("unbounded minimization reported as {other:?}"),
    }
}

/// Regression (audit finding: lexicographic scopes pushed but never popped).
/// After a two-objective optimize, the optimizer must be reusable: adding a
/// constraint that only conflicts with a *leaked* fixed-objective equality
/// must not turn a satisfiable problem spuriously UNSAT.
#[test]
fn test_lexicographic_reuse_no_scope_leak() {
    let mut opt = Optimizer::new();
    let mut tm = TermManager::new();
    opt.set_logic("QF_LIA");

    let x = tm.mk_var("x", tm.sorts.int_sort);
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let zero = tm.mk_int(BigInt::zero());
    let zero_y = tm.mk_int(BigInt::zero());
    let ten = tm.mk_int(BigInt::from(10));
    let ten_y = tm.mk_int(BigInt::from(10));

    opt.assert(tm.mk_ge(x, zero));
    opt.assert(tm.mk_ge(y, zero_y));
    opt.assert(tm.mk_le(x, ten));
    opt.assert(tm.mk_le(y, ten_y));
    opt.minimize(x); // optimal x = 0
    opt.minimize(y); // optimal y = 0

    let _ = opt.optimize(&mut tm);

    // Reuse: require x >= 5. If the first call leaked eq(x, 0), this becomes
    // spuriously UNSAT; rebuilding a fresh solver keeps the problem SAT and the
    // last objective (y) still minimizes to 0 under the new constraint.
    let five = tm.mk_int(BigInt::from(5));
    opt.assert(tm.mk_ge(x, five));
    match opt.optimize(&mut tm) {
        OptimizationResult::Optimal { value, .. } => {
            // Returned value is the last objective's optimum: y = 0.
            match tm.get(value).map(|t| t.kind.clone()) {
                Some(TermKind::IntConst(n)) => {
                    assert_eq!(n, BigInt::zero(), "reuse gave wrong optimum for y");
                }
                other => panic!("expected integer optimum, got {other:?}"),
            }
        }
        other => panic!("reuse after lexicographic optimize returned {other:?} (scope leak)"),
    }
}

/// Regression: minimizing an integer objective with only an upper bound is
/// genuinely unbounded below and must be reported `Unbounded` (never a
/// fabricated finite `Optimal`, never a spurious `Unsat`).
#[test]
fn test_unbounded_minimize_reports_unbounded() {
    let mut opt = Optimizer::new();
    let mut tm = TermManager::new();
    opt.set_logic("QF_LIA");
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let hundred = tm.mk_int(BigInt::from(100));
    opt.assert(tm.mk_le(x, hundred));
    opt.minimize(x);
    assert!(
        matches!(opt.optimize(&mut tm), OptimizationResult::Unbounded),
        "unbounded-below integer minimize should report Unbounded"
    );
}

/// Regression: maximizing an integer objective with only a lower bound is
/// unbounded above.
#[test]
fn test_unbounded_maximize_reports_unbounded() {
    let mut opt = Optimizer::new();
    let mut tm = TermManager::new();
    opt.set_logic("QF_LIA");
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let zero = tm.mk_int(BigInt::zero());
    opt.assert(tm.mk_ge(x, zero));
    opt.maximize(x);
    assert!(
        matches!(opt.optimize(&mut tm), OptimizationResult::Unbounded),
        "unbounded-above integer maximize should report Unbounded"
    );
}

/// A bounded objective near (but within) the unbounded threshold must still be
/// optimized to its exact value without overflowing the theory solver.
#[test]
fn test_bounded_large_optimum_no_overflow() {
    let mut opt = Optimizer::new();
    let mut tm = TermManager::new();
    opt.set_logic("QF_LIA");
    let x = tm.mk_var("x", tm.sorts.int_sort);
    // x in [1_000_000, 2_000_000]; minimize -> 1_000_000.
    let lo = tm.mk_int(BigInt::from(1_000_000));
    let hi = tm.mk_int(BigInt::from(2_000_000));
    opt.assert(tm.mk_ge(x, lo));
    opt.assert(tm.mk_le(x, hi));
    opt.minimize(x);
    match opt.optimize(&mut tm) {
        OptimizationResult::Optimal { value, .. } => match tm.get(value).map(|t| t.kind.clone()) {
            Some(TermKind::IntConst(n)) => {
                assert_eq!(n, BigInt::from(1_000_000), "wrong optimum");
            }
            other => panic!("expected integer optimum, got {other:?}"),
        },
        other => panic!("expected Optimal, got {other:?}"),
    }
}
