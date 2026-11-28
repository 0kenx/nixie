//! `tests`: tests for `arith_bounds`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

#[test]
fn test_tactic_creation() {
    let tactic = ArithBoundsTactic::default_config();
    assert_eq!(tactic.stats().goals_processed, 0);
}

#[test]
fn test_bound_consistency() {
    let mut bound = Bound::unbounded();
    bound.lower = Some(BigRational::from_integer(BigInt::from(5)));
    bound.upper = Some(BigRational::from_integer(BigInt::from(10)));

    assert!(bound.is_consistent());
}

#[test]
fn test_bound_inconsistency() {
    let mut bound = Bound::unbounded();
    bound.lower = Some(BigRational::from_integer(BigInt::from(10)));
    bound.upper = Some(BigRational::from_integer(BigInt::from(5)));

    assert!(!bound.is_consistent());
}

#[test]
fn test_bound_intersect() {
    let mut bound1 = Bound::unbounded();
    bound1.lower = Some(BigRational::from_integer(BigInt::from(0)));
    bound1.upper = Some(BigRational::from_integer(BigInt::from(10)));

    let mut bound2 = Bound::unbounded();
    bound2.lower = Some(BigRational::from_integer(BigInt::from(5)));
    bound2.upper = Some(BigRational::from_integer(BigInt::from(15)));

    bound1.intersect(&bound2);

    assert_eq!(
        bound1.lower,
        Some(BigRational::from_integer(BigInt::from(5)))
    );
    assert_eq!(
        bound1.upper,
        Some(BigRational::from_integer(BigInt::from(10)))
    );
}

#[test]
fn test_add_bound() {
    let mut tactic = ArithBoundsTactic::default_config();

    let mut bound = Bound::unbounded();
    bound.lower = Some(BigRational::from_integer(BigInt::from(0)));

    tactic.add_bound(0, bound);

    assert!(tactic.get_bound(0).is_some());
    assert_eq!(tactic.stats().bounds_discovered, 1);
}

// Regression tests for the previously-permanent-NotApplicable stub:
// `analyze` must do real term-aware bounds analysis.

#[test]
fn test_analyze_detects_inconsistency() {
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let ten = manager.mk_int(10);
    let five = manager.mk_int(5);
    let ge = manager.mk_ge(x, ten); // x >= 10
    let le = manager.mk_le(x, five); // x <= 5

    let goal = Goal::new(vec![ge, le]);
    let mut tactic = ArithBoundsTactic::default_config();
    let result = tactic
        .analyze(&goal, &manager)
        .expect("test operation should succeed");

    assert!(matches!(result, TacticResult::Solved(SolveResult::Unsat)));
}

#[test]
fn test_analyze_not_applicable_without_literal_bounds() {
    let mut manager = TermManager::default();
    let bool_sort = manager.sorts.bool_sort;
    let p = manager.mk_var("p", bool_sort);

    let goal = Goal::new(vec![p]);
    let mut tactic = ArithBoundsTactic::default_config();
    let result = tactic
        .analyze(&goal, &manager)
        .expect("test operation should succeed");

    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_analyze_drops_assertion_implied_by_others() {
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let three = manager.mk_int(3);
    let five = manager.mk_int(5);
    let ge5 = manager.mk_ge(x, five); // x >= 5
    let ge3 = manager.mk_ge(x, three); // x >= 3 (implied by x >= 5)

    let goal = Goal::new(vec![ge5, ge3]);
    let mut tactic = ArithBoundsTactic::default_config();
    let result = tactic
        .analyze(&goal, &manager)
        .expect("test operation should succeed");

    match result {
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            assert_eq!(goals[0].assertions, vec![ge5]);
        }
        other => panic!("expected SubGoals dropping the redundant assertion, got {other:?}"),
    }
}

#[test]
fn test_analyze_never_uses_an_assertion_to_justify_itself() {
    // A single literal bound must never be treated as "provably true"
    // (and therefore droppable) using only its own contribution --
    // that would silently discard the constraint and unsoundly widen
    // the goal.
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let five = manager.mk_int(5);
    let ge5 = manager.mk_ge(x, five); // x >= 5, alone

    let goal = Goal::new(vec![ge5]);
    let mut tactic = ArithBoundsTactic::default_config();
    let result = tactic
        .analyze(&goal, &manager)
        .expect("test operation should succeed");

    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_analyze_keeps_one_of_two_identical_bounds() {
    // Regression: two syntactically-identical bounds `x >= 5, x >= 5`
    // must NOT both be dropped. Dropping both would yield an empty goal
    // that still carries `Precision::Precise` and admits `x = 0`, which
    // the original forbids – a model-widening (unsound) transformation.
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let five = manager.mk_int(5);
    let ge5a = manager.mk_ge(x, five); // x >= 5
    let ge5b = manager.mk_ge(x, five); // x >= 5 (same term)

    let goal = Goal::new(vec![ge5a, ge5b]);
    let mut tactic = ArithBoundsTactic::default_config();
    let result = tactic
        .analyze(&goal, &manager)
        .expect("test operation should succeed");

    match result {
        // Either untouched, or exactly one copy dropped – but never both.
        TacticResult::NotApplicable => {}
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            assert_eq!(
                goals[0].assertions.len(),
                1,
                "must retain the bound, not drop both copies"
            );
            assert_eq!(goals[0].assertions[0], ge5a);
        }
        other => panic!("unexpected result {other:?}"),
    }
}

#[test]
fn test_analyze_keeps_one_of_two_equivalent_bounds() {
    // Regression: `x >= 5` and `5 <= x` are syntactically distinct but
    // logically equivalent. They must not mutually justify each other's
    // removal (which would drop both and lose the bound entirely).
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let five = manager.mk_int(5);
    let ge = manager.mk_ge(x, five); // x >= 5
    let le = manager.mk_le(five, x); // 5 <= x  (equivalent)

    let goal = Goal::new(vec![ge, le]);
    let mut tactic = ArithBoundsTactic::default_config();
    let result = tactic
        .analyze(&goal, &manager)
        .expect("test operation should succeed");

    match result {
        TacticResult::NotApplicable => {}
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            assert_eq!(
                goals[0].assertions.len(),
                1,
                "must retain one bound, not drop both equivalent copies"
            );
        }
        other => panic!("unexpected result {other:?}"),
    }
}
