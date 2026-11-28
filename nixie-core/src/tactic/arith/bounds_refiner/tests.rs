//! `tests`: tests for `bounds_refiner`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

#[test]
fn test_bounds_update() {
    let mut bounds = Bounds::default();

    assert!(bounds.update_lower(rat(5), false));
    assert_eq!(bounds.lower, Some(rat(5)));

    // Tighter bound
    assert!(bounds.update_lower(rat(10), false));
    assert_eq!(bounds.lower, Some(rat(10)));

    // Looser bound is rejected
    assert!(!bounds.update_lower(rat(1), false));
    assert_eq!(bounds.lower, Some(rat(10)));
}

#[test]
fn test_bounds_consistency() {
    let mut bounds = Bounds {
        lower: Some(rat(5)),
        upper: Some(rat(10)),
        ..Bounds::default()
    };
    assert!(bounds.is_consistent());

    bounds.upper = Some(rat(3));
    assert!(!bounds.is_consistent());
}

#[test]
fn test_interval_add() {
    let i1 = Interval {
        lower: Some(rat(1)),
        upper: Some(rat(3)),
    };

    let i2 = Interval {
        lower: Some(rat(2)),
        upper: Some(rat(4)),
    };

    let sum = i1.add(&i2).expect("test operation should succeed");
    assert_eq!(sum.lower, Some(rat(3)));
    assert_eq!(sum.upper, Some(rat(7)));
}

#[test]
fn test_bounds_refiner_creation() {
    let config = BoundsRefinerConfig::default();
    let tactic = BoundsRefinerTactic::new(config);
    assert_eq!(tactic.stats().iterations, 0);
}

#[test]
fn test_manager_free_dispatch_is_not_applicable() {
    let tactic = BoundsRefinerTactic::default();
    let result = tactic
        .apply(&Goal::empty())
        .expect("test operation should succeed");
    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_refine_drops_provably_true_constraint() {
    // 0 <= x, x <= 5  ==>  x < 10 is provably true and is dropped.
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let five = manager.mk_int(5);
    let ten = manager.mk_int(10);

    let lower = manager.mk_le(zero, x);
    let upper = manager.mk_le(x, five);
    let implied = manager.mk_lt(x, ten);

    let goal = Goal::new(vec![lower, upper, implied]);
    let mut tactic = BoundsRefinerTactic::default();
    let result = tactic
        .refine(&goal, &mut manager)
        .expect("test operation should succeed");

    match result {
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            assert!(!goals[0].assertions.contains(&implied));
            assert!(goals[0].assertions.contains(&lower));
            assert!(goals[0].assertions.contains(&upper));
        }
        other => panic!("expected SubGoals, got {other:?}"),
    }
}

#[test]
fn test_refine_detects_contradictory_bounds() {
    // 10 <= x and x <= 5 is UNSAT.
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let five = manager.mk_int(5);
    let ten = manager.mk_int(10);

    let lower = manager.mk_le(ten, x);
    let upper = manager.mk_le(x, five);

    let goal = Goal::new(vec![lower, upper]);
    let mut tactic = BoundsRefinerTactic::default();
    let result = tactic
        .refine(&goal, &mut manager)
        .expect("test operation should succeed");

    assert!(matches!(result, TacticResult::Solved(SolveResult::Unsat)));
}

/// Run `body` on a worker thread with a deliberately small (1 MiB) stack,
/// so a recursive walk over a deep term would abort instead of getting
/// away with the main thread's much larger stack.
fn run_with_small_stack<F>(body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(body)
        .expect("thread spawn should succeed")
        .join()
        .expect("deep-nesting walk must not overflow the stack");
}

#[test]
fn test_extract_bounds_handles_deeply_nested_conjunctions() {
    run_with_small_stack(|| {
        const DEPTH: usize = 50_000;

        let mut manager = TermManager::default();
        let bool_sort = manager.sorts.bool_sort;
        let int_sort = manager.sorts.int_sort;
        let x = manager.mk_var("x", int_sort);
        let zero = manager.mk_int(0);
        let five = manager.mk_int(5);

        // `And(And(...And(0 <= x, x <= 5)...), x <= 5)`, nested 50k deep.
        // `intern_term` bypasses `mk_and`'s flattening so the nesting is
        // real.
        let lower = manager.mk_le(zero, x);
        let upper = manager.mk_le(x, five);
        let mut current = lower;
        for _ in 0..DEPTH {
            current = manager.intern_term(TermKind::And(vec![current, upper].into()), bool_sort);
        }

        let mut tactic = BoundsRefinerTactic::default();
        let mut bounds = FxHashMap::default();
        tactic
            .extract_bounds(current, &mut bounds, &manager)
            .expect("deep extraction should succeed");

        let x_bounds = bounds.get("x").expect("x must have bounds");
        assert_eq!(x_bounds.lower, Some(rat(0)));
        assert_eq!(x_bounds.upper, Some(rat(5)));
    });
}

#[test]
fn test_evaluate_interval_handles_deeply_nested_arithmetic() {
    run_with_small_stack(|| {
        const DEPTH: usize = 50_000;

        let mut manager = TermManager::default();
        let int_sort = manager.sorts.int_sort;
        let one = manager.mk_int(1);

        // `((...(1 + 1) + 1...) + 1)`, nested 50k deep. `intern_term`
        // bypasses `mk_add`'s constant folding and flattening.
        let mut current = one;
        for _ in 0..DEPTH {
            current = manager.intern_term(TermKind::Add(vec![current, one].into()), int_sort);
        }

        let tactic = BoundsRefinerTactic::default();
        let bounds = FxHashMap::default();
        let interval = tactic
            .evaluate_interval(current, &bounds, &manager)
            .expect("deep interval evaluation should succeed");

        let expected = rat(DEPTH as i64 + 1);
        assert_eq!(interval.lower, Some(expected.clone()));
        assert_eq!(interval.upper, Some(expected));
    });
}

#[test]
fn test_evaluate_interval_reports_unsupported_terms_as_none() {
    let mut manager = TermManager::default();
    let bool_sort = manager.sorts.bool_sort;
    let flag = manager.mk_var("p", bool_sort);
    let negated = manager.mk_not(flag);

    let tactic = BoundsRefinerTactic::default();
    let bounds = FxHashMap::default();
    assert!(
        tactic
            .evaluate_interval(negated, &bounds, &manager)
            .is_none()
    );
}

#[test]
fn test_refine_keeps_undecided_constraint() {
    // 0 <= x alone says nothing about x <= 5.
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let five = manager.mk_int(5);

    let lower = manager.mk_le(zero, x);
    let undecided = manager.mk_le(x, five);

    let goal = Goal::new(vec![lower, undecided]);
    let mut tactic = BoundsRefinerTactic::default();
    let result = tactic
        .refine(&goal, &mut manager)
        .expect("test operation should succeed");

    assert!(matches!(result, TacticResult::NotApplicable));
}
