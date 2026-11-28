//! `tests`: tests for `registry`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_registry_contains_simplify() {
    let reg = default_registry();
    assert!(reg.contains("simplify"));
}

#[test]
fn test_registry_create_simplify_returns_some() {
    let reg = default_registry();
    assert!(reg.create("simplify").is_some());
}

#[test]
fn test_registry_create_unknown_returns_none() {
    let reg = default_registry();
    assert!(reg.create("not-a-real-tactic").is_none());
}

#[test]
fn test_registry_names_sorted() {
    let reg = default_registry();
    let names = reg.names();
    assert!(!names.is_empty());
    assert!(names.contains(&"simplify"));
    // names should be sorted
    let mut sorted = names.clone();
    sorted.sort_unstable();
    assert_eq!(names, sorted);
}

#[test]
fn test_registry_create_produces_independent_instances() {
    let reg = default_registry();
    let _t1 = reg.create("simplify").unwrap();
    let _t2 = reg.create("simplify").unwrap();
    // Two independent instances – just verifying both are Some
}

#[test]
fn test_registry_contains_all_core_tactics() {
    let reg = default_registry();
    let expected = [
        "simplify",
        "propagate-values",
        "bit-blast",
        "ackermannize",
        "ctx-solver-simplify",
        "elim-uncnstr",
        "pb2bv",
        "solve-eqs",
        "fm",
        "nnf",
        "tseitin-cnf",
        "split",
        "aggressive-simplify",
        "lia2card",
        "nla2bv",
        "arith-bounds",
        "factor",
        "bvarray2uf",
        "skip",
    ];
    for name in expected {
        assert!(
            reg.contains(name),
            "default_registry missing tactic: {}",
            name
        );
    }
}

#[test]
fn test_registry_create_skip_returns_subgoals() {
    let reg = default_registry();
    let tactic = reg.create("skip").unwrap();
    let goal = crate::tactic::core::Goal::empty();
    let result = tactic.apply(&goal).expect("skip should not fail");
    assert!(matches!(result, TacticResult::SubGoals(_)));
}

#[test]
fn test_registry_names_count() {
    let reg = default_registry();
    // We register 19 tactics; ensure count is at least 19
    assert!(reg.names().len() >= 19);
}

#[test]
fn test_registry_tactic_names_match_canonical() {
    let reg = default_registry();
    let names = reg.names();
    for name in &names {
        let tactic = reg.create(name).unwrap();
        assert_eq!(
            tactic.name(),
            *name,
            "tactic.name() '{}' does not match registry key '{}'",
            tactic.name(),
            name
        );
    }
}

#[test]
fn test_registry_default_is_empty() {
    let reg = TacticRegistry::default();
    assert!(reg.names().is_empty());
    assert!(!reg.contains("simplify"));
}

#[test]
fn test_registry_register_and_create() {
    let mut reg = TacticRegistry::new();
    reg.register("skip", || Box::new(SkipTactic));
    assert!(reg.contains("skip"));
    let tactic = reg.create("skip").unwrap();
    assert_eq!(tactic.name(), "skip");
}

// ======== ManagedTactic wiring regression tests ========
//
// Wave-1 left `ArithBoundsTactic::apply` and the `Tactic` impls around
// bit-blasting honestly `NotApplicable`/detection-only, because
// `Tactic::apply` has no `TermManager` parameter. These tests confirm
// that by-name lookup on the *managed* path returns the real,
// TermManager-backed implementations instead.

#[test]
fn test_registry_create_managed_unknown_returns_none() {
    let reg = default_registry();
    assert!(reg.create_managed("not-a-real-tactic").is_none());
}

#[test]
fn test_registry_managed_names_contains_arith_bounds_and_bit_blast() {
    let reg = default_registry();
    let names = reg.managed_names();
    assert!(names.contains(&"arith-bounds"));
    assert!(names.contains(&"bit-blast"));
}

#[test]
fn test_registry_managed_tactic_names_match_canonical() {
    let reg = default_registry();
    for name in reg.managed_names() {
        let tactic = reg
            .create_managed(name)
            .expect("managed_names() entries must be creatable");
        assert_eq!(
            tactic.name(),
            name,
            "ManagedTactic::name() '{}' does not match registry key '{}'",
            tactic.name(),
            name
        );
    }
}

#[test]
fn test_registry_managed_arith_bounds_detects_inconsistency() {
    use crate::tactic::core::SolveResult;

    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let ten = manager.mk_int(10);
    let five = manager.mk_int(5);
    let ge = manager.mk_ge(x, ten); // x >= 10
    let le = manager.mk_le(x, five); // x <= 5

    let goal = Goal::new(vec![ge, le]);
    let reg = default_registry();
    let mut tactic = reg
        .create_managed("arith-bounds")
        .expect("arith-bounds must be manager-aware registered");
    let result = tactic
        .apply_with_manager(&goal, &mut manager)
        .expect("analyze should not error");

    assert!(matches!(result, TacticResult::Solved(SolveResult::Unsat)));
}

#[test]
fn test_registry_managed_arith_bounds_drops_redundant_assertion() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let three = manager.mk_int(3);
    let five = manager.mk_int(5);
    let ge5 = manager.mk_ge(x, five); // x >= 5
    let ge3 = manager.mk_ge(x, three); // x >= 3, implied by x >= 5

    let goal = Goal::new(vec![ge5, ge3]);
    let reg = default_registry();
    let mut tactic = reg
        .create_managed("arith-bounds")
        .expect("arith-bounds must be manager-aware registered");
    let result = tactic
        .apply_with_manager(&goal, &mut manager)
        .expect("analyze should not error");

    match result {
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            assert_eq!(goals[0].assertions, vec![ge5]);
        }
        other => panic!("expected SubGoals dropping the redundant assertion, got {other:?}"),
    }
}

#[test]
fn test_registry_managed_bit_blast_produces_pure_boolean_circuit() {
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(3u64, 4);
    let b = manager.mk_bitvec(5u64, 4);
    // Interned raw: `mk_bv_add` folds two literals, and a goal with no BV
    // structure left would be honestly NotApplicable instead of exercising
    // the registry's manager-aware bit-blast path.
    let bv4 = manager.sorts.bitvec(4);
    let sum = manager.intern_term(crate::ast::TermKind::BvAdd(a, b), bv4);
    let expected = manager.mk_bitvec(8u64, 4); // 3 + 5 = 8
    let eq = manager.mk_eq(sum, expected);

    let goal = Goal::new(vec![eq]);
    let reg = default_registry();
    let mut tactic = reg
        .create_managed("bit-blast")
        .expect("bit-blast must be manager-aware registered");
    let result = tactic
        .apply_with_manager(&goal, &mut manager)
        .expect("blast_goal should not error");

    match result {
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            // The blasted circuit for a valid arithmetic identity must
            // simplify away to the Boolean constant `true` -- a real
            // transformation happened, not a pass-through.
            assert_eq!(goals[0].assertions, vec![manager.mk_true()]);
        }
        other => panic!("expected SubGoals with a blasted circuit, got {other:?}"),
    }
}

#[test]
fn test_registry_plain_arith_bounds_stays_honestly_not_applicable() {
    // The plain `Tactic`-only path has no manager access and must stay
    // an honest NotApplicable rather than silently doing (or faking)
    // the real analysis performed on the managed path above.
    let reg = default_registry();
    let tactic = reg.create("arith-bounds").unwrap();
    let goal = Goal::empty();
    let result = tactic.apply(&goal).expect("apply should not error");
    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_registry_plain_bit_blast_is_honestly_not_applicable() {
    // The plain `Tactic`-only path cannot allocate terms, so even a goal
    // with real BitVector content must come back honestly NotApplicable
    // (never a silent goal-unchanged "success", never a partial/incorrect
    // blast).
    let mut manager = TermManager::new();
    let a = manager.mk_bitvec(3u64, 4);
    let b = manager.mk_bitvec(5u64, 4);
    let sum = manager.mk_bv_add(a, b);
    let expected = manager.mk_bitvec(8u64, 4);
    let eq = manager.mk_eq(sum, expected);

    let reg = default_registry();
    let tactic = reg.create("bit-blast").unwrap();
    let goal = Goal::new(vec![eq]);
    let result = tactic.apply(&goal).expect("apply should not error");
    assert!(matches!(result, TacticResult::NotApplicable));
}

#[test]
fn test_registry_plain_transforming_tactics_are_not_applicable() {
    // Every manager-requiring stateless tactic's plain path must be an
    // honest NotApplicable rather than a silent goal-unchanged success
    // (P4-1107). `skip` is intentionally excluded – its name honestly
    // advertises a no-op.
    let reg = default_registry();
    let goal = Goal::empty();
    for name in [
        "simplify",
        "propagate-values",
        "ctx-solver-simplify",
        "aggressive-simplify",
        "elim-uncnstr",
        "solve-eqs",
        "fm",
        "nnf",
        "tseitin-cnf",
        "ackermannize",
        "split",
        "bit-blast",
        "arith-bounds",
    ] {
        let tactic = reg.create(name).unwrap();
        let result = tactic.apply(&goal).expect("apply should not error");
        assert!(
            matches!(result, TacticResult::NotApplicable),
            "plain path of '{name}' must be NotApplicable, got {result:?}"
        );
    }
}

#[test]
fn test_registry_managed_solve_eqs_performs_real_substitution() {
    // The managed path must actually solve `x = 5` and substitute, not
    // return the goal unchanged.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let five = manager.mk_int(5);
    let eq_x5 = manager.mk_eq(x, five); // x = 5
    let x_gt_y = manager.mk_gt(x, y); // x > y

    let goal = Goal::new(vec![eq_x5, x_gt_y]);
    let reg = default_registry();
    let mut tactic = reg
        .create_managed("solve-eqs")
        .expect("solve-eqs must be manager-aware registered");
    let result = tactic
        .apply_with_manager(&goal, &mut manager)
        .expect("apply_mut should not error");

    match result {
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            // The x = 5 equation is consumed and x is substituted, so the
            // transformed goal is strictly smaller than the original and
            // no longer contains the solved equation.
            assert!(
                !goals[0].assertions.contains(&eq_x5),
                "solved equation must be removed"
            );
            assert!(goals[0].assertions.len() < 2);
        }
        other => panic!("expected SubGoals from real solve-eqs, got {other:?}"),
    }
}

#[test]
fn test_registry_managed_simplify_performs_real_simplification() {
    // simplify on `(or true false)` must fold to a solved/true result,
    // not return the goal unchanged.
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();
    let or_tf = manager.mk_or([t, f]); // simplifies to true

    let goal = Goal::new(vec![or_tf]);
    let reg = default_registry();
    let mut tactic = reg
        .create_managed("simplify")
        .expect("simplify must be manager-aware registered");
    let result = tactic
        .apply_with_manager(&goal, &mut manager)
        .expect("apply_mut should not error");

    // `(or true false)` == true, so the single assertion folds away and
    // the goal is solved SAT.
    assert!(matches!(
        result,
        TacticResult::Solved(crate::tactic::core::SolveResult::Sat)
    ));
}

#[test]
fn test_registry_managed_names_cover_transforming_tactics() {
    let reg = default_registry();
    let names = reg.managed_names();
    for expected in [
        "arith-bounds",
        "bit-blast",
        "simplify",
        "propagate-values",
        "ctx-solver-simplify",
        "aggressive-simplify",
        "elim-uncnstr",
        "solve-eqs",
        "fm",
        "nnf",
        "tseitin-cnf",
        "ackermannize",
        "split",
    ] {
        assert!(
            names.contains(&expected),
            "managed registry missing '{expected}'"
        );
    }
}
