//! `tests`: tests for `cube_improve`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;
use nixie_core::tactic::Goal;

fn make_manager_with_bool_vars(count: usize) -> (TermManager, Vec<TermId>) {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let vars: Vec<TermId> = (0..count)
        .map(|i| manager.mk_var(&format!("b{i}"), bool_sort))
        .collect();
    (manager, vars)
}

/// A term nested 100_000 levels deep, walked on a 1 MiB stack. The
/// assertion is that the walk *returns* – a stack overflow aborts the
/// whole process, so returning at all proves it no longer recurses.
///
/// `Sub` is used for the spine because `mk_and`/`mk_or` flatten nested
/// conjunctions/disjunctions and `mk_not` collapses double negation, so
/// none of them can build a deep spine through the public builder.
#[test]
fn test_collect_boolean_vars_deep_term_does_not_overflow() {
    let worker = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        let (mut manager, vars) = make_manager_with_bool_vars(2);
        let mut term = vars[0];
        for _ in 0..100_000 {
            term = manager.mk_sub(term, vars[1]);
        }
        let collected = collect_boolean_vars(&manager, &[term]);
        let activity = collect_activity(&manager, &[term], &collected);
        (collected, activity.len())
    });
    let (collected, activity_len) = match worker.map(std::thread::JoinHandle::join) {
        Ok(Ok(result)) => result,
        _ => panic!("deep-term worker thread did not complete"),
    };
    // Pre-order, left-to-right: the innermost left operand is `b0`,
    // and `b1` is first seen as the right operand of the outermost
    // `Sub`... which is visited after the whole left spine.
    assert_eq!(collected.len(), 2);
    assert_eq!(activity_len, 2);
}

/// A doubling DAG `t_k = (- t_{k-1} t_{k-1})`: 60 levels, 61 distinct
/// hash-consed nodes, 2^60 tree-unfoldings. Without a traversal-pruning
/// visited set both walks re-expand every shared node and never finish.
#[test]
fn test_shared_dag_is_not_re_expanded() {
    let (mut manager, vars) = make_manager_with_bool_vars(1);
    let mut term = vars[0];
    for _ in 0..60 {
        term = manager.mk_sub(term, term);
    }
    let collected = collect_boolean_vars(&manager, &[term]);
    assert_eq!(collected, vec![vars[0]]);
    let activity = collect_activity(&manager, &[term], &collected);
    assert_eq!(activity.len(), 1);
}

/// Semantic pin: variables are reported in first-occurrence pre-order,
/// left-to-right, and each is reported once.
#[test]
fn test_collect_boolean_vars_order_preserved() {
    let (mut manager, vars) = make_manager_with_bool_vars(3);
    // (or b2 (and b0 b1) b0)
    let inner = manager.mk_and(vec![vars[0], vars[1]]);
    let term = manager.mk_or(vec![vars[2], inner, vars[0]]);
    let collected = collect_boolean_vars(&manager, &[term]);
    assert_eq!(collected, vec![vars[2], vars[0], vars[1]]);
}

/// Applying CubeImproveTactic to a goal with Boolean vars should produce
/// at least 2 sub-goals, each containing more assertions than the original.
#[test]
fn test_cube_improve_tactic_emits_subgoals_per_cube() {
    let (mut manager, vars) = make_manager_with_bool_vars(4);
    // Build a goal with all four vars as direct assertions
    let goal = Goal::new(vars.clone());
    let original_len = goal.assertions.len();

    let mut tactic = CubeImproveTactic::new(&mut manager);
    let result = tactic.apply_mut(&goal).expect("tactic application failed");

    match result {
        TacticResult::SubGoals(subgoals) => {
            assert!(
                subgoals.len() >= 2,
                "expected at least 2 sub-goals, got {}",
                subgoals.len()
            );
            for (i, sg) in subgoals.iter().enumerate() {
                assert!(
                    sg.assertions.len() > original_len,
                    "subgoal {} has {} assertions, expected more than original {}",
                    i,
                    sg.assertions.len(),
                    original_len
                );
            }
        }
        other => panic!("expected SubGoals, got {other:?}"),
    }
}

/// The precision field of the original goal should be propagated to all sub-goals.
#[test]
fn test_cube_improve_precision_preserved() {
    use nixie_core::tactic::Precision;

    let (mut manager, vars) = make_manager_with_bool_vars(4);
    let goal = Goal {
        assertions: vars.clone(),
        precision: Precision::Over,
    };

    let mut tactic = CubeImproveTactic::new(&mut manager);
    let result = tactic.apply_mut(&goal).expect("tactic application failed");

    match result {
        TacticResult::SubGoals(subgoals) => {
            assert!(!subgoals.is_empty());
            for (i, sg) in subgoals.iter().enumerate() {
                assert_eq!(
                    sg.precision,
                    Precision::Over,
                    "subgoal {} precision should be Over, got {:?}",
                    i,
                    sg.precision
                );
            }
        }
        other => panic!("expected SubGoals, got {other:?}"),
    }
}
