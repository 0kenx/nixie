//! `tests`: tests for `aggressive_simplify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_aggressive_simplify_ite_same_branches() {
    let mut manager = TermManager::new();
    let cond = manager.mk_var("cond", manager.sorts.bool_sort);
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let ite = manager.mk_ite(cond, x, x);

    let goal = Goal::new(vec![ite]);
    let mut tactic = AggressiveSimplifyTactic::new(&mut manager);
    let result = tactic
        .apply_mut(&goal)
        .expect("test operation should succeed");

    match result {
        TacticResult::SubGoals(goals) => {
            assert_eq!(goals.len(), 1);
            assert_eq!(goals[0].assertions, vec![x]);
        }
        TacticResult::NotApplicable => {
            assert_eq!(goal.assertions, vec![x]);
        }
        other => panic!("expected subgoal, got {other:?}"),
    }
}
