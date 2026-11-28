//! `tests`: tests for `trail`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_trail_basic() {
    let mut trail = Trail::new(5);

    assert_eq!(trail.decision_level(), 0);
    assert!(!trail.is_assigned(Var::new(0)));

    trail.new_decision_level();
    trail.assign_decision(Lit::pos(Var::new(0)));

    assert_eq!(trail.decision_level(), 1);
    assert!(trail.is_assigned(Var::new(0)));
    assert!(trail.lit_value(Lit::pos(Var::new(0))).is_true());
    assert!(trail.lit_value(Lit::neg(Var::new(0))).is_false());
}

#[test]
fn test_trail_backtrack() {
    let mut trail = Trail::new(5);

    trail.new_decision_level();
    trail.assign_decision(Lit::pos(Var::new(0)));

    trail.new_decision_level();
    trail.assign_decision(Lit::neg(Var::new(1)));

    assert_eq!(trail.decision_level(), 2);
    assert_eq!(trail.num_assigned(), 2);

    trail.backtrack_to(1);

    assert_eq!(trail.decision_level(), 1);
    assert_eq!(trail.num_assigned(), 1);
    assert!(trail.is_assigned(Var::new(0)));
    assert!(!trail.is_assigned(Var::new(1)));
}

#[test]
fn test_trail_propagation() {
    let mut trail = Trail::new(5);

    trail.new_decision_level();
    trail.assign_decision(Lit::pos(Var::new(0)));
    trail.assign_propagation(Lit::neg(Var::new(1)), ClauseId::new(0));

    assert!(trail.has_pending_propagation());
    assert_eq!(trail.next_to_propagate(), Some(Lit::pos(Var::new(0))));
    assert_eq!(trail.next_to_propagate(), Some(Lit::neg(Var::new(1))));
    assert!(!trail.has_pending_propagation());
}
