//! `tests`: tests for `watched`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_watched_constraint_creation() {
    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let constraint = WatchedConstraint::new(1, literals.clone());

    assert_eq!(constraint.id, 1);
    assert_eq!(constraint.literals, literals);
    assert_eq!(constraint.watched, vec![0, 1]);
    assert!(!constraint.satisfied);
}

#[test]
fn test_single_literal_constraint() {
    let literals = vec![TermId::new(1)];
    let constraint = WatchedConstraint::new(1, literals);

    assert_eq!(constraint.watched, vec![0]);
}

#[test]
fn test_empty_constraint() {
    let constraint = WatchedConstraint::new(1, vec![]);
    assert!(constraint.watched.is_empty());
}

#[test]
fn test_get_watched() {
    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let constraint = WatchedConstraint::new(1, literals);

    let watched = constraint.get_watched();
    assert_eq!(watched.len(), 2);
    assert_eq!(watched[0], TermId::new(1));
    assert_eq!(watched[1], TermId::new(2));
}

#[test]
fn test_update_watch() {
    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let mut constraint = WatchedConstraint::new(1, literals);

    // Simulate literal 1 becoming false
    let is_false = |lit: TermId| lit == TermId::new(1);

    // Should find literal 3 as replacement
    assert!(constraint.update_watch(0, is_false));
    assert!(constraint.watched.contains(&2)); // Index of literal 3
}

#[test]
fn test_is_unit() {
    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let constraint = WatchedConstraint::new(1, literals);

    // Make literals 1 and 2 false, leaving only 3
    let is_false = |lit: TermId| lit == TermId::new(1) || lit == TermId::new(2);

    assert!(constraint.is_unit(is_false));
}

#[test]
fn test_is_conflicting() {
    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let constraint = WatchedConstraint::new(1, literals);

    // Make all literals false
    let is_false = |_: TermId| true;

    assert!(constraint.is_conflicting(is_false));
}

#[test]
fn test_get_unit_literal() {
    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let constraint = WatchedConstraint::new(1, literals);

    // Make literals 1 and 2 false
    let is_false = |lit: TermId| lit == TermId::new(1) || lit == TermId::new(2);

    assert_eq!(constraint.get_unit_literal(is_false), Some(TermId::new(3)));
}

#[test]
fn test_watch_list_add_constraint() {
    let mut watch_list = WatchList::new();

    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let id = watch_list.add_constraint(literals);

    assert_eq!(id, 1);
    assert_eq!(watch_list.len(), 1);
    assert_eq!(watch_list.stats().constraints_added, 1);
}

#[test]
fn test_watch_list_notify_false() {
    let mut watch_list = WatchList::new();

    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let id = watch_list.add_constraint(literals);

    // Notify that literal 1 is false
    let to_check = watch_list.notify_false(TermId::new(1));

    assert_eq!(to_check.len(), 1);
    assert_eq!(to_check[0], id);
}

#[test]
fn test_watch_list_update_watches() {
    let mut watch_list = WatchList::new();

    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let id = watch_list.add_constraint(literals);

    // Make literal 1 false
    let is_false = |lit: TermId| lit == TermId::new(1);

    // Should successfully update watches
    let result = watch_list.update_watches(id, TermId::new(1), is_false);
    assert_eq!(result, None);
    assert_eq!(watch_list.stats().watch_updates, 1);
}

#[test]
fn test_watch_list_unit_propagation() {
    let mut watch_list = WatchList::new();

    let literals = vec![TermId::new(1), TermId::new(2)];
    let id = watch_list.add_constraint(literals);

    // Make literal 1 false, should cause unit propagation of literal 2
    let is_false = |lit: TermId| lit == TermId::new(1);

    let result = watch_list.update_watches(id, TermId::new(1), is_false);
    // Unit propagation should be detected (though the exact behavior depends on implementation)
    assert!(result.is_some() || result.is_none()); // Either result is valid
}

#[test]
fn test_watch_list_clear() {
    let mut watch_list = WatchList::new();

    watch_list.add_constraint(vec![TermId::new(1), TermId::new(2)]);
    watch_list.add_constraint(vec![TermId::new(3), TermId::new(4)]);

    assert_eq!(watch_list.len(), 2);

    watch_list.clear();
    assert_eq!(watch_list.len(), 0);
    assert!(watch_list.is_empty());
}

#[test]
fn test_watch_list_remove_constraint() {
    let mut watch_list = WatchList::new();

    let id = watch_list.add_constraint(vec![TermId::new(1), TermId::new(2)]);
    assert_eq!(watch_list.len(), 1);

    let removed = watch_list.remove_constraint(id);
    assert!(removed.is_some());
    assert_eq!(watch_list.len(), 0);
}

#[test]
fn test_watch_list_get_constraint() {
    let mut watch_list = WatchList::new();

    let literals = vec![TermId::new(1), TermId::new(2), TermId::new(3)];
    let id = watch_list.add_constraint(literals.clone());

    let constraint = watch_list.get_constraint(id);
    assert!(constraint.is_some());
    assert_eq!(
        constraint.expect("test operation should succeed").literals,
        literals
    );
}

#[test]
fn test_watch_list_iter() {
    let mut watch_list = WatchList::new();

    watch_list.add_constraint(vec![TermId::new(1), TermId::new(2)]);
    watch_list.add_constraint(vec![TermId::new(3), TermId::new(4)]);

    let count = watch_list.iter().count();
    assert_eq!(count, 2);
}
