//! `tests`: tests for `chc`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_chc_system_creation() {
    let terms = TermManager::new();
    let mut system = ChcSystem::new();

    // Declare predicates
    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);
    let err = system.declare_predicate("Err", []);

    assert_eq!(system.num_predicates(), 2);
    assert_eq!(
        system
            .get_predicate(inv)
            .expect("test operation should succeed")
            .name,
        "Inv"
    );
    assert_eq!(
        system
            .get_predicate(err)
            .expect("test operation should succeed")
            .arity(),
        0
    );
}

#[test]
fn test_chc_rules() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);

    // Init rule: x = 0 => Inv(x)
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init_constraint = terms.mk_eq(x, zero);

    system.add_init_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        init_constraint,
        inv,
        [x],
    );

    // Transition rule: Inv(x) /\ x' = x + 1 => Inv(x')
    let x_prime = terms.mk_var("x'", terms.sorts.int_sort);
    let one = terms.mk_int(1);
    let x_plus_one = terms.mk_add([x, one]);
    let trans_constraint = terms.mk_eq(x_prime, x_plus_one);

    system.add_transition_rule(
        [
            ("x".to_string(), terms.sorts.int_sort),
            ("x'".to_string(), terms.sorts.int_sort),
        ],
        [PredicateApp::new(inv, [x])],
        trans_constraint,
        inv,
        [x_prime],
    );

    // Query: Inv(x) /\ x < 0 => false
    let neg_constraint = terms.mk_lt(x, zero);
    system.add_query(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        neg_constraint,
    );

    assert_eq!(system.num_rules(), 3);
    assert_eq!(system.entries().count(), 1);
    assert_eq!(system.queries().count(), 1);
}

#[test]
fn test_rule_indexing() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let p = system.declare_predicate("P", [terms.sorts.int_sort]);
    let q = system.declare_predicate("Q", [terms.sorts.int_sort]);

    let x = terms.mk_var("x", terms.sorts.int_sort);
    let constraint = terms.mk_true();

    // P(x) => Q(x)
    system.add_transition_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(p, [x])],
        constraint,
        q,
        [x],
    );

    // Rules with head Q
    assert_eq!(system.rules_by_head(q).count(), 1);
    assert_eq!(system.rules_by_head(p).count(), 0);

    // Rules using P in body
    assert_eq!(system.rules_using(p).count(), 1);
    assert_eq!(system.rules_using(q).count(), 0);
}

#[test]
fn test_topological_order() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    let p1 = system.declare_predicate("P1", [terms.sorts.int_sort]);
    let p2 = system.declare_predicate("P2", [terms.sorts.int_sort]);
    let p3 = system.declare_predicate("P3", [terms.sorts.int_sort]);

    let x = terms.mk_var("x", terms.sorts.int_sort);
    let constraint = terms.mk_true();

    // P1 => P2, P2 => P3 (acyclic)
    system.add_transition_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(p1, [x])],
        constraint,
        p2,
        [x],
    );
    system.add_transition_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(p2, [x])],
        constraint,
        p3,
        [x],
    );

    let order = system.topological_order();
    assert!(order.is_some());

    let order = order.expect("test operation should succeed");
    let p1_pos = order
        .iter()
        .position(|&id| id == p1)
        .expect("element should be found");
    let p2_pos = order
        .iter()
        .position(|&id| id == p2)
        .expect("element should be found");
    let p3_pos = order
        .iter()
        .position(|&id| id == p3)
        .expect("element should be found");

    // P1 should come before P2, P2 before P3
    assert!(p1_pos < p2_pos);
    assert!(p2_pos < p3_pos);
}
