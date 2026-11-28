//! `tests`: tests for `graph`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_constraint_graph_creation() {
    let graph = ConstraintGraph::new(true);
    assert_eq!(graph.num_vars(), 0);
    assert!(graph.is_integer());
}

#[test]
fn test_variable_creation() {
    let mut graph = ConstraintGraph::new(true);
    let term1 = TermId::from(1u32);
    let term2 = TermId::from(2u32);

    let var1 = graph.get_or_create_var(term1);
    let var2 = graph.get_or_create_var(term2);

    assert_eq!(graph.num_vars(), 2);
    assert_ne!(var1, var2);
    assert_eq!(graph.get_var(term1), Some(var1));
    assert_eq!(graph.get_term(var1), Some(term1));
}

#[test]
fn test_add_constraint() {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // Add constraint x - y ≤ 5
    let constraint = DiffConstraint::new_leq(x, y, Rational64::from_integer(5), origin);
    let idx = graph.add_constraint(constraint);

    assert_eq!(graph.num_constraints(), 1);
    assert!(graph.get_constraint(idx).is_some());

    // Check that edge y → x exists with weight 5
    let edges: Vec<_> = graph.get_edges(y).collect();
    assert!(!edges.is_empty());
    assert_eq!(edges[0].to, x);
    assert_eq!(edges[0].weight, Rational64::from_integer(5));
}

#[test]
fn test_strict_constraint_integer() {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // Add constraint x - y < 5 (becomes x - y ≤ 4 for integers)
    let constraint = DiffConstraint::new_lt(x, y, Rational64::from_integer(5), origin);
    let effective = constraint.effective_bound(true);

    assert_eq!(effective, Rational64::from_integer(4));
}

#[test]
fn test_push_pop() {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // Level 0: add constraint x - y ≤ 5
    let constraint1 = DiffConstraint::new_leq(x, y, Rational64::from_integer(5), origin);
    graph.add_constraint(constraint1);
    assert_eq!(graph.num_constraints(), 1);

    // Push to level 1
    graph.push();
    assert_eq!(graph.current_level(), 1);

    // Level 1: add constraint x - y ≤ 3
    let constraint2 = DiffConstraint::new_leq(x, y, Rational64::from_integer(3), origin);
    graph.add_constraint(constraint2);
    assert_eq!(graph.num_constraints(), 2);

    // Pop to level 0
    graph.pop(1);
    assert_eq!(graph.current_level(), 0);
    assert_eq!(graph.num_constraints(), 1);

    // Edge for constraint2 should be removed
    let edges: Vec<_> = graph
        .get_edges(y)
        .filter(|e| e.constraint_idx == 1)
        .collect();
    assert!(edges.is_empty());
    // Edge for constraint1 survives.
    assert_eq!(graph.get_edges(y).count(), 1);
}

#[test]
fn source_edges_anchored() {
    let mut graph = ConstraintGraph::new(true);
    let t1 = TermId::from(1u32);
    let t2 = TermId::from(2u32);
    graph.get_or_create_var(t1);
    graph.get_or_create_var(t2);
    // Every node has a 0-weight anchor from SOURCE.
    assert_eq!(graph.get_edges(DiffVar::SOURCE).count(), 2);
    assert!(
        graph
            .get_edges(DiffVar::SOURCE)
            .all(|e| e.weight == Rational64::from_integer(0))
    );
}
