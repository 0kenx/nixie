//! `tests`: tests for `graph`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_doubled_node() {
    let pos = DoubledNode::positive(5);
    let neg = DoubledNode::negative(5);

    assert!(pos.positive);
    assert!(!neg.positive);
    assert_eq!(pos.var_id, neg.var_id);
    assert_eq!(pos.complement(), neg);
    assert_eq!(neg.complement(), pos);
}

#[test]
fn test_graph_creation() {
    let graph = DoubledGraph::new(true);
    assert_eq!(graph.num_vars(), 0);
    assert!(graph.is_integer());
}

#[test]
fn test_add_variable() {
    let mut graph = DoubledGraph::new(true);
    let term1 = TermId::from(1u32);
    let term2 = TermId::from(2u32);

    let var1 = graph.get_or_create_var(term1);
    let var2 = graph.get_or_create_var(term2);

    assert_eq!(graph.num_vars(), 2);
    assert_ne!(var1, var2);
    assert_eq!(graph.get_term(var1), Some(term1));
    assert_eq!(graph.get_var(term1), Some(var1));
}

#[test]
fn test_diff_constraint() {
    let mut graph = DoubledGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // x - y ≤ 5
    let constraint = UtConstraint::diff(x, y, Rational64::from_integer(5), origin);
    graph.add_constraint(constraint);

    assert_eq!(graph.num_constraints(), 1);

    // Check edges: (y⁺ → x⁺) and (x⁻ → y⁻)
    let edges_from_y_pos: Vec<_> = graph.get_edges(DoubledNode::positive(y)).collect();
    assert!(!edges_from_y_pos.is_empty());
}

#[test]
fn test_sum_constraint() {
    let mut graph = DoubledGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // x + y ≤ 10
    let constraint = UtConstraint::sum(x, y, Rational64::from_integer(10), origin);
    graph.add_constraint(constraint);

    assert_eq!(graph.num_constraints(), 1);

    // Check edges: (y⁻ → x⁺) and (x⁻ → y⁺)
    let edges_from_y_neg: Vec<_> = graph.get_edges(DoubledNode::negative(y)).collect();
    assert!(!edges_from_y_neg.is_empty());
}

#[test]
fn test_unary_constraint() {
    let mut graph = DoubledGraph::new(true);
    let term_x = TermId::from(1u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);

    // x ≤ 7
    let constraint = UtConstraint::upper(x, Rational64::from_integer(7), origin);
    graph.add_constraint(constraint);

    assert_eq!(graph.num_constraints(), 1);

    // Check edge: (x⁻ → x⁺, 14) (doubled for unary)
    let edges_from_x_neg: Vec<_> = graph.get_edges(DoubledNode::negative(x)).collect();
    assert!(!edges_from_x_neg.is_empty());
    assert_eq!(
        edges_from_x_neg[0].weight,
        BigDeltaRational::real_only(BigRational::from_integer(14.into()))
    );
}

#[test]
fn test_push_pop() {
    let mut graph = DoubledGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // Level 0
    graph.add_constraint(UtConstraint::diff(
        x,
        y,
        Rational64::from_integer(5),
        origin,
    ));

    graph.push();
    assert_eq!(graph.current_level(), 1);

    // Level 1
    graph.add_constraint(UtConstraint::sum(
        x,
        y,
        Rational64::from_integer(10),
        origin,
    ));
    assert_eq!(graph.num_constraints(), 2);

    graph.pop(1);
    assert_eq!(graph.current_level(), 0);
}
