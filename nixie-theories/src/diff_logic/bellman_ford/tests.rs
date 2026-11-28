//! `tests`: tests for `bellman_ford`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::diff_logic::graph::DiffConstraint;
use nixie_core::ast::TermId;

fn create_test_graph() -> ConstraintGraph {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let term_z = TermId::from(3u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);
    let z = graph.get_or_create_var(term_z);

    // x - y ≤ 3, y - z ≤ 2, z - x ≤ 1 (cycle 6 ≥ 0).
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(3),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        y,
        z,
        Rational64::from_integer(2),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        z,
        x,
        Rational64::from_integer(1),
        origin,
    ));

    let _ = (x, y, z);
    graph
}

#[test]
fn test_bellman_ford_no_cycle() {
    let graph = create_test_graph();
    let mut bf = BellmanFord::new();
    match bf.run(&graph) {
        BellmanFordResult::Distances(dists) => {
            assert_eq!(dists.len(), 3);
            // Multi-source: every distance ≤ 0.
            assert!(
                dists
                    .iter()
                    .flatten()
                    .all(|d| *d <= Rational64::from_integer(0))
            );
        }
        BellmanFordResult::NegativeCycle(_) => {
            panic!("Should not detect negative cycle");
        }
    }
}

#[test]
fn test_bellman_ford_negative_cycle() {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let term_z = TermId::from(3u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);
    let z = graph.get_or_create_var(term_z);

    // x - y ≤ -1, y - z ≤ -1, z - x ≤ -1 (cycle -3 < 0).
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(-1),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        y,
        z,
        Rational64::from_integer(-1),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        z,
        x,
        Rational64::from_integer(-1),
        origin,
    ));

    let mut bf = BellmanFord::new();
    match bf.run(&graph) {
        BellmanFordResult::Distances(_) => {
            panic!("Should detect negative cycle");
        }
        BellmanFordResult::NegativeCycle(cycle) => {
            assert!(!cycle.edges.is_empty());
            assert!(cycle.total_weight < Rational64::from_integer(0));
        }
    }
}

#[test]
fn test_spfa_no_cycle() {
    let graph = create_test_graph();
    let mut spfa = Spfa::new();
    match spfa.run(&graph) {
        BellmanFordResult::Distances(dists) => {
            assert_eq!(dists.len(), 3);
        }
        BellmanFordResult::NegativeCycle(_) => {
            panic!("Should not detect negative cycle");
        }
    }
}

#[test]
fn test_spfa_negative_cycle() {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // x - y ≤ -1, y - x ≤ -1 (cycle -2 < 0).
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(-1),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        y,
        x,
        Rational64::from_integer(-1),
        origin,
    ));

    let mut spfa = Spfa::new();
    match spfa.run(&graph) {
        BellmanFordResult::Distances(_) => {
            panic!("Should detect negative cycle");
        }
        BellmanFordResult::NegativeCycle(cycle) => {
            assert!(!cycle.edges.is_empty());
        }
    }
}

#[test]
fn seeded_spfa_updates_distances() {
    // (The former `seed_from` API was removed: relaxing from the new
    // edge's source over cached multi-source distances can be absorbed
    // by a shorter distance from another source and miss a genuinely
    // new negative cycle – the false-SAT regression covered by
    // `incremental_check_absorption_still_detects_cycle` in solver.rs.
    // The multi-source closure itself stays covered above.)
    let mut graph = ConstraintGraph::new(true);
    let tx = TermId::from(1u32);
    let ty = TermId::from(2u32);
    let origin = TermId::from(9u32);
    let x = graph.get_or_create_var(tx);
    let y = graph.get_or_create_var(ty);
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(3),
        origin,
    ));
    let mut spfa = Spfa::new();
    match spfa.run(&graph) {
        BellmanFordResult::Distances(d) => {
            assert_eq!(d[y.id() as usize], Some(Rational64::from_integer(0)));
        }
        _ => panic!("consistent"),
    }
}
