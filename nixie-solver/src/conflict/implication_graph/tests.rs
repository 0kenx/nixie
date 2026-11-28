//! `tests`: tests for `implication_graph`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn lit(n: i32) -> Lit {
    Lit::from_dimacs(n)
}

#[test]
fn test_graph_creation() {
    let graph = ImplicationGraph::new();
    assert_eq!(graph.num_nodes(), 0);
    assert_eq!(graph.current_level(), 0);
}

#[test]
fn test_add_decision() {
    let mut graph = ImplicationGraph::new();

    graph.add_decision(lit(1), 1);

    assert_eq!(graph.num_nodes(), 1);
    assert_eq!(graph.get_level(lit(1)), Some(1));
    assert_eq!(graph.current_level(), 1);
}

#[test]
fn test_add_propagation() {
    let mut graph = ImplicationGraph::new();

    graph.add_decision(lit(1), 1);
    graph.add_propagation(lit(2), 1, vec![lit(1)]);

    assert_eq!(graph.num_nodes(), 2);
    assert_eq!(graph.get_antecedents(lit(2)), Some(&[lit(1)][..]));
}

#[test]
fn test_get_level() {
    let mut graph = ImplicationGraph::new();

    graph.add_decision(lit(1), 1);
    graph.add_decision(lit(2), 2);

    assert_eq!(graph.get_level(lit(1)), Some(1));
    assert_eq!(graph.get_level(lit(2)), Some(2));
    assert_eq!(graph.get_level(lit(3)), None);
}

#[test]
fn test_backjump_level() {
    let mut graph = ImplicationGraph::new();

    graph.add_decision(lit(1), 1);
    graph.add_decision(lit(2), 2);
    graph.add_decision(lit(3), 3);

    let clause = vec![lit(1), lit(2), lit(3)];
    let level = graph.compute_backjump_level(&clause);

    assert_eq!(level, 2); // Second-highest level
}

#[test]
fn test_backtrack() {
    let mut graph = ImplicationGraph::new();

    graph.add_decision(lit(1), 1);
    graph.add_decision(lit(2), 2);
    graph.add_decision(lit(3), 3);

    graph.backtrack(1);

    assert_eq!(graph.num_nodes(), 1);
    assert_eq!(graph.get_level(lit(1)), Some(1));
    assert_eq!(graph.get_level(lit(2)), None);
    assert_eq!(graph.get_level(lit(3)), None);
}

#[test]
fn test_clear() {
    let mut graph = ImplicationGraph::new();

    graph.add_decision(lit(1), 1);
    graph.add_decision(lit(2), 2);

    graph.clear();

    assert_eq!(graph.num_nodes(), 0);
    assert_eq!(graph.current_level(), 0);
}

#[test]
fn test_find_first_uip() {
    let mut graph = ImplicationGraph::new();

    graph.add_decision(lit(1), 1);
    graph.add_propagation(lit(2), 1, vec![lit(1)]);
    graph.add_propagation(lit(3), 1, vec![lit(2)]);

    let conflict = vec![lit(3)];
    let uip = graph.find_first_uip(&conflict, 1);

    assert!(uip.is_some());
}

#[test]
fn test_compaction() {
    let config = ImplicationGraphConfig {
        enable_compaction: true,
        max_size: 2,
    };

    let mut graph = ImplicationGraph::with_config(config);

    graph.add_decision(lit(1), 1);
    graph.add_decision(lit(2), 2);
    graph.add_decision(lit(3), 3); // Should trigger compaction

    assert!(graph.stats().compactions > 0);
}
