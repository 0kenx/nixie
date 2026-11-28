//! `tests`: tests for `resolution_graph`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_resolution_graph_creation() {
    let graph = ResolutionGraph::new();
    assert_eq!(graph.num_nodes(), 0);
}

#[test]
fn test_add_clause() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);
    let v1 = Var(1);

    let clause1 = vec![Lit::pos(v0), Lit::pos(v1)];
    let id1 = graph.add_clause(clause1.clone(), 0);

    assert_eq!(id1, 0);
    assert_eq!(graph.num_nodes(), 1);

    // Adding same clause should return same ID
    let id2 = graph.add_clause(clause1, 0);
    assert_eq!(id1, id2);
    assert_eq!(graph.num_nodes(), 1);
}

#[test]
fn test_add_decision() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);

    let id = graph.add_decision(Lit::pos(v0), 1);
    assert_eq!(id, 0);
    assert_eq!(graph.num_nodes(), 1);

    let node = graph
        .get_node(id)
        .expect("Decision node must exist in graph");
    assert!(node.is_decision());
    assert_eq!(node.decision_level(), 1);
}

#[test]
fn test_resolution() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);
    let v1 = Var(1);

    // Clause 1: x0 ∨ x1
    let clause1 = vec![Lit::pos(v0), Lit::pos(v1)];
    let id1 = graph.add_clause(clause1, 0);

    // Clause 2: ~x0 ∨ x1
    let clause2 = vec![Lit::neg(v0), Lit::pos(v1)];
    let id2 = graph.add_clause(clause2, 0);

    // Resolution on x0 produces: x1
    let result = vec![Lit::pos(v1)];
    let id3 = graph.add_resolution(id1, id2, v0, result, 1);

    assert_eq!(graph.num_nodes(), 3);

    let node = graph
        .get_node(id3)
        .expect("Resolution node must exist in graph");
    assert_eq!(node.parents().len(), 2);
    assert_eq!(node.resolved_var(), Some(v0));
    assert_eq!(graph.stats().resolutions, 1);
}

#[test]
fn test_compute_depth() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);
    let v1 = Var(1);

    // Build a simple resolution chain
    let id1 = graph.add_clause(vec![Lit::pos(v0)], 0);
    let id2 = graph.add_clause(vec![Lit::neg(v0), Lit::pos(v1)], 0);
    let id3 = graph.add_resolution(id1, id2, v0, vec![Lit::pos(v1)], 1);

    assert_eq!(graph.compute_depth(id1), 1); // Leaf
    assert_eq!(graph.compute_depth(id2), 1); // Leaf
    assert_eq!(graph.compute_depth(id3), 2); // One level above leaves
}

/// A node id that is not in the graph has no depth. This used to index
/// the node vector directly and panic.
#[test]
fn test_compute_depth_unknown_node_is_zero() {
    let graph = ResolutionGraph::new();
    assert_eq!(graph.compute_depth(42), 0);
}

/// Regression: the previous walk shared one `visited` set across the
/// whole traversal and never unwound it, so the *second* visit to a
/// shared parent contributed depth 0 and the reported depth was too
/// small. Here `mid1` and `mid2` share the leaf `root`, and the top
/// node has both as parents.
#[test]
fn test_compute_depth_counts_shared_parents_correctly() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);
    let v1 = Var(1);
    let v2 = Var(2);

    let leaf_a = graph.add_clause(vec![Lit::pos(v0)], 0);
    let leaf_b = graph.add_clause(vec![Lit::neg(v0), Lit::pos(v1)], 0);
    let mid1 = graph.add_resolution(leaf_a, leaf_b, v0, vec![Lit::pos(v1)], 1);
    let leaf_c = graph.add_clause(vec![Lit::neg(v1), Lit::pos(v2)], 0);
    let mid2 = graph.add_resolution(mid1, leaf_c, v1, vec![Lit::pos(v2)], 2);
    let top = graph.add_resolution(mid1, mid2, v2, vec![Lit::pos(v2), Lit::neg(v0)], 3);

    assert_eq!(graph.compute_depth(mid1), 2);
    assert_eq!(graph.compute_depth(mid2), 3);
    // 1 + max(depth(mid1)=2, depth(mid2)=3) = 4. The old walk visited
    // `mid1` first, marked its subtree, and then scored `mid2` as 0,
    // reporting 3.
    assert_eq!(graph.compute_depth(top), 4);
}

/// A 100_000-deep resolution chain on a 1 MiB stack: the assertion is
/// that `compute_depth` returns at all (a stack overflow aborts the
/// process), plus that the depth it reports is exact.
#[test]
fn test_compute_depth_deep_chain_does_not_overflow() {
    let worker = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        const CHAIN: usize = 100_000;
        let mut graph = ResolutionGraph::new();
        let v0 = Var(0);
        let mut current = graph.add_clause(vec![Lit::pos(v0)], 0);
        for level in 1..=CHAIN {
            let side = graph.add_clause(vec![Lit::neg(Var(level as u32))], 0);
            current =
                graph.add_resolution(current, side, v0, vec![Lit::pos(Var(level as u32))], level);
        }
        (graph.compute_depth(current), CHAIN)
    });
    let (depth, chain) = match worker.map(std::thread::JoinHandle::join) {
        Ok(Ok(result)) => result,
        _ => panic!("deep-chain depth worker thread did not complete"),
    };
    assert_eq!(depth, chain + 1);
}

#[test]
fn test_analyze() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);
    let v1 = Var(1);

    let id1 = graph.add_clause(vec![Lit::pos(v0)], 0);
    let id2 = graph.add_clause(vec![Lit::neg(v0), Lit::pos(v1)], 0);
    graph.add_resolution(id1, id2, v0, vec![Lit::pos(v1)], 1);

    graph.analyze();

    assert_eq!(graph.stats().resolutions, 1);
    assert!(graph.stats().max_depth > 0);
}

#[test]
fn test_frequent_vars() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);
    let v1 = Var(1);
    let v2 = Var(2);

    // Multiple resolutions on v0
    let id1 = graph.add_clause(vec![Lit::pos(v0)], 0);
    let id2 = graph.add_clause(vec![Lit::neg(v0), Lit::pos(v1)], 0);
    graph.add_resolution(id1, id2, v0, vec![Lit::pos(v1)], 1);

    let id3 = graph.add_clause(vec![Lit::pos(v0), Lit::pos(v2)], 0);
    let id4 = graph.add_clause(vec![Lit::neg(v0)], 0);
    graph.add_resolution(id3, id4, v0, vec![Lit::pos(v2)], 1);

    let freq = graph.get_frequent_vars(10);
    assert!(!freq.is_empty());
    assert_eq!(freq[0].0, v0); // v0 should be most frequent
    assert_eq!(freq[0].1, 2); // Resolved twice
}

#[test]
fn test_resolution_analyzer() {
    let mut analyzer = ResolutionAnalyzer::new();
    assert!(analyzer.is_enabled());

    let v0 = Var(0);
    let v1 = Var(1);

    let id1 = analyzer.graph_mut().add_clause(vec![Lit::pos(v0)], 0);
    let id2 = analyzer
        .graph_mut()
        .add_clause(vec![Lit::neg(v0), Lit::pos(v1)], 0);
    analyzer
        .graph_mut()
        .add_resolution(id1, id2, v0, vec![Lit::pos(v1)], 1);

    analyzer.analyze();

    // v0 should have some importance since it was resolved on
    assert!(analyzer.variable_importance(v0) > 0.0);
}

#[test]
fn test_important_vars() {
    let mut analyzer = ResolutionAnalyzer::new();
    let v0 = Var(0);
    let v1 = Var(1);
    let v2 = Var(2);

    // Create multiple resolutions
    let id1 = analyzer.graph_mut().add_clause(vec![Lit::pos(v0)], 0);
    let id2 = analyzer
        .graph_mut()
        .add_clause(vec![Lit::neg(v0), Lit::pos(v1)], 0);
    analyzer
        .graph_mut()
        .add_resolution(id1, id2, v0, vec![Lit::pos(v1)], 1);

    let id3 = analyzer
        .graph_mut()
        .add_clause(vec![Lit::pos(v0), Lit::pos(v2)], 0);
    let id4 = analyzer.graph_mut().add_clause(vec![Lit::neg(v0)], 0);
    analyzer
        .graph_mut()
        .add_resolution(id3, id4, v0, vec![Lit::pos(v2)], 1);

    analyzer.analyze();

    let important = analyzer.get_important_vars(2);
    assert!(!important.is_empty());
    assert_eq!(important[0].0, v0); // v0 should be most important
}

#[test]
fn test_clear() {
    let mut analyzer = ResolutionAnalyzer::new();
    let v0 = Var(0);

    analyzer.graph_mut().add_clause(vec![Lit::pos(v0)], 0);
    assert_eq!(analyzer.graph().num_nodes(), 1);

    analyzer.clear();
    assert_eq!(analyzer.graph().num_nodes(), 0);
}

#[test]
fn test_clause_quality() {
    let mut graph = ResolutionGraph::new();
    let v0 = Var(0);
    let v1 = Var(1);

    let id1 = graph.add_clause(vec![Lit::pos(v0)], 0);
    let id2 = graph.add_clause(vec![Lit::neg(v0), Lit::pos(v1)], 0);
    let id3 = graph.add_resolution(id1, id2, v0, vec![Lit::pos(v1)], 1);

    graph.analyze();

    // Leaf clauses should have better quality (lower score) than derived clauses
    let quality1 = graph.clause_quality(id1);
    let quality3 = graph.clause_quality(id3);

    assert!(quality1 <= quality3);
}

#[test]
fn test_disabled_analyzer() {
    let mut analyzer = ResolutionAnalyzer::new();
    analyzer.set_enabled(false);
    assert!(!analyzer.is_enabled());

    let v0 = Var(0);
    analyzer.graph_mut().add_clause(vec![Lit::pos(v0)], 0);

    // Analyze should do nothing when disabled
    analyzer.analyze();
    assert!(analyzer.var_scores.is_empty());
}
