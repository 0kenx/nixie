//! `tests`: tests for `term_graph`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_term_graph_creation() {
    let graph = TermGraph::new();
    assert_eq!(graph.nodes.len(), 0);
    assert!(graph.roots().is_empty());
}

#[test]
fn test_term_node_creation() {
    let t = TermId::from(1u32);
    let node = TermNode::new(t, TermNodeKind::Variable);
    assert_eq!(node.term_id, t);
    assert_eq!(node.kind, TermNodeKind::Variable);
    assert_eq!(node.occurrences, 1);
}

#[test]
fn test_term_graph_config() {
    let config = TermGraphConfig::default();
    assert_eq!(config.max_depth, 100);
    assert!(config.track_occurrences);
    assert!(config.compute_influence);
}

#[test]
fn test_classify_term() {
    use crate::interner::Key;
    assert_eq!(
        TermGraph::classify_term(&TermKind::Var(
            crate::interner::Spur::try_from_usize(0).expect("valid")
        )),
        TermNodeKind::Variable
    );
    assert_eq!(
        TermGraph::classify_term(&TermKind::True),
        TermNodeKind::Constant
    );
    assert_eq!(
        TermGraph::classify_term(&TermKind::IntConst(42.into())),
        TermNodeKind::Constant
    );
}

#[test]
fn test_term_graph_stats() {
    let stats = TermGraphStats::default();
    assert_eq!(stats.num_nodes, 0);
    assert_eq!(stats.num_edges, 0);
    assert_eq!(stats.max_depth, 0);
}

#[test]
fn test_empty_graph_operations() {
    let graph = TermGraph::new();
    let t = TermId::from(1u32);

    assert!(graph.get_node(t).is_none());
    assert!(graph.terms_with_variable(t).is_empty());
    assert!(!graph.is_shared_variable(t));
    assert_eq!(graph.variable_influence(t), 0);
}

#[test]
fn test_bfs_traversal_empty() {
    let graph = TermGraph::new();
    let t = TermId::from(1u32);
    let result = graph.bfs_traversal(t);
    assert_eq!(result, vec![t]);
}

#[test]
fn test_apply_children_are_tracked() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let fx = manager.mk_apply("f", [x], int_sort);
    let one = manager.mk_int(1);
    let formula = manager.mk_gt(fx, one);

    let graph = TermGraph::from_formula(formula, &manager);

    // `f(x)`'s argument must be reachable, and `x` must be free in the
    // whole formula: the old catch-all dropped `Apply` children.
    let node = graph.get_node(fx).expect("apply node present");
    assert_eq!(node.children, vec![x]);
    assert!(graph.variables().contains(&x));
    let root = graph.get_node(formula).expect("root node present");
    assert!(root.free_vars.contains(&x));
    assert!(graph.identify_important_variables().contains(&x));
}

#[test]
fn test_free_vars_with_shared_subterm() {
    // `x` first appears deep inside the left conjunct and is shared with
    // a shallow occurrence on the right; a depth-ordered bottom-up pass
    // would visit the shallow parent before the deep child.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let mut deep = x;
    for _ in 0..8 {
        deep = manager.mk_apply("f", [deep], int_sort);
    }
    let zero = manager.mk_int(0);
    let left = manager.mk_gt(deep, zero);
    let right = manager.mk_gt(x, zero);
    let formula = manager.mk_and([left, right]);

    let graph = TermGraph::from_formula(formula, &manager);
    let root = graph.get_node(formula).expect("root node present");
    assert!(root.free_vars.contains(&x));
    let right_node = graph.get_node(right).expect("right node present");
    assert!(right_node.free_vars.contains(&x));
}

#[test]
fn test_build_graph_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let mut term = manager.mk_var("x", int_sort);
            for _ in 0..60_000 {
                term = manager.mk_apply("f", [term], int_sort);
            }
            let graph = TermGraph::from_formula(term, &manager);
            graph.stats().num_nodes
        })
        .expect("thread spawn should succeed");

    // The whole chain is analyzed: no silent truncation at depth 100.
    let num_nodes = handle.join().expect("deep build_graph must not overflow");
    assert_eq!(num_nodes, 60_001);
}

#[test]
fn test_comparison_subformulas_empty() {
    let graph = TermGraph::new();
    assert!(graph.comparison_subformulas().is_empty());
}
