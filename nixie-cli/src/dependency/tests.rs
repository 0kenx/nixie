//! `tests`: tests for `dependency`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_dependency_graph_creation() {
    let mut graph = DependencyGraph::new();
    graph.add_declaration("x".to_string());
    graph.add_declaration("y".to_string());
    graph.add_assertion(0, "(assert (= x 5))");
    graph.add_assertion(1, "(assert (> y 10))");

    assert_eq!(graph.declared_symbols.len(), 2);
    assert_eq!(graph.assertions.len(), 2);
}

#[test]
fn test_symbol_extraction() {
    let expr = "(and (= x 5) (> y 10))";
    let symbols = DependencyGraph::extract_symbols(expr);

    assert!(symbols.contains("x"));
    assert!(symbols.contains("y"));
    assert!(!symbols.contains("and"));
    assert!(!symbols.contains("="));
}

#[test]
fn test_dependency_analysis() {
    let script = r#"
            (declare-const x Int)
            (declare-const y Int)
            (assert (= x 5))
            (assert (> y 10))
            (assert (= (+ x y) 15))
        "#;

    let graph = analyze_dependencies(script);

    assert_eq!(graph.declared_symbols.len(), 2);
    assert_eq!(graph.assertions.len(), 3);

    // Check that x is used in assertions 0 and 2
    let x_assertions = graph.find_dependent_assertions("x");
    assert!(x_assertions.contains(&0));
    assert!(x_assertions.contains(&2));
}

#[test]
fn test_related_assertions() {
    let script = r#"
            (declare-const x Int)
            (declare-const y Int)
            (assert (= x 5))
            (assert (> y 10))
            (assert (= (+ x y) 15))
        "#;

    let graph = analyze_dependencies(script);

    // Assertion 0 and 2 both use x, so they should be related
    let related = graph.find_related_assertions(0);
    assert!(related.contains(&2));
}

#[test]
fn test_hub_symbols() {
    let mut graph = DependencyGraph::new();
    graph.add_declaration("x".to_string());

    // x is used in 4 assertions
    for i in 0..4 {
        graph.add_assertion(i, &format!("(assert (= x {}))", i));
    }

    let hubs = graph.find_hub_symbols(3);
    assert_eq!(hubs.len(), 1);
    assert_eq!(hubs[0].0, "x");
    assert_eq!(hubs[0].1, 4);
}

#[test]
fn test_statistics() {
    let script = r#"
            (declare-const x Int)
            (declare-const y Int)
            (assert (= x 5))
            (assert (> y 10))
        "#;

    let graph = analyze_dependencies(script);
    let stats = graph.statistics();

    assert_eq!(stats.total_assertions, 2);
    assert_eq!(stats.declared_symbols, 2);
}
