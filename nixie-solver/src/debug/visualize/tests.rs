//! `tests`: tests for `visualize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_empty_snapshot() {
    let snap = SolverStateSnapshot::new("test");
    assert_eq!(snap.label, "test");
    assert!(snap.assignments.is_empty());
    assert!(snap.trail.is_empty());
    assert!(snap.conflicts.is_empty());
    assert!(snap.theory_states.is_empty());
}

#[test]
fn test_snapshot_add_assignment() {
    let mut snap = SolverStateSnapshot::new("assign_test");
    snap.add_assignment(VarAssignment {
        var_id: 1,
        name: "x".to_string(),
        bool_value: Some(true),
        theory_value: None,
        decision_level: 0,
    });
    snap.add_assignment(VarAssignment {
        var_id: 2,
        name: "y".to_string(),
        bool_value: Some(false),
        theory_value: Some("42".to_string()),
        decision_level: 1,
    });
    assert_eq!(snap.assignments.len(), 2);
    assert_eq!(snap.assignments[0].name, "x");
    assert_eq!(snap.assignments[1].theory_value.as_deref(), Some("42"));
}

#[test]
fn test_snapshot_format_text() {
    let mut snap = SolverStateSnapshot::new("text_test");
    snap.set_statistics(StatsSnapshot {
        decisions: 10,
        conflicts: 3,
        propagations: 50,
        restarts: 1,
        learned_clauses: 3,
        theory_propagations: 5,
        theory_conflicts: 1,
    });
    snap.add_assignment(VarAssignment {
        var_id: 1,
        name: "p".to_string(),
        bool_value: Some(true),
        theory_value: None,
        decision_level: 0,
    });
    snap.add_trail_entry(TrailDecision {
        var_id: 1,
        value: true,
        level: 0,
        is_propagation: false,
        reason_clause: None,
    });

    let text = snap.format_state_text();
    assert!(text.contains("Solver State: text_test"));
    assert!(text.contains("Decisions:           10"));
    assert!(text.contains("p (v1): bool=true"));
    assert!(text.contains("v1 = true (decide"));
}

#[test]
fn test_snapshot_format_text_with_conflict() {
    let mut snap = SolverStateSnapshot::new("conflict_test");
    snap.add_conflict(ActiveConflict {
        clause_id: 7,
        literals: vec![1, -2, 3],
        description: "Theory conflict in EUF".to_string(),
    });

    let text = snap.format_state_text();
    assert!(text.contains("Active Conflicts"));
    assert!(text.contains("Clause #7"));
    assert!(text.contains("Theory conflict in EUF"));
}

#[test]
fn test_snapshot_format_dot() {
    let mut snap = SolverStateSnapshot::new("dot_test");
    snap.add_trail_entry(TrailDecision {
        var_id: 1,
        value: true,
        level: 0,
        is_propagation: false,
        reason_clause: None,
    });
    snap.add_trail_entry(TrailDecision {
        var_id: 2,
        value: false,
        level: 0,
        is_propagation: true,
        reason_clause: Some(5),
    });

    let dot = snap.format_state_dot();
    assert!(dot.contains("digraph solver_state"));
    assert!(dot.contains("n1"));
    assert!(dot.contains("n2"));
    assert!(dot.contains("shape=box")); // decision
    assert!(dot.contains("shape=ellipse")); // propagation
}

#[test]
fn test_implication_graph_dot_empty() {
    let dot = ImplicationGraphDot::new("empty");
    let output = dot.to_dot();
    assert!(output.contains("digraph empty"));
    assert!(output.contains('}'));
}

#[test]
fn test_implication_graph_dot_from_data() {
    let implications = vec![
        (1_i64, 0_u32, vec![], true), // x1=T at level 0, decision
        (2, 0, vec![1], false),       // x2=T at level 0, propagated from x1
        (-3, 1, vec![], true),        // x3=F at level 1, decision
        (4, 1, vec![2, -3], false),   // x4=T at level 1, propagated from x2, x3
    ];
    let conflict_clause = vec![4, -2];

    let dot = ImplicationGraphDot::from_implication_data(&implications, &conflict_clause);
    let output = dot.to_dot();

    assert!(output.contains("digraph implication_graph"));
    assert!(output.contains("CONFLICT"));
    // Should have decision nodes and propagation nodes
    assert!(output.contains("shape=box")); // decisions
    assert!(output.contains("shape=ellipse")); // propagations
    assert!(output.contains("shape=octagon")); // conflict
}

#[test]
fn test_theory_state_display() {
    let mut snap = SolverStateSnapshot::new("theory_test");
    snap.add_theory_state(TheorySolverState {
        name: "EUF".to_string(),
        num_terms: 15,
        num_equalities: 3,
        num_disequalities: 2,
        is_consistent: true,
        info: vec!["Congruence classes: 5".to_string()],
    });
    snap.add_theory_state(TheorySolverState {
        name: "LRA".to_string(),
        num_terms: 8,
        num_equalities: 1,
        num_disequalities: 0,
        is_consistent: false,
        info: vec![],
    });

    let text = snap.format_state_text();
    assert!(text.contains("EUF: terms=15"));
    assert!(text.contains("consistent"));
    assert!(text.contains("LRA: terms=8"));
    assert!(text.contains("INCONSISTENT"));
    assert!(text.contains("Congruence classes: 5"));
}

/// Regression: the synthetic clause node used to be `100_000 + clause_id`,
/// which collided with a real variable id of `100_000 + clause_id` and
/// silently produced a graph whose reason edge pointed at the wrong node.
#[test]
fn test_dot_node_ids_never_collide_with_large_var_ids() {
    let mut snap = SolverStateSnapshot::new("collide");
    snap.add_trail_entry(TrailDecision {
        var_id: 100_005,
        value: true,
        level: 0,
        is_propagation: false,
        reason_clause: None,
    });
    snap.add_trail_entry(TrailDecision {
        var_id: 7,
        value: false,
        level: 1,
        is_propagation: true,
        reason_clause: Some(5),
    });

    let (clause_base, conflict_base) = snap.dot_id_bases();
    assert!(clause_base > 100_005);
    assert!(conflict_base > clause_base + 5);

    let dot = snap.format_state_dot();
    // The clause node must not reuse the variable node's id.
    assert!(dot.contains("clause #5"));
    assert_eq!(
        dot.matches("n100005 [").count(),
        1,
        "variable node declared exactly once:\n{dot}"
    );
}

/// A reason clause shared by several propagations must be declared once.
#[test]
fn test_shared_reason_clause_node_is_declared_once() {
    let mut snap = SolverStateSnapshot::new("shared");
    for var_id in 1..4 {
        snap.add_trail_entry(TrailDecision {
            var_id,
            value: true,
            level: 0,
            is_propagation: true,
            reason_clause: Some(2),
        });
    }
    let dot = snap.format_state_dot();
    assert_eq!(dot.matches("clause #2").count(), 1, "{dot}");
    assert_eq!(dot.matches("[label=\"reason\"]").count(), 3, "{dot}");
}

#[test]
fn test_dot_labels_and_names_are_escaped() {
    let mut dot = ImplicationGraphDot::new("bad name-with-dashes");
    dot.add_decision_node(1, "x = \"q\"\\nlevel=0");
    dot.add_propagation_node(2, "y");
    dot.add_edge(1, 2, "a\"b");

    let output = dot.to_dot();
    assert!(output.contains("digraph bad_name_with_dashes"), "{output}");
    // Quotes escaped, but the literal `\n` line break preserved.
    assert!(output.contains(r#"x = \"q\"\nlevel=0"#), "{output}");
    assert!(output.contains(r#"[label="a\"b"]"#), "{output}");
}

#[test]
fn test_implication_conflict_node_avoids_large_var_ids() {
    let implications = vec![(999_999_i64, 0_u32, Vec::new(), true)];
    let conflict_clause = vec![999_999];
    let dot = ImplicationGraphDot::from_implication_data(&implications, &conflict_clause);
    let output = dot.to_dot();
    assert!(output.contains("n1000000 [label=\"CONFLICT\""), "{output}");
}

#[test]
fn test_dot_edge_labels() {
    let mut dot = ImplicationGraphDot::new("edges");
    dot.add_decision_node(1, "x1");
    dot.add_propagation_node(2, "x2");
    dot.add_edge(1, 2, "unit");
    dot.add_edge(2, 1, "");

    let output = dot.to_dot();
    assert!(output.contains("n1 -> n2 [label=\"unit\"]"));
    assert!(output.contains("n2 -> n1;"));
}
