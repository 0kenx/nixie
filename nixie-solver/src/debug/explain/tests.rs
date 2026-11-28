//! `tests`: tests for `explain`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_conflict_explainer_new() {
    let explainer = ConflictExplainer::new();
    assert_eq!(explainer.num_conflicts(), 0);
}

#[test]
fn test_record_and_explain_conflict() {
    let mut explainer = ConflictExplainer::new();
    explainer.register_assertion(0, "x > 0");
    explainer.register_assertion(1, "x < 0");

    explainer.record_propagation(PropagationStep {
        literal: 1,
        description: "x1 = true (from x > 0)".to_string(),
        reason_clause: Some(0),
        level: 0,
    });
    explainer.record_propagation(PropagationStep {
        literal: -2,
        description: "x2 = false (from x < 0)".to_string(),
        reason_clause: Some(1),
        level: 0,
    });

    explainer.record_conflict(
        5,
        vec![0, 1],
        Some(TheoryConflictInfo {
            theory: "LRA".to_string(),
            reason: "x > 0 AND x < 0 is contradictory".to_string(),
            involved_terms: vec!["x".to_string()],
        }),
    );

    assert_eq!(explainer.num_conflicts(), 1);

    let explanation = explainer.explain_conflict(5);
    assert!(explanation.is_some());
    let expl = explanation.expect("should have explanation");
    assert_eq!(expl.clause_id, 5);
    assert_eq!(expl.contributing_assertions, vec![0, 1]);
    assert!(expl.theory_info.is_some());
    assert_eq!(expl.propagation_chain.len(), 2);
}

#[test]
fn test_explain_unsat() {
    let mut explainer = ConflictExplainer::new();
    explainer.register_assertion(0, "p");
    explainer.register_assertion(1, "NOT p");

    explainer.record_conflict(1, vec![0, 1], None);

    let unsat = explainer.explain_unsat();
    assert_eq!(unsat.all_assertions, vec![0, 1]);
    assert!(!unsat.summary.is_empty());
    assert_eq!(unsat.conflict_chain.len(), 1);
}

#[test]
fn test_format_conflict_explanation() {
    let explanation = ConflictExplanation {
        clause_id: 3,
        contributing_assertions: vec![0, 1, 2],
        propagation_chain: vec![
            PropagationStep {
                literal: 1,
                description: "x = true".to_string(),
                reason_clause: None,
                level: 0,
            },
            PropagationStep {
                literal: -2,
                description: "y = false".to_string(),
                reason_clause: Some(1),
                level: 0,
            },
        ],
        theory_info: Some(TheoryConflictInfo {
            theory: "EUF".to_string(),
            reason: "congruence conflict".to_string(),
            involved_terms: vec!["f(a)".to_string(), "f(b)".to_string()],
        }),
        minimal_subset: vec![0, 1],
    };

    let text = explanation.format();
    assert!(text.contains("Conflict Explanation (clause #3)"));
    assert!(text.contains("Assertion #0"));
    assert!(text.contains("x = true"));
    assert!(text.contains("EUF"));
    assert!(text.contains("congruence conflict"));
    assert!(text.contains("f(a)"));
}

#[test]
fn test_format_unsat_explanation() {
    let mut explainer = ConflictExplainer::new();
    explainer.record_conflict(
        1,
        vec![0, 1],
        Some(TheoryConflictInfo {
            theory: "LRA".to_string(),
            reason: "linear arithmetic conflict".to_string(),
            involved_terms: vec![],
        }),
    );

    let unsat = explainer.explain_unsat();
    let text = unsat.format();
    assert!(text.contains("UNSAT Explanation"));
    assert!(text.contains("LRA"));
    assert!(text.contains("linear arithmetic conflict"));
}

#[test]
fn test_assertion_descriptions_are_readable() {
    let mut explainer = ConflictExplainer::new();
    explainer.register_assertion(0, "x > 0");
    explainer.register_assertion(3, "y < 0");

    assert_eq!(explainer.assertion_description(0), Some("x > 0"));
    assert_eq!(explainer.assertion_description(3), Some("y < 0"));
    // Gap slots created by the resize are holes, not empty labels.
    assert_eq!(explainer.assertion_description(1), None);
    assert_eq!(explainer.assertion_description(99), None);
    assert_eq!(explainer.num_registered_assertions(), 4);

    explainer.clear();
    assert_eq!(explainer.assertion_description(0), None);
    assert_eq!(explainer.num_registered_assertions(), 0);
}

#[test]
fn test_explainer_clear() {
    let mut explainer = ConflictExplainer::new();
    explainer.register_assertion(0, "test");
    explainer.record_conflict(1, vec![0], None);
    assert_eq!(explainer.num_conflicts(), 1);

    explainer.clear();
    assert_eq!(explainer.num_conflicts(), 0);
}
