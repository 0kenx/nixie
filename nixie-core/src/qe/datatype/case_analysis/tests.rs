//! `tests`: tests for `case_analysis`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermKind;

fn either_ctors() -> Vec<Constructor> {
    vec![
        Constructor {
            id: 0,
            name: "Nothing".to_string(),
            arg_sorts: vec![],
        },
        Constructor {
            id: 1,
            name: "Just".to_string(),
            arg_sorts: vec![],
        },
    ]
}

#[test]
fn test_analyzer_creation() {
    let analyzer = CaseAnalyzer::default_config();
    assert_eq!(analyzer.stats().cases_generated, 0);
}

#[test]
fn test_register_datatype() {
    let mut analyzer = CaseAnalyzer::default_config();
    analyzer.register_datatype("Maybe".to_string(), either_ctors());
    let ctors = analyzer
        .get_constructors("Maybe")
        .expect("test operation should succeed");
    assert_eq!(ctors.len(), 2);
    assert_eq!(ctors[0].arity(), 0);
}

#[test]
fn test_analyze_enum_produces_real_cases() {
    // ∃ x:Maybe. (x = Nothing). The other constructor case folds to false.
    let mut tm = TermManager::new();
    let maybe = tm.sorts.mk_datatype_sort("Maybe");
    let x = tm.mk_var("x", maybe);
    let nothing = tm.mk_dt_constructor("Nothing", core::iter::empty(), maybe);
    let phi = tm.mk_eq(x, nothing);

    let mut analyzer = CaseAnalyzer::default_config();
    analyzer.register_datatype("Maybe".to_string(), either_ctors());

    let result = analyzer.analyze(x, "Maybe", phi, &mut tm);
    assert!(result.complete);
    assert_eq!(result.cases.len(), 1);
    assert_eq!(analyzer.stats().cases_generated, 2);

    // The variable must not appear free in any case (real substitution).
    for &case in &result.cases {
        assert!(!tm.free_vars(case).contains(&x));
    }

    // Case for Nothing is `Nothing = Nothing` which folds to true.
    assert!(matches!(
        tm.get(result.cases[0]).map(|t| &t.kind),
        Some(TermKind::True)
    ));
}

#[test]
fn test_analyze_unknown_datatype() {
    let mut tm = TermManager::new();
    let s = tm.sorts.mk_datatype_sort("Unknown");
    let x = tm.mk_var("x", s);
    let t = tm.mk_true();
    let mut analyzer = CaseAnalyzer::default_config();
    let result = analyzer.analyze(x, "Unknown", t, &mut tm);
    assert!(!result.complete);
    assert!(result.cases.is_empty());
}

#[test]
fn test_stats() {
    let mut analyzer = CaseAnalyzer::default_config();
    analyzer.stats.cases_generated = 10;
    analyzer.stats.cases_pruned = 3;

    assert_eq!(analyzer.stats().cases_generated, 10);
    assert_eq!(analyzer.stats().cases_pruned, 3);

    analyzer.reset_stats();
    assert_eq!(analyzer.stats().cases_generated, 0);
}
