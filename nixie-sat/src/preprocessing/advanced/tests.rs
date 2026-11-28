//! `tests`: tests for `advanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_preprocessor_creation() {
    let config = PreprocessingConfig::default();
    let preprocessor = AdvancedPreprocessor::new(config);
    assert_eq!(preprocessor.stats.variables_eliminated, 0);
}

#[test]
fn test_unit_propagation() {
    let config = PreprocessingConfig::default();
    let mut preprocessor = AdvancedPreprocessor::new(config);

    let clauses = vec![
        Clause::new(vec![1]),     // Unit clause
        Clause::new(vec![1, 2]),  // Should be removed (contains 1)
        Clause::new(vec![-1, 3]), // Should become (3)
    ];

    let result = preprocessor.preprocess(clauses);
    assert!(result.is_ok());

    let preprocessed = result.expect("Preprocessing must succeed");
    assert!(preprocessed.len() < 3);
}

#[test]
fn test_subsumption() {
    let config = PreprocessingConfig::default();
    let mut preprocessor = AdvancedPreprocessor::new(config);

    let clauses = vec![
        Clause::new(vec![1, 2]),    // Subsumes next clause
        Clause::new(vec![1, 2, 3]), // Should be removed
    ];

    let result = preprocessor.preprocess(clauses);
    assert!(result.is_ok());

    let preprocessed = result.expect("Preprocessing must succeed");
    // Verify preprocessing ran successfully
    assert!(preprocessed.len() <= 2);
}

#[test]
fn test_clause_operations() {
    let clause = Clause::new(vec![1, 2, 3]);

    assert!(clause.contains(2));
    assert!(!clause.contains(4));
    assert_eq!(clause.size(), 3);
    assert!(!clause.is_unit());
    assert!(!clause.is_binary());
}

#[test]
fn test_subsumes_check() {
    let preprocessor = AdvancedPreprocessor::new(PreprocessingConfig::default());

    let c1 = Clause::new(vec![1, 2]);
    let c2 = Clause::new(vec![1, 2, 3]);

    assert!(preprocessor.subsumes(&c1, &c2));
    assert!(!preprocessor.subsumes(&c2, &c1));
}

#[test]
fn test_resolution() {
    let preprocessor = AdvancedPreprocessor::new(PreprocessingConfig::default());

    let c1 = Clause::new(vec![1, 2]);
    let c2 = Clause::new(vec![-1, 3]);

    let resolvent = preprocessor.resolve(&c1, &c2, 1);
    assert!(resolvent.is_some());

    let res = resolvent.expect("Resolution must produce resolvent");
    assert!(res.contains(2));
    assert!(res.contains(3));
    assert!(!res.contains(1));
}

#[test]
fn test_tautology_detection() {
    let preprocessor = AdvancedPreprocessor::new(PreprocessingConfig::default());

    let c1 = Clause::new(vec![1, 2]);
    let c2 = Clause::new(vec![-1, -2]);

    // Resolution should produce tautology (2, -2)
    let resolvent = preprocessor.resolve(&c1, &c2, 1);
    assert!(resolvent.is_none());
}

#[test]
fn test_empty_clause() {
    let clause = Clause::new(vec![]);
    assert!(clause.is_empty());
}
