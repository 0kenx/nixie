//! `tests`: tests for `quantifier_elim`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_eliminator_creation() {
    let config = ArrayQeConfig::default();
    let eliminator = ArrayQuantifierEliminator::new(config);
    assert_eq!(eliminator.stats.eliminations, 0);
}

#[test]
fn test_index_set_creation() {
    let mut index_set = IndexSet {
        concrete: FxHashSet::default(),
        symbolic: FxHashSet::default(),
        constraints: Vec::new(),
    };

    index_set.add_concrete(1);
    index_set.add_concrete(2);
    index_set.add_symbolic("i".to_string());

    assert_eq!(index_set.size(), 3);
    assert!(index_set.concrete.contains(&1));
    assert!(index_set.symbolic.contains("i"));
}

#[test]
fn test_index_constraints() {
    let mut index_set = IndexSet {
        concrete: FxHashSet::default(),
        symbolic: FxHashSet::default(),
        constraints: Vec::new(),
    };

    index_set.add_constraint(IndexConstraint::Equal(1, 2));
    index_set.add_constraint(IndexConstraint::Disjoint(3, 4));

    assert!(index_set.are_equal(1, 2));
    assert!(index_set.are_disjoint(3, 4));
    assert!(!index_set.are_equal(3, 4));
}

#[test]
fn test_eliminate_simple() {
    let config = ArrayQeConfig::default();
    let mut eliminator = ArrayQuantifierEliminator::new(config);

    let formula = 42; // Dummy formula
    let result = eliminator.eliminate(formula, &[]);

    assert!(result.is_ok());
    assert_eq!(result.expect("test operation should succeed"), formula);
}

#[test]
fn test_collect_index_sets() {
    let config = ArrayQeConfig {
        use_index_sets: true,
        ..Default::default()
    };
    let mut eliminator = ArrayQuantifierEliminator::new(config);

    let vars = vec!["i".to_string(), "j".to_string()];
    let result = eliminator.collect_index_sets(0, &vars);

    assert!(result.is_ok());
    assert_eq!(eliminator.index_sets.len(), 2);
    assert_eq!(eliminator.stats.index_sets_created, 2);
}

#[test]
fn test_skolemization_of_empty_vars_is_identity() {
    // Skolemizing zero variables is trivially sound: the formula is
    // returned unchanged.
    let config = ArrayQeConfig::default();
    let mut eliminator = ArrayQuantifierEliminator::new(config);

    let result = eliminator.skolemize(42, &[]);
    assert_eq!(result, Ok(42));
    assert_eq!(eliminator.stats.skolemizations, 0);
}

#[test]
fn test_skolemization_is_honest_about_being_unimplemented() {
    // Regression: skolemize() used to silently return the formula
    // unchanged and claim success (incrementing stats.skolemizations)
    // without ever substituting a Skolem constant into the formula.
    // That fabricated a "successful" elimination that never happened.
    // With a real variable to eliminate it must now surface an
    // explicit error instead of a fabricated formula.
    let config = ArrayQeConfig::default();
    let mut eliminator = ArrayQuantifierEliminator::new(config);

    let vars = vec!["x".to_string()];
    let result = eliminator.skolemize(42, &vars);

    assert!(result.is_err());
    assert!(eliminator.skolem_functions.is_empty());
}

#[test]
fn test_extensionality_simplification_is_honest_about_being_unimplemented() {
    // Regression: simplify_extensionality() used to fabricate a
    // hardcoded index set ([0, 1]) and dummy select/eq/and terms
    // regardless of the actual lhs/rhs, reporting a meaningless
    // "successful" rewrite. It must now surface an explicit error
    // rather than a fabricated answer.
    let config = ArrayQeConfig::default();
    let mut eliminator = ArrayQuantifierEliminator::new(config);

    let result = eliminator.simplify_extensionality(1, 2);

    assert!(result.is_err());
    assert_eq!(eliminator.stats.rewrites, 0);
}

#[test]
fn test_eliminate_nontrivial_vars_does_not_fabricate_result() {
    // Regression: with a genuinely quantified variable, this
    // placeholder-only module cannot honestly produce an eliminated
    // formula (no TermManager, no real formula analysis). It must
    // error rather than silently returning an unchanged/fabricated
    // formula as if elimination had succeeded.
    let config = ArrayQeConfig::default();
    let mut eliminator = ArrayQuantifierEliminator::new(config);

    let formula = 42;
    let result = eliminator.eliminate(formula, &["i".to_string()]);

    assert!(result.is_err());
}

#[test]
fn test_template_matching_empty() {
    let config = ArrayQeConfig {
        use_templates: true,
        ..Default::default()
    };
    let eliminator = ArrayQuantifierEliminator::new(config);

    let result = eliminator.try_template_matching(42, &[]);
    assert!(result.is_ok());
    assert_eq!(result.expect("test operation should succeed"), None);
}

#[test]
fn test_reset() {
    let config = ArrayQeConfig::default();
    let mut eliminator = ArrayQuantifierEliminator::new(config);

    eliminator.index_sets.insert(
        "i".to_string(),
        IndexSet {
            concrete: FxHashSet::default(),
            symbolic: FxHashSet::default(),
            constraints: Vec::new(),
        },
    );
    eliminator.skolem_functions.insert("x".to_string(), 42);

    eliminator.reset();

    assert!(eliminator.index_sets.is_empty());
    assert!(eliminator.skolem_functions.is_empty());
}
