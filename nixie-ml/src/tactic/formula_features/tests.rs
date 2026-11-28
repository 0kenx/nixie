//! `tests`: tests for `formula_features`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_formula_features_extract() {
    let features = FormulaFeatures::extract(
        100,   // num_variables
        200,   // num_clauses
        5.0,   // avg_clause_size
        10,    // num_quantifiers
        80,    // num_boolean_vars
        20,    // num_arithmetic_vars
        50,    // num_theory_atoms
        10,    // max_nesting_depth
        true,  // has_arrays
        false, // has_bitvectors
        true,  // has_uninterpreted_functions
    );

    assert_eq!(features.features.len(), TACTIC_FEATURE_SIZE);
    assert!(features.features.iter().all(|&f| f.is_finite()));
}

#[test]
fn test_formula_features_default() {
    let features = FormulaFeatures::default();
    assert_eq!(features.features.len(), TACTIC_FEATURE_SIZE);
}

#[test]
fn test_feature_extractor_bare_term_is_nonzero() {
    let mut extractor = FeatureExtractor::new();
    let features = extractor.extract_from_formula("(and p q)");
    assert_eq!(features.features.len(), TACTIC_FEATURE_SIZE);
    // Two Boolean variables => a non-zero variable-count feature.
    assert!(
        features.features[0] > 0.0,
        "expected a non-zero variable feature for a real formula, got {:?}",
        features.features
    );
    assert!(extractor.cached().is_some());
}

#[test]
fn test_extract_stats_linear_arithmetic_script() {
    let script = "(declare-const x Int)\n\
                      (declare-const y Int)\n\
                      (assert (> x 0))\n\
                      (assert (< (+ x y) 10))\n\
                      (check-sat)\n";
    let stats = extract_formula_stats(script);

    assert_eq!(stats.num_variables, 2, "x and y");
    assert_eq!(stats.num_int_vars, 2);
    assert_eq!(stats.num_bool_vars, 0);
    assert_eq!(stats.num_assertions, 2);
    assert!(stats.num_arith_ops >= 1, "the (+ x y) add and comparisons");
    assert!(stats.num_theory_atoms >= 2, "two comparison atoms");
    assert!(!stats.has_bitvectors);
    assert!(!stats.has_arrays);
    assert!(!stats.has_uf);
    // declare-const registers two arity-0 symbols.
    assert_eq!(stats.arity_histogram.get(&0).copied(), Some(2));
}

#[test]
fn test_extract_stats_detects_theories() {
    let script = "(declare-const a (Array Int Int))\n\
                      (declare-const b (_ BitVec 8))\n\
                      (declare-fun f (Int) Int)\n\
                      (assert (= (select a 0) 1))\n\
                      (assert (= (bvadd b b) b))\n\
                      (assert (> (f 3) 0))\n\
                      (check-sat)\n";
    let stats = extract_formula_stats(script);

    assert!(stats.has_arrays, "select => arrays");
    assert!(stats.has_bitvectors, "bvadd / (_ BitVec 8) => bitvectors");
    assert!(stats.has_uf, "f application => UF");
    assert!(stats.num_array_ops >= 1);
    assert!(stats.num_bv_ops >= 1);
    assert!(stats.num_uf_apps >= 1);
    assert!(stats.bv_widths.contains(&8));
    // f has arity 1.
    assert_eq!(stats.arity_histogram.get(&1).copied(), Some(1));
}

#[test]
fn test_extract_stats_quantifier_depth() {
    let script = "(declare-fun p (Int Int) Bool)\n\
                      (assert (forall ((x Int)) (exists ((y Int)) (p x y))))\n\
                      (check-sat)\n";
    let stats = extract_formula_stats(script);

    assert_eq!(stats.num_quantifiers, 2, "one forall, one exists");
    assert_eq!(stats.max_quantifier_depth, 2, "exists nested in forall");
}

#[test]
fn test_extract_stats_arithmetic_degree() {
    // (* x x x) => multiplicative degree of 1 at the Mul node (single Mul
    // node), whereas nested multiplication increases the degree.
    let script = "(declare-const x Int)\n\
                      (assert (> (* x (* x x)) 0))\n\
                      (check-sat)\n";
    let stats = extract_formula_stats(script);
    assert!(
        stats.max_arith_degree >= 2,
        "nested multiplications should raise the degree, got {}",
        stats.max_arith_degree
    );
}

#[test]
fn test_features_from_stats_uses_extended_slots() {
    let script = "(declare-const b (_ BitVec 16))\n\
                      (assert (= (bvmul b b) b))\n\
                      (check-sat)\n";
    let features = extract_formula_features(script);
    assert_eq!(features.features.len(), TACTIC_FEATURE_SIZE);
    // Slot 11 (index 10) = has_bitvectors.
    assert_eq!(features.features[10], 1.0);
    // Slot 16 (index 15) = max bv width / 64 = 16/64.
    assert!((features.features[15] - (16.0 / 64.0)).abs() < 1e-9);
    // Slot 15 (index 14) = arithmetic degree > 0 (bvmul present).
    assert!(features.features[14] > 0.0);
}

#[test]
fn test_empty_input_yields_zero_features() {
    // Nothing measurable (empty / comment-only): honest all-zero vector,
    // not a fabricated one.
    for input in ["", "   \n\t ", "; just a comment\n"] {
        let features = extract_formula_features(input);
        assert_eq!(features.features.len(), TACTIC_FEATURE_SIZE);
        assert!(
            features.features.iter().all(|&f| f == 0.0),
            "expected all-zero features for {input:?}, got {:?}",
            features.features
        );
    }
}
