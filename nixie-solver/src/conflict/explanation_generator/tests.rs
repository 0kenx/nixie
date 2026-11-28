//! `tests`: tests for `explanation_generator`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_sat::Var;

#[test]
fn test_explanation_creation() {
    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::neg(Var::new(1));

    let exp = Explanation::new(vec![lit1, lit2], 0);

    assert_eq!(exp.size(), 2);
    assert!(exp.contains(lit1));
    assert!(exp.contains(lit2));
    assert_eq!(exp.theory, 0);
}

#[test]
fn test_generator_creation() {
    let generator = ExplanationGenerator::default_config();
    assert_eq!(generator.stats().explanations_generated, 0);
}

#[test]
fn test_explain_conflict() {
    let mut generator = ExplanationGenerator::default_config();

    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::neg(Var::new(1));

    let exp = generator.explain_conflict(vec![lit1, lit2], 0);

    assert_eq!(exp.size(), 2);
    assert_eq!(generator.stats().explanations_generated, 1);
}

#[test]
fn test_minimization() {
    let mut generator = ExplanationGenerator::default_config();

    let lit1 = Lit::pos(Var::new(0));
    let lit2 = Lit::pos(Var::new(0)); // Duplicate

    let exp = generator.explain_conflict(vec![lit1, lit2], 0);

    // Should remove duplicate
    assert_eq!(exp.size(), 1);
    assert!(generator.stats().explanations_minimized > 0);
}

#[test]
fn test_caching() {
    let mut generator = ExplanationGenerator::default_config();

    let lits = vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))];

    // First call - cache miss
    let exp1 = generator.explain_conflict(lits.clone(), 0);
    assert_eq!(generator.stats().cache_misses, 1);

    // Second call - cache hit
    let exp2 = generator.explain_conflict(lits, 0);
    assert_eq!(generator.stats().cache_hits, 1);

    assert_eq!(exp1, exp2);
}

#[test]
fn test_explain_propagation() {
    let config = ExplanationConfig {
        generate_proofs: true,
        ..Default::default()
    };

    let mut generator = ExplanationGenerator::new(config);

    let prop_lit = Lit::pos(Var::new(2));
    let antecedents = vec![Lit::pos(Var::new(0)), Lit::neg(Var::new(1))];

    let exp = generator.explain_propagation(prop_lit, antecedents, 0);

    assert_eq!(exp.size(), 2);
    assert!(exp.justification.is_some());
}

#[test]
fn test_merge_explanations() {
    let mut generator = ExplanationGenerator::default_config();

    let exp1 = Explanation::new(vec![Lit::pos(Var::new(0))], 0);
    let exp2 = Explanation::new(vec![Lit::neg(Var::new(1))], 1);

    let merged = generator.merge_explanations(vec![exp1, exp2]);

    assert_eq!(merged.size(), 2);
}

#[test]
fn test_clear_cache() {
    let mut generator = ExplanationGenerator::default_config();

    generator.explain_conflict(vec![Lit::pos(Var::new(0))], 0);
    assert!(!generator.cache.is_empty());

    generator.clear_cache();
    assert!(generator.cache.is_empty());
}
