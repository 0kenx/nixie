//! `tests`: tests for `convert`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::theory::ProofTerm;

#[test]
fn test_theory_to_alethe_simple() {
    let mut theory = TheoryProof::new();
    theory.refl("x");

    let alethe = theory_to_alethe(&theory).expect("well-formed proof must convert");
    assert_eq!(alethe.len(), 1);
}

#[test]
fn test_theory_to_alethe_transitivity() {
    let mut theory = TheoryProof::new();

    let s1 = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    theory.trans(s1, s2, "a", "c");

    let alethe = theory_to_alethe(&theory).expect("well-formed proof must convert");
    assert_eq!(alethe.len(), 3);
}

#[test]
fn test_theory_to_alethe_arithmetic() {
    let mut theory = TheoryProof::new();

    let s1 = theory.add_axiom(TheoryRule::Custom("bound".into()), "(>= x 10)");
    let s2 = theory.add_axiom(TheoryRule::Custom("bound".into()), "(<= x 5)");
    theory.farkas(
        vec![s1, s2],
        &[ProofTerm("1".into()), ProofTerm("1".into())],
    );

    let alethe = theory_to_alethe(&theory).expect("well-formed proof must convert");
    assert_eq!(alethe.len(), 3);
}

#[test]
fn test_conversion_stats() {
    let mut theory = TheoryProof::new();

    theory.add_axiom(TheoryRule::Custom("assert".into()), "(= x y)");
    theory.add_axiom(TheoryRule::Custom("assert".into()), "(= y z)");
    theory.refl("w");

    let alethe = theory_to_alethe(&theory).expect("well-formed proof must convert");
    let stats = ConversionStats::compute(&theory, &alethe);

    assert_eq!(stats.source_steps, 3);
    assert_eq!(stats.assumptions, 3);
    assert_eq!(stats.inferences, 0);
}

#[test]
fn test_theory_to_alethe_with_stats() {
    let mut theory = TheoryProof::new();

    let s1 = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    theory.trans(s1, s2, "a", "c");

    let (alethe, stats) =
        theory_to_alethe_with_stats(&theory).expect("well-formed proof must convert");

    assert_eq!(alethe.len(), 3);
    assert_eq!(stats.source_steps, 3);
    assert_eq!(stats.assumptions, 2);
    assert_eq!(stats.inferences, 1);
}

/// The bug this module's `# Errors` doc comment documents: a dangling
/// premise ID (here, one from a *different* `TheoryProof` entirely --
/// the sharpest possible demonstration that `TheoryProof::add_step`
/// performs no validation of its `premises` argument) must be reported
/// as a conversion error, not silently dropped from the converted step's
/// premise list.
#[test]
fn test_theory_to_alethe_rejects_dangling_premise() {
    let mut other_theory = TheoryProof::new();
    let foreign_step = other_theory.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");

    let mut theory = TheoryProof::new();
    // `foreign_step` names a step of `other_theory`, not `theory`: from
    // `theory`'s point of view this is a dangling premise.
    theory.add_step(TheoryRule::Refl, vec![foreign_step], "(= a a)");

    let result = theory_to_alethe(&theory);
    assert!(
        matches!(result, Err(ConversionError::InvalidSource { .. })),
        "a dangling premise must be reported, not silently dropped: {result:?}"
    );
}

/// Round-trip check: a well-formed theory proof converts to an Alethe
/// proof that `ProofChecker::check_alethe_proof` accepts (structurally
/// -- see `map_theory_rule_to_alethe`'s doc comment on why most theory
/// rules map to Alethe's `ThLemma`, which the checker does not further
/// verify semantically). This is the check the coordinator asked for:
/// building via this module's converter is not evidence of correctness
/// by itself, only actually being accepted by the checker is.
#[test]
fn test_theory_to_alethe_output_passes_the_alethe_checker() {
    let mut theory = TheoryProof::new();
    let s1 = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = theory.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    theory.trans(s1, s2, "a", "c");

    let alethe = theory_to_alethe(&theory).expect("well-formed proof must convert");

    let mut checker = crate::checker::ProofChecker::new();
    let result = checker.check_alethe_proof(&alethe);
    assert!(
        matches!(result, crate::checker::CheckResult::Valid),
        "converted Alethe proof must pass the checker: {result:?}"
    );
}

#[test]
fn test_map_theory_rule_to_alethe() {
    assert_eq!(
        map_theory_rule_to_alethe(&TheoryRule::Refl),
        AletheRule::Refl
    );
    assert_eq!(
        map_theory_rule_to_alethe(&TheoryRule::Trans),
        AletheRule::Trans
    );
    assert_eq!(
        map_theory_rule_to_alethe(&TheoryRule::LaGeneric),
        AletheRule::LaGeneric
    );
    assert_eq!(
        map_theory_rule_to_alethe(&TheoryRule::ArrReadWrite1),
        AletheRule::ArrayRowSame
    );
}

#[test]
fn test_is_assumption() {
    assert!(is_assumption(&TheoryRule::Refl));
    assert!(is_assumption(&TheoryRule::Custom("test".into())));
    assert!(!is_assumption(&TheoryRule::Trans));
    assert!(!is_assumption(&TheoryRule::Cong));
}
