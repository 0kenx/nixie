//! `tests`: tests for `stats`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_detailed_proof_stats() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let _p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    let stats = DetailedProofStats::compute(&proof);

    assert_eq!(stats.total_steps, 3);
    assert_eq!(stats.axioms, 2);
    assert_eq!(stats.inferences, 1);
    assert_eq!(stats.unique_conclusions, 3);
    assert_eq!(stats.rule_usage.get("and"), Some(&1));
}

#[test]
fn test_theory_proof_stats() {
    let mut proof = TheoryProof::new();

    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    proof.trans(s1, s2, "a", "c");

    let stats = DetailedProofStats::compute_theory(&proof);

    assert_eq!(stats.total_steps, 3);
    assert_eq!(stats.axioms, 2);
    assert_eq!(stats.inferences, 1);
    assert_eq!(stats.theory_usage.get("EUF"), Some(&1));
    assert_eq!(stats.theory_usage.get("Custom(assert)"), Some(&2));
}

#[test]
fn test_categorize_theory_rule() {
    assert_eq!(categorize_theory_rule(&TheoryRule::Refl), "EUF");
    assert_eq!(categorize_theory_rule(&TheoryRule::LaGeneric), "Arithmetic");
    assert_eq!(categorize_theory_rule(&TheoryRule::BvBlastEq), "BitVector");
    assert_eq!(categorize_theory_rule(&TheoryRule::ArrReadWrite1), "Array");
}

#[test]
fn test_proof_quality() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let _p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    let stats = DetailedProofStats::compute(&proof);
    let quality = ProofQuality::compute(&stats);

    assert!(quality.redundancy >= 0.0 && quality.redundancy <= 1.0);
    assert!(quality.efficiency > 0.0);
    assert!(quality.compactness > 0.0);
    assert!(quality.overall_score >= 0.0 && quality.overall_score <= 100.0);
}

#[test]
fn test_complexity_score() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let _p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    let stats = DetailedProofStats::compute(&proof);

    assert!(stats.complexity_score > 0.0);
}

#[test]
fn test_avg_leaf_depth() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");
    let _p4 = proof.add_inference("or", vec![p3], "(or (and p q))");

    let stats = DetailedProofStats::compute(&proof);

    assert!(stats.avg_leaf_depth > 0.0);
}
