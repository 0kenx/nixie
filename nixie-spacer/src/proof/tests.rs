//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_proof_creation() {
    let proof = SafetyProof::new();
    assert_eq!(proof.steps().len(), 0);
    assert_eq!(proof.invariants().len(), 0);
}

#[test]
fn test_proof_validation_empty() {
    let proof = SafetyProof::new();
    assert_eq!(proof.validate(), Err(ProofError::EmptyProof));
}

#[test]
fn test_proof_with_fixpoint() {
    let mut proof = SafetyProof::new();

    proof.add_step(ProofStep::Fixpoint {
        level: 5,
        lemmas: SmallVec::from_vec(vec![LemmaId::new(0), LemmaId::new(1)]),
    });

    let mut invariants = HashMap::new();
    invariants.insert(PredId::new(0), SmallVec::from_vec(vec![TermId::new(1)]));
    proof.set_invariants(invariants);

    assert!(proof.validate().is_ok());
}

#[test]
fn test_proof_stats() {
    let mut proof = SafetyProof::new();

    proof.add_step(ProofStep::InitialLemma {
        pred: PredId::new(0),
        lemma: TermId::new(1),
        justification: Justification::Initial {
            rule: RuleId::new(0),
        },
    });

    proof.add_step(ProofStep::InductiveLemma {
        pred: PredId::new(0),
        lemma: TermId::new(2),
        level: 1,
        dependencies: SmallVec::new(),
    });

    proof.add_step(ProofStep::Fixpoint {
        level: 2,
        lemmas: SmallVec::from_vec(vec![LemmaId::new(0)]),
    });

    let stats = proof.stats();
    assert_eq!(stats.num_initial, 1);
    assert_eq!(stats.num_inductive, 1);
    assert_eq!(stats.num_fixpoints, 1);
}

#[test]
fn test_proof_builder() {
    let mut builder = ProofBuilder::new(true);
    assert!(builder.is_enabled());
    assert_eq!(builder.num_steps(), 0);

    builder.record_initial(PredId::new(0), TermId::new(1), RuleId::new(0));
    assert_eq!(builder.num_steps(), 1);

    let invariants = HashMap::new();
    let proof = builder.build(invariants);
    assert_eq!(proof.steps().len(), 1);
}

#[test]
fn test_proof_builder_disabled() {
    let mut builder = ProofBuilder::new(false);
    builder.record_initial(PredId::new(0), TermId::new(1), RuleId::new(0));

    assert_eq!(builder.num_steps(), 0); // Nothing recorded when disabled
}
