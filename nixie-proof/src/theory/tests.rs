//! `tests`: tests for `theory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_theory_step_id_display() {
    let id = TheoryStepId(42);
    assert_eq!(format!("{}", id), "t42");
}

#[test]
fn test_theory_rule_display() {
    assert_eq!(format!("{}", TheoryRule::Refl), "refl");
    assert_eq!(format!("{}", TheoryRule::Trans), "trans");
    assert_eq!(format!("{}", TheoryRule::LaGeneric), "la_generic");
    assert_eq!(format!("{}", TheoryRule::ArrReadWrite1), "arr_read_write_1");
}

#[test]
fn test_theory_proof_reflexivity() {
    let mut proof = TheoryProof::new();

    let step = proof.refl("x");
    assert_eq!(step.0, 0);

    let s = proof.get_step(step).expect("test operation should succeed");
    assert_eq!(s.conclusion.0, "(= x x)");
    assert_eq!(s.rule, TheoryRule::Refl);
    assert!(s.premises.is_empty());
}

#[test]
fn test_theory_proof_transitivity() {
    let mut proof = TheoryProof::new();

    // Step 1: a = b (axiom)
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");

    // Step 2: b = c (axiom)
    let s2 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");

    // Step 3: a = c (by transitivity)
    let s3 = proof.trans(s1, s2, "a", "c");

    let step = proof.get_step(s3).expect("test operation should succeed");
    assert_eq!(step.conclusion.0, "(= a c)");
    assert_eq!(step.rule, TheoryRule::Trans);
    assert_eq!(step.premises.len(), 2);
}

#[test]
fn test_theory_proof_farkas() {
    let mut proof = TheoryProof::new();

    // x >= 10
    let s1 = proof.add_axiom(TheoryRule::Custom("bound".into()), "(>= x 10)");

    // x <= 5
    let s2 = proof.add_axiom(TheoryRule::Custom("bound".into()), "(<= x 5)");

    // Conflict by Farkas lemma with coefficients [1, 1]
    let s3 = proof.farkas(
        vec![s1, s2],
        &[ProofTerm("1".into()), ProofTerm("1".into())],
    );

    let step = proof.get_step(s3).expect("test operation should succeed");
    assert_eq!(step.conclusion.0, "false");
    assert_eq!(step.rule, TheoryRule::LaGeneric);
}

#[test]
fn test_theory_proof_array_read_write() {
    let mut proof = TheoryProof::new();

    let step = proof.read_write_same("a", "i", "v");

    let s = proof.get_step(step).expect("test operation should succeed");
    assert!(s.conclusion.0.contains("select"));
    assert!(s.conclusion.0.contains("store"));
    assert_eq!(s.rule, TheoryRule::ArrReadWrite1);
}

#[test]
fn test_euf_proof_recorder() {
    let mut recorder = EufProofRecorder::new();

    let s1 = recorder.record_equality(0, 1, "(= a b)");
    let s2 = recorder.record_equality(1, 2, "(= b c)");
    let _s3 = recorder.record_transitivity(vec![s1, s2], "(= a c)");

    assert_eq!(recorder.proof().len(), 3);
}

#[test]
fn test_arith_proof_recorder() {
    let mut recorder = ArithProofRecorder::new();

    recorder.record_bound("(>= x 10)");
    recorder.record_bound("(<= x 5)");
    let conflict = recorder.record_farkas_conflict(&[0, 1]);

    let step = recorder
        .proof()
        .get_step(conflict)
        .expect("test operation should succeed");
    assert_eq!(step.conclusion.0, "false");
}

#[test]
fn test_theory_proof_clear() {
    let mut proof = TheoryProof::new();
    proof.refl("x");
    proof.refl("y");

    assert_eq!(proof.len(), 2);
    proof.clear();
    assert!(proof.is_empty());
}

#[test]
fn test_theory_proof_write() {
    let mut proof = TheoryProof::new();
    proof.refl("x");

    let output = proof.to_string_repr();
    assert!(output.contains("Theory proof"));
    assert!(output.contains("(= x x)"));
}

#[test]
fn test_quantifier_forall_elim() {
    let mut proof = TheoryProof::new();

    // ∀x. P(x)
    let forall_step = proof.add_axiom(TheoryRule::Custom("axiom".into()), "(forall x (P x))");

    // ∀x. P(x) ⊢ P(5)
    let inst_step = proof.forall_elim(forall_step, "x", "5", "(P 5)");

    let step = proof
        .get_step(inst_step)
        .expect("test operation should succeed");
    assert_eq!(step.rule, TheoryRule::ForallElim);
    assert_eq!(step.premises.len(), 1);
    assert_eq!(step.args.len(), 2);
}

#[test]
fn test_quantifier_exists_intro() {
    let mut proof = TheoryProof::new();

    // P(5)
    let concrete = proof.add_axiom(TheoryRule::Custom("axiom".into()), "(P 5)");

    // P(5) ⊢ ∃x. P(x)
    let exists_step = proof.exists_intro(concrete, "5", "(exists x (P x))");

    let step = proof
        .get_step(exists_step)
        .expect("test operation should succeed");
    assert_eq!(step.rule, TheoryRule::ExistsIntro);
    assert_eq!(step.args.len(), 1);
}

#[test]
fn test_quantifier_skolemization() {
    let mut proof = TheoryProof::new();

    // ∃x. P(x)
    let exists_step = proof.add_axiom(TheoryRule::Custom("axiom".into()), "(exists x (P x))");

    // ∃x. P(x) ⊢ P(sk_1)
    let skolem_step = proof.skolemize(exists_step, "sk_1", "(P sk_1)");

    let step = proof
        .get_step(skolem_step)
        .expect("test operation should succeed");
    assert_eq!(step.rule, TheoryRule::Skolemize);
    assert!(step.conclusion.0.contains("sk_1"));
}

#[test]
fn test_quantifier_inst_pattern() {
    let mut proof = TheoryProof::new();

    // ∀x. (P x) => (Q x)
    let forall_step = proof.add_axiom(
        TheoryRule::Custom("axiom".into()),
        "(forall x (=> (P x) (Q x)))",
    );

    // Instantiate with pattern matching
    let inst_step = proof.quant_inst(
        forall_step,
        "(P x)",
        vec![ProofTerm("a".into())],
        "(=> (P a) (Q a))",
    );

    let step = proof
        .get_step(inst_step)
        .expect("test operation should succeed");
    assert_eq!(step.rule, TheoryRule::QuantInst);
    assert!(!step.args.is_empty());
}

#[test]
fn test_quantifier_rule_display() {
    assert_eq!(format!("{}", TheoryRule::ForallElim), "forall_elim");
    assert_eq!(format!("{}", TheoryRule::ExistsIntro), "exists_intro");
    assert_eq!(format!("{}", TheoryRule::Skolemize), "skolemize");
    assert_eq!(format!("{}", TheoryRule::QuantInst), "quant_inst");
}
