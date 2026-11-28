//! `tests`: tests for `checker`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::theory::ProofTerm;

#[test]
fn test_check_result_is_valid() {
    assert!(CheckResult::Valid.is_valid());
    assert!(
        !CheckResult::Invalid {
            step: 0,
            error: CheckError::EmptyProof
        }
        .is_valid()
    );
}

#[test]
fn test_check_error_display() {
    let err = CheckError::MissingPremise(5);
    let msg = format!("{}", err);
    assert!(msg.contains("5"));
    assert!(msg.contains("does not exist"));

    let err = CheckError::WrongPremiseCount {
        expected: 2,
        got: 1,
    };
    let msg = format!("{}", err);
    assert!(msg.contains("requires 2"));
    assert!(msg.contains("1 was provided"));
}

#[test]
fn test_theory_proof_empty() {
    let proof = TheoryProof::new();
    let result = proof.check();
    assert!(!result.is_valid());
    assert!(matches!(result.error(), Some(CheckError::EmptyProof)));
}

#[test]
fn test_theory_proof_valid_refl() {
    let mut proof = TheoryProof::new();
    proof.refl("x");

    let result = proof.check();
    assert!(result.is_valid());
}

#[test]
fn test_theory_proof_valid_transitivity() {
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    proof.trans(s1, s2, "a", "c");

    let result = proof.check();
    assert!(result.is_valid());
}

#[test]
fn test_theory_proof_invalid_trans_premises() {
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    // Trans with only 1 premise should fail
    proof.add_step(TheoryRule::Trans, vec![s1], "(= a c)");

    let result = proof.check();
    assert!(!result.is_valid());
}

#[test]
fn test_theory_proof_missing_premise() {
    let mut proof = TheoryProof::new();
    // Reference a non-existent premise
    proof.add_step(
        TheoryRule::Trans,
        vec![TheoryStepId(99), TheoryStepId(100)],
        "(= a c)",
    );

    let result = proof.check();
    assert!(!result.is_valid());
    assert!(matches!(
        result.error(),
        Some(CheckError::MissingPremise(_))
    ));
}

#[test]
fn test_alethe_proof_empty() {
    let proof = AletheProof::new();
    let result = proof.check();
    assert!(!result.is_valid());
}

#[test]
fn test_alethe_proof_valid() {
    let mut proof = AletheProof::new();
    proof.assume("p");
    proof.step_simple(vec![], AletheRule::Refl);

    let result = proof.check();
    assert!(result.is_valid());
}

#[test]
fn test_checker_continue_on_error() {
    let mut proof = TheoryProof::new();
    // Multiple invalid steps
    proof.add_step(TheoryRule::Trans, vec![TheoryStepId(99)], "(= a b)");
    proof.add_step(TheoryRule::Trans, vec![TheoryStepId(100)], "(= c d)");

    let config = CheckerConfig {
        continue_on_error: true,
        ..Default::default()
    };

    let result = proof.check_with_config(config);
    assert!(matches!(result, CheckResult::MultipleErrors(_)));
}

#[test]
fn test_checker_refl_with_premises_fails() {
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    // Refl should have no premises
    proof.add_step(TheoryRule::Refl, vec![s1], "(= x x)");

    let result = proof.check();
    assert!(!result.is_valid());
}

#[test]
fn test_checker_farkas_needs_premises() {
    let mut proof = TheoryProof::new();
    // Farkas with only 1 premise should fail
    let s1 = proof.add_axiom(TheoryRule::Custom("bound".into()), "(>= x 0)");
    proof.add_step(TheoryRule::LaGeneric, vec![s1], "false");

    let result = proof.check();
    assert!(!result.is_valid());
}

#[test]
fn test_checker_arr_read_write_1_axiom() {
    let mut proof = TheoryProof::new();
    // ArrReadWrite1 is an axiom (no premises)
    proof.add_axiom(TheoryRule::ArrReadWrite1, "(= (select (store a i v) i) v)");

    let result = proof.check();
    assert!(result.is_valid());
}

#[test]
fn test_checker_arr_read_write_2_needs_premise() {
    let mut proof = TheoryProof::new();
    // ArrReadWrite2 needs proof of i ≠ j
    proof.add_axiom(
        TheoryRule::ArrReadWrite2,
        "(= (select (store a i v) j) (select a j))",
    );

    let result = proof.check();
    assert!(!result.is_valid());
}

// ========  ========
// verify_conclusions gating (audit finding proof-p3 / checker.rs:279)
// ========  ========

#[test]
fn test_verify_conclusions_off_accepts_bogus_trans_conclusion() {
    // Default config: verify_conclusions is false, so only structural
    // checks run. A Trans step whose conclusion has nothing to do with
    // its premises must still be accepted (unchanged legacy behavior).
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    proof.add_step(TheoryRule::Trans, vec![s1, s2], "(= x y)");

    let result = proof.check();
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_on_rejects_bogus_trans_conclusion() {
    // Same proof as above, but with verify_conclusions: true the
    // fabricated conclusion "(= x y)" must now be rejected: it does not
    // follow from "(= a b)" and "(= b c)".
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    proof.add_step(TheoryRule::Trans, vec![s1, s2], "(= x y)");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(!result.is_valid());
    assert!(matches!(
        result.error(),
        Some(CheckError::InvalidConclusion(_))
    ));
}

#[test]
fn test_verify_conclusions_on_accepts_genuine_trans_conclusion() {
    // A correctly derived transitivity conclusion must still pass with
    // semantic checking enabled.
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    let s2 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    proof.trans(s1, s2, "a", "c");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_on_accepts_reversed_premise_trans() {
    // Transitivity must also chain correctly when a premise equality is
    // stated in the reverse orientation.
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b a)");
    let s2 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= b c)");
    proof.add_step(TheoryRule::Trans, vec![s1, s2], "(= a c)");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_on_rejects_bogus_refl() {
    let mut proof = TheoryProof::new();
    proof.add_axiom(TheoryRule::Refl, "(= x y)");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(!result.is_valid());
}

#[test]
fn test_verify_conclusions_on_accepts_genuine_refl() {
    let mut proof = TheoryProof::new();
    proof.refl("x");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_on_rejects_bogus_symm() {
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    proof.add_step(TheoryRule::Symm, vec![s1], "(= a b)");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(!result.is_valid());
}

#[test]
fn test_verify_conclusions_on_accepts_genuine_symm() {
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    proof.symm(s1, "a", "b");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_on_accepts_genuine_cong() {
    let mut proof = TheoryProof::new();
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    proof.cong(
        vec![s1],
        "f",
        &[ProofTerm::from("a")],
        &[ProofTerm::from("b")],
    );

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_on_rejects_bogus_cong() {
    let mut proof = TheoryProof::new();
    // Premise establishes a = b, but the congruence conclusion claims
    // f(a) = f(c) -- c was never shown equal to a.
    let s1 = proof.add_axiom(TheoryRule::Custom("assert".into()), "(= a b)");
    proof.add_step(TheoryRule::Cong, vec![s1], "(= (f a) (f c))");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(!result.is_valid());
}

#[test]
fn test_verify_conclusions_on_rejects_bogus_array_axiom() {
    let mut proof = TheoryProof::new();
    // Claims the wrong value is returned by the store-then-select.
    proof.add_axiom(TheoryRule::ArrReadWrite1, "(= (select (store a i v) i) w)");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(!result.is_valid());
}

#[test]
fn test_verify_conclusions_on_accepts_genuine_array_axiom() {
    let mut proof = TheoryProof::new();
    proof.add_axiom(TheoryRule::ArrReadWrite1, "(= (select (store a i v) i) v)");

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_alethe_off_accepts_bogus_trans() {
    let mut proof = AletheProof::new();
    let a1 = proof.assume("(= a b)");
    let a2 = proof.assume("(= b c)");
    proof.step(
        vec!["(= x y)".to_string()],
        AletheRule::Trans,
        vec![a1, a2],
        vec![],
    );

    let result = proof.check();
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_alethe_on_rejects_bogus_trans() {
    let mut proof = AletheProof::new();
    let a1 = proof.assume("(= a b)");
    let a2 = proof.assume("(= b c)");
    proof.step(
        vec!["(= x y)".to_string()],
        AletheRule::Trans,
        vec![a1, a2],
        vec![],
    );

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(!result.is_valid());
}

#[test]
fn test_verify_conclusions_alethe_on_accepts_genuine_trans() {
    let mut proof = AletheProof::new();
    let a1 = proof.assume("(= a b)");
    let a2 = proof.assume("(= b c)");
    proof.step(
        vec!["(= a c)".to_string()],
        AletheRule::Trans,
        vec![a1, a2],
        vec![],
    );

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}

#[test]
fn test_verify_conclusions_alethe_on_rejects_bogus_resolution() {
    let mut proof = AletheProof::new();
    let a1 = proof.assume("p");
    let a2 = proof.assume("(not p)");
    // A conclusion literal ("q") that appears in neither premise clause
    // cannot be derived by resolution from them.
    proof.step(
        vec!["q".to_string()],
        AletheRule::Resolution,
        vec![a1, a2],
        vec![],
    );

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(!result.is_valid());
}

#[test]
fn test_verify_conclusions_alethe_on_accepts_valid_resolution() {
    let mut proof = AletheProof::new();
    // Two "input" clauses [p, q] and [(not p)]; resolving on p yields [q].
    let c1 = proof.step(
        vec!["p".to_string(), "q".to_string()],
        AletheRule::Input,
        vec![],
        vec![],
    );
    let c2 = proof.step(
        vec!["(not p)".to_string()],
        AletheRule::Input,
        vec![],
        vec![],
    );
    proof.step(
        vec!["q".to_string()],
        AletheRule::Resolution,
        vec![c1, c2],
        vec![],
    );

    let config = CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    };
    let result = proof.check_with_config(config);
    assert!(result.is_valid());
}
