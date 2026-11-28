//! `arena_tests`: tests for `recorder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::validation::FormatValidator;
use smallvec::SmallVec;

#[test]
fn arena_recorded_proof_passes_checker() {
    let mut recorder = Recorder::new();

    let left = recorder.record_step(ProofStep::Axiom {
        conclusion: "p".to_string(),
    });
    let right = recorder.record_step(ProofStep::Axiom {
        conclusion: "q".to_string(),
    });

    let arena_id = recorder.record_step_arena(ProofStep::Inference {
        rule: "and_intro".to_string(),
        premises: SmallVec::from_vec(vec![left, right]),
        conclusion: "(and p q)".to_string(),
        args: SmallVec::new(),
    });
    assert!(arena_id.is_some());

    recorder.record_step(ProofStep::Inference {
        rule: "and_intro".to_string(),
        premises: SmallVec::from_vec(vec![left, right]),
        conclusion: "(and p q)".to_string(),
        args: SmallVec::new(),
    });

    let validator = FormatValidator::new();
    assert!(validator.validate_proof(recorder.proof()).is_ok());
}

#[test]
fn arena_step_returns_valid_id() {
    let mut recorder = Recorder::new();

    let maybe_step_id = recorder.record_step_arena(ProofStep::Axiom {
        conclusion: "p".to_string(),
    });

    let Some(step_id) = maybe_step_id else {
        panic!("arena should allocate a proof step id");
    };

    match recorder.get(step_id) {
        Some(ProofStep::Axiom { conclusion }) => assert_eq!(conclusion, "p"),
        _ => panic!("expected arena-recorded axiom"),
    }
}
