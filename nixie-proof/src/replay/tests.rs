//! `tests`: tests for `replay`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::logging::ProofLogger;
use crate::proof::{ProofNodeId, ProofStep};
use smallvec::SmallVec;

fn temp_path(name: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("nixie_replay_{}.nixielog", name))
}

#[test]
fn test_roundtrip_axiom() {
    let path = temp_path("roundtrip_axiom");
    let _ = std::fs::remove_file(&path);

    {
        let mut logger = ProofLogger::create(&path).expect("create");
        let step = ProofStep::Axiom {
            conclusion: "(= x 0)".to_string(),
        };
        logger.log_step(ProofNodeId(0), &step).expect("log");
        logger.close().expect("close");
    }

    let result = ProofReplayer::replay_from_file(&path).expect("replay");
    assert_eq!(result, VerificationResult::Valid);

    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_roundtrip_inference_chain() {
    let path = temp_path("roundtrip_chain");
    let _ = std::fs::remove_file(&path);

    {
        let mut logger = ProofLogger::create(&path).expect("create");

        // Step 0: axiom  p
        logger
            .log_step(
                ProofNodeId(0),
                &ProofStep::Axiom {
                    conclusion: "p".to_string(),
                },
            )
            .expect("log");

        // Step 1: axiom  p → q
        logger
            .log_step(
                ProofNodeId(1),
                &ProofStep::Axiom {
                    conclusion: "(=> p q)".to_string(),
                },
            )
            .expect("log");

        // Step 2: modus ponens  p, p→q  ⊢  q
        logger
            .log_step(
                ProofNodeId(2),
                &ProofStep::Inference {
                    rule: "mp".to_string(),
                    premises: SmallVec::from_vec(vec![ProofNodeId(0), ProofNodeId(1)]),
                    conclusion: "q".to_string(),
                    args: SmallVec::new(),
                },
            )
            .expect("log");

        logger.close().expect("close");
    }

    let mut replayer = ProofReplayer::new();
    let result = replayer.replay(&path).expect("replay");
    assert_eq!(result, VerificationResult::Valid);
    assert_eq!(replayer.stats().total_steps, 3);
    assert_eq!(replayer.stats().axiom_count, 2);
    assert_eq!(replayer.stats().inference_count, 1);
    assert_eq!(replayer.stats().total_premises, 2);

    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_empty_log_is_error() {
    let path = temp_path("empty_log");
    let _ = std::fs::remove_file(&path);

    // Write only the header, no records.
    {
        let mut logger = ProofLogger::create(&path).expect("create");
        logger.close().expect("close");
    }

    let result = ProofReplayer::replay_from_file(&path);
    assert!(matches!(result, Err(ProofError::EmptyLog)));

    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_bad_magic() {
    let path = temp_path("bad_magic");
    let _ = std::fs::remove_file(&path);

    std::fs::write(
        &path,
        b"BADMAGIC\x01\x00\x00\x00\x00\x00\x00\x00\
                                 \x00\x00\x00\x00\x00\x00\x00\x00\
                                 \x00\x00\x00\x00\x00\x00\x00\x00",
    )
    .expect("write");

    let err = ProofReplayer::replay_from_file(&path).expect_err("should fail");
    assert!(matches!(err, ProofError::InvalidMagic { .. }));

    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_verification_result_display() {
    assert_eq!(VerificationResult::Valid.to_string(), "valid");
    assert_eq!(
        VerificationResult::Invalid("bad step".to_string()).to_string(),
        "invalid: bad step"
    );
    assert_eq!(VerificationResult::Incomplete.to_string(), "incomplete");
}
