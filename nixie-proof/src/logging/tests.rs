//! `tests`: tests for `logging`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::proof::{ProofNodeId, ProofStep};
use smallvec::SmallVec;

fn temp_log_path(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!("nixie_proof_log_{}.nixielog", name))
}

#[test]
fn test_create_and_close() {
    let path = temp_log_path("create_close");
    let _ = std::fs::remove_file(&path);

    let mut logger = ProofLogger::create(&path).expect("create failed");
    assert!(!logger.is_closed());
    logger.close().expect("close failed");
    assert!(logger.is_closed());
    assert!(path.exists());

    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_log_axiom() {
    let path = temp_log_path("log_axiom");
    let _ = std::fs::remove_file(&path);

    let mut logger = ProofLogger::create(&path).expect("create failed");
    let step = ProofStep::Axiom {
        conclusion: "(assert (= x 0))".to_string(),
    };
    logger.log_step(ProofNodeId(0), &step).expect("log failed");
    logger.close().expect("close failed");

    assert!(path.metadata().expect("stat failed").len() > 32);

    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_log_inference() {
    let path = temp_log_path("log_inference");
    let _ = std::fs::remove_file(&path);

    let mut logger = ProofLogger::create(&path).expect("create failed");

    let axiom = ProofStep::Axiom {
        conclusion: "p".to_string(),
    };
    logger.log_step(ProofNodeId(0), &axiom).expect("log failed");

    let inference = ProofStep::Inference {
        rule: "mp".to_string(),
        premises: SmallVec::from_vec(vec![ProofNodeId(0)]),
        conclusion: "q".to_string(),
        args: SmallVec::new(),
    };
    logger
        .log_step(ProofNodeId(1), &inference)
        .expect("log failed");

    assert_eq!(logger.step_count(), 2);
    logger.close().expect("close failed");

    let _ = std::fs::remove_file(&path);
}

#[test]
fn test_write_after_close_fails() {
    let path = temp_log_path("after_close");
    let _ = std::fs::remove_file(&path);

    let mut logger = ProofLogger::create(&path).expect("create failed");
    logger.close().expect("close failed");

    let step = ProofStep::Axiom {
        conclusion: "p".to_string(),
    };
    let result = logger.log_step(ProofNodeId(0), &step);
    assert!(matches!(result, Err(LoggingError::AlreadyClosed)));

    let _ = std::fs::remove_file(&path);
}
