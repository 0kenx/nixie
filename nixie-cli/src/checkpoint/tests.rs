//! `tests`: tests for `checkpoint`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_checkpoint_creation() {
    let checkpoint = Checkpoint::new(
        "(assert true)".to_string(),
        Some("QF_LIA".to_string()),
        SolverState::new(),
        ProgressInfo::new(1000, 50.0, "solving".to_string()),
        vec![("timeout".to_string(), "30".to_string())],
    )
    .expect("clock should be readable");

    assert!(!checkpoint.id.is_empty());
    assert_eq!(checkpoint.problem, "(assert true)");
    assert_eq!(checkpoint.logic, Some("QF_LIA".to_string()));
}

#[test]
fn test_checkpoint_save_load() {
    use std::env;
    let temp_dir = env::temp_dir().join(format!("nixie_test_{}", std::process::id()));
    let _ = fs::create_dir_all(&temp_dir);

    let checkpoint = Checkpoint::new(
        "(assert (= x 1))".to_string(),
        Some("QF_LIA".to_string()),
        SolverState::new(),
        ProgressInfo::new(2000, 75.0, "solving".to_string()),
        vec![],
    )
    .expect("clock should be readable");

    let path = checkpoint
        .save(&temp_dir)
        .expect("test operation should succeed");
    assert!(path.exists());

    let loaded = Checkpoint::load(&path).expect("test operation should succeed");
    assert_eq!(loaded.problem, checkpoint.problem);
    assert_eq!(loaded.logic, checkpoint.logic);

    // Cleanup
    let _ = fs::remove_dir_all(&temp_dir);
}
