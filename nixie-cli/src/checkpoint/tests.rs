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

#[test]
fn test_checkpoint_manager() {
    use std::env;
    let temp_dir = env::temp_dir().join(format!("nixie_test_mgr_{}", std::process::id()));
    let _ = fs::create_dir_all(&temp_dir);

    let mut manager = CheckpointManager::new(temp_dir.clone(), 10, 3);

    assert!(manager.should_checkpoint());

    let checkpoint1 = Checkpoint::new(
        "(assert true)".to_string(),
        None,
        SolverState::new(),
        ProgressInfo::new(1000, 33.0, "solving".to_string()),
        vec![],
    )
    .expect("clock should be readable");

    manager
        .save_checkpoint(checkpoint1)
        .expect("test operation should succeed");

    // Immediately shouldn't checkpoint again
    assert!(!manager.should_checkpoint());

    // Cleanup
    let _ = fs::remove_dir_all(&temp_dir);
}

#[test]
fn test_checkpoint_cleanup() {
    use std::env;
    let temp_dir = env::temp_dir().join(format!("nixie_test_cleanup_{}", std::process::id()));
    let _ = fs::create_dir_all(&temp_dir);

    let mut manager = CheckpointManager::new(temp_dir.clone(), 0, 2);

    // Create 3 checkpoints with explicit timestamps (no need for sleep)
    for i in 0..3 {
        let checkpoint = Checkpoint::with_timestamp(
            1000 + i, // Different timestamps: 1000, 1001, 1002
            format!("(assert (= x {}))", i),
            None,
            SolverState::new(),
            ProgressInfo::new(1000 * i as u128, 33.0, "solving".to_string()),
            vec![],
        );
        manager
            .save_checkpoint(checkpoint)
            .expect("test operation should succeed");
    }

    // Should have only 2 checkpoints (cleanup happens after each save)
    let checkpoints =
        Checkpoint::list_checkpoints(&temp_dir).expect("test operation should succeed");
    assert_eq!(checkpoints.len(), 2);

    // Verify that the most recent 2 checkpoints are kept
    let loaded1 = Checkpoint::load(&checkpoints[0]).expect("test operation should succeed");
    let loaded2 = Checkpoint::load(&checkpoints[1]).expect("test operation should succeed");

    // The most recent should be checkpoint_1002 and checkpoint_1001
    assert!(loaded1.id == "checkpoint_1002" || loaded1.id == "checkpoint_1001");
    assert!(loaded2.id == "checkpoint_1002" || loaded2.id == "checkpoint_1001");
    assert_ne!(loaded1.id, loaded2.id);

    // Cleanup
    let _ = fs::remove_dir_all(&temp_dir);
}
