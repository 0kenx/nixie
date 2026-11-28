//! `tests`: tests for `resumption`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::BenchmarkStatus;
use crate::loader::ExpectedStatus;
use std::time::Duration;
use tempfile::tempdir;

fn make_result(name: &str, status: BenchmarkStatus) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/{}", name)),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(100))
}

#[test]
fn test_checkpoint_creation() {
    let config = CheckpointConfig::default();
    let mut checkpoint = Checkpoint::new("test_session", 100, config);

    assert_eq!(checkpoint.total_benchmarks, 100);
    assert_eq!(checkpoint.completed, 0);
    assert!(!checkpoint.is_complete());
    assert_eq!(checkpoint.progress(), 0.0);

    checkpoint.mark_completed(Path::new("/tmp/test.smt2"));
    assert_eq!(checkpoint.completed, 1);
    assert!(checkpoint.is_completed(Path::new("/tmp/test.smt2")));
}

#[test]
fn test_result_saver() {
    let dir = tempdir().expect("test operation should succeed");
    let config = CheckpointConfig::default();
    let mut saver =
        ResultSaver::new(dir.path(), "test", 10, config).expect("test operation should succeed");

    let result = make_result("test.smt2", BenchmarkStatus::Sat);
    saver
        .save_result(&result)
        .expect("test operation should succeed");

    assert_eq!(saver.checkpoint().completed, 1);
    assert!(saver.should_skip(Path::new("/tmp/test.smt2")));
    assert!(!saver.should_skip(Path::new("/tmp/other.smt2")));

    saver.finalize().expect("test operation should succeed");

    // Verify files were created
    assert!(dir.path().join("test.jsonl").exists());
    assert!(dir.path().join("test.checkpoint.json").exists());
}

#[test]
fn test_result_loader() {
    let dir = tempdir().expect("test operation should succeed");
    let config = CheckpointConfig::default();

    // Save some results
    {
        let mut saver =
            ResultSaver::new(dir.path(), "test", 3, config).expect("test operation should succeed");
        saver
            .save_result(&make_result("a.smt2", BenchmarkStatus::Sat))
            .expect("test operation should succeed");
        saver
            .save_result(&make_result("b.smt2", BenchmarkStatus::Unsat))
            .expect("test operation should succeed");
        saver.finalize().expect("test operation should succeed");
    }

    // Load results
    let results =
        ResultLoader::load(dir.path().join("test.jsonl")).expect("test operation should succeed");
    assert_eq!(results.len(), 2);

    // Load checkpoint
    let checkpoint = ResultLoader::load_checkpoint(dir.path().join("test.checkpoint.json"))
        .expect("test operation should succeed");
    assert_eq!(checkpoint.completed, 2);
}

#[test]
fn test_session_resumption() {
    let dir = tempdir().expect("test operation should succeed");
    let config = CheckpointConfig::default();

    // Start a session
    {
        let mut saver = ResultSaver::new(dir.path(), "resume_test", 10, config.clone())
            .expect("test operation should succeed");
        saver
            .save_result(&make_result("a.smt2", BenchmarkStatus::Sat))
            .expect("test operation should succeed");
        saver.finalize().expect("test operation should succeed");
    }

    // Try to resume
    let resumed =
        ResultSaver::try_resume(dir.path(), "resume_test").expect("test operation should succeed");
    assert!(resumed.is_some());

    let saver = resumed.expect("test operation should succeed");
    assert_eq!(saver.checkpoint().completed, 1);
    assert!(saver.should_skip(Path::new("/tmp/a.smt2")));
}

#[test]
fn test_filter_remaining() {
    let benchmarks = vec![
        BenchmarkMeta {
            path: PathBuf::from("/tmp/a.smt2"),
            logic: None,
            expected_status: None,
            file_size: 0,
            category: None,
            structural_features: None,
        },
        BenchmarkMeta {
            path: PathBuf::from("/tmp/b.smt2"),
            logic: None,
            expected_status: None,
            file_size: 0,
            category: None,
            structural_features: None,
        },
    ];

    let mut completed = HashSet::new();
    completed.insert(PathBuf::from("/tmp/a.smt2"));

    let remaining = filter_remaining(&benchmarks, &completed);
    assert_eq!(remaining.len(), 1);
    assert_eq!(remaining[0].path, PathBuf::from("/tmp/b.smt2"));
}
