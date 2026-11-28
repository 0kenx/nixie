//! `tests`: tests for `svcomp`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use tempfile::TempDir;

fn make_temp_dir() -> TempDir {
    tempfile::TempDir::new().expect("temp dir should be created in tests")
}

#[test]
fn test_is_smt2_extension() {
    assert!(is_smt2_extension("smt2"));
    assert!(is_smt2_extension("SMT2"));
    assert!(!is_smt2_extension("c"));
    assert!(!is_smt2_extension("yml"));
}

#[test]
fn test_is_c_source_extension() {
    assert!(is_c_source_extension("c"));
    assert!(is_c_source_extension("i"));
    assert!(is_c_source_extension("cpp"));
    assert!(is_c_source_extension("C"));
    assert!(!is_c_source_extension("smt2"));
}

#[test]
fn test_expected_status_svcomp_verdicts() {
    let task_true = SvCompTask {
        name: "test".into(),
        sources: vec![],
        expected_verdict: Some("true".into()),
        options: HashMap::new(),
        format_version: None,
    };
    assert_eq!(task_true.expected_status(), Some(ExpectedStatus::Unsat));

    let task_false = SvCompTask {
        name: "test".into(),
        sources: vec![],
        expected_verdict: Some("false".into()),
        options: HashMap::new(),
        format_version: None,
    };
    assert_eq!(task_false.expected_status(), Some(ExpectedStatus::Sat));

    let task_sat = SvCompTask {
        name: "test".into(),
        sources: vec![],
        expected_verdict: Some("sat".into()),
        options: HashMap::new(),
        format_version: None,
    };
    assert_eq!(task_sat.expected_status(), Some(ExpectedStatus::Sat));
}

#[test]
fn test_resolve_expected_verdict_top_level() {
    let top = Some("true".to_string());
    let result = resolve_expected_verdict(&top, &None);
    assert_eq!(result, Some("true".to_string()));
}

#[test]
fn test_resolve_expected_verdict_unanimous_properties() {
    let top = Some("true".to_string());
    let props = Some(vec![
        SvCompProperty {
            expected_verdict: Some("false".to_string()),
        },
        SvCompProperty {
            expected_verdict: Some("false".to_string()),
        },
    ]);
    let result = resolve_expected_verdict(&top, &props);
    assert_eq!(result, Some("false".to_string()));
}

#[test]
fn test_resolve_expected_verdict_disagreeing_properties_falls_back() {
    let top = Some("true".to_string());
    let props = Some(vec![
        SvCompProperty {
            expected_verdict: Some("true".to_string()),
        },
        SvCompProperty {
            expected_verdict: Some("false".to_string()),
        },
    ]);
    let result = resolve_expected_verdict(&top, &props);
    assert_eq!(result, Some("true".to_string()));
}

#[test]
fn test_discover_empty_directory() {
    let dir = make_temp_dir();
    let reader = SvCompReader::discover(dir.path()).expect("discover should succeed");
    assert_eq!(reader.tasks().len(), 0);
    assert_eq!(reader.skipped_count(), 0);
}

#[test]
fn test_discover_nonexistent_directory() {
    let result = SvCompReader::discover(Path::new("/nonexistent/svcomp/path/12345"));
    // Should return Io error for nonexistent root
    assert!(result.is_err());
}
