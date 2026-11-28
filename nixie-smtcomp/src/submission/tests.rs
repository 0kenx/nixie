//! `tests`: tests for `submission`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::benchmark::{BenchmarkStatus, SingleResult};
use crate::loader::{BenchmarkMeta, ExpectedStatus};
use std::path::PathBuf;
use std::time::Duration;

fn make_meta(logic: &str, expected: ExpectedStatus) -> BenchmarkMeta {
    BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/{}.smt2", logic)),
        logic: Some(logic.to_string()),
        expected_status: Some(expected),
        file_size: 100,
        category: None,
        structural_features: None,
    }
}

fn make_result(meta: &BenchmarkMeta, status: BenchmarkStatus) -> SingleResult {
    SingleResult::new(meta, status, Duration::from_millis(50))
}

#[test]
fn test_submission_config_builder() {
    let contact = ContactInfo::new("Test User", "test@example.com", "Test Org");
    let config = SubmissionConfig::new("TestSolver", "1.0.0", contact)
        .with_division("QF_LIA")
        .with_division("QF_BV");

    assert_eq!(config.solver_name, "TestSolver");
    assert_eq!(config.version, "1.0.0");
    assert_eq!(config.divisions.len(), 2);
    assert!(config.divisions.contains(&"QF_LIA".to_string()));
}

#[test]
fn test_validate_divisions_passes() {
    let contact = ContactInfo::new("Test", "t@t.com", "Org");
    let config = SubmissionConfig::new("Solver", "1.0", contact).with_division("QF_LIA");

    let meta = make_meta("QF_LIA", ExpectedStatus::Sat);
    let results = vec![make_result(&meta, BenchmarkStatus::Sat)];

    let validation = validate_divisions(&config, &results).expect("validation should pass");
    assert_eq!(validation.len(), 1);
    assert!(validation[0].passed);
    assert_eq!(validation[0].passing_count, 1);
}

#[test]
fn test_validate_divisions_fails_no_results() {
    let contact = ContactInfo::new("Test", "t@t.com", "Org");
    let config = SubmissionConfig::new("Solver", "1.0", contact).with_division("QF_LIA");

    let err = validate_divisions(&config, &[]).expect_err("should fail with no results");
    assert!(matches!(err, SubmissionError::DivisionNotValidated(_)));
}

#[test]
fn test_validate_divisions_rejects_unknown() {
    let contact = ContactInfo::new("Test", "t@t.com", "Org");
    let config = SubmissionConfig::new("Solver", "1.0", contact).with_division("QF_UNKNOWN_LOGIC");

    let err = validate_divisions(&config, &[]).expect_err("should fail with unknown division");
    assert!(matches!(err, SubmissionError::UnknownDivision(_)));
}

#[test]
fn test_generate_submission_package() {
    let output_dir = std::env::temp_dir().join("nixie_smtcomp_test_pkg");
    let _ = fs::remove_dir_all(&output_dir);

    let contact = ContactInfo::new("Test User", "test@example.com", "Test Org")
        .with_url("https://example.com");
    let config = SubmissionConfig::new("Nixie", "0.2.2", contact)
        .with_division("QF_LIA")
        .with_division("QF_BV");

    let pkg = generate_submission_package(&config, &output_dir)
        .expect("package generation should succeed");

    assert!(pkg.run_script.exists());
    assert!(pkg.description_file.exists());
    assert!(pkg.config_xml.exists());
    assert_eq!(pkg.divisions.len(), 2);

    let _ = fs::remove_dir_all(&output_dir);
}

#[test]
fn test_generate_package_missing_field() {
    let output_dir = std::env::temp_dir().join("nixie_smtcomp_test_empty");
    let contact = ContactInfo::new("Test", "t@t.com", "Org");
    let config = SubmissionConfig::new("", "1.0", contact);
    // No divisions either, but solver_name checked first
    let err = generate_submission_package(&config, &output_dir)
        .expect_err("should fail with empty solver_name");
    assert!(matches!(err, SubmissionError::MissingField(_)));
}

#[test]
fn test_all_2026_divisions_are_valid() {
    let valid: HashSet<&str> = SMT_COMP_2026_DIVISIONS.iter().copied().collect();
    assert_eq!(
        valid.len(),
        SMT_COMP_2026_DIVISIONS.len(),
        "no duplicate divisions"
    );
    assert!(valid.contains("QF_LIA"));
    assert!(valid.contains("AUFLIRA"));
    assert!(valid.contains("QF_NIRA"));
}

#[test]
fn test_xml_escape() {
    assert_eq!(
        xml_escape("a&b<c>d\"e'f"),
        "a&amp;b&lt;c&gt;d&quot;e&apos;f"
    );
}

// ======== Track infrastructure tests ========

#[test]
fn test_default_config_uses_smtcomp_binary() {
    let cfg = SubmissionConfig::default_nixie_2026();
    assert_eq!(cfg.solver_binary, "bin/smtcomp2026");
}

#[test]
fn test_default_config_version_matches_cargo() {
    let cfg = SubmissionConfig::default_nixie_2026();
    assert_eq!(cfg.version, env!("CARGO_PKG_VERSION"));
}

#[test]
fn test_track_enum_round_trip() {
    for track in Track::all() {
        let suffix = track.as_starexec_suffix();
        assert!(!suffix.is_empty());
        // Every suffix must be unique across all tracks.
        let count = Track::all()
            .iter()
            .filter(|t| t.as_starexec_suffix() == suffix)
            .count();
        assert_eq!(count, 1, "suffix '{suffix}' is not unique");
    }
}

#[test]
fn test_generate_emits_per_track_scripts() {
    let dir = std::env::temp_dir().join(format!("nixie_track_scripts_{}", std::process::id()));
    let cfg = SubmissionConfig::default_nixie_2026();
    let _pkg = generate_submission_package(&cfg, &dir).expect("package generation failed");
    for track in Track::all() {
        let script = dir
            .join("bin")
            .join(format!("starexec_run_{}", track.as_starexec_suffix()));
        assert!(
            script.exists(),
            "missing run script for track {:?}: {:?}",
            track,
            script
        );
    }
    let _ = fs::remove_dir_all(&dir);
}
