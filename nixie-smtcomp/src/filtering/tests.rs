//! `tests`: tests for `filtering`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use std::path::PathBuf;
use std::time::Duration;

fn make_meta(
    path: &str,
    logic: Option<&str>,
    expected: Option<ExpectedStatus>,
    size: u64,
) -> BenchmarkMeta {
    BenchmarkMeta {
        path: PathBuf::from(path),
        logic: logic.map(String::from),
        expected_status: expected,
        file_size: size,
        category: None,
        structural_features: None,
    }
}

fn make_result(status: BenchmarkStatus, time_ms: u64, logic: Option<&str>) -> SingleResult {
    let meta = make_meta("/tmp/test.smt2", logic, Some(ExpectedStatus::Sat), 100);
    SingleResult::new(&meta, status, Duration::from_millis(time_ms))
}

#[test]
fn test_simple_glob_match() {
    assert!(simple_glob_match("*.smt2", "test.smt2"));
    assert!(simple_glob_match("test*", "test.smt2"));
    assert!(simple_glob_match("*test*", "my_test_file.smt2"));
    assert!(!simple_glob_match("*.smt2", "test.txt"));
    assert!(simple_glob_match("QF_*", "QF_LIA"));
}

#[test]
fn test_filter_by_expected_status() {
    let sat = make_meta("/tmp/sat.smt2", None, Some(ExpectedStatus::Sat), 100);
    let unsat = make_meta("/tmp/unsat.smt2", None, Some(ExpectedStatus::Unsat), 100);
    let unknown = make_meta("/tmp/unknown.smt2", None, None, 100);

    let sat_filter = FilterCriteria::new().with_expected_status(ExpectedStatusFilter::Sat);
    assert!(sat_filter.matches(&sat));
    assert!(!sat_filter.matches(&unsat));
    assert!(!sat_filter.matches(&unknown));

    let decided_filter = FilterCriteria::new().with_expected_status(ExpectedStatusFilter::Decided);
    assert!(decided_filter.matches(&sat));
    assert!(decided_filter.matches(&unsat));
    assert!(!decided_filter.matches(&unknown));
}

#[test]
fn test_filter_by_logic() {
    let qf_lia = make_meta("/tmp/test.smt2", Some("QF_LIA"), None, 100);
    let qf_bv = make_meta("/tmp/test.smt2", Some("QF_BV"), None, 100);
    let no_logic = make_meta("/tmp/test.smt2", None, None, 100);

    let filter = FilterCriteria::new().with_logic("QF_LIA");
    assert!(filter.matches(&qf_lia));
    assert!(!filter.matches(&qf_bv));
    assert!(!filter.matches(&no_logic));

    let multi_filter = FilterCriteria::new().with_logics(["QF_LIA", "QF_BV"]);
    assert!(multi_filter.matches(&qf_lia));
    assert!(multi_filter.matches(&qf_bv));
}

#[test]
fn test_filter_by_file_size() {
    let small = make_meta("/tmp/small.smt2", None, None, 100);
    let large = make_meta("/tmp/large.smt2", None, None, 10_000_000);

    let filter = FilterCriteria::new().with_file_size_range(None, Some(1_000_000));
    assert!(filter.matches(&small));
    assert!(!filter.matches(&large));
}

#[test]
fn test_result_filter_by_status() {
    let sat = make_result(BenchmarkStatus::Sat, 100, None);
    let timeout = make_result(BenchmarkStatus::Timeout, 60000, None);

    let filter =
        ResultFilterCriteria::new().with_statuses([BenchmarkStatus::Sat, BenchmarkStatus::Unsat]);
    assert!(filter.matches(&sat));
    assert!(!filter.matches(&timeout));
}

#[test]
fn test_result_filter_by_time() {
    let fast = make_result(BenchmarkStatus::Sat, 100, None);
    let slow = make_result(BenchmarkStatus::Sat, 5000, None);

    let filter = ResultFilterCriteria::new().with_time_range(None, Some(1.0));
    assert!(filter.matches(&fast));
    assert!(!filter.matches(&slow));
}

#[test]
fn test_presets() {
    let sat = make_meta(
        "/tmp/sat.smt2",
        Some("QF_LIA"),
        Some(ExpectedStatus::Sat),
        100,
    );
    let unsat = make_meta(
        "/tmp/unsat.smt2",
        Some("QF_LIA"),
        Some(ExpectedStatus::Unsat),
        100,
    );

    assert!(presets::sat_only().matches(&sat));
    assert!(!presets::sat_only().matches(&unsat));

    assert!(!presets::unsat_only().matches(&sat));
    assert!(presets::unsat_only().matches(&unsat));
}
