//! `tests`: tests for `starexec`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::ExpectedStatus;
use std::time::Duration;

fn make_result(status: BenchmarkStatus, time_ms: u64) -> SingleResult {
    let meta = BenchmarkMeta {
        path: PathBuf::from("/tmp/test.smt2"),
        logic: Some("QF_LIA".to_string()),
        expected_status: Some(ExpectedStatus::Sat),
        file_size: 100,
        category: None,
        structural_features: None,
    };
    SingleResult::new(&meta, status, Duration::from_millis(time_ms))
}

#[test]
fn test_starexec_job_builder() {
    let job = StarExecJob::new("Test Job")
        .with_description("A test job")
        .with_timeout(600)
        .with_memory_limit(8192);

    assert_eq!(job.name, "Test Job");
    assert_eq!(job.description, Some("A test job".to_string()));
    assert_eq!(job.cpu_timeout, 600);
    assert_eq!(job.memory_limit, 8192);
}

#[test]
fn test_starexec_result_from_single() {
    let result = make_result(BenchmarkStatus::Sat, 1234);
    let se_result = StarExecBenchmarkResult::from_single_result(&result, 1, 1, "Nixie", "default");

    assert_eq!(se_result.status, "sat");
    assert!((se_result.cpu_time - 1.234).abs() < 0.001);
}

#[test]
fn test_starexec_csv_write() {
    let results = vec![
        make_result(BenchmarkStatus::Sat, 100),
        make_result(BenchmarkStatus::Unsat, 200),
    ];

    let mut writer = StarExecWriter::new("Nixie", "default");
    let mut output = Vec::new();
    writer
        .write_csv(&results, &mut output)
        .expect("test operation should succeed");

    let csv = String::from_utf8(output).expect("test operation should succeed");
    assert!(csv.contains("pair id"));
    assert!(csv.contains("sat"));
    assert!(csv.contains("unsat"));
}

#[test]
fn test_starexec_output_parse() {
    let content = "sat\nstarexec-result=sat\nstarexec-time=1.234\nstarexec-memory=1024\n";
    let output = StarExecReader::parse_solver_output_content(content)
        .expect("test operation should succeed");

    assert_eq!(output.status, Some("sat".to_string()));
    assert_eq!(output.result, Some("sat".to_string()));
    assert_eq!(output.time, Some(1.234));
    assert_eq!(output.memory_kb, Some(1024));
    assert_eq!(output.to_benchmark_status(), BenchmarkStatus::Sat);
}

#[test]
fn test_starexec_space() {
    let mut space = StarExecSpace::new("SMT-LIB", 1);
    let mut qf_lia = StarExecSpace::new("QF_LIA", 2);
    qf_lia.add_benchmark("test1.smt2");
    qf_lia.add_benchmark("test2.smt2");
    space.add_child(qf_lia);

    assert_eq!(space.total_benchmarks(), 2);
    assert_eq!(space.children[0].parent_id, Some(1));
}
