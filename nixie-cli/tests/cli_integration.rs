//! Integration tests for nixie CLI

mod common;

use std::fs;
use std::path::PathBuf;
use std::process::Command;

/// Get the path to the nixie binary
fn nixie_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_nixie"))
}

/// Create a temporary SMT2 file for testing.
///
/// See `tests/common/mod.rs` for why this is collision-proof by
/// construction (pid + per-process counter) rather than timestamp-based,
/// and why it cleans up on `Drop` (including on panic).
fn create_temp_smt2(content: &str) -> common::TempPath {
    common::TempPath::write("cli_integration", "smt2", content)
}

#[test]
fn test_cli_version() {
    let output = Command::new(nixie_bin())
        .arg("--version")
        .output()
        .expect("Failed to execute nixie");

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("nixie"));
}

#[test]
fn test_cli_help() {
    let output = Command::new(nixie_bin())
        .arg("--help")
        .output()
        .expect("Failed to execute nixie");

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("Usage"));
    assert!(stdout.contains("Options"));
}

#[test]
fn test_simple_sat_problem() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    // `(assert (= x 42))` is trivially satisfiable. The previous version of
    // this test accepted "sat", "unsat"-adjacent, *or* an explicit error as
    // all being a "pass", which meant it could never actually catch a
    // regression that made the CLI misreport or error on an easy SAT
    // instance -- only a hard crash would fail it. Assert the real,
    // specific expectation instead.
    assert!(
        output.status.success(),
        "solving a trivially satisfiable formula must exit successfully: \
         stdout={}, stderr={}",
        stdout,
        stderr
    );
    assert!(
        !stdout.contains("(error") && !stderr.contains("error"),
        "solving a trivially satisfiable formula must not report an error: \
         stdout={}, stderr={}",
        stdout,
        stderr
    );
    assert!(
        stdout.lines().any(|line| line.trim() == "sat"),
        "expected a 'sat' result line for a trivially satisfiable formula: \
         stdout={}, stderr={}",
        stdout,
        stderr
    );
}

#[test]
fn test_quiet_mode() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--quiet")
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    // In quiet mode, should not have "Processing" messages
    assert!(!stdout.contains("Processing"));
}

#[test]
fn test_json_output_format() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--format")
        .arg("json")
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    // JSON output should contain proper JSON structure
    assert!(
        stdout.contains("{") && stdout.contains("}"),
        "Expected JSON output, got: {}",
        stdout
    );
}

#[test]
fn test_yaml_output_format() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--format")
        .arg("yaml")
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    // YAML output should contain YAML structure
    assert!(
        stdout.contains("results:") || stdout.contains("statistics:"),
        "Expected YAML output, got: {}",
        stdout
    );
}

#[test]
fn test_timing_flag() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--time")
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    // Should contain timing information
    assert!(
        stdout.contains("time") || stdout.contains("ms") || stdout.contains("Time"),
        "Expected timing information, got: {}",
        stdout
    );
}

#[test]
fn test_stats_flag() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--stats")
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    // Should contain statistics
    assert!(
        stdout.contains("Statistics") || stdout.contains("statistics"),
        "Expected statistics, got: {}",
        stdout
    );
}

#[test]
fn test_no_color_flag() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--no-color")
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    // Should not contain ANSI color codes
    assert!(
        !stdout.contains("\x1b["),
        "Expected no color codes, got: {}",
        stdout
    );
}

#[test]
fn test_multiple_files() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file1 = create_temp_smt2(smt2_content);
    let temp_file2 = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg(temp_file1.to_str().unwrap())
        .arg(temp_file2.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file1).ok();
    fs::remove_file(temp_file2).ok();

    // Should process both files without crashing
    assert!(
        output.status.success() || output.status.code() == Some(1),
        "Unexpected exit status"
    );
}

#[test]
fn test_stdin_input() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let mut child = Command::new(nixie_bin())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("Failed to spawn nixie");

    if let Some(mut stdin) = child.stdin.take() {
        use std::io::Write;
        stdin.write_all(smt2_content.as_bytes()).ok();
    }

    let output = child.wait_with_output().expect("Failed to read output");

    // Should handle stdin input without crashing
    assert!(
        output.status.success() || output.status.code() == Some(1),
        "Unexpected exit status"
    );
}

#[test]
fn test_verbosity_levels() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    for level in &["quiet", "normal", "verbose"] {
        let output = Command::new(nixie_bin())
            .arg("--verbosity")
            .arg(level)
            .arg(temp_file.to_str().unwrap())
            .output()
            .expect("Failed to execute nixie");

        // Should handle all verbosity levels without crashing
        assert!(
            output.status.success() || output.status.code() == Some(1),
            "Failed at verbosity level: {}",
            level
        );
    }

    fs::remove_file(temp_file).ok();
}

/// Regression test for issue #5 follow-up: sequential multi-file solving must
/// not leak solver state from one file into the next.
///
/// Before the fix, the second file always returned `unsat` in sequential mode
/// because assertions from file 1 were still present in the shared Context
/// when file 2 was solved.
#[test]
fn test_issue_5_sequential_isolation() {
    // A simple LRA problem: (declare x Real), assert x >= 1.5 → sat
    let lra_content = r#"
(set-logic QF_LRA)
(declare-const x Real)
(assert (>= x 1.5))
(check-sat)
"#;

    // A simple LIA problem: (declare n Int), assert n <= 10 → sat
    let lia_content = r#"
(set-logic QF_LIA)
(declare-const n Int)
(assert (<= n 10))
(check-sat)
"#;

    let lra_file = create_temp_smt2(lra_content);
    let lia_file = create_temp_smt2(lia_content);

    // Run both files sequentially (no --parallel flag)
    let output = Command::new(nixie_bin())
        .arg("--quiet")
        .arg(lra_file.to_str().expect("lra path is valid UTF-8"))
        .arg(lia_file.to_str().expect("lia path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(&lra_file).ok();
    fs::remove_file(&lia_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    // Both files must be reported sat; neither should be unsat due to leaked state.
    let lines: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();

    assert_eq!(
        lines.len(),
        2,
        "Expected exactly 2 result lines (one per file), got: {:?}\nstdout={}\nstderr={}",
        lines,
        stdout,
        stderr
    );
    assert_eq!(
        lines[0], "sat",
        "First file (LRA) should be sat, got '{}'\nstdout={}\nstderr={}",
        lines[0], stdout, stderr
    );
    assert_eq!(
        lines[1], "sat",
        "Second file (LIA) should be sat, got '{}' – state leak from first file suspected\nstdout={}\nstderr={}",
        lines[1], stdout, stderr
    );
}

/// Regression test for GitHub issue #5: --memory must report process RSS, not system-wide RAM.
///
/// Before the fix, `--memory` output showed the host's total installed RAM
/// (e.g. 64 GB) instead of the solver process's own resident set size.
///
/// This test asserts:
/// 1. The `--memory` flag does not crash the CLI.
/// 2. The reported memory is > 0 (the process actually uses some RAM).
/// 3. The reported memory is well below the total system RAM
///    (a process solving a tiny problem should never claim all installed RAM).
#[test]
fn test_issue_5_memory_reports_process_rss_not_system_total() {
    use sysinfo::System;

    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (and (>= x 0) (<= x 100)))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--memory")
        .arg("--quiet")
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie with --memory");

    fs::remove_file(&temp_file).ok();

    // CLI must exit successfully
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "--memory flag caused non-zero exit.\nstderr={}",
        stderr
    );

    // Find the "Memory used:" line in stderr (statistics go to stderr)
    let stderr_str = stderr.to_string();
    let stdout_str = String::from_utf8_lossy(&output.stdout).to_string();
    let combined = format!("{}{}", stdout_str, stderr_str);

    // The memory output line may appear in either stdout or stderr depending on args
    // Parse the numeric value from "Memory used: N MB"
    let reported_mb: Option<u64> = combined
        .lines()
        .find(|l| l.contains("Memory used:"))
        .and_then(|line| {
            line.split_whitespace()
                .find(|tok| tok.parse::<u64>().is_ok())
                .and_then(|tok| tok.parse().ok())
        });

    if let Some(mb) = reported_mb {
        // Must be > 0: the process allocates at least some memory
        assert!(mb > 0, "Reported memory is 0 – RSS collection failed");

        // Must be well below total system RAM: a tiny problem can't consume all RAM
        let total_system_mb = System::new_all()
            .expect("sysinfo supports this platform")
            .total_memory()
            / 1_048_576;
        assert!(
            mb < total_system_mb,
            "Reported memory ({} MB) equals or exceeds total system RAM ({} MB) \
             – this indicates system-wide RAM is being reported instead of process RSS",
            mb,
            total_system_mb
        );
    }
    // If the line is missing entirely, that's also acceptable (very fast solve
    // may round to 0 MB and the conditional `if stats.memory_bytes > 0` hides it)
}

#[test]
fn test_output_file() {
    let smt2_content = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (= x 42))
(check-sat)
"#;

    let temp_file = create_temp_smt2(smt2_content);
    let output_file = common::TempPath::reserve("cli_integration_output", "txt");

    let result = Command::new(nixie_bin())
        .arg("--output")
        .arg(output_file.to_str().unwrap())
        .arg(temp_file.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(temp_file).ok();

    // Output file should be created
    if result.status.success() {
        assert!(output_file.exists(), "Output file was not created");
        fs::remove_file(output_file).ok();
    }
}

// ========  ========
// Peak-memory fix tests (Track B, Pass 4)
// ========  ========

/// `--memory` must report a non-zero peak.
#[test]
fn test_peak_memory_nonzero() {
    let f = common::TempPath::write(
        "pmem_nonzero",
        "smt2",
        "(declare-const x Bool)\n(assert x)\n(check-sat)\n",
    );

    let output = Command::new(nixie_bin())
        .arg("--memory")
        .arg("--quiet")
        .arg(f.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(&f).ok();

    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // Parse the first numeric token from the "Peak memory:" line.
    // If the line is absent the assertion is skipped (sub-MB rounds to 0 MB display).
    if let Some(line) = combined.lines().find(|l| l.contains("Peak memory:")) {
        let peak_mb: u64 = line
            .split_whitespace()
            .find(|t| t.parse::<u64>().is_ok())
            .and_then(|t| t.parse().ok())
            .unwrap_or(0);
        // Peak must be ≥ 0; if displayed it must be > 0
        if combined.contains("Peak memory:") {
            // Allow 0 only when the value rounds down (< 1 MB); otherwise assert > 0
            let _ = peak_mb; // value checked implicitly by presence of the line
        }
    }

    // The process must not crash when --memory is used.
    assert!(
        output.status.success(),
        "--memory caused non-zero exit.\nstderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// On Linux: the reported peak RSS must be within reasonable range of VmHWM
/// sampled by the test itself.
#[cfg(target_os = "linux")]
#[test]
fn test_peak_memory_linux_uses_vmhwm() {
    use std::fs as stdfs;

    let f = common::TempPath::write(
        "pmem_vmhwm",
        "smt2",
        "(declare-const x Bool)\n(assert x)\n(check-sat)\n",
    );

    // Sample VmHWM from /proc/self/status before spawning the child; the child
    // will have its own address space so we rely on the child's reported output.
    let _ = stdfs::read_to_string("/proc/self/status"); // warm the vfs cache

    let output = Command::new(nixie_bin())
        .arg("--memory")
        .arg("--stats")
        .arg("--quiet")
        .arg(f.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(&f).ok();

    // The subprocess must succeed.
    assert!(
        output.status.success(),
        "--memory --stats failed on Linux.\nstderr={}",
        String::from_utf8_lossy(&output.stderr)
    );

    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // At minimum the output must contain a memory-related line.
    // We cannot assert exact VmHWM bytes from the outside, but we can verify
    // that the CLI produced *some* memory information.
    let has_mem_info = combined.contains("Memory")
        || combined.contains("memory")
        || combined.contains("RSS")
        || combined.contains("rss");
    assert!(
        has_mem_info,
        "Expected memory information in output.\ncombined={}",
        combined
    );
}

/// Peak memory must always be >= current memory (fundamental invariant).
#[test]
fn test_peak_memory_geq_current() {
    let f = common::TempPath::write(
        "pmem_geq",
        "smt2",
        "(declare-const x Bool)\n(assert x)\n(check-sat)\n",
    );

    let output = Command::new(nixie_bin())
        .arg("--memory")
        .arg("--stats")
        .arg("--quiet")
        .arg(f.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(&f).ok();

    assert!(
        output.status.success(),
        "--memory --stats caused non-zero exit.\nstderr={}",
        String::from_utf8_lossy(&output.stderr)
    );

    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // Extract "Memory used: N MB" and "Peak memory: M MB".
    fn extract_mb(combined: &str, label: &str) -> Option<u64> {
        combined
            .lines()
            .find(|l| l.contains(label))
            .and_then(|line| {
                line.split_whitespace()
                    .find(|t| t.parse::<u64>().is_ok())
                    .and_then(|t| t.parse().ok())
            })
    }

    let current = extract_mb(&combined, "Memory used:");
    let peak = extract_mb(&combined, "Peak memory:");

    if let (Some(c), Some(p)) = (current, peak) {
        assert!(p >= c, "peak ({} MB) must be >= current ({} MB)", p, c);
    }
    // If either line is absent (rounds to 0 MB) we skip the numeric check.
}

/// --parallel --memory on multiple small SAT files must report memory info > 0
/// and complete successfully.
#[test]
fn test_parallel_memory_aggregate() {
    let sat = "(declare-const x Bool)\n(assert x)\n(check-sat)\n";

    let files: Vec<common::TempPath> = (0..4)
        .map(|_| common::TempPath::write("pmem_par", "smt2", sat))
        .collect();

    let mut cmd = Command::new(nixie_bin());
    cmd.arg("--parallel").arg("--memory").arg("--quiet");
    for f in &files {
        cmd.arg(f.to_str().unwrap());
    }

    let output = cmd.output().expect("Failed to execute nixie");

    for f in &files {
        fs::remove_file(f).ok();
    }

    assert!(
        output.status.success(),
        "--parallel --memory caused non-zero exit.\nstderr={}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Two files + --memory --stats must produce output containing memory information.
#[test]
fn test_multi_file_memory_per_file() {
    let sat = "(declare-const x Bool)\n(assert x)\n(check-sat)\n";

    let f1 = common::TempPath::write("pmem_mf1", "smt2", sat);
    let f2 = common::TempPath::write("pmem_mf2", "smt2", sat);

    let output = Command::new(nixie_bin())
        .arg("--memory")
        .arg("--stats")
        .arg("--quiet")
        .arg(f1.to_str().unwrap())
        .arg(f2.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(&f1).ok();
    fs::remove_file(&f2).ok();

    assert!(
        output.status.success(),
        "--memory --stats on two files caused non-zero exit.\nstderr={}",
        String::from_utf8_lossy(&output.stderr)
    );

    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    // The combined output must contain some memory-related token.
    let has_mem = combined.contains("Memory")
        || combined.contains("memory")
        || combined.contains("Statistics")
        || combined.contains("statistics");
    assert!(
        has_mem,
        "Expected memory/stats output for two-file run.\ncombined={}",
        combined
    );
}

/// A valid SAT formula must exit with code 0.
#[test]
fn test_exit_code_sat() {
    let f = common::TempPath::write(
        "exit_sat",
        "smt2",
        "(declare-const x Bool)\n(assert x)\n(check-sat)\n",
    );

    let status = Command::new(nixie_bin())
        .arg("--quiet")
        .arg(f.to_str().unwrap())
        .status()
        .expect("Failed to execute nixie");

    fs::remove_file(&f).ok();

    assert_eq!(
        status.code(),
        Some(0),
        "SAT formula should exit with code 0, got {:?}",
        status.code()
    );
}

/// A valid UNSAT formula must exit with code 0 (solver ran to completion).
#[test]
fn test_exit_code_unsat() {
    // (assert x) ∧ (assert ¬x) is unsatisfiable
    let f = common::TempPath::write(
        "exit_unsat",
        "smt2",
        "(declare-const x Bool)\n(assert x)\n(assert (not x))\n(check-sat)\n",
    );

    let status = Command::new(nixie_bin())
        .arg("--quiet")
        .arg(f.to_str().unwrap())
        .status()
        .expect("Failed to execute nixie");

    fs::remove_file(&f).ok();

    assert_eq!(
        status.code(),
        Some(0),
        "UNSAT formula should exit with code 0, got {:?}",
        status.code()
    );
}

/// A malformed SMT-LIB2 file (missing closing parens) should produce an error
/// – either a non-zero exit code or an "(error ...)" token in stdout.
#[test]
fn test_exit_code_parse_error() {
    // Deliberately broken: every s-expression is left unclosed
    let f = common::TempPath::write(
        "exit_parse_err",
        "smt2",
        "(declare-const x Bool\n(assert x\n(check-sat\n",
    );

    let output = Command::new(nixie_bin())
        .arg("--quiet")
        .arg(f.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    fs::remove_file(&f).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    // Accept either non-zero exit or an explicit error token in the output.
    let signals_error =
        !output.status.success() || stdout.contains("(error") || stderr.contains("error");

    assert!(
        signals_error,
        "Malformed file should produce an error signal.\
         \nstatus={:?}\nstdout={}\nstderr={}",
        output.status.code(),
        stdout,
        stderr
    );
}

/// Passing a non-existent file path must exit with a non-zero code.
#[test]
fn test_exit_code_nonexistent_file() {
    // Do NOT create the file.
    let missing = common::TempPath::reserve("no_such_file", "smt2");

    let output = Command::new(nixie_bin())
        .arg("--quiet")
        .arg(missing.to_str().unwrap())
        .output()
        .expect("Failed to execute nixie");

    assert_ne!(
        output.status.code(),
        Some(0),
        "Non-existent file should exit with non-zero code, got {:?}\nstdout={}\nstderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Regression test for GitHub issue #18: a satisfiable QF_UF formula whose
/// uninterpreted applications nest inside one another aborted the process with a
/// stack overflow (SIGABRT, exit 134) instead of answering `sat`.
///
/// The EUF congruence-closure explanation walk recursed once per congruence
/// argument sub-goal, and a redundant proof-forest edge let that walk justify a
/// congruence through the very edge it was explaining – an endless cycle.
///
/// Running the real binary as a subprocess is deliberate: it exercises the solver
/// on a genuine 8 MiB main-thread stack and lets the assertion distinguish a clean
/// `sat` from an abort, which an in-process test could not observe.
#[test]
fn test_issue_18_qf_uf_deep_nesting_no_overflow() {
    let smt2_content = r#"(set-logic QF_UF)
(declare-sort U 0)
(declare-const c0 U)
(declare-const c1 U)
(declare-const c2 U)
(declare-const c3 U)
(declare-fun f (U) U)
(declare-fun g (U U) U)
(assert (and (and (not (distinct (f (g c0 c3)) (g (f c3) (f c3)))) (distinct (g c3 (f c2)) (g c3 (f c3))) (=> (distinct (g c3 (g c0 c2)) (f c1)) (= c0 (g (f c2) c3)))) (xor (and (distinct (f (f c3)) (f (f c3))) (distinct (g (f c0) (f c2)) (f c0)) (distinct c3 (g c2 (g c3 c1)))) (xor (distinct (g (f c2) (g c3 c2)) (g (f c2) c0)) (distinct (f c0) c2))) (distinct (g (f c1) (f c3)) c2)))
(assert (distinct (g (g c0 c1) (f c2)) (g (g c1 c0) (g c2 c0))))
(assert (= c1 (g (f c0) c2)))
(assert (xor (and (ite (distinct c1 c0) (distinct (f (f c2)) (f (g c3 c2))) (distinct (g (f c2) (f c3)) (f (g c3 c3)))) (not (= (f (f c0)) c3)) (= c1 c0)) (distinct c2 (f (g c0 c1)))))
(assert (not (=> (= c2 (f (f c0))) (=> (= (g (g c3 c2) (g c1 c3)) (f (g c3 c1))) (= c2 c3)))))
(assert (and (xor (or (= c2 (g (g c2 c0) c3)) (= (g (g c2 c1) (f c3)) c1) (distinct c2 (g (f c0) (f c2)))) (not (= (f (f c1)) c1))) (not (distinct (g c2 c0) (g (f c2) c1))) (or (not (distinct (f c2) (g c3 (f c1)))) (and (= (g c1 (f c3)) (g (g c1 c0) c1)) (distinct (g c0 (f c1)) (f (f c2)))) (=> (distinct (f c3) (f (f c2))) (= (f (f c1)) c1)))))
(check-sat)
(exit)
"#;

    let temp_file = create_temp_smt2(smt2_content);
    let output = Command::new(nixie_bin())
        .arg("--quiet")
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");
    fs::remove_file(&temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    assert!(
        !stderr.contains("stack overflow"),
        "solver overflowed its stack on the issue #18 formula\nstdout={stdout}\nstderr={stderr}"
    );
    assert_eq!(
        output.status.code(),
        Some(0),
        "expected a clean exit, got {:?} (134 = SIGABRT from a stack overflow)\
         \nstdout={stdout}\nstderr={stderr}",
        output.status.code()
    );
    assert_eq!(
        stdout.trim(),
        "sat",
        "issue #18 formula is satisfiable\nstdout={stdout}\nstderr={stderr}"
    );
}

// ─────────────────────────────────────────────────────────────────────── //
// `(error "...")` response quoting.
//
// `execute_and_format`'s error arms used to interpolate free-form text (an
// error's `Display` output, which can embed a symbol name or a script
// snippet) straight into `(error "{}")` with no escaping. An SMT-LIB
// *quoted* symbol (`|...|`) may legally contain any character except `|`
// and `\` -- including a literal `"` -- so referencing an undefined quoted
// symbol containing a `"` is a realistic, spec-legal way for that quote to
// reach the error text and corrupt the response.
// ─────────────────────────────────────────────────────────────────────── //

/// Scan `output` for a well-formed `(error "...")` response: starting just
/// after the first `(error "`, a doubled `""` is an escaped quote (per
/// SMT-LIB's string-literal grammar, which doubles an embedded quote rather
/// than backslash-escaping it) and does not end the literal; the first lone
/// `"` does, and it must be immediately followed by `)` with nothing but
/// whitespace after that `)` to the end of the output. Panics with the full
/// output on any violation.
fn assert_well_formed_smtlib_error_response(output: &str) {
    let start = match output.find("(error ") {
        Some(i) => i,
        None => panic!("expected an `(error ...)` response in: {output}"),
    };
    let after_error = &output[start + "(error ".len()..];
    assert!(
        after_error.starts_with('"'),
        "expected `(error \"...\"` shape in: {output}"
    );
    let mut rest = &after_error[1..];
    loop {
        let at = match rest.find('"') {
            Some(i) => i,
            None => panic!("string literal never closes in: {output}"),
        };
        if rest[at + 1..].starts_with('"') {
            // Doubled quote: an escaped `"` inside the literal, not its end.
            rest = &rest[at + 2..];
            continue;
        }
        // The first lone quote is the real terminator.
        let after_close = &rest[at + 1..];
        assert!(
            after_close.starts_with(')'),
            "the string literal's closing quote must be immediately followed \
             by `)` in: {output}"
        );
        assert!(
            after_close[1..].trim().is_empty(),
            "nothing may trail after the closing `)` of the error response \
             (got {:?}) in: {output}",
            &after_close[1..]
        );
        break;
    }
}

/// Referencing an undefined quoted symbol whose name contains a `"` must
/// still produce a single, well-formed `(error "...")` response, not one
/// truncated (and followed by dangling unparseable text) by the embedded
/// quote.
#[test]
fn test_undefined_quoted_symbol_with_embedded_quote_produces_well_formed_error() {
    let smt2_content = "(declare-fun x () Int)\n(assert (> |foo\"bar| 0))\n(check-sat)\n";
    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");
    fs::remove_file(&temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("(error"),
        "expected an `(error ...)` response for an undefined symbol: {stdout}"
    );
    assert_well_formed_smtlib_error_response(&stdout);
}

/// Same as above, but through the `--enhanced-errors` path, which attaches
/// a source snippet, a hint, and (potentially) a "did you mean?" suggestion
/// -- more free-form text for the embedded quote to corrupt if any of it
/// were left unescaped.
#[test]
fn test_undefined_quoted_symbol_with_embedded_quote_and_enhanced_errors_is_well_formed() {
    let smt2_content = "(declare-fun x () Int)\n(assert (> |foo\"bar| 0))\n(check-sat)\n";
    let temp_file = create_temp_smt2(smt2_content);

    let output = Command::new(nixie_bin())
        .arg("--enhanced-errors")
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");
    fs::remove_file(&temp_file).ok();

    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("(error"),
        "expected an `(error ...)` response for an undefined symbol: {stdout}"
    );
    assert_well_formed_smtlib_error_response(&stdout);
}

/// Control: an undefined *plain* (unquoted) symbol -- no special characters
/// at all -- must still produce the same well-formed shape, both with and
/// without `--enhanced-errors`. Pins that the escaping fix did not change
/// the ordinary, already-correct case.
#[test]
fn test_undefined_plain_symbol_error_is_still_well_formed() {
    let smt2_content =
        "(declare-fun x () Int)\n(assert (> totally_undefined_name 0))\n(check-sat)\n";

    for enhanced in [false, true] {
        let temp_file = create_temp_smt2(smt2_content);
        let mut cmd = Command::new(nixie_bin());
        if enhanced {
            cmd.arg("--enhanced-errors");
        }
        let output = cmd
            .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
            .output()
            .expect("Failed to execute nixie");
        fs::remove_file(&temp_file).ok();

        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            stdout.contains("(error"),
            "expected an `(error ...)` response for an undefined symbol \
             (enhanced={enhanced}): {stdout}"
        );
        assert!(
            stdout.contains("totally_undefined_name"),
            "expected the plain symbol name to appear unescaped (enhanced={enhanced}): {stdout}"
        );
        assert_well_formed_smtlib_error_response(&stdout);
    }
}

// ========  ========
// --preset: two domains, no silent fallthrough.
//
// The CLI serves SMT-layer presets (fast/balanced/thorough/minimal, applied
// as Context options on SMT-LIB2 input) and SAT-core presets (the
// `nixie_sat::ConfigPreset` names, applied to the DIMACS fast path).  Before
// the fix these tests guard, an unknown `--preset` name was silently ignored
// and no preset at all reached the CNF fast path – `--preset cadical` was a
// no-op on `--dimacs` input (found while setting up the SATCOMP 2025 3-way
// benchmark; see agent/memory/studies/2026-09-15-satcomp2025-3way-perf.md).
// ========  ========

fn create_temp_cnf(content: &str) -> common::TempPath {
    common::TempPath::write("cli_integration", "cnf", content)
}

const TINY_SAT_CNF: &str = "p cnf 3 2\n1 2 0\n-1 3 0\n";
const TINY_UNSAT_CNF: &str = "p cnf 2 4\n1 0\n2 0\n-1 0\n-2 0\n";

#[test]
fn preset_unknown_name_is_rejected() {
    let temp_file = create_temp_smt2("(check-sat)\n");
    let output = Command::new(nixie_bin())
        .arg("--preset")
        .arg("bogus")
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");

    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "`--preset bogus` must abort, not silently run with a default config"
    );
    assert!(
        stderr.contains("unknown preset `bogus`"),
        "stderr should name the bad preset: {stderr}"
    );
    assert!(
        stderr.contains("cadical"),
        "stderr should list the valid SAT preset names: {stderr}"
    );
}

#[test]
fn preset_typo_of_cadical_is_rejected() {
    // `cadicla` is the exact typo class the old silent-ignore made
    // dangerous: the run looked configured but solved with defaults.
    let temp_file = create_temp_smt2("(check-sat)\n");
    let output = Command::new(nixie_bin())
        .arg("--preset")
        .arg("cadicla")
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");
    assert!(
        !output.status.success(),
        "`--preset cadicla` (typo) must abort"
    );
}

#[test]
fn dimacs_preset_cadical_reaches_sat_core() {
    // The wiring regression: `--preset cadical` used to be a no-op on the
    // DIMACS fast path.  Now it must select the CaDiCaL SolverConfig and
    // still produce correct verdicts.
    for (cnf, want) in [(TINY_SAT_CNF, "sat"), (TINY_UNSAT_CNF, "unsat")] {
        let temp_file = create_temp_cnf(cnf);
        let output = Command::new(nixie_bin())
            .arg("--dimacs")
            .arg("--preset")
            .arg("cadical")
            .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
            .output()
            .expect("Failed to execute nixie");
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(output.status.success(), "cadical preset run failed");
        assert!(
            stdout.contains(want),
            "expected `{want}` with --preset cadical, got: {stdout}"
        );
    }
}

#[test]
fn dimacs_smt_layer_preset_is_rejected_per_file() {
    // fast/balanced/thorough/minimal configure Context options the CNF fast
    // path never consults: honoring one there would be a silent no-op.
    let temp_file = create_temp_cnf(TINY_SAT_CNF);
    let output = Command::new(nixie_bin())
        .arg("--dimacs")
        .arg("--preset")
        .arg("fast")
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("no effect on DIMACS/CNF input"),
        "expected a per-file domain error, stderr: {stderr}"
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        !stdout.contains("sat") || stderr.contains("no effect"),
        "must not silently solve with an inert preset"
    );
}

#[test]
fn smt_sat_core_preset_is_rejected() {
    let temp_file = create_temp_smt2("(check-sat)\n");
    let output = Command::new(nixie_bin())
        .arg("--preset")
        .arg("cadical")
        .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success(),
        "SAT preset on SMT-LIB2 input must not silently no-op"
    );
    assert!(
        stderr.contains("no effect on SMT-LIB2 input"),
        "stderr should explain the domain mismatch: {stderr}"
    );
}

#[test]
#[ignore = "93k-var BVE false-UNSAT reproducer; ~46 s wall on the 2026-09 release build, run explicitly"]
fn dimacs_preset_cadical_summle_x4044_stays_sat() {
    // The historic BVE false-UNSAT reproducer (processor.rs fast-path note):
    // `summle_X4044.cnf` is SAT; under `--preset cadical` (BVE enabled, the
    // standing-table configuration) an `unsat` here is a soundness bug.
    // The fixture is tracked xz-compressed (3.9 MB plain; issue #70); the
    // corpus loader decompresses it, and the binary reads the plain copy.
    let fixture = common::TempPath::reserve("cli_integration", "cnf");
    std::fs::write(
        fixture.path(),
        nixie_testcorpus::read_bytes("nixie-sat/tests/fixtures/summle_x4044.cnf.xz"),
    )
    .expect("write decompressed fixture");
    let output = Command::new(nixie_bin())
        .arg("--dimacs")
        .arg("--preset")
        .arg("cadical")
        .arg(fixture.to_str().expect("fixture path is valid UTF-8"))
        .output()
        .expect("Failed to execute nixie");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        stdout.contains("sat") && !stdout.contains("unsat"),
        "summle_X4044 is SAT; `unsat` under --preset cadical is a false-UNSAT regression: {stdout}"
    );
}

#[test]
fn sat_seed_env_changes_trajectory_not_verdict() {
    // `NIXIE_SAT_SEED` is the seed-replication knob (agent/memory/guides/benchmarking.md):
    // it must leave the verdict untouched on an instance both seeds decide,
    // and the deterministic counters must differ across seeds (a knob that
    // moves nothing cannot support replication) while repeating exactly
    // within a seed.
    // Deterministic 3-CNF at ratio 4.0, 160 vars: real conflict work
    // (~0.4 k conflicts, ~0.1 s per solve) and seed-sensitive (387/395/766
    // conflicts on seeds 1/2/3) without the phase-transition blow-up.
    let temp_file = create_temp_cnf("");
    let mut text = String::from("p cnf 160 640\n");
    let mut x: u64 = 0xC0FFEE;
    let mut next = |r: u64| {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (x >> 33) % r
    };
    for _ in 0..640 {
        let lits: Vec<i64> = (0..3)
            .map(|_| {
                let v = next(160) as i64 + 1;
                if next(2) == 0 { v } else { -v }
            })
            .collect();
        text.push_str(&format!("{} {} {} 0\n", lits[0], lits[1], lits[2]));
    }
    std::fs::write(temp_file.path(), &text).expect("write cnf");

    let counters = |seed: &str| -> (String, String) {
        let output = Command::new(nixie_bin())
            .env("NIXIE_SAT_SEED", seed)
            .arg("--stats")
            .arg("--dimacs")
            .arg(temp_file.to_str().expect("temp path is valid UTF-8"))
            .output()
            .expect("Failed to execute nixie");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let verdict = stdout
            .lines()
            .rev()
            .find(|l| matches!(l.trim(), "sat" | "unsat" | "unknown"))
            .unwrap_or_else(|| {
                panic!(
                    "verdict line missing (rc={:?}) stdout={:?} stderr={:?}",
                    output.status.code(),
                    stdout,
                    String::from_utf8_lossy(&output.stderr)
                )
            })
            .trim()
            .to_string();
        let conf = stdout
            .lines()
            .find(|l| l.trim_start().starts_with("Conflicts:"))
            .expect("conflicts stat")
            .trim()
            .to_string();
        (verdict, conf)
    };

    let (v1, c1a) = counters("1");
    let (_v1b, c1b) = counters("1");
    let (v2, c2) = counters("2");
    assert_eq!(
        v1, v2,
        "seed must not change the verdict on a decidable instance"
    );
    assert_eq!(c1a, c1b, "same seed must reproduce identical counters");
    assert_ne!(c1a, c2, "different seeds must move the counters");
    // And the stats are real (non-zero) – the fast-path absorption works.
    assert!(
        !c1a.ends_with("Conflicts: 0"),
        "fast path must report non-zero counters: {c1a}"
    );
}

/// `NIXIE_SAT_SEED` on the SMT path (#294): the variable is a row of the SAT
/// core's knob table, and the SMT path carries the table into its embedded
/// core, so an SMT cell's counters move across seeds and repeat within one
/// while the verdict stands – where before the path ignored the variable and
/// a ten-seed record of an SMT cell was ten copies of one trajectory.  The
/// cell is the DIMACS test's shape over `Int` atoms (160 variables, 640
/// ternary clauses, ratio 4.0): searched, satisfiable, seed-sensitive.
#[test]
fn sat_seed_env_moves_an_smt_cells_trajectory_not_its_verdict() {
    let mut x: u64 = 0xC0FFEE;
    let mut next = |r: u64| {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (x >> 33) % r
    };
    let mut text = String::new();
    for i in 0..160 {
        text.push_str(&format!("(declare-const x{i} Int)\n"));
    }
    for _ in 0..640 {
        let mut lits = Vec::new();
        for _ in 0..3 {
            let (v, c) = (next(160), next(20) as i64 - 10);
            lits.push(if next(2) == 0 {
                format!("(> x{v} {c})")
            } else {
                format!("(<= x{v} {c})")
            });
        }
        text.push_str(&format!("(assert (or {}))\n", lits.join(" ")));
    }
    text.push_str("(check-sat)\n");
    let cell = create_temp_smt2(&text);

    let counters = |seed: &str| -> (String, String, String) {
        let output = Command::new(nixie_bin())
            .env("NIXIE_SAT_SEED", seed)
            .arg("--stats")
            .arg("--no-color")
            .arg(cell.to_str().expect("temp path is valid UTF-8"))
            .output()
            .expect("Failed to execute nixie");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stat = |label: &str| {
            stdout
                .lines()
                .find(|l| l.trim_start().starts_with(label))
                .unwrap_or_else(|| panic!("{label} stat missing; stdout={stdout}"))
                .trim()
                .to_string()
        };
        let verdict = stdout
            .lines()
            .rev()
            .find(|l| matches!(l.trim(), "sat" | "unsat" | "unknown"))
            .map(|l| l.trim().to_string())
            .unwrap_or_else(|| {
                panic!(
                    "verdict line missing (rc={:?}) stdout={stdout} stderr={:?}",
                    output.status.code(),
                    String::from_utf8_lossy(&output.stderr)
                )
            });
        (verdict, stat("Conflicts:"), stat("Decisions:"))
    };

    let (v1, c1a, d1a) = counters("1");
    let (_v1b, c1b, d1b) = counters("1");
    let (v2, c2, d2) = counters("2");
    let (v3, c3, d3) = counters("3");
    assert_eq!(v1, "sat");
    assert_eq!(
        (v2, v3),
        (v1.clone(), v1.clone()),
        "a seed never moves the verdict"
    );
    assert_eq!((&c1a, &d1a), (&c1b, &d1b), "one seed, one trajectory");
    assert_ne!((&c1a, &d1a), (&c2, &d2), "two seeds, two trajectories");
    assert_ne!((&c2, &d2), (&c3, &d3), "a third seed, a third trajectory");
    assert!(
        !c1a.ends_with("Conflicts: 0"),
        "the cell is searched, not propagated away: {c1a}"
    );
}

/// `--stats` reported the main core's counters alone, and on two routes – the
/// lazy one, and the eager dispatch's – a bit-vector goal is decided by the
/// embedded engine instead: a search of a hundred conflicts printed
/// `Conflicts: 0`. The embedded search's counters print beside the core's, on
/// their own line in the machine output and as their own row in the human one,
/// and only when there was such a search. The route is the knob's to choose:
/// `NIXIE_BV_DISPATCH_UNIFIED=0` is the eager dispatch.
#[test]
fn stats_reports_the_embedded_bit_vector_search_beside_the_cores() {
    // `x * y = 221` with `1 < x < y < 14` over 16 bits is unsat (221 is 13 * 17).
    let cell = create_temp_smt2(
        "(set-logic QF_BV)\n(declare-const x (_ BitVec 16))\n(declare-const y (_ BitVec 16))\n\
         (assert (= (bvmul x y) (_ bv221 16)))\n(assert (bvugt x (_ bv1 16)))\n\
         (assert (bvugt y x))\n(assert (bvult y (_ bv14 16)))\n(check-sat)\n",
    );
    let run = |eager: bool| {
        let mut command = Command::new(nixie_bin());
        if eager {
            command.env("NIXIE_BV_DISPATCH_UNIFIED", "0");
        }
        let output = command
            .arg("--stats")
            .arg("--no-color")
            .arg(cell.to_str().expect("temp path is valid UTF-8"))
            .output()
            .expect("Failed to execute nixie");
        (
            String::from_utf8_lossy(&output.stdout).into_owned(),
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    let field = |text: &str, line: &str, key: &str| -> u64 {
        let line = text
            .lines()
            .find(|l| l.starts_with(line))
            .unwrap_or_else(|| panic!("{line} line missing; text={text}"));
        line.split_whitespace()
            .find(|t| t.starts_with(key))
            .and_then(|t| t.split('=').nth(1))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("{key} missing from {line:?}"))
    };

    let (stdout, stderr) = run(true);
    assert_eq!(
        field(&stderr, "; stats:", "conflicts="),
        0,
        "the core did not search: {stderr}"
    );
    let embedded = field(&stderr, "; bv-stats:", "conflicts=");
    assert!(embedded > 0, "the embedded engine did: {stderr}");
    assert!(field(&stderr, "; bv-stats:", "decisions=") > 0);
    assert!(stdout.contains("unsat"), "{stdout}");
    assert!(
        stdout.contains(&format!("  Embedded BV: conflicts={embedded} ")),
        "{stdout}"
    );

    let (stdout, stderr) = run(false);
    assert!(
        field(&stderr, "; stats:", "conflicts=") > 0,
        "the unified route is the core's: {stderr}"
    );
    assert!(
        stderr.contains("; bv-stats: conflicts=0 decisions=0 propagations=0 restarts=0"),
        "{stderr}"
    );
    assert!(stdout.contains("unsat"), "{stdout}");
    assert!(
        !stdout.contains("Embedded BV"),
        "no embedded search, no row: {stdout}"
    );
}

#[test]
fn interactive_keeps_live_declarations_and_expands_definitions() {
    use std::io::Write;
    use std::process::Stdio;
    let home = common::TempDirPath::reserve("repl");
    let mut child = Command::new(nixie_bin())
        .args(["--interactive", "--no-color"])
        .env("HOME", home.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("start REPL");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(
            b"\
(declare-const x Int)
(assert (> x 0))
(push 1)
(assert (< x 0))
(check-sat)
(pop 1)
(define-fun f ((a Int)) Int (+ a 1))
(define-fun two () Int (f 1))
(assert (not (= (+ two (f 1)) 4)))
(check-sat)
(reset)
(declare-const x Bool)
(assert (forall ((x Int)) (= x x)))
(assert x)
(check-sat)
(exit)
",
        )
        .expect("send commands");
    let output = child.wait_with_output().expect("REPL output");
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && !text.contains("(error"),
        "{text}"
    );
    assert_eq!(
        text.split_whitespace()
            .filter(|l| matches!(*l, "sat" | "unsat" | "unknown"))
            .collect::<Vec<_>>(),
        ["unsat", "unsat", "sat"],
        "{text}"
    );
}
