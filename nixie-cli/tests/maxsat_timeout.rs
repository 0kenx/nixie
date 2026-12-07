//! `nixie --maxsat --timeout N`: a run cut by the deadline answers with the
//! best model it found (`sat <cost>`), not `unknown` (issue #175).
//!
//! The timeout supervisor kills the solving child at `--timeout` and zeroes
//! the child's own `args.timeout`; the MaxSAT path reads the supervised
//! limit and stops a little before it.

mod common;

use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Duration, Instant};

fn nixie_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_nixie"))
}

/// Random 3-CNF hard clauses at ratio 3.5 (satisfiable, a model in a few
/// conflicts) and one unit soft clause per variable: far beyond a 4 s
/// budget to prove optimal, trivial to find some model of.
fn hard_instance() -> String {
    let (n, h) = (400u64, 1400);
    let mut state = 0x2545_F491_4F6C_DD1Du64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let top = 1_000_000;
    let mut out = format!("p wcnf {n} {} {top}\n", h + n);
    for _ in 0..h {
        let _ = write!(out, "{top}");
        for _ in 0..3 {
            let v = (next() % n + 1) as i64;
            let _ = write!(out, " {}", if next() % 2 == 0 { v } else { -v });
        }
        out.push_str(" 0\n");
    }
    for v in 1..=n as i64 {
        let _ = writeln!(out, "1 {} 0", if next() % 2 == 0 { v } else { -v });
    }
    out
}

#[test]
fn a_capped_run_reports_its_best_model() {
    let file = common::TempPath::write("maxsat_timeout", "wcnf", &hard_instance());
    let start = Instant::now();
    let out = Command::new(nixie_bin())
        .args(["--maxsat", "--timeout", "4"])
        .arg(file.path())
        .output()
        .expect("nixie runs");
    let elapsed = start.elapsed();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let verdict = stdout
        .lines()
        .find(|l| l.starts_with("optimal") || l.starts_with("sat") || l.starts_with("unknown"))
        .unwrap_or("");
    assert!(
        verdict.starts_with("sat ") || verdict.starts_with("optimal "),
        "expected the best model's cost, got {verdict:?}\n{stdout}"
    );
    assert!(
        stdout.lines().any(|l| l.starts_with("v ")),
        "a model line follows the cost\n{stdout}"
    );
    assert!(elapsed < Duration::from_secs(12), "took {elapsed:?}");
}
