//! End-to-end coverage for the externally enforced certification policy.

mod common;

use std::path::PathBuf;
use std::process::Command;

fn nixie_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_nixie"))
}

#[test]
fn certified_mode_is_off_by_default() {
    let script = common::TempPath::write(
        "certified_default_off",
        "smt2",
        "(get-option :certified-mode)\n(declare-const x Int)\n(assert (< x 0))\n(assert (>= x 0))\n(check-sat)\n",
    );
    let output = Command::new(nixie_bin())
        .args(["--quiet", script.to_str().unwrap_or("")])
        .output()
        .expect("run nixie without certified mode");

    assert!(output.status.success());
    assert_eq!(
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .collect::<Vec<_>>(),
        vec!["false", "unsat"]
    );
}

#[test]
fn certified_mode_verifies_a_boolean_unsat_result() {
    let script = common::TempPath::write(
        "certified_boolean_unsat",
        "smt2",
        "(declare-const p Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n",
    );
    let output = Command::new(nixie_bin())
        .args(["--certified-mode", "--quiet", script.to_str().unwrap_or("")])
        .output()
        .expect("run nixie in certified mode");

    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "unsat");
}

#[test]
fn certified_mode_fails_closed_for_unsupported_theory_unsat() {
    // Integer-only conflicts (`x = 2y+1 ∧ x = 2z`) have been certifiable since
    // the gate derived Gomory cuts (2026-12); the fail-closed example is now
    // a conflict outside the verifier's fragment – `mod` is not a linear atom.
    let script = common::TempPath::write(
        "certified_theory_unsat",
        "smt2",
        "(declare-const x Int)\n(assert (= (mod x 2) 1))\n(assert (= (mod x 2) 0))\n(check-sat)\n",
    );
    let output = Command::new(nixie_bin())
        .args(["--certified-mode", "--quiet", script.to_str().unwrap_or("")])
        .output()
        .expect("run nixie in certified mode");

    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "unknown");
}

#[test]
fn certified_mode_accepts_an_integer_only_conflict_by_cuts() {
    // `x = 2y+1 ∧ x = 2z` is feasible over the rationals and has no Farkas
    // certificate; the gate derives two cuts, the checker rounds and sums
    // them, and the verdict is `unsat`.
    let script = common::TempPath::write(
        "certified_parity_unsat",
        "smt2",
        "(declare-const x Int)\n(declare-const y Int)\n(declare-const z Int)\n(assert (= x (+ (* 2 y) 1)))\n(assert (= x (* 2 z)))\n(check-sat)\n",
    );
    let output = Command::new(nixie_bin())
        .args(["--certified-mode", "--quiet", script.to_str().unwrap_or("")])
        .output()
        .expect("run nixie in certified mode");

    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "unsat");
}

#[test]
fn certified_mode_accepts_lp_refutable_theory_unsat() {
    // `(and (< x 0) (>= x 0))` is infeasible over the rationals: the
    // recorded theory lemma verifies by a Farkas certificate and the gate
    // refutes.
    let script = common::TempPath::write(
        "certified_lp_theory_unsat",
        "smt2",
        "(declare-const x Int)\n(assert (< x 0))\n(assert (>= x 0))\n(check-sat)\n",
    );
    let output = Command::new(nixie_bin())
        .args(["--certified-mode", "--quiet", script.to_str().unwrap_or("")])
        .output()
        .expect("run nixie in certified mode");

    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "unsat");
}

#[test]
fn certified_cli_policy_cannot_be_disabled_by_the_script() {
    let script = common::TempPath::write(
        "certified_not_downgradable",
        "smt2",
        "(set-option :certified-mode false)\n(reset)\n(get-option :certified-mode)\n(declare-const p Bool)\n(assert p)\n(assert (not p))\n(check-sat)\n",
    );
    let output = Command::new(nixie_bin())
        .args(["--certified-mode", "--quiet", script.to_str().unwrap_or("")])
        .output()
        .expect("run nixie in certified mode");

    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert_eq!(stdout.lines().collect::<Vec<_>>(), vec!["true", "unsat"]);
}
