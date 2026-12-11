//! `nixie FILE.smt2` with `(set-logic HORN)`: the script is solved by Spacer
//! and answered `sat` / `unsat`, where the SMT-LIB front end used to refuse
//! the logic (issue #207).

mod common;

use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn nixie_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_nixie"))
}

const SAFE: &str = "(set-logic HORN)
(declare-fun Inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Inv x))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (< x 10) (= y (+ x 1))) (Inv y))))
(assert (forall ((x Int)) (=> (and (Inv x) (> x 10)) false)))
(check-sat)
";

fn verdict(stdout: &[u8]) -> String {
    String::from_utf8_lossy(stdout)
        .lines()
        .map(str::trim)
        .find(|l| matches!(*l, "sat" | "unsat" | "unknown") || l.starts_with("(error"))
        .unwrap_or_default()
        .to_string()
}

#[test]
fn a_horn_file_is_answered() {
    let safe = common::TempPath::write("horn_safe", "smt2", SAFE);
    let unsafe_ =
        common::TempPath::write("horn_unsafe", "smt2", &SAFE.replace("(> x 10)", "(= x 10)"));
    for (file, want) in [(&safe, "sat"), (&unsafe_, "unsat")] {
        let out = Command::new(nixie_bin())
            .arg(file.path())
            .output()
            .expect("nixie runs");
        assert_eq!(
            verdict(&out.stdout),
            want,
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn a_horn_script_on_stdin_is_answered() {
    let mut child = Command::new(nixie_bin())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("nixie runs");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(SAFE.as_bytes())
        .expect("write");
    let out = child.wait_with_output().expect("nixie exits");
    assert_eq!(verdict(&out.stdout), "sat");
}
