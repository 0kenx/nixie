//! `tests`: tests for `lib`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

const FIXTURE: &str = "nixie-testcorpus/tests/fixtures/hello.txt";
const FIXTURE_XZ: &str = "nixie-testcorpus/tests/fixtures/hello.txt.xz";

#[test]
fn reads_present_file() {
    assert_eq!(read(FIXTURE).trim(), "corpus fixture");
    assert_eq!(
        read_opt(FIXTURE).map(|s| s.trim().to_string()).as_deref(),
        Some("corpus fixture")
    );
    assert!(require_path(FIXTURE).ends_with("hello.txt"));
}

#[test]
fn reads_xz_compressed_file_transparently() {
    // `hello.txt.xz` is `xz -9` of `hello.txt`; the loader hands back
    // the content, so a fixture can be stored compressed.
    assert_eq!(read(FIXTURE_XZ).trim(), "corpus fixture");
    assert_eq!(read_bytes(FIXTURE_XZ), read_bytes(FIXTURE));
    assert!(require_path(FIXTURE_XZ).ends_with("hello.txt.xz"));
}

#[test]
fn external_and_tracked_paths_are_told_apart() {
    assert!(is_external("smt-lib/non-incremental/QF_LIA/x.smt2"));
    assert!(is_external("/satcomp2024/bench/x.cnf"));
    assert!(!is_external("nixie-sat/tests/fixtures/x.cnf.xz"));
    assert!(!is_external("hello.txt"));
}

#[test]
fn missing_tracked_fixture_names_a_broken_checkout() {
    let result = std::panic::catch_unwind(|| read("nixie-sat/tests/fixtures/nope.cnf.xz"));
    let msg = match result {
        Err(payload) => payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_default(),
        Ok(_) => panic!("read() must panic on a missing fixture"),
    };
    assert!(msg.contains("[fixture-missing]"), "message: {msg}");
    assert!(msg.contains("tracked in git"), "message: {msg}");
}

#[test]
fn missing_file_panics_with_actionable_diagnosis() {
    let result = std::panic::catch_unwind(|| read("smt-lib/definitely/not/here.smt2"));
    let msg = match result {
        Err(payload) => payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_default(),
        Ok(_) => panic!("read() must panic on a missing corpus file"),
    };
    assert!(msg.contains("[corpus-missing]"), "message: {msg}");
    assert!(msg.contains("NIXIE_CORPUS_MISSING=skip"), "message: {msg}");
    assert!(
        msg.contains("worktree") || msg.contains("workspace root"),
        "message: {msg}"
    );
}

#[test]
fn missing_path_require_panics_loudly() {
    let result = std::panic::catch_unwind(|| require_path("satcomp2024/nope.cnf"));
    assert!(result.is_err(), "require_path() must panic on missing file");
}

#[test]
fn corpus_path_is_root_relative() {
    let p = corpus_path("satcomp2024/bench/x.cnf");
    assert!(p.starts_with(repo_root()));
    assert!(p.ends_with("satcomp2024/bench/x.cnf"));
}

#[test]
fn skip_env_not_set_in_tests() {
    // nextest runs each test in its own process, so asserting the
    // *unset* default here also documents the default policy.
    assert!(!skip_requested());
}

#[test]
fn read_or_skip_macro_yields_content() {
    // In-process: with the file present the macro is just read().
    let text: String = read_or_skip!(FIXTURE);
    assert_eq!(text.trim(), "corpus fixture");
}
