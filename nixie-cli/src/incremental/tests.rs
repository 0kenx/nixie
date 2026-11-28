//! `tests`: tests for `incremental`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn combine_keeps_all_scripts_in_order() {
    let combined = combine_scripts(&[
        "(declare-const x Int)".to_string(),
        "(assert (> x 0))".to_string(),
    ]);
    assert!(combined.contains("declare-const x"));
    assert!(combined.contains("assert"));
    // Declaration must precede use.
    assert!(combined.find("declare-const").unwrap() < combined.find("assert").unwrap());
}

#[test]
fn combine_separates_files_with_newline() {
    // Without a separator, `Int` and `(assert` on adjacent file boundaries
    // could fuse into one token; the newline prevents that.
    let combined = combine_scripts(&[
        "(declare-const x Int)".to_string(),
        "(check-sat)".to_string(),
    ]);
    assert!(combined.contains("Int)\n(check-sat)"));
}
