//! `split_into_commands_tests`: tests for `solver_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::split_into_commands;

#[test]
fn splits_simple_single_line_commands() {
    let script = "(set-logic QF_LIA)\n(declare-const x Int)\n(check-sat)";
    let commands = split_into_commands(script);
    assert_eq!(commands.len(), 3);
    assert_eq!(commands[0], "(set-logic QF_LIA)");
    assert_eq!(commands[2], "(check-sat)");
}

/// Regression: a command whose parentheses span many lines must stay
/// intact as a single chunk, even when the script is much longer than
/// the old fixed 20-line chunk boundary.
fn multiline_assert(depth: usize) -> String {
    // Build `(assert (and true (and true (and true ... ))))` deep
    // enough that a naive 20-line chunker would previously have cut
    // straight through the middle of it.
    let mut s = String::from("(assert\n  (and true\n");
    for _ in 0..depth {
        s.push_str("    (and true\n");
    }
    for _ in 0..depth {
        s.push_str("    )\n");
    }
    s.push_str("  )\n)");
    s
}

#[test]
fn keeps_deeply_nested_multiline_command_intact() {
    let assertion = multiline_assert(30); // spans well over 20 lines
    let script = format!(
        "(set-logic QF_LIA)\n(declare-const x Int)\n{}\n(check-sat)",
        assertion
    );
    let commands = split_into_commands(&script);
    assert_eq!(commands.len(), 4);
    assert_eq!(commands[2], assertion);
    assert_eq!(commands[3], "(check-sat)");
}

#[test]
fn ignores_parens_inside_string_literals() {
    let script = r#"(assert (= s "a ( b ) c"))(check-sat)"#;
    let commands = split_into_commands(script);
    assert_eq!(commands.len(), 2);
    assert_eq!(commands[0], r#"(assert (= s "a ( b ) c"))"#);
}

#[test]
fn handles_escaped_quotes_in_string_literals() {
    let script = r#"(assert (= s "a ""quoted"" b"))(check-sat)"#;
    let commands = split_into_commands(script);
    assert_eq!(commands.len(), 2);
}

#[test]
fn ignores_parens_inside_quoted_symbols() {
    let script = "(declare-const |a ( weird ) name| Int)(check-sat)";
    let commands = split_into_commands(script);
    assert_eq!(commands.len(), 2);
}

#[test]
fn ignores_parens_inside_line_comments() {
    let script = "; a comment with ( unbalanced parens\n(check-sat)";
    let commands = split_into_commands(script);
    assert_eq!(commands.len(), 1);
    assert!(commands[0].ends_with("(check-sat)"));
}
