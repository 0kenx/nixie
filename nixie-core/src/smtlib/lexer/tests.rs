//! `tests`: tests for `lexer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_basic_tokens() {
    let mut lexer = Lexer::new("(+ 1 2)");
    assert!(matches!(
        lexer.next_token().expect("should get lparen token").kind,
        TokenKind::LParen
    ));
    assert!(matches!(
        lexer.next_token().expect("should get plus symbol token").kind,
        TokenKind::Symbol(s) if s == "+"
    ));
    assert!(matches!(
        lexer.next_token().expect("should get numeral 1 token").kind,
        TokenKind::Numeral(n) if n == "1"
    ));
    assert!(matches!(
        lexer.next_token().expect("should get numeral 2 token").kind,
        TokenKind::Numeral(n) if n == "2"
    ));
    assert!(matches!(
        lexer.next_token().expect("should get rparen token").kind,
        TokenKind::RParen
    ));
}

#[test]
fn test_comments() {
    let mut lexer = Lexer::new("; this is a comment\n(test)");
    assert!(matches!(
        lexer
            .next_token()
            .expect("should get lparen token after comment")
            .kind,
        TokenKind::LParen
    ));
    assert!(matches!(
        lexer.next_token().expect("should get test symbol token").kind,
        TokenKind::Symbol(s) if s == "test"
    ));
}

#[test]
fn test_hex_binary() {
    let mut lexer = Lexer::new("#xDEAD #b1010");
    assert!(matches!(
        lexer.next_token().expect("should get hexadecimal token").kind,
        TokenKind::Hexadecimal(h) if h == "DEAD"
    ));
    assert!(matches!(
        lexer.next_token().expect("should get binary token").kind,
        TokenKind::Binary(b) if b == "1010"
    ));
}

#[test]
fn test_string_literal() {
    let mut lexer = Lexer::new("\"hello world\"");
    assert!(matches!(
        lexer.next_token().expect("should get string literal token").kind,
        TokenKind::StringLit(s) if s == "hello world"
    ));
}

#[test]
fn test_keyword() {
    let mut lexer = Lexer::new(":named");
    assert!(matches!(
        lexer.next_token().expect("should get keyword token").kind,
        TokenKind::Keyword(k) if k == "named"
    ));
}

/// Lex `input` (which must be a single string literal) and return its
/// decoded value together with whether any lexical error was recorded.
fn lex_string_lit(input: &str) -> (String, bool) {
    let mut lexer = Lexer::new(input);
    let token = lexer.next_token().expect("should get a token");
    match token.kind {
        TokenKind::StringLit(s) => (s, lexer.has_errors()),
        other => panic!("expected a string literal token, got {other:?}"),
    }
}

#[test]
fn test_string_escape_braced_form() {
    // `\u{d...}` with 1..=5 hex digits decodes to one code point.
    let (value, errored) = lex_string_lit(r#""\u{e9}""#);
    assert_eq!(value, "\u{e9}");
    assert_eq!(value.chars().count(), 1);
    assert!(!errored);

    let (value, _) = lex_string_lit(r#""\u{7}""#);
    assert_eq!(value.chars().count(), 1);
    let (value, _) = lex_string_lit(r#""\u{1F600}""#);
    assert_eq!(value, "\u{1f600}");
    assert_eq!(value.chars().count(), 1);
}

#[test]
fn test_string_escape_four_digit_form() {
    // The unbraced form requires exactly four hexadecimal digits.
    let (value, errored) = lex_string_lit("\"\\u0041\"");
    assert_eq!(value, "A");
    assert!(!errored);

    // Three digits then a non-hex character is not an escape.
    let (value, _) = lex_string_lit(r#""\u004z""#);
    assert_eq!(value, r"\u004z");
}

#[test]
fn test_string_escape_code_point_boundaries() {
    // 0 and 0x2FFFF are both in range and decode to one character.
    let (value, _) = lex_string_lit(r#""\u{0}""#);
    assert_eq!(value, "\0");
    assert_eq!(value.chars().count(), 1);

    let (value, _) = lex_string_lit(r#""\u{2ffff}""#);
    assert_eq!(value, "\u{2ffff}");
    assert_eq!(value.chars().count(), 1);

    // 0x30000 is one above the SMT-LIB alphabet's maximum, so the
    // sequence is not an escape and stands for itself.
    let (value, errored) = lex_string_lit(r#""\u{30000}""#);
    assert_eq!(value, r"\u{30000}");
    assert_eq!(value.chars().count(), 9);
    assert!(!errored);
}

#[test]
fn test_string_non_escape_backslash_stands_for_itself() {
    for (input, expected) in [
        (r#""\q""#, r"\q"),
        (r#""\u{}""#, r"\u{}"),
        (r#""\u{110000}""#, r"\u{110000}"),
        (r#""\u{000041}""#, r"\u{000041}"),
        (r#""\u00""#, r"\u00"),
        (r#""\\""#, r"\\"),
    ] {
        let (value, errored) = lex_string_lit(input);
        assert_eq!(value, expected, "input {input}");
        assert!(!errored, "input {input} should not be a lexical error");
    }
}

#[test]
fn test_string_doubled_quote_escape() {
    let (value, errored) = lex_string_lit("\"a\"\"b\"");
    assert_eq!(value, "a\"b");
    assert!(!errored);
}

#[test]
fn test_string_mixed_escapes_and_plain_text() {
    let (value, errored) = lex_string_lit("\"a\\u{62}c\\u0064e\"");
    assert_eq!(value, "abcde");
    assert!(!errored);
}

#[test]
fn test_string_surrogate_escape_is_a_lexical_error() {
    let (_, errored) = lex_string_lit(r#""\ud800""#);
    assert!(errored, "a lone surrogate escape must be reported");
    let (_, errored) = lex_string_lit(r#""\u{dfff}""#);
    assert!(errored, "a lone surrogate escape must be reported");
}
/// Drain `input` with a hard step budget, returning the tokens read and
/// whether any lexical error was recorded.
///
/// The budget is the point: a `next_token` that fails to advance `self.pos`
/// yields the same zero-width token for ever, and a test that simply loops
/// until `Eof` would hang the whole test binary instead of failing. This
/// one fails.
fn lex_until_eof(input: &str) -> (Vec<TokenKind>, bool) {
    const MAX_STEPS: usize = 1000;

    let mut lexer = Lexer::new(input);
    let mut kinds = Vec::new();
    for _ in 0..MAX_STEPS {
        let Some(token) = lexer.next_token() else {
            break;
        };
        let done = token.kind == TokenKind::Eof;
        kinds.push(token.kind);
        if done {
            return (kinds, lexer.has_errors());
        }
    }
    panic!("lexing {input:?} did not terminate within {MAX_STEPS} tokens");
}

#[test]
fn test_unlexable_character_terminates_with_an_error() {
    // Every one of these is neither alphanumeric nor one of the symbol
    // punctuation characters, so `read_symbol_chars` reads nothing at all.
    // Before the fix the catch-all arm turned that into a `Symbol("")` at
    // an unchanged position, and the token stream never reached `Eof`.
    for input in [
        "\u{0}", ",", "[", "]", "{", "}", "\\", "'", "`", "\u{7f}", "\u{1}",
    ] {
        let (kinds, errored) = lex_until_eof(input);
        assert!(errored, "input {input:?} must record a lexical error");
        assert_eq!(kinds.last(), Some(&TokenKind::Eof), "input {input:?}");
        assert!(kinds.len() >= 2, "input {input:?} must yield a real token");
    }
}

#[test]
fn test_unlexable_character_at_command_head_still_terminates() {
    // The shape that hung the wasm build: an unlexable byte in command-head
    // position, with a well-formed script around it.
    let (kinds, errored) = lex_until_eof("(\u{0}check-sat)(check-sat)");
    assert!(errored, "an unlexable head character must be reported");
    assert_eq!(kinds.last(), Some(&TokenKind::Eof));
    assert!(
        kinds
            .iter()
            .any(|k| matches!(k, TokenKind::Symbol(s) if s == "check-sat")),
        "lexing must make progress past the offending character: {kinds:?}"
    );
}

#[test]
fn test_lexing_stays_exact_for_well_formed_input() {
    // Control: the new error path must not fire on ordinary scripts.
    let (_, errored) = lex_until_eof("(set-logic QF_LIA)(assert (= x 1))(check-sat)");
    assert!(
        !errored,
        "a well-formed script must record no lexical error"
    );
}
