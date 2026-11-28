//! `string_literal_tests`: tests for `printer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::format_string_literal;
use crate::smtlib::{Lexer, TokenKind};

/// Largest code point in the alphabet of the SMT-LIB 2.6 Unicode Strings
/// theory; kept in step with the lexer's constant of the same name.
const MAX_CODE_POINT: u32 = 0x2_FFFF;

/// Decode an SMT-LIB string literal with the real lexer, panicking on any
/// lexical error – the printer's output must always be clean input.
fn decode(literal: &str) -> String {
    let mut lexer = Lexer::new(literal);
    let token = lexer
        .next_token()
        .expect("a string literal must lex to a token");
    assert!(
        !lexer.has_errors(),
        "the printer emitted {literal:?}, which the lexer rejects: {:?}",
        lexer.errors()
    );
    match token.kind {
        TokenKind::StringLit(s) => s,
        other => panic!("{literal:?} lexed as {other:?}, not a string literal"),
    }
}

/// The fixed table of tricky values: `(value, expected literal)`.
///
/// Every expected literal was cross-checked against z3 4.15 by feeding it
/// back to z3 and comparing `str.len` and equality with the original.
/// Deterministic by construction – no RNG, no wall-clock.
const CASES: &[(&str, &str)] = &[
    // Empty and plain ASCII: no escaping whatsoever.
    ("", r#""""#),
    ("hello world", r#""hello world""#),
    // The doubled quote is the only escape the core language defines.
    ("\"", r#""""""#),
    ("a\"b", r#""a""b""#),
    ("\"\"", r#""""""""#),
    // A backslash stands for itself.
    ("\\", r#""\""#),
    ("a\\b", r#""a\b""#),
    ("back\\slash", r#""back\slash""#),
    // ... unless it would start a `\u` escape on the way back in.
    ("\\u0041", r#""\u{5c}u0041""#),
    ("\\u{41}", r#""\u{5c}u{41}""#),
    // Only the backslash immediately before the `u` needs escaping.
    ("\\\\u", r#""\\u{5c}u""#),
    // A backslash before a character that itself escapes stays verbatim,
    // because the escape it is followed by does not begin with `u`.
    ("\\\u{e9}", r#""\\u{e9}""#),
    // Outside printable ASCII: `\u{...}`, lowercase, unpadded.
    ("\u{e9}", r#""\u{e9}""#),
    ("\u{1f600}", r#""\u{1f600}""#),
    ("\n\t\r", r#""\u{a}\u{9}\u{d}""#),
    // Every boundary of the printable-ASCII window and of the alphabet.
    ("\u{0}", r#""\u{0}""#),
    ("\u{1f}", r#""\u{1f}""#),
    (" ", r#"" ""#),
    ("~", r#""~""#),
    ("\u{7f}", r#""\u{7f}""#),
    ("\u{80}", r#""\u{80}""#),
    ("\u{ffff}", r#""\u{ffff}""#),
    ("\u{2ffff}", r#""\u{2ffff}""#),
    // Everything at once.
    ("x\u{e9}\"y\\z", r#""x\u{e9}""y\z""#),
];

/// Each tricky value encodes to exactly the literal z3 would print.
#[test]
fn test_string_literal_encoding_table() {
    for (value, expected) in CASES {
        assert_eq!(
            &format_string_literal(value),
            expected,
            "{value:?} encoded wrongly"
        );
    }
}

/// Property-style round trip over the same fixed table: whatever the
/// printer writes, the lexer must read back as the identical value.
#[test]
fn test_string_literal_round_trips() {
    for (value, _) in CASES {
        let literal = format_string_literal(value);
        assert_eq!(
            &decode(&literal),
            value,
            "{value:?} printed as {literal} did not round-trip"
        );
        // The literal must also be portable ASCII, so a reader that works
        // in bytes (as z3 does) sees exactly these characters.
        assert!(
            literal.is_ascii(),
            "{value:?} printed as non-ASCII text {literal}"
        );
    }
}

/// Spec rule 1: `"` is written `""`, and that is the *only* in-literal
/// escape the core language defines. It is never written `\"` – a
/// backslash before a quote would end the literal, not escape it.
#[test]
fn test_string_literal_quote_is_doubled_never_backslashed() {
    assert_eq!(format_string_literal("\""), r#""""""#);
    assert_eq!(format_string_literal("a\"b"), r#""a""b""#);
    for (value, _) in CASES {
        let literal = format_string_literal(value);
        // Inside the enclosing quotes, every `"` must come in a pair.
        let body = &literal[1..literal.len() - 1];
        let mut rest = body;
        while let Some(at) = rest.find('"') {
            assert!(
                rest[at + 1..].starts_with('"'),
                "{value:?} printed a lone quote, which ends the literal: {literal}"
            );
            rest = &rest[at + 2..];
        }
        // ... and the number of quotes inside is exactly twice the number
        // of quote characters in the value.
        assert_eq!(
            body.matches('"').count(),
            2 * value.matches('"').count(),
            "{value:?} printed the wrong number of quotes: {literal}"
        );
    }
}

/// Spec rule 2: `\` is not an escape introducer, so it is emitted
/// verbatim and never doubled.
#[test]
fn test_string_literal_backslash_is_verbatim() {
    assert_eq!(format_string_literal("\\"), r#""\""#);
    assert_eq!(format_string_literal("a\\b"), r#""a\b""#);
    // A single backslash must survive as a single backslash.
    assert_eq!(decode(&format_string_literal("\\")), "\\");
    // `\\` is not an escape either: two backslashes stay two.
    assert_eq!(format_string_literal("\\\\"), r#""\\""#);
    assert_eq!(decode(&format_string_literal("\\\\")), "\\\\");
}

/// Spec rule 3: the `\u` forms *are* recognised on input, so a backslash
/// that would begin one is escaped as `\u{5c}` – and only then.
#[test]
fn test_string_literal_backslash_before_u_is_escaped() {
    // The four-digit and the braced form, as literal text.
    assert_eq!(format_string_literal("\\u0041"), r#""\u{5c}u0041""#);
    assert_eq!(format_string_literal("\\u{41}"), r#""\u{5c}u{41}""#);
    assert_eq!(decode(&format_string_literal("\\u0041")), "\\u0041");
    assert_eq!(decode(&format_string_literal("\\u{41}")), "\\u{41}");
    // Not even a *malformed* `\u` may go out raw: the reader's lookahead
    // does not know it is malformed until it has consumed the backslash.
    assert_eq!(format_string_literal("\\uZZZZ"), r#""\u{5c}uZZZZ""#);
    // A backslash followed by anything else needs no treatment.
    for follower in ['a', 'U', 'v', '{', '\\', '0'] {
        let value = format!("\\{follower}");
        assert_eq!(
            format_string_literal(&value),
            format!("\"\\{follower}\""),
            "\\{follower} must keep its backslash verbatim"
        );
    }
    // A trailing backslash has nothing after it, so it stays verbatim.
    assert_eq!(format_string_literal("ab\\"), r#""ab\""#);
}

/// Spec rule 4, at every boundary: printable ASCII is `0x20..=0x7E`;
/// everything below or above it is escaped.
#[test]
fn test_string_literal_boundary_code_points() {
    let boundaries: &[(u32, &str)] = &[
        (0x00, r#""\u{0}""#),
        (0x1f, r#""\u{1f}""#),
        (0x20, r#"" ""#),
        (0x7e, r#""~""#),
        (0x7f, r#""\u{7f}""#),
        (0x80, r#""\u{80}""#),
        (0xff, r#""\u{ff}""#),
        (0xffff, r#""\u{ffff}""#),
        (0x1_0000, r#""\u{10000}""#),
        (MAX_CODE_POINT, r#""\u{2ffff}""#),
    ];
    for (code_point, expected) in boundaries {
        let c = char::from_u32(*code_point).expect("boundary is a valid char");
        let value = c.to_string();
        assert_eq!(
            &format_string_literal(&value),
            expected,
            "U+{code_point:04X} encoded wrongly"
        );
        assert_eq!(decode(expected), value, "U+{code_point:04X} did not decode");
    }
}

/// Exhaustive sweep of the whole theory alphabet: every code point the
/// SMT-LIB Unicode Strings theory admits and a Rust `char` can hold must
/// survive a print/parse round trip, on its own and after a backslash.
#[test]
fn test_string_literal_every_code_point_in_the_alphabet_round_trips() {
    for code_point in 0..=MAX_CODE_POINT {
        // `None` exactly on the surrogate range, which a Rust `char`
        // cannot hold and the lexer rejects; the two layers agree.
        let Some(c) = char::from_u32(code_point) else {
            assert!(
                (0xd800..=0xdfff).contains(&code_point),
                "U+{code_point:04X} is not a char for an unexpected reason"
            );
            continue;
        };
        let value = c.to_string();
        let literal = format_string_literal(&value);
        assert!(
            literal.is_ascii(),
            "U+{code_point:04X} printed non-ASCII text"
        );
        assert_eq!(
            decode(&literal),
            value,
            "U+{code_point:04X} printed as {literal} did not round-trip"
        );
    }
}

/// The lookahead that decides whether a backslash needs escaping must be
/// right for *every* possible follower, not just `u`.
#[test]
fn test_string_literal_backslash_followed_by_any_ascii_round_trips() {
    for code_point in 0..0x80u32 {
        let c = char::from_u32(code_point).expect("ASCII is a valid char");
        let value = format!("\\{c}");
        let literal = format_string_literal(&value);
        assert_eq!(
            decode(&literal),
            value,
            "\\U+{code_point:04X} printed as {literal} did not round-trip"
        );
    }
}

/// The surrogate range is unrepresentable in a Rust `char`, so the
/// printer can never emit an escape the lexer would reject.
#[test]
fn test_string_literal_never_emits_a_surrogate_escape() {
    for surrogate in 0xd800..=0xdfffu32 {
        assert!(
            char::from_u32(surrogate).is_none(),
            "U+{surrogate:04X} must not be constructible as a char"
        );
    }
    for (value, _) in CASES {
        let literal = format_string_literal(value);
        for surrogate in [0xd800u32, 0xdabc, 0xdfff] {
            let escape = format!("\\u{{{surrogate:x}}}");
            assert!(
                !literal.contains(&escape),
                "{value:?} printed a surrogate escape: {literal}"
            );
        }
    }
}

/// **Control**: ordinary text must print completely unchanged. Escaping
/// a character that needs no escaping would be silently ugly in every
/// model Nixie prints, so pin it: every printable ASCII character except
/// the quote goes out as itself.
#[test]
fn test_control_plain_ascii_prints_unchanged() {
    for text in [
        "hello world",
        "The quick brown fox jumps over the lazy dog.",
        "0123456789",
        "abcdefghijklmnopqrstuvwxyz",
        "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
        "!#$%&'()*+,-./:;<=>?@[]^_`{|}~",
        "a b\tc", // only the tab is outside the printable window
    ] {
        let literal = format_string_literal(text);
        if text.contains('\t') {
            assert_eq!(literal, "\"a b\\u{9}c\"");
            continue;
        }
        assert_eq!(
            literal,
            format!("\"{text}\""),
            "{text:?} must print unchanged inside its quotes"
        );
        assert!(
            !literal[1..literal.len() - 1].contains('\\'),
            "{text:?} gained a gratuitous escape: {literal}"
        );
    }
    // Character by character: `"` doubles, everything else in
    // `0x20..=0x7E` is emitted as itself.
    for code_point in 0x20..=0x7eu32 {
        let c = char::from_u32(code_point).expect("printable ASCII is a char");
        let expected = if c == '"' {
            r#""""""#.to_string()
        } else {
            format!("\"{c}\"")
        };
        assert_eq!(
            format_string_literal(&c.to_string()),
            expected,
            "U+{code_point:04X} must not be escaped"
        );
    }
}

/// Documented limitation: a code point above the theory's alphabet has no
/// literal spelling at all. `\u{...}` with six hex digits is *not* an
/// escape sequence for any reader, so neither z3 nor Nixie reads it back
/// as one character. Pinned so the gap stays visible rather than
/// pretending it round-trips.
#[test]
fn test_code_point_above_the_alphabet_has_no_literal_spelling() {
    let out_of_alphabet = char::from_u32(MAX_CODE_POINT + 1).expect("U+30000 is a char");
    let value = out_of_alphabet.to_string();
    let literal = format_string_literal(&value);
    assert_eq!(literal, r#""\u{30000}""#);
    // The escape names the code point, but a reader takes the backslash
    // literally, so this is the one case that does not round-trip.
    assert_ne!(decode(&literal), value);
    assert_eq!(decode(&literal), "\\u{30000}");
}
