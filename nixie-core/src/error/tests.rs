//! `tests`: tests for `error`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
#[test]
fn test_source_location_display() {
    assert_eq!(SourceLocation::new(5, 10, 42).to_string(), "5:10");
}
#[test]
fn test_source_span_display_same_line() {
    assert_eq!(
        SourceSpan::new(
            SourceLocation::new(5, 10, 42),
            SourceLocation::new(5, 20, 52)
        )
        .to_string(),
        "5:10-20"
    );
}
#[test]
fn test_source_span_display_multi_line() {
    assert_eq!(
        SourceSpan::new(
            SourceLocation::new(5, 10, 42),
            SourceLocation::new(7, 5, 82)
        )
        .to_string(),
        "5:10-7:5"
    );
}
#[test]
fn test_error_constructors() {
    let span = SourceSpan::from_location(SourceLocation::new(5, 10, 42));
    assert!(matches!(
        NixieError::sort_mismatch(span, "Int", "Bool"),
        NixieError::SortMismatch { .. }
    ));
    assert!(matches!(
        NixieError::parse_error(span, "unexpected token"),
        NixieError::ParseErrorWithLocation { .. }
    ));
    assert!(matches!(
        NixieError::undefined_symbol(span, "foo"),
        NixieError::UndefinedSymbol { .. }
    ));
    assert!(matches!(
        NixieError::type_error(span, "cannot apply"),
        NixieError::TypeError { .. }
    ));
    assert!(matches!(
        NixieError::arity_mismatch(span, 2, 3),
        NixieError::ArityMismatch { .. }
    ));
}
#[test]
fn test_detailed_error_messages() {
    let span = SourceSpan::from_location(SourceLocation::new(5, 10, 42));
    let d = NixieError::sort_mismatch(span, "Int", "Bool").detailed_message();
    assert!(d.contains("Hint") && d.contains("Int") && d.contains("Bool"));
    let d = NixieError::undefined_symbol(span, "foo").detailed_message();
    assert!(d.contains("declare") && d.contains("foo"));
    let d = NixieError::arity_mismatch(span, 2, 3).detailed_message();
    assert!(d.contains("2") && d.contains("3"));
}
#[test]
fn test_is_recoverable() {
    let span = SourceSpan::from_location(SourceLocation::new(5, 10, 42));
    assert!(NixieError::parse_error(span, "test").is_recoverable());
    assert!(NixieError::undefined_symbol(span, "foo").is_recoverable());
    assert!(!NixieError::Internal("test".to_string()).is_recoverable());
    assert!(!NixieError::sort_mismatch(span, "Int", "Bool").is_recoverable());
}
#[test]
fn test_levenshtein_distance_identical() {
    assert_eq!(levenshtein_distance("hello", "hello"), 0);
}
#[test]
fn test_levenshtein_distance_one_edit() {
    assert_eq!(levenshtein_distance("hello", "helo"), 1);
    assert_eq!(levenshtein_distance("hello", "helloo"), 1);
    assert_eq!(levenshtein_distance("hello", "hella"), 1);
}
#[test]
fn test_levenshtein_distance_empty() {
    assert_eq!(levenshtein_distance("", "abc"), 3);
    assert_eq!(levenshtein_distance("abc", ""), 3);
    assert_eq!(levenshtein_distance("", ""), 0);
}
#[test]
fn test_find_closest_match() {
    assert_eq!(
        find_closest_match(
            "assrt",
            vec!["declare-const", "declare-fun", "assert", "check-sat"].into_iter(),
            2
        ),
        Some("assert")
    );
}
#[test]
fn test_find_closest_match_no_match() {
    assert!(
        find_closest_match(
            "xyz_totally_different",
            vec!["declare-const", "declare-fun"].into_iter(),
            3
        )
        .is_none()
    );
}
#[test]
fn test_extract_context_snippet() {
    let source = "(declare-const x Int)\n(assert (> x 0))\n(check-sat)";
    let span = SourceSpan::new(
        SourceLocation::new(2, 9, 30),
        SourceLocation::new(2, 14, 35),
    );
    let s = extract_context_snippet(source, &span).expect("should have snippet");
    assert!(s.contains("(assert (> x 0))") && s.contains("^"));
}
#[test]
fn test_enhanced_error_display() {
    let span = SourceSpan::from_location(SourceLocation::new(1, 5, 4));
    let enhanced = EnhancedError::new(NixieError::undefined_symbol(span, "foo_bar"))
        .with_hint("declare the symbol first")
        .with_did_you_mean("foo_baz");
    let display = format!("{}", enhanced);
    assert!(
        display.contains("foo_bar")
            && display.contains("did you mean 'foo_baz'")
            && display.contains("hint: declare the symbol first")
    );
}
#[test]
fn test_enhance_undefined_symbol_with_candidates() {
    let span = SourceSpan::from_location(SourceLocation::new(1, 10, 9));
    let enhanced = NixieError::undefined_symbol(span, "varx")
        .enhance(Some("(assert (> varx 0))"), &["var_x", "var_y", "total"]);
    assert_eq!(enhanced.did_you_mean.as_deref(), Some("var_x"));
    assert!(enhanced.hint.is_some() && enhanced.context_snippet.is_some());
}
#[test]
fn test_resource_exhausted_error() {
    let msg = NixieError::ResourceExhausted {
        reason: "timeout".to_string(),
    }
    .detailed_message();
    assert!(msg.contains("timeout") && msg.contains("Hint"));
}
