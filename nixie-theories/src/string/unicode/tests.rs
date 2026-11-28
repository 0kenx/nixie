//! `tests`: tests for `unicode`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_letter_category() {
    assert!(UnicodeCategory::Letter.contains('a'));
    assert!(UnicodeCategory::Letter.contains('Z'));
    assert!(UnicodeCategory::Letter.contains('α')); // Greek
    assert!(!UnicodeCategory::Letter.contains('1'));
    assert!(!UnicodeCategory::Letter.contains(' '));
}

#[test]
fn test_number_category() {
    assert!(UnicodeCategory::Number.contains('0'));
    assert!(UnicodeCategory::Number.contains('9'));
    assert!(UnicodeCategory::DecimalNumber.contains('5'));
    assert!(!UnicodeCategory::Number.contains('a'));
}

#[test]
fn test_punctuation_category() {
    assert!(UnicodeCategory::Punctuation.contains('.'));
    assert!(UnicodeCategory::Punctuation.contains(','));
    assert!(UnicodeCategory::Punctuation.contains('!'));
    assert!(!UnicodeCategory::Punctuation.contains('a'));
}

#[test]
fn test_category_parse() {
    assert_eq!(UnicodeCategory::parse("L"), Some(UnicodeCategory::Letter));
    assert_eq!(
        UnicodeCategory::parse("Ll"),
        Some(UnicodeCategory::LowercaseLetter)
    );
    assert_eq!(
        UnicodeCategory::parse("Nd"),
        Some(UnicodeCategory::DecimalNumber)
    );
    assert_eq!(UnicodeCategory::parse("Invalid"), None);
}

#[test]
fn test_separator_category() {
    assert!(UnicodeCategory::Separator.contains(' '));
    assert!(UnicodeCategory::SpaceSeparator.contains(' '));
    assert!(!UnicodeCategory::Separator.contains('a'));
}
