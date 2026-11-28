//! `tests`: tests for `char_ops`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_code_point_creation() {
    assert!(CodePoint::new(b'A' as u32).is_some());
    assert!(CodePoint::new(0x10FFFF).is_some());
    assert!(CodePoint::new(0x110000).is_none()); // Out of range
    assert!(CodePoint::new(0xD800).is_none()); // Surrogate
}

#[test]
fn test_code_point_properties() {
    let a = CodePoint::new(b'A' as u32).expect("valid");
    assert!(a.is_ascii());
    assert!(a.is_alphabetic());
    assert!(a.is_alphanumeric());
    assert!(!a.is_digit());

    let nine = CodePoint::new(b'9' as u32).expect("valid");
    assert!(nine.is_digit());
    assert!(nine.is_alphanumeric());
}

#[test]
fn test_char_class_single() {
    let cls = CharClass::Single(CodePoint::new(b'A' as u32).expect("valid"));
    assert!(cls.matches(CodePoint::new(b'A' as u32).expect("valid")));
    assert!(!cls.matches(CodePoint::new(b'B' as u32).expect("valid")));
}

#[test]
fn test_char_class_range() {
    let cls = CharClass::Range(
        CodePoint::new(b'A' as u32).expect("valid"),
        CodePoint::new(b'Z' as u32).expect("valid"),
    );
    assert!(cls.matches(CodePoint::new(b'A' as u32).expect("valid")));
    assert!(cls.matches(CodePoint::new(b'M' as u32).expect("valid")));
    assert!(cls.matches(CodePoint::new(b'Z' as u32).expect("valid")));
    assert!(!cls.matches(CodePoint::new(b'a' as u32).expect("valid")));
}

#[test]
fn test_char_class_predefined() {
    let digit = CharClass::Predefined(PredefinedClass::Digit);
    assert!(digit.matches(CodePoint::new(b'5' as u32).expect("valid")));
    assert!(!digit.matches(CodePoint::new(b'A' as u32).expect("valid")));

    let alpha = CharClass::Predefined(PredefinedClass::Alpha);
    assert!(alpha.matches(CodePoint::new(b'A' as u32).expect("valid")));
    assert!(!alpha.matches(CodePoint::new(b'5' as u32).expect("valid")));
}

#[test]
fn test_char_class_negation() {
    let not_digit = CharClass::Negated(Box::new(CharClass::Predefined(PredefinedClass::Digit)));
    assert!(!not_digit.matches(CodePoint::new(b'5' as u32).expect("valid")));
    assert!(not_digit.matches(CodePoint::new(b'A' as u32).expect("valid")));
}

#[test]
fn test_char_class_simplify() {
    let double_neg = CharClass::Negated(Box::new(CharClass::Negated(Box::new(CharClass::Single(
        CodePoint::new(b'A' as u32).expect("valid"),
    )))));
    let simplified = double_neg.simplify();
    assert!(
        matches!(simplified, CharClass::Single(_)),
        "double negation should simplify"
    );
}
