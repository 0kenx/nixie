//! `tests`: tests for `str_fold`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn lexicographic_order_is_over_code_points() {
    assert!(str_lt("abc", "abd"));
    assert!(!str_lt("abd", "abc"));
    // A proper prefix is strictly smaller.
    assert!(str_lt("ab", "abc"));
    assert!(!str_lt("abc", "ab"));
    // Irreflexive / reflexive.
    assert!(!str_lt("abc", "abc"));
    assert!(str_le("abc", "abc"));
    // The empty string is the minimum.
    assert!(str_lt("", "a"));
    assert!(!str_lt("a", ""));
    assert!(str_le("", ""));
}

/// The three UTF-8 length boundaries: a byte-order implementation that
/// forgot to decode would still pass these, but a code-unit implementation
/// over UTF-16 would not (`U+FFFF` vs `U+10000`).
#[test]
fn order_agrees_across_encoding_length_boundaries() {
    assert!(str_lt("\u{7f}", "\u{80}"));
    assert!(str_lt("\u{7ff}", "\u{800}"));
    assert!(str_lt("\u{ffff}", "\u{10000}"));
    assert!(str_lt("\u{ff}", "\u{100}"));
}

#[test]
fn to_code_is_minus_one_unless_singleton() {
    assert_eq!(str_to_code("A"), BigInt::from(65));
    assert_eq!(str_to_code(""), BigInt::from(-1));
    assert_eq!(str_to_code("AB"), BigInt::from(-1));
    // A single non-BMP character is still a singleton string.
    assert_eq!(str_to_code("\u{2ffff}"), BigInt::from(0x2_FFFF));
}

#[test]
fn from_code_covers_the_alphabet_and_its_boundaries() {
    assert_eq!(str_from_code(&BigInt::from(0)), FromCode::Char('\0'));
    assert_eq!(str_from_code(&BigInt::from(65)), FromCode::Char('A'));
    assert_eq!(
        str_from_code(&BigInt::from(0x2_FFFF)),
        FromCode::Char('\u{2ffff}')
    );
    // One past the alphabet, and negative.
    assert_eq!(str_from_code(&BigInt::from(0x3_0000)), FromCode::Empty);
    assert_eq!(str_from_code(&BigInt::from(-1)), FromCode::Empty);
    // Surrogates are inside the alphabet but not representable.
    assert_eq!(
        str_from_code(&BigInt::from(0xD800)),
        FromCode::Unrepresentable
    );
    assert_eq!(
        str_from_code(&BigInt::from(0xDFFF)),
        FromCode::Unrepresentable
    );
    assert_eq!(
        str_from_code(&BigInt::from(0xE000)),
        FromCode::Char('\u{e000}')
    );
}
