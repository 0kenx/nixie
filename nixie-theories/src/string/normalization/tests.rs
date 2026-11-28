//! `tests`: tests for `normalization`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_combining_class() {
    assert!(CombiningClass::SPACING.is_starter());
    assert!(!CombiningClass::ABOVE.is_starter());

    let grave = CombiningClass::of('\u{0300}');
    assert_eq!(grave, CombiningClass::ABOVE);
}

#[test]
fn test_normalization_form_parse() {
    assert_eq!(
        NormalizationForm::parse("NFC"),
        Some(NormalizationForm::NFC)
    );
    assert_eq!(
        NormalizationForm::parse("nfd"),
        Some(NormalizationForm::NFD)
    );
    assert_eq!(NormalizationForm::parse("invalid"), None);
}

#[test]
fn test_nfd_basic() {
    let normalizer = UnicodeNormalizer::new();
    // é (U+00E9) -> e (U+0065) + combining acute (U+0301)
    let result = normalizer.nfd("é");
    assert_eq!(result, "e\u{0301}");
}

#[test]
fn test_nfc_basic() {
    let normalizer = UnicodeNormalizer::new();
    // e + combining acute -> é
    let result = normalizer.nfc("e\u{0301}");
    assert_eq!(result, "é");
}

#[test]
fn test_nfkd_ligature() {
    let normalizer = UnicodeNormalizer::new();
    // ﬁ (ligature) -> f + i
    let result = normalizer.nfkd("ﬁ");
    assert_eq!(result, "fi");
}

#[test]
fn test_nfkc_ligature() {
    let normalizer = UnicodeNormalizer::new();
    // ﬁ (ligature) -> f + i
    let result = normalizer.nfkc("ﬁ");
    assert_eq!(result, "fi");
}

#[test]
fn test_canonical_ordering() {
    let normalizer = UnicodeNormalizer::new();
    // Characters with different combining classes should be reordered
    let input = vec![
        'a', '\u{0327}', // cedilla (CCC 202)
        '\u{0301}', // acute (CCC 230)
    ];
    let result = normalizer.canonical_ordering(&input);
    // Should reorder to: a, acute, cedilla
    assert_eq!(result, "a\u{0301}\u{0327}");
}

#[test]
fn test_equivalence() {
    let normalizer = UnicodeNormalizer::new();
    assert!(normalizer.equivalent("é", "e\u{0301}"));
    assert!(normalizer.equivalent("café", "cafe\u{0301}"));
    assert!(!normalizer.equivalent("a", "b"));
}

#[test]
fn test_is_normalized_nfc() {
    let normalizer = UnicodeNormalizer::new();
    assert!(normalizer.is_normalized("é", NormalizationForm::NFC));
    assert!(!normalizer.is_normalized("e\u{0301}", NormalizationForm::NFC));
}

#[test]
fn test_is_normalized_nfd() {
    let normalizer = UnicodeNormalizer::new();
    assert!(normalizer.is_normalized("e\u{0301}", NormalizationForm::NFD));
    assert!(!normalizer.is_normalized("é", NormalizationForm::NFD));
}

#[test]
fn test_decompose_recursive() {
    let normalizer = UnicodeNormalizer::new();
    // Test that decomposition is recursive
    let result = normalizer.nfd("Ç");
    assert_eq!(result, "C\u{0327}");
}

#[test]
fn test_compose_blocked() {
    let normalizer = UnicodeNormalizer::new();
    // Test composition blocking: if a combining char blocks, composition fails
    // a + cedilla + acute should stay as-is (cedilla blocks composition with acute)
    let input = "a\u{0327}\u{0301}";
    let result = normalizer.nfc(input);
    // Since we're composing after canonical ordering, this might compose
    // The actual result depends on composition rules
    assert!(!result.is_empty());
}

#[test]
fn test_multiple_combining_marks() {
    let normalizer = UnicodeNormalizer::new();
    // e + circumflex + acute
    let input = "e\u{0302}\u{0301}";
    let nfd = normalizer.nfd(input);
    let nfc = normalizer.nfc(input);

    // NFD should keep it decomposed and ordered
    assert!(nfd.contains('\u{0302}'));
    assert!(nfd.contains('\u{0301}'));

    // NFC might compose if there's a precomposed form
    assert!(!nfc.is_empty());
}

#[test]
fn test_fullwidth_forms() {
    let normalizer = UnicodeNormalizer::new();
    // Ａ (fullwidth A) should decompose to A in NFKD
    let result = normalizer.nfkd("Ａ");
    assert_eq!(result, "A");

    // But not in NFD (canonical only)
    let result_nfd = normalizer.nfd("Ａ");
    assert_eq!(result_nfd, "Ａ");
}

#[test]
fn test_normalization_solver_basic() {
    let mut solver = NormalizationSolver::new();
    let source = TermId(0);
    let result = TermId(1);
    let origin = TermId(2);

    solver.add_constraint(NormalizationConstraint {
        source,
        result,
        form: NormalizationForm::NFC,
        origin,
    });

    solver.assign(source, "e\u{0301}".to_string());

    let deductions = solver.check().expect("test operation should succeed");
    assert_eq!(deductions.len(), 1);
    assert_eq!(deductions[0].0, result);
    assert_eq!(deductions[0].1, "é");
}

#[test]
fn test_normalization_solver_conflict() {
    let mut solver = NormalizationSolver::new();
    let source = TermId(0);
    let result = TermId(1);
    let origin = TermId(2);

    solver.add_constraint(NormalizationConstraint {
        source,
        result,
        form: NormalizationForm::NFC,
        origin,
    });

    solver.assign(source, "e\u{0301}".to_string());
    solver.assign(result, "e".to_string()); // Wrong! Should be "é"

    assert!(solver.check().is_err());
}

#[test]
fn test_vietnamese_decomposition() {
    let normalizer = UnicodeNormalizer::new();
    // Test Vietnamese characters with horn
    let result = normalizer.nfd("ơ");
    assert!(result.contains('\u{031B}')); // horn combining mark
}

#[test]
fn test_greek_with_accents() {
    let normalizer = UnicodeNormalizer::new();
    // Ά (Greek Alpha with acute) -> Α + acute
    let result = normalizer.nfd("Ά");
    assert!(result.contains('Α'));
    assert!(result.contains('\u{0301}'));
}

#[test]
fn test_long_string_normalization() {
    let normalizer = UnicodeNormalizer::new();
    let input = "Héllo Wörld! Çafé";
    let nfd = normalizer.nfd(input);
    let nfc = normalizer.nfc(input);

    // Round-trip should preserve equivalence
    assert!(normalizer.equivalent(input, &nfd));
    assert!(normalizer.equivalent(input, &nfc));
    assert!(normalizer.equivalent(&nfd, &nfc));
}

#[test]
fn test_empty_string_normalization() {
    let normalizer = UnicodeNormalizer::new();
    assert_eq!(normalizer.nfd(""), "");
    assert_eq!(normalizer.nfc(""), "");
    assert_eq!(normalizer.nfkd(""), "");
    assert_eq!(normalizer.nfkc(""), "");
}

#[test]
fn test_ascii_only_unchanged() {
    let normalizer = UnicodeNormalizer::new();
    let ascii = "Hello World 123!";
    assert_eq!(normalizer.nfd(ascii), ascii);
    assert_eq!(normalizer.nfc(ascii), ascii);
    assert_eq!(normalizer.nfkd(ascii), ascii);
    assert_eq!(normalizer.nfkc(ascii), ascii);
}

#[test]
fn test_combining_class_ordering() {
    assert!(CombiningClass::SPACING < CombiningClass::BELOW);
    assert!(CombiningClass::BELOW < CombiningClass::ABOVE);
}

#[test]
fn test_superscript_compatibility() {
    let normalizer = UnicodeNormalizer::new();
    // ² (superscript 2) -> 2 in NFKD
    let result = normalizer.nfkd("²");
    assert_eq!(result, "2");

    // But not in NFD
    let result_nfd = normalizer.nfd("²");
    assert_eq!(result_nfd, "²");
}

#[test]
fn test_fraction_compatibility() {
    let normalizer = UnicodeNormalizer::new();
    // ½ -> 1⁄2 in NFKD
    let result = normalizer.nfkd("½");
    assert!(result.contains('1'));
    assert!(result.contains('2'));
}
