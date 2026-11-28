//! `tests`: tests for `tutorial`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parse_tutorial_section() {
    assert_eq!(
        parse_tutorial_section("introduction"),
        Some(TutorialSection::Introduction)
    );
    assert_eq!(
        parse_tutorial_section("basic"),
        Some(TutorialSection::BasicUsage)
    );
    assert_eq!(parse_tutorial_section("all"), Some(TutorialSection::All));
    assert_eq!(parse_tutorial_section("invalid"), None);
}

#[test]
fn test_parse_tutorial_section_numbers() {
    assert_eq!(
        parse_tutorial_section("1"),
        Some(TutorialSection::Introduction)
    );
    assert_eq!(
        parse_tutorial_section("2"),
        Some(TutorialSection::BasicUsage)
    );
    assert_eq!(parse_tutorial_section("3"), Some(TutorialSection::Theories));
}
