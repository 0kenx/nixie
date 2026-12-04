//! `tests`: tests for `string_utils`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_join_strings_empty() {
    let strings: Vec<String> = vec![];
    let result = join_strings(&strings, ", ");
    assert_eq!(result, "");
}

#[test]
fn test_join_strings_single() {
    let strings = vec!["hello".to_string()];
    let result = join_strings(&strings, ", ");
    assert_eq!(result, "hello");
}

#[test]
fn test_join_strings_multiple() {
    let strings = vec!["a".to_string(), "b".to_string(), "c".to_string()];
    let result = join_strings(&strings, ", ");
    assert_eq!(result, "a, b, c");
}

#[test]
fn test_join_lines() {
    let strings = vec![
        "line1".to_string(),
        "line2".to_string(),
        "line3".to_string(),
    ];
    let result = join_lines(&strings);
    assert_eq!(result, "line1\nline2\nline3");
}

#[test]
fn test_is_effectively_empty() {
    assert!(is_effectively_empty(""));
    assert!(is_effectively_empty("   "));
    assert!(is_effectively_empty("\t\n"));
    assert!(!is_effectively_empty("a"));
    assert!(!is_effectively_empty("  a  "));
}

#[test]
fn test_trim() {
    assert_eq!(trim("  hello  "), "hello");
    assert_eq!(trim("\thello\n"), "hello");
    assert_eq!(trim("hello"), "hello");
}
