//! `tests`: tests for `chccomp`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_chccomp_parser_creation() {
    let mut terms = TermManager::new();
    let _parser = ChcCompParser::new(&mut terms);
}

#[test]
fn test_predicate_declaration() {
    let mut terms = TermManager::new();
    let mut parser = ChcCompParser::new(&mut terms);

    let result = parser.declare_predicate("P", vec!["Int".to_string(), "Bool".to_string()], "Bool");
    assert!(result.is_ok());

    assert_eq!(parser.system.num_predicates(), 1);
    assert!(parser.pred_map.contains_key("P"));
}

#[test]
fn test_invalid_return_sort() {
    let mut terms = TermManager::new();
    let mut parser = ChcCompParser::new(&mut terms);

    let result = parser.declare_predicate("P", vec!["Int".to_string()], "Int");
    assert!(result.is_err());
}

#[test]
fn test_parse_sort_names() {
    let mut terms = TermManager::new();
    let bool_sort = terms.sorts.bool_sort;
    let int_sort = terms.sorts.int_sort;
    let real_sort = terms.sorts.real_sort;

    let mut parser = ChcCompParser::new(&mut terms);

    assert_eq!(parser.parse_sort_name("Bool"), bool_sort);
    assert_eq!(parser.parse_sort_name("Int"), int_sort);
    assert_eq!(parser.parse_sort_name("Real"), real_sort);
}
