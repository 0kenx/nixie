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

    assert_eq!(parser.parse_sort_name("Bool").expect("Bool"), bool_sort);
    assert_eq!(parser.parse_sort_name("Int").expect("Int"), int_sort);
    assert_eq!(parser.parse_sort_name("Real").expect("Real"), real_sort);
    assert!(matches!(
        parser.parse_sort_name("(Array Int Int)"),
        Err(ChcCompError::Unsupported(_))
    ));
}

#[test]
fn parses_zero_arity_predicate_in_head_and_body() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun |fail| () Bool)
(declare-fun |inv| (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (and (inv x) (< x 0)) fail)))
(assert (forall ((u Bool)) (=> (and fail true) false)))
(check-sat)";
    let system = ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse must succeed");
    assert_eq!(system.num_predicates(), 2);
    let fail_id = system.get_predicate_by_name("fail").expect("fail").id;
    let queries: Vec<_> = system.queries().collect();
    assert_eq!(queries.len(), 1);
    assert_eq!(queries[0].body.predicates.len(), 1);
    assert_eq!(queries[0].body.predicates[0].pred, fail_id);
    assert!(queries[0].body.predicates[0].args.is_empty());
}

#[test]
fn parses_constraint_head_and_negated_query() {
    let mut terms = TermManager::new();
    let script = "(set-logic HORN)
(declare-fun Inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Inv x))))
(assert (forall ((x Int)) (=> (Inv x) (>= x 0))))
(assert (forall ((x Int)) (not (and (Inv x) (< x 0)))))
(check-sat)";
    let system = ChcCompParser::new(&mut terms)
        .parse(script)
        .expect("parse must succeed");
    assert_eq!(system.queries().count(), 2);
}
