//! `tests`: tests for `parser`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parser_creation() {
    let mut terms = TermManager::new();
    let parser = ChcParser::new(&mut terms);
    let system = parser.system();
    assert!(system.is_empty());
}

#[test]
fn test_programmatic_construction() {
    let mut terms = TermManager::new();

    // Create terms first
    let int_sort = terms.sorts.int_sort;
    let x = terms.mk_var("x", int_sort);
    let zero = terms.mk_int(0);
    let constraint = terms.mk_eq(x, zero);

    // Now create parser and use the terms
    let mut parser = ChcParser::new(&mut terms);
    let inv = parser.declare_predicate("Inv", [int_sort]);
    parser.add_init_rule([("x".to_string(), int_sort)], constraint, inv, [x]);

    let system = parser.system();
    assert_eq!(system.num_predicates(), 1);
    assert_eq!(system.num_rules(), 1);
}

#[test]
fn test_full_parse_basic() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    let result = parser.parse("(set-logic HORN)");
    assert!(result.is_ok());
}

#[test]
fn test_parse_predicate_declaration() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    let input = "(declare-fun P (Int Bool) Bool)";
    let result = parser.parse(input);
    assert!(result.is_ok());

    let system = result.expect("test operation should succeed");
    assert_eq!(system.num_predicates(), 1);
}

#[test]
fn test_parse_arithmetic() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    // Test integer parsing
    let result = parser.parse_atom(&Token::Numeral("42".to_string()));
    assert!(result.is_ok());

    // Test arithmetic expression
    let expr = SExpr::List(vec![
        SExpr::Atom(Token::Symbol("+".to_string())),
        SExpr::Atom(Token::Numeral("1".to_string())),
        SExpr::Atom(Token::Numeral("2".to_string())),
    ]);
    let result = parser.parse_term(&expr);
    assert!(result.is_ok());
}

// ========  ========
// Regression tests for the `sweep-backend-misc` triage sweep.
// ========  ========

/// Decimal literals used to always parse as the constant `0`
/// regardless of their actual text (`parse_atom`'s `Token::Decimal`
/// arm discarded both parsed components and hardcoded `mk_int(0)`).
/// This verifies decimals now parse to their true rational value.
#[test]
fn test_parse_decimal_literal_exact_value() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    let term = parser
        .parse_atom(&Token::Decimal("3.25".to_string()))
        .expect("3.25 should parse");
    let node = parser.terms.get(term).expect("term must exist");
    assert_eq!(node.kind, TermKind::RealConst(Rational64::new(325, 100)));
    assert_eq!(node.sort, parser.terms.sorts.real_sort);
}

#[test]
fn test_parse_decimal_literal_negative() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    let term = parser
        .parse_atom(&Token::Decimal("-0.5".to_string()))
        .expect("-0.5 should parse");
    let node = parser.terms.get(term).expect("term must exist");
    assert_eq!(node.kind, TermKind::RealConst(Rational64::new(-1, 2)));
}

#[test]
fn test_parse_decimal_literal_trailing_zeros_preserved_exactly() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    // "3.05" must be 305/100, not 35/10 or 0.
    let term = parser
        .parse_atom(&Token::Decimal("3.05".to_string()))
        .expect("3.05 should parse");
    let node = parser.terms.get(term).expect("term must exist");
    assert_eq!(node.kind, TermKind::RealConst(Rational64::new(305, 100)));
}

#[test]
fn test_parse_decimal_literal_malformed_is_error() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    assert!(
        parser
            .parse_atom(&Token::Decimal("1.2.3".to_string()))
            .is_err()
    );
    assert!(
        parser
            .parse_atom(&Token::Decimal(".5".to_string()))
            .is_err()
    );
    assert!(
        parser
            .parse_atom(&Token::Decimal("5.".to_string()))
            .is_err()
    );
}

/// Unknown sort names used to silently resolve to `Bool`. This
/// verifies they now surface as an honest parse error instead.
#[test]
fn test_parse_unknown_sort_is_error_not_silent_bool() {
    let mut terms = TermManager::new();
    let parser = ChcParser::new(&mut terms);

    let err = parser
        .parse_sort("BitVec")
        .expect_err("unknown sort must error, not silently become Bool");
    assert!(matches!(err, ParseError::UndefinedSymbol(_)));
}

#[test]
fn test_parse_unknown_sort_in_declare_fun_propagates_error() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    let result = parser.parse("(declare-fun P (BitVec) Bool)");
    assert!(
        result.is_err(),
        "an undeclared/unsupported sort in declare-fun must fail parsing, \
             not silently declare the argument as Bool"
    );
}

#[test]
fn test_parse_known_sorts_still_work() {
    let mut terms = TermManager::new();
    let parser = ChcParser::new(&mut terms);

    assert_eq!(
        parser.parse_sort("Bool").expect("Bool is known"),
        parser.terms.sorts.bool_sort
    );
    assert_eq!(
        parser.parse_sort("Int").expect("Int is known"),
        parser.terms.sorts.int_sort
    );
    assert_eq!(
        parser.parse_sort("Real").expect("Real is known"),
        parser.terms.sorts.real_sort
    );
}

#[test]
fn test_lexer_basic() {
    let mut lexer = Lexer::new("(set-logic HORN)");
    let tokens = lexer.tokenize().expect("test operation should succeed");

    assert_eq!(tokens.len(), 4);
    assert_eq!(tokens[0], Token::LParen);
    assert_eq!(tokens[1], Token::Symbol("set-logic".to_string()));
    assert_eq!(tokens[2], Token::Symbol("HORN".to_string()));
    assert_eq!(tokens[3], Token::RParen);
}

#[test]
fn test_lexer_keywords() {
    let mut lexer = Lexer::new(":name :type");
    let tokens = lexer.tokenize().expect("test operation should succeed");

    assert_eq!(tokens.len(), 2);
    assert_eq!(tokens[0], Token::Keyword("name".to_string()));
    assert_eq!(tokens[1], Token::Keyword("type".to_string()));
}

#[test]
fn test_lexer_numbers() {
    let mut lexer = Lexer::new("42 3.14");
    let tokens = lexer.tokenize().expect("test operation should succeed");

    assert_eq!(tokens.len(), 2);
    assert_eq!(tokens[0], Token::Numeral("42".to_string()));
    assert_eq!(tokens[1], Token::Decimal("3.14".to_string()));
}

#[test]
fn test_lexer_string() {
    let mut lexer = Lexer::new(r#""hello world""#);
    let tokens = lexer.tokenize().expect("test operation should succeed");

    assert_eq!(tokens.len(), 1);
    assert_eq!(tokens[0], Token::StringLit("hello world".to_string()));
}

#[test]
fn test_lexer_comments() {
    let mut lexer = Lexer::new("; this is a comment\n(foo bar)");
    let tokens = lexer.tokenize().expect("test operation should succeed");

    assert_eq!(tokens.len(), 4);
    assert_eq!(tokens[0], Token::LParen);
    assert_eq!(tokens[1], Token::Symbol("foo".to_string()));
    assert_eq!(tokens[2], Token::Symbol("bar".to_string()));
    assert_eq!(tokens[3], Token::RParen);
}

#[test]
fn test_sexpr_parser_atom() {
    let exprs = SExprParser::parse_str("foo").expect("test operation should succeed");

    assert_eq!(exprs.len(), 1);
    assert!(exprs[0].is_atom());
    assert_eq!(exprs[0].as_symbol(), Some("foo"));
}

#[test]
fn test_sexpr_parser_list() {
    let exprs = SExprParser::parse_str("(foo bar)").expect("test operation should succeed");

    assert_eq!(exprs.len(), 1);
    assert!(exprs[0].is_list());

    let list = exprs[0].as_list().expect("test operation should succeed");
    assert_eq!(list.len(), 2);
    assert_eq!(list[0].as_symbol(), Some("foo"));
    assert_eq!(list[1].as_symbol(), Some("bar"));
}

#[test]
fn test_sexpr_parser_nested() {
    let exprs =
        SExprParser::parse_str("(foo (bar baz) qux)").expect("test operation should succeed");

    assert_eq!(exprs.len(), 1);
    let list = exprs[0].as_list().expect("test operation should succeed");
    assert_eq!(list.len(), 3);
    assert_eq!(list[0].as_symbol(), Some("foo"));
    assert!(list[1].is_list());
    assert_eq!(list[2].as_symbol(), Some("qux"));

    let inner = list[1].as_list().expect("test operation should succeed");
    assert_eq!(inner.len(), 2);
    assert_eq!(inner[0].as_symbol(), Some("bar"));
    assert_eq!(inner[1].as_symbol(), Some("baz"));
}

#[test]
fn test_sexpr_parser_multiple() {
    let exprs = SExprParser::parse_str("(foo) (bar)").expect("test operation should succeed");

    assert_eq!(exprs.len(), 2);
    assert!(exprs[0].is_list());
    assert!(exprs[1].is_list());
}

#[test]
fn test_sexpr_parser_error_unclosed() {
    let result = SExprParser::parse_str("(foo bar");
    assert!(result.is_err());
}

#[test]
fn test_sexpr_parser_error_unexpected_close() {
    let result = SExprParser::parse_str("foo)");
    assert!(result.is_err());
}

// ======== process_assertion tests ========

/// A query assertion `(assert false)` should produce a query rule.
#[test]
fn test_parse_assertion_false_query() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    let input = "(set-logic HORN)\n\
                     (declare-fun Inv (Int) Bool)\n\
                     (assert false)";
    let result = parser.parse(input);
    assert!(result.is_ok(), "parse failed: {:?}", result);
    let system = result.expect("parse succeeded");
    // A bare `false` assertion becomes a query rule.
    assert!(
        system.num_rules() > 0,
        "expected at least one rule from (assert false)"
    );
}

/// A forward Horn clause: `(assert (forall ((x Int)) (=> (and (= x 0)) (Inv x))))`.
/// Parses correctly and registers 1 predicate and 1 rule.
#[test]
fn test_parse_assertion_forall_horn_clause() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    // This input: x=0 implies Inv(x).  One Horn rule with Inv in the head.
    let input = "(set-logic HORN)\n\
                     (declare-fun Inv (Int) Bool)\n\
                     (assert (forall ((x Int)) (=> (= x 0) (Inv x))))";
    let result = parser.parse(input);
    assert!(result.is_ok(), "parse failed: {:?}", result);
    let system = result.expect("parse succeeded");
    assert_eq!(system.num_predicates(), 1, "should have 1 predicate (Inv)");
    assert_eq!(system.num_rules(), 1, "should have 1 Horn rule");
}

/// Parsing two Horn clauses produces 2 rules.
#[test]
fn test_parse_assertion_two_clauses() {
    let mut terms = TermManager::new();
    let mut parser = ChcParser::new(&mut terms);

    let input = "(set-logic HORN)\n\
                     (declare-fun Inv (Int) Bool)\n\
                     (assert (forall ((x Int)) (=> (= x 0) (Inv x))))\n\
                     (assert (forall ((x Int)) (=> (Inv x) false)))";
    let result = parser.parse(input);
    assert!(result.is_ok(), "parse failed: {:?}", result);
    let system = result.expect("parse succeeded");
    assert_eq!(system.num_predicates(), 1);
    assert_eq!(system.num_rules(), 2, "should have 2 Horn rules");
}

/// 100k nested parentheses must parse without overflowing the stack –
/// the nesting depth is directly attacker-controlled.
#[test]
fn parse_sexpr_survives_deep_nesting() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let mut input = String::with_capacity(DEPTH * 2 + 1);
            input.push_str(&"(".repeat(DEPTH));
            input.push('a');
            input.push_str(&")".repeat(DEPTH));

            let parsed = SExprParser::parse_str(&input).expect("deep s-expr must parse");
            assert_eq!(parsed.len(), 1);

            // Walk down iteratively to confirm the shape, then drop the
            // value without recursing (`SExpr`'s own `Drop` is derived
            // and recursive, so keep the depth check cheap).
            let mut depth = 0usize;
            let mut node = &parsed[0];
            while let SExpr::List(items) = node {
                depth += 1;
                match items.first() {
                    Some(first) => node = first,
                    None => break,
                }
            }
            assert_eq!(depth, DEPTH, "every level must be preserved");
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep parse must return");
}

/// The three error cases of `parse_sexpr` must be reported exactly as
/// before the explicit-stack rewrite.
#[test]
fn parse_sexpr_error_cases_are_unchanged() {
    let err = SExprParser::parse_str("(a b").expect_err("unclosed list must fail");
    assert!(
        err.to_string().contains("unclosed parenthesis"),
        "got: {err}"
    );

    let err = SExprParser::parse_str(")").expect_err("stray `)` must fail");
    assert!(
        err.to_string().contains("unexpected closing parenthesis"),
        "got: {err}"
    );

    let mut parser = SExprParser::new(Vec::new());
    let err = parser.parse_sexpr().expect_err("empty input must fail");
    assert!(
        err.to_string().contains("unexpected end of input"),
        "got: {err}"
    );
}

/// Nested lists keep their structure and order.
#[test]
fn parse_sexpr_preserves_nested_structure() {
    let parsed = SExprParser::parse_str("(a (b c) d)").expect("must parse");
    assert_eq!(parsed.len(), 1);
    let SExpr::List(items) = &parsed[0] else {
        panic!("expected a list");
    };
    assert_eq!(items.len(), 3);
    assert_eq!(items[0].as_symbol(), Some("a"));
    let SExpr::List(inner) = &items[1] else {
        panic!("expected a nested list");
    };
    assert_eq!(inner.len(), 2);
    assert_eq!(inner[0].as_symbol(), Some("b"));
    assert_eq!(inner[1].as_symbol(), Some("c"));
    assert_eq!(items[2].as_symbol(), Some("d"));
}

/// A term nested far past [`MAX_TERM_NESTING`] must be *rejected*, not
/// crash the process and not silently produce a truncated term.
#[test]
fn parse_term_rejects_excessive_nesting() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let mut input = String::from("(assert ");
            input.push_str(&"(not ".repeat(DEPTH));
            input.push_str("true");
            input.push_str(&")".repeat(DEPTH));
            input.push(')');

            let mut terms = TermManager::new();
            let mut parser = ChcParser::new(&mut terms);
            let err = parser
                .parse(&input)
                .expect_err("a 100k-deep term must be refused");
            assert!(
                err.to_string().contains("term nesting exceeds"),
                "got: {err}"
            );
        })
        .expect("thread spawn should succeed");
    handle
        .join()
        .expect("over-deep term parsing must return an error, not abort");
}

/// The limit itself must be *reachable* on a small stack: a term just
/// under [`MAX_TERM_NESTING`] parses successfully inside a 1 MiB
/// thread, so the bound rejects only inputs that would have crashed.
#[test]
fn parse_term_accepts_nesting_just_under_the_limit() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let depth = MAX_TERM_NESTING - 10;
            let mut input = String::from("(assert ");
            input.push_str(&"(and ".repeat(depth));
            input.push_str("true");
            input.push_str(&")".repeat(depth));
            input.push(')');

            let mut terms = TermManager::new();
            let mut parser = ChcParser::new(&mut terms);
            assert!(
                parser.parse(&input).is_ok(),
                "a term just under the limit must still parse"
            );
        })
        .expect("thread spawn should succeed");
    handle
        .join()
        .expect("parsing at the configured depth limit must not overflow");
}
