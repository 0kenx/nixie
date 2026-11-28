//! `tests`: tests for `parser`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// A bit-vector term as an `ite` condition is ill-typed SMT-LIB (Z3:
/// "Sort mismatch at argument #1 for function ite"); the parser must
/// reject it instead of interning a term whose condition position no
/// encoder expects (the width-1 encodings are the tempting shape).
#[test]
fn ite_condition_must_be_bool() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_BV)
            (declare-fun b () (_ BitVec 1))
            (declare-fun x () (_ BitVec 8))
            (declare-fun y () (_ BitVec 8))
            (assert (ite b x y))
        "#;
    let err = parse_script(script, &mut manager).expect_err("BV ite condition must be rejected");
    let msg = err.to_string();
    assert!(
        msg.contains("condition must be Bool") && msg.contains("(_ BitVec 1)"),
        "{msg}"
    );
}

/// `ite` branches of different sorts are ill-typed (here: BV8 vs Bool).
#[test]
fn ite_branches_must_share_a_sort() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_BV)
            (declare-fun p () Bool)
            (declare-fun x () (_ BitVec 8))
            (assert (ite p x true))
        "#;
    let err =
        parse_script(script, &mut manager).expect_err("mismatched ite branches must be rejected");
    assert!(
        err.to_string().contains("branches have different sorts"),
        "{err}"
    );
}

/// `=` between different bit-vector widths is ill-typed (Z3: "Sorts
/// (_ BitVec 1) and (_ BitVec 128) are incompatible") – the sighting
/// that motivated the check: the term interned with the first
/// operand's sort and no theory could honestly encode the comparison.
#[test]
fn equality_requires_compatible_sorts() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_BV)
            (declare-fun a () (_ BitVec 1))
            (declare-fun b () (_ BitVec 128))
            (assert (= a b))
        "#;
    let err = parse_script(script, &mut manager).expect_err("mixed-width = must be rejected");
    let msg = err.to_string();
    assert!(
        msg.contains("(_ BitVec 1)")
            && msg.contains("(_ BitVec 128)")
            && msg.contains("incompatible"),
        "{msg}"
    );
}

/// `distinct` carries the same same-sort requirement.
#[test]
fn distinct_requires_compatible_sorts() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_BV)
            (declare-fun a () (_ BitVec 8))
            (declare-fun b () (_ BitVec 9))
            (assert (distinct a b))
        "#;
    let err =
        parse_script(script, &mut manager).expect_err("mixed-width distinct must be rejected");
    assert!(err.to_string().contains("incompatible"), "{err}");
}

/// The compatible cases must keep parsing: Bool conditions, same-width
/// chains, integer numerals next to Real operands (SMT-LIB numerals
/// are polymorphic – `(> x 0)` with `x : Real`), and `to_real`-embedded
/// Int variables (nixie represents `to_real n` as the Int-sorted
/// variable itself, so a well-typed script mixes Int and Real sorts
/// internally).
#[test]
fn compatible_sorts_still_parse() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic ALL)
            (declare-fun p () Bool)
            (declare-fun x () (_ BitVec 8))
            (declare-fun r () Real)
            (declare-fun n () Int)
            (assert (= (ite p x x) x))
            (assert (= x (_ bv7 8)))
            (assert (> r 0))
            (assert (< (to_real n) 2.5))
            (assert (distinct x (_ bv9 8)))
        "#;
    let commands = parse_script(script, &mut manager).expect("well-typed script must parse");
    assert_eq!(commands.len(), 10);
}

#[test]
fn test_parse_nary_left_associative_bv_operators() {
    // SMT-LIB 2.6 declares `bvadd`/`bvmul`/`concat`/… `:left-associative`,
    // and Z3 accepts `(bvadd a b c)` / the arity-1 identity `(bvadd x)`.
    // This regressed as "expected ')', found …" parse errors on every
    // three-or-more-operand application (e.g. UltimateAutomizer's
    // `cohencu.c_4`).
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_BV)
            (declare-fun a () (_ BitVec 8))
            (declare-fun b () (_ BitVec 8))
            (declare-fun c () (_ BitVec 8))
            (declare-fun y () (_ BitVec 8))
            (assert (= y (bvadd (_ bv7 8) a (bvmul (_ bv9 8) a))))
            (assert (= y (bvadd a)))
            ;; n-ary concat parses; the 24-bit result is compared against a
            ;; 24-bit literal (`(= y ..)` here would be ill-typed – y is
            ;; 8-bit – and is now rejected at parse time, as in Z3).
            (assert (= (concat a b c) (_ bv0 24)))
            (assert (= y (bvand a b c)))
            (assert (= y (bvudiv a b c)))
            (assert (let ((_cse0 (bvmul (_ bv3 8) a)))
              (= y (bvadd (_ bv7 8) _cse0 (bvmul (_ bv9 8) a)))))
            (check-sat)
        "#;
    let commands = parse_script(script, &mut manager).expect("n-ary bv operators must parse");
    assert_eq!(commands.len(), 12);
}

#[test]
fn test_parse_bv_comparison_arity_stays_binary() {
    // BV comparisons are plain binary in Z3 (not chainable), so a
    // three-operand `bvult` is an arity error.
    let mut manager = TermManager::new();
    let script = "
            (set-logic QF_BV)
            (declare-fun a () (_ BitVec 8))
            (declare-fun b () (_ BitVec 8))
            (declare-fun c () (_ BitVec 8))
            (assert (bvult a b c))
        ";
    assert!(parse_script(script, &mut manager).is_err());
}

#[test]
fn test_parse_constants() {
    let mut manager = TermManager::new();

    let t = parse_term("true", &mut manager).expect("should parse true");
    assert_eq!(t, manager.mk_true());

    let f = parse_term("false", &mut manager).expect("should parse false");
    assert_eq!(f, manager.mk_false());

    let n = parse_term("42", &mut manager).expect("should parse 42");
    let expected = manager.mk_int(42);
    assert_eq!(n, expected);
}

#[test]
fn test_parse_boolean_ops() {
    let mut manager = TermManager::new();

    let not_true = parse_term("(not true)", &mut manager).expect("should parse (not true)");
    assert_eq!(not_true, manager.mk_false());

    let and_expr =
        parse_term("(and true false)", &mut manager).expect("should parse (and true false)");
    assert_eq!(and_expr, manager.mk_false());

    let or_expr =
        parse_term("(or true false)", &mut manager).expect("should parse (or true false)");
    assert_eq!(or_expr, manager.mk_true());
}

#[test]
fn test_parse_arithmetic() {
    let mut manager = TermManager::new();

    let _add = parse_term("(+ 1 2 3)", &mut manager).expect("should parse (+ 1 2 3)");
    let _lt = parse_term("(< x y)", &mut manager).expect("should parse (< x y)");
}

#[test]
fn test_parse_script() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (assert (< x y))
            (check-sat)
        "#;

    let commands = parse_script(script, &mut manager).expect("should parse script");
    assert_eq!(commands.len(), 5);
}

#[test]
fn test_parse_define_sort() {
    let mut manager = TermManager::new();
    let script = r#"
            (define-sort MyInt () Int)
            (declare-const x MyInt)
            (check-sat)
        "#;

    let commands = parse_script(script, &mut manager).expect("should parse define-sort script");
    assert_eq!(commands.len(), 3);

    // Check that define-sort command is correctly parsed
    match &commands[0] {
        Command::DefineSort(name, params, body) => {
            assert_eq!(name, "MyInt");
            assert!(params.is_empty());
            assert_eq!(body, "Int");
        }
        _ => panic!("expected DefineSort command"),
    }
}

#[test]
fn test_parse_define_fun() {
    let mut manager = TermManager::new();
    let script = r#"
            (declare-const x Int)
            (declare-const y Int)
            (define-fun myFunc ((a Int) (b Int)) Bool (< a b))
            (assert (myFunc x y))
            (check-sat)
        "#;

    let commands = parse_script(script, &mut manager).expect("should parse define-fun script");
    assert_eq!(commands.len(), 5);

    match &commands[2] {
        Command::DefineFun(name, params, ret_sort, _body) => {
            assert_eq!(name, "myFunc");
            assert_eq!(params.len(), 2);
            assert_eq!(ret_sort, "Bool");
        }
        _ => panic!("expected DefineFun command"),
    }
}

#[test]
fn test_parse_define_fun_nullary() {
    let mut manager = TermManager::new();
    let script = r#"
            (declare-const a Int)
            (declare-const b Int)
            (define-fun arr () (Array Int Int) ((as const (Array Int Int)) 0))
            (assert (= (select arr 3) 0))
            (check-sat)
        "#;

    let _commands =
        parse_script(script, &mut manager).expect("should parse define-fun nullary script");
}

#[test]
fn test_parse_new_commands() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (> x 0))
            (check-sat)
            (get-unsat-core)
            (get-assertions)
            (get-assignment)
            (get-proof)
            (reset-assertions)
            (echo "hello")
            (set-info :author "test")
            (get-info :version)
            (exit)
        "#;

    let commands = parse_script(script, &mut manager).expect("should parse new commands");
    assert_eq!(commands.len(), 13);
}

#[test]
fn test_parse_check_sat_assuming() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-const y Int)
            (assert (> x 0))
            (check-sat-assuming (true false))
        "#;

    let commands = parse_script(script, &mut manager).expect("should parse check-sat-assuming");
    assert_eq!(commands.len(), 5);

    match &commands[4] {
        Command::CheckSatAssuming(assumptions) => {
            assert_eq!(assumptions.len(), 2);
        }
        _ => panic!("expected CheckSatAssuming command"),
    }
}

#[test]
fn test_parse_simplify() {
    let mut manager = TermManager::new();
    let script = r#"
            (declare-const x Int)
            (simplify (+ x 0))
        "#;

    let commands = parse_script(script, &mut manager).expect("should parse simplify");
    assert_eq!(commands.len(), 2);

    match &commands[1] {
        Command::Simplify(_term) => {}
        _ => panic!("expected Simplify command"),
    }
}

#[test]
fn test_parse_annotations() {
    let mut manager = TermManager::new();
    let expr =
        parse_term("(! true :named foo)", &mut manager).expect("should parse annotated term");
    assert_eq!(expr, manager.mk_true());
}

#[test]
fn test_parse_pattern_annotation() {
    let mut manager = TermManager::new();
    let script = r#"
            (declare-const f Int)
            (assert (forall ((x Int)) (! (> x 0) :pattern (x))))
        "#;

    let _commands = parse_script(script, &mut manager).expect("should parse pattern annotation");
}

#[test]
fn test_parse_multiple_annotations() {
    let mut manager = TermManager::new();
    let expr = parse_term("(! true :named foo :weight 3)", &mut manager).expect("should parse");
    assert_eq!(expr, manager.mk_true());
}

#[test]
fn test_error_recovery() {
    let mut manager = TermManager::new();
    let result = parse_term("(+ x", &mut manager);
    assert!(result.is_err());
}

#[test]
fn test_error_recovery_infrastructure() {
    let mut manager = TermManager::new();
    let script = r#"
            (set-logic QF_LIA)
            (declare-const x Int)
            (assert (> x 0))
            (unknown-command arg1 arg2)
            (check-sat)
        "#;

    // Unknown commands are skipped-and-CONTINUED, but observably:
    // they parse as `Command::Unsupported` so the consumer can answer
    // them per SMT-LIB (`unsupported`, z3's observable behavior)
    // instead of the historical silent swallow – a script whose only
    // `(check-sat)` sat inside a stray form used to execute nothing
    // and exit 0 with no output at all.
    let commands =
        parse_script(script, &mut manager).expect("should continue past unknown commands");
    // set-logic, declare-const, assert, unsupported, check-sat
    assert_eq!(commands.len(), 5);
    assert!(matches!(
        commands[3],
        Command::Unsupported(ref name) if name == "unknown-command"
    ));
}

#[test]
fn test_parse_decimal_literals() {
    let mut manager = TermManager::new();

    let zero_point_five = parse_term("0.5", &mut manager).expect("should parse 0.5");
    let expected_half = manager.mk_real(num_rational::Rational64::new(1, 2));
    assert_eq!(zero_point_five, expected_half);

    let five_point_five = parse_term("5.5", &mut manager).expect("should parse 5.5");
    let expected_5_5 = manager.mk_real(num_rational::Rational64::new(11, 2));
    assert_eq!(five_point_five, expected_5_5);

    let three_point_14 = parse_term("3.14", &mut manager).expect("should parse 3.14");
    let expected_314 = manager.mk_real(num_rational::Rational64::new(314, 100));
    assert_eq!(three_point_14, expected_314);

    let zero = parse_term("0.0", &mut manager).expect("should parse 0.0");
    let expected_zero = manager.mk_real(num_rational::Rational64::new(0, 1));
    assert_eq!(zero, expected_zero);
}

#[test]
fn test_parse_real_arithmetic() {
    let mut manager = TermManager::new();

    // A variable operand keeps the Add node: the parser builds through
    // the same `mk_add` the API uses, and its constant folding reduces
    // an all-numeral add (`(+ 1.5 2.5)`) to the literal `4.0`.
    let add = parse_term("(+ x 1.5)", &mut manager).expect("should parse real addition");

    // Verify it's an addition node
    let term = manager.get(add).expect("term should exist");
    match &term.kind {
        crate::ast::TermKind::Add(_) => {}
        _ => panic!("expected Add term, got {:?}", term.kind),
    }

    // And the all-numeral form folds to the exact sum.
    let folded = parse_term("(+ 1.5 2.5)", &mut manager).expect("should parse real addition");
    match &manager.get(folded).expect("term should exist").kind {
        crate::ast::TermKind::RealConst(r) => {
            assert_eq!(*r, num_rational::Rational64::from_integer(4));
        }
        other => panic!("expected folded RealConst(4), got {other:?}"),
    }
}

#[test]
fn test_parse_unary_minus_real() {
    let mut manager = TermManager::new();

    // Test (- 3.5) - should parse as negation of 3.5
    let neg_real = parse_term("(- 3.5)", &mut manager).expect("should parse (- 3.5)");
    let term = manager.get(neg_real).expect("term should exist");
    match &term.kind {
        crate::ast::TermKind::Neg(_) => {}
        crate::ast::TermKind::RealConst(r) => {
            // Might be constant-folded
            assert!(
                *r < num_rational::Rational64::new(0, 1),
                "should be negative"
            );
        }
        _ => panic!("expected Neg or RealConst term, got {:?}", term.kind),
    }

    // Test (- 0.0) - should parse as negation of zero
    let neg_zero = parse_term("(- 0.0)", &mut manager).expect("should parse (- 0.0)");
    let term2 = manager.get(neg_zero).expect("term should exist");
    match &term2.kind {
        crate::ast::TermKind::Neg(_) => {}
        crate::ast::TermKind::RealConst(_) => {}
        _ => panic!("expected Neg or RealConst term, got {:?}", term2.kind),
    }

    // Test (- 1.5 0.5) - should parse as subtraction
    let sub_real = parse_term("(- 1.5 0.5)", &mut manager).expect("should parse (- 1.5 0.5)");
    let term3 = manager.get(sub_real).expect("term should exist");
    match &term3.kind {
        crate::ast::TermKind::Sub(_, _) => {}
        crate::ast::TermKind::RealConst(r) => {
            assert_eq!(*r, num_rational::Rational64::new(1, 1));
        }
        _ => panic!("expected Sub or RealConst term, got {:?}", term3.kind),
    }
}

#[test]
fn test_parse_array_sort() {
    let mut manager = TermManager::new();
    let script = r#"
            (declare-const a (Array Int Int))
            (declare-const i Int)
            (assert (= (select a i) 0))
            (check-sat)
        "#;

    let commands = parse_script(script, &mut manager).expect("should parse array sort");
    assert_eq!(commands.len(), 4);

    match &commands[0] {
        Command::DeclareConst(name, sort) => {
            assert_eq!(name, "a");
            assert!(
                sort.contains("Array"),
                "sort should mention Array: {}",
                sort
            );
        }
        _ => panic!("expected DeclareConst"),
    }
}

#[test]
fn test_parse_string_literal() {
    let mut manager = TermManager::new();

    // Parse a simple string literal
    let s = parse_term(r#""hello""#, &mut manager).expect("should parse string literal");
    let term = manager.get(s).expect("term should exist");
    match &term.kind {
        crate::ast::TermKind::StringLit(val) => {
            assert_eq!(val, "hello");
        }
        _ => panic!("expected StringLit term, got {:?}", term.kind),
    }

    // Parse a string concatenation
    let concat = parse_term(r#"(str.++ "hello" " world")"#, &mut manager)
        .expect("should parse string concatenation");
    let concat_term = manager.get(concat).expect("term should exist");
    match &concat_term.kind {
        crate::ast::TermKind::StrConcat(_, _) => {}
        _ => panic!("expected StrConcat term, got {:?}", concat_term.kind),
    }

    // Parse string contains
    let contains = parse_term(r#"(str.contains "hello world" "world")"#, &mut manager)
        .expect("should parse string contains");
    let contains_term = manager.get(contains).expect("term should exist");
    match &contains_term.kind {
        crate::ast::TermKind::StrContains(_, _) => {}
        _ => panic!("expected StrContains term, got {:?}", contains_term.kind),
    }
}

#[test]
fn test_parse_nary_core_operators() {
    // Regression: chainable / n-ary core operators `=`, `<`, `<=`, `>`,
    // `>=`, `=>`, `xor`, `-` were previously rejected with more than two
    // operands. They must now parse per the SMT-LIB grammar.
    let mut manager = TermManager::new();
    let script = r#"
            (declare-const a Int)
            (declare-const b Int)
            (declare-const c Int)
            (assert (= a b c))
            (assert (< a b c))
            (assert (> a b c))
            (assert (<= a b c))
            (assert (>= a b c))
            (assert (=> (> a 0) (> b 0) (> c 0)))
            (assert (xor (> a 0) (> b 0) (> c 0)))
            (assert (= (- a b c) 0))
        "#;
    let commands = parse_script(script, &mut manager).expect("should parse n-ary core operators");
    // 3 declares + 8 asserts.
    assert_eq!(commands.len(), 11);
}

#[test]
fn test_nary_eq_expands_to_conjunction() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let t = {
        let mut parser = Parser::with_context(
            "(= a b c)",
            &mut manager,
            [
                ("a".to_string(), int_sort),
                ("b".to_string(), int_sort),
                ("c".to_string(), int_sort),
            ],
        );
        parser.parse_term().expect("should parse (= a b c)")
    };
    match &manager.get(t).expect("term should exist").kind {
        crate::ast::TermKind::And(atoms) => {
            assert_eq!(atoms.len(), 2, "(= a b c) => (and (= a b) (= b c))");
        }
        other => panic!("expected And of two Eq atoms, got {other:?}"),
    }
}

#[test]
fn test_binary_eq_keeps_eq_kind() {
    // The binary case must be unchanged: a lone `(= a b)` stays an `Eq`
    // node, not a one-element conjunction.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let t = {
        let mut parser = Parser::with_context(
            "(= a b)",
            &mut manager,
            [("a".to_string(), int_sort), ("b".to_string(), int_sort)],
        );
        parser.parse_term().expect("should parse (= a b)")
    };
    match &manager.get(t).expect("term should exist").kind {
        crate::ast::TermKind::Eq(_, _) => {}
        other => panic!("expected Eq term, got {other:?}"),
    }
}

#[test]
fn test_nary_minus_left_associative() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let t = {
        let mut parser = Parser::with_context(
            "(- a b c)",
            &mut manager,
            [
                ("a".to_string(), int_sort),
                ("b".to_string(), int_sort),
                ("c".to_string(), int_sort),
            ],
        );
        parser.parse_term().expect("should parse (- a b c)")
    };
    // (- a b c) = (- (- a b) c): outer node is a Sub whose lhs is a Sub.
    match &manager.get(t).expect("term should exist").kind {
        crate::ast::TermKind::Sub(lhs, _) => {
            match &manager.get(*lhs).expect("lhs should exist").kind {
                crate::ast::TermKind::Sub(_, _) => {}
                other => panic!("expected left-nested Sub, got {other:?}"),
            }
        }
        other => panic!("expected Sub term, got {other:?}"),
    }
}

#[test]
fn test_seed_declaration_resolves_sort() {
    // A seeded constant must resolve to a variable of its declared sort,
    // even though the constant was not declared in the parsed text.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let t = {
        let mut parser = Parser::new("x", &mut manager);
        parser.seed_declaration("x", int_sort);
        parser.parse_term().expect("seeded x should resolve")
    };
    let sort = manager.get(t).expect("term should exist").sort;
    assert_eq!(sort, int_sort, "seeded symbol keeps its true sort");
}

#[test]
fn test_with_context_seeds_and_stays_strict() {
    // `with_context` seeds declarations and enables strict resolution:
    // seeded symbols resolve, genuinely-unknown symbols still error.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    // Seeded symbol resolves.
    {
        let mut parser = Parser::with_context("y", &mut manager, [("y".to_string(), int_sort)]);
        let t = parser.parse_term().expect("seeded y should resolve");
        let sort = parser.manager.get(t).expect("term should exist").sort;
        assert_eq!(sort, int_sort);
    }

    // Unseeded symbol errors in the strict seeded context.
    {
        let empty: Vec<(String, SortId)> = Vec::new();
        let mut parser = Parser::with_context("z", &mut manager, empty);
        let result = parser.parse_term();
        assert!(
            result.is_err(),
            "unseeded symbol must error in a strict seeded context"
        );
    }
}

#[test]
fn test_parse_array_operations() {
    let mut manager = TermManager::new();
    let script = r#"
            (declare-const a (Array Int Int))
            (declare-const i Int)
            (declare-const v Int)
            (assert (= (select (store a i v) i) v))
            (check-sat)
        "#;

    let _commands = parse_script(script, &mut manager).expect("should parse array operations");
}
