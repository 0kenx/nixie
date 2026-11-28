//! `tests`: tests for `solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_constructor_builder() {
    let cons = Constructor::new("cons", 0)
        .with_field("head", "Int")
        .with_field("tail", "List");

    assert_eq!(cons.name, "cons");
    assert_eq!(cons.arity(), 2);
    assert!(!cons.is_nullary());
    assert_eq!(cons.fields[0].name, "head");
    assert_eq!(cons.fields[1].name, "tail");
}

#[test]
fn test_datatype_list() {
    let list = DatatypeDecl::list("Int");

    assert_eq!(list.sort.name, "List");
    assert_eq!(list.sort.arity, 1);
    assert!(list.is_recursive);
    assert_eq!(list.constructors.len(), 2);

    assert!(
        list.get_constructor("nil")
            .expect("test operation should succeed")
            .is_nullary()
    );
    assert_eq!(
        list.get_constructor("cons")
            .expect("test operation should succeed")
            .arity(),
        2
    );
}

#[test]
fn test_datatype_tree() {
    let tree = DatatypeDecl::tree("Int");

    assert_eq!(tree.sort.name, "Tree");
    assert!(tree.is_recursive);
    assert_eq!(tree.constructors.len(), 2);

    assert_eq!(
        tree.get_constructor("leaf")
            .expect("test operation should succeed")
            .arity(),
        1
    );
    assert_eq!(
        tree.get_constructor("node")
            .expect("test operation should succeed")
            .arity(),
        2
    );
}

#[test]
fn test_enumeration() {
    let color = DatatypeDecl::enumeration("Color", &["Red", "Green", "Blue"]);

    assert_eq!(color.sort.name, "Color");
    assert_eq!(color.constructors.len(), 3);
    assert!(
        color
            .get_constructor("Red")
            .expect("test operation should succeed")
            .is_nullary()
    );
    assert!(
        color
            .get_constructor("Green")
            .expect("test operation should succeed")
            .is_nullary()
    );
    assert!(
        color
            .get_constructor("Blue")
            .expect("test operation should succeed")
            .is_nullary()
    );
}

#[test]
fn test_selectors() {
    let pair = DatatypeDecl::pair("Int", "Bool");
    let selectors = pair.selectors();

    assert_eq!(selectors.len(), 2);
    assert!(selectors.iter().any(|s| s.name == "first"));
    assert!(selectors.iter().any(|s| s.name == "second"));
}

#[test]
fn test_recognizers() {
    let list = DatatypeDecl::list("Int");
    let recognizers = list.recognizers();

    assert_eq!(recognizers.len(), 2);
    assert!(recognizers.contains(&"is-nil".to_string()));
    assert!(recognizers.contains(&"is-cons".to_string()));
}

#[test]
fn test_solver_register_datatype() {
    let mut solver = DatatypeSolver::new();
    let list = DatatypeDecl::list("Int");
    solver.register_datatype(list);

    assert!(solver.get_datatype("List").is_some());
}

#[test]
fn test_solver_constructor_distinctness() {
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let nil = TermId::new(1);
    let cons = TermId::new(2);
    let head = TermId::new(3);
    let tail = TermId::new(4);
    let reason = TermId::new(100);

    solver.register_constructor(nil, "nil", vec![]);
    solver.register_constructor(cons, "cons", vec![head, tail]);

    // Assert nil = cons (should cause conflict)
    solver.assert_eq(nil, cons, reason);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_solver_same_constructor_no_conflict() {
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let nil1 = TermId::new(1);
    let nil2 = TermId::new(2);
    let reason = TermId::new(100);

    solver.register_constructor(nil1, "nil", vec![]);
    solver.register_constructor(nil2, "nil", vec![]);

    // Assert nil1 = nil2 (same constructor, should be OK)
    solver.assert_eq(nil1, nil2, reason);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_solver_injectivity_conflict() {
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::pair("Int", "Int"));

    let pair1 = TermId::new(1);
    let pair2 = TermId::new(2);
    let a = TermId::new(3);
    let b = TermId::new(4);
    let c = TermId::new(5);
    let reason_eq = TermId::new(100);
    let reason_neq = TermId::new(101);

    solver.register_constructor(pair1, "mkpair", vec![a, b]);
    solver.register_constructor(pair2, "mkpair", vec![c, b]);

    // Assert pair1 = pair2
    solver.assert_eq(pair1, pair2, reason_eq);

    // Assert a != c (conflict with injectivity)
    solver.assert_neq(a, c, reason_neq);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_solver_push_pop() {
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let nil = TermId::new(1);
    let cons = TermId::new(2);
    let head = TermId::new(3);
    let tail = TermId::new(4);
    let reason = TermId::new(100);

    solver.register_constructor(nil, "nil", vec![]);
    solver.register_constructor(cons, "cons", vec![head, tail]);

    solver.push();

    solver.assert_eq(nil, cons, reason);
    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));

    solver.pop();

    // After pop, should be SAT again
    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_option_datatype() {
    let option = DatatypeDecl::option("Int");

    assert_eq!(option.sort.name, "Option");
    assert_eq!(option.constructors.len(), 2);
    assert!(option.get_constructor("None").is_some());
    assert!(
        option
            .get_constructor("None")
            .is_some_and(|c| c.is_nullary())
    );
    assert!(
        option
            .get_constructor("Some")
            .is_some_and(|c| c.arity() == 1)
    );
}

#[test]
fn test_solver_constructor_mutual_exclusivity() {
    // Test: x = Monday AND x = Tuesday should be UNSAT
    // This is the dt_08 test case
    let mut solver = DatatypeSolver::new();

    // Register a Weekday enumeration
    let weekday = DatatypeDecl::enumeration(
        "Weekday",
        &[
            "Monday",
            "Tuesday",
            "Wednesday",
            "Thursday",
            "Friday",
            "Saturday",
            "Sunday",
        ],
    );
    solver.register_datatype(weekday);

    // day is a variable (no constructor registered for it)
    let day = TermId::new(1);

    // Monday and Tuesday are constructor applications
    let monday = TermId::new(2);
    let tuesday = TermId::new(3);
    solver.register_constructor(monday, "Monday", vec![]);
    solver.register_constructor(tuesday, "Tuesday", vec![]);

    let reason1 = TermId::new(100);
    let reason2 = TermId::new(101);

    // Assert day = Monday
    solver.assert_eq(day, monday, reason1);
    // Assert day = Tuesday (contradiction!)
    solver.assert_eq(day, tuesday, reason2);

    let result = solver.check();
    assert!(result.is_ok());
    assert!(
        matches!(result, Ok(TheoryResult::Unsat(_))),
        "Expected UNSAT when variable equals two different constructors"
    );
}

#[test]
fn test_solver_same_constructor_multiple_eq() {
    // Test: x = Monday AND y = Monday should be SAT (no conflict)
    let mut solver = DatatypeSolver::new();

    let weekday = DatatypeDecl::enumeration("Weekday", &["Monday", "Tuesday"]);
    solver.register_datatype(weekday);

    let x = TermId::new(1);
    let y = TermId::new(2);
    let monday1 = TermId::new(3);
    let monday2 = TermId::new(4);
    solver.register_constructor(monday1, "Monday", vec![]);
    solver.register_constructor(monday2, "Monday", vec![]);

    let reason1 = TermId::new(100);
    let reason2 = TermId::new(101);

    solver.assert_eq(x, monday1, reason1);
    solver.assert_eq(y, monday2, reason2);

    let result = solver.check();
    assert!(result.is_ok());
    assert!(
        matches!(result, Ok(TheoryResult::Sat)),
        "Expected SAT when different variables equal same constructor"
    );
}

#[test]
fn test_acyclicity_self_cons_is_unsat() {
    // Regression (audit theories-p3): x = cons(h, x) has no finite model and
    // must be reported UNSAT by the acyclicity (occurs) check.
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let x = TermId::new(1);
    let head = TermId::new(2);
    let cons = TermId::new(3);
    let reason = TermId::new(100);

    // cons(head, x)
    solver.register_constructor(cons, "cons", vec![head, x]);
    // x = cons(head, x)
    solver.assert_eq(x, cons, reason);

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Unsat(_)),
        "cyclic term x = cons(h, x) must be UNSAT"
    );
}

#[test]
fn test_acyclicity_acyclic_is_sat() {
    // A finite well-founded term must remain SAT.
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let nil = TermId::new(1);
    let head = TermId::new(2);
    let cons = TermId::new(3);
    let x = TermId::new(4);
    let reason = TermId::new(100);

    solver.register_constructor(nil, "nil", vec![]);
    solver.register_constructor(cons, "cons", vec![head, nil]);
    solver.assert_eq(x, cons, reason);

    let result = solver.check().expect("check must not error");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_transitive_constructor_conflict() {
    // Regression: x = y, y = Monday, x = Tuesday should be UNSAT even though
    // no single variable is directly equated to two constructors.
    let mut solver = DatatypeSolver::new();
    let weekday = DatatypeDecl::enumeration("Weekday", &["Monday", "Tuesday"]);
    solver.register_datatype(weekday);

    let x = TermId::new(1);
    let y = TermId::new(2);
    let monday = TermId::new(3);
    let tuesday = TermId::new(4);
    solver.register_constructor(monday, "Monday", vec![]);
    solver.register_constructor(tuesday, "Tuesday", vec![]);

    solver.assert_eq(x, y, TermId::new(100));
    solver.assert_eq(y, monday, TermId::new(101));
    solver.assert_eq(x, tuesday, TermId::new(102));

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Unsat(_)),
        "x=y ∧ y=Monday ∧ x=Tuesday must be UNSAT"
    );
}

#[test]
fn test_pop_restores_constructor_tag() {
    // Regression (audit theories-p3): a recognizer/constructor tag asserted
    // inside a scope must not survive pop().
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let x = TermId::new(1);
    let cons = TermId::new(2);
    let head = TermId::new(3);
    let tail = TermId::new(4);
    solver.register_term(x, "List");
    solver.register_constructor(cons, "cons", vec![head, tail]);

    solver.push();
    // Inside the scope: x is a cons.
    solver.assert_constructor(x, "cons");
    assert_eq!(
        solver.get_constructor_tag(x),
        solver.get_constructor_tag(cons)
    );
    solver.pop();

    // After pop, x must no longer carry the cons tag.
    assert_eq!(
        solver.get_constructor_tag(x),
        None,
        "constructor tag must be undone by pop()"
    );
}

#[test]
fn test_pop_restores_constructor_app() {
    // A constructor application registered inside a scope must be removed by
    // pop() so later checks do not see leaked apps.
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let cons = TermId::new(2);
    let head = TermId::new(3);
    let tail = TermId::new(4);

    solver.push();
    solver.register_constructor(cons, "cons", vec![head, tail]);
    assert!(solver.get_constructor_tag(cons).is_some());
    solver.pop();

    assert_eq!(
        solver.get_constructor_tag(cons),
        None,
        "constructor app must be undone by pop()"
    );
    assert!(!solver.is_datatype_term(cons));
}

#[test]
fn test_negated_recognizer_all_excluded_is_unsat() {
    // not(is-nil(x)) ∧ not(is-cons(x)) excludes every constructor of List,
    // so x has no possible value -> UNSAT.
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let x = TermId::new(1);
    solver.register_term(x, "List");

    let is_nil = TermId::new(10);
    let is_cons = TermId::new(11);
    solver.register_recognizer(is_nil, "is-nil", x);
    solver.register_recognizer(is_cons, "is-cons", x);

    solver
        .assert_false(is_nil)
        .expect("assert_false must not error");
    solver
        .assert_false(is_cons)
        .expect("assert_false must not error");

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Unsat(_)),
        "excluding all constructors of x must be UNSAT"
    );
}

#[test]
fn test_negated_recognizer_conflicts_with_constructor() {
    // is-cons asserted true (x is cons) together with not(is-cons(x)) is a
    // direct contradiction.
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let x = TermId::new(1);
    solver.register_term(x, "List");

    let is_cons_pos = TermId::new(10);
    let is_cons_neg = TermId::new(11);
    solver.register_recognizer(is_cons_pos, "is-cons", x);
    solver.register_recognizer(is_cons_neg, "is-cons", x);

    // Assert is-cons(x) true -> x has constructor cons.
    solver
        .assert_true(is_cons_pos)
        .expect("assert_true must not error");
    // Assert not(is-cons(x)) -> x excludes cons.
    solver
        .assert_false(is_cons_neg)
        .expect("assert_false must not error");

    let result = solver.check().expect("check must not error");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_negated_recognizer_undone_by_pop() {
    // A negated recognizer asserted inside a scope must not constrain the
    // term after pop().
    let mut solver = DatatypeSolver::new();
    solver.register_datatype(DatatypeDecl::list("Int"));

    let x = TermId::new(1);
    solver.register_term(x, "List");
    let is_nil = TermId::new(10);
    let is_cons = TermId::new(11);
    solver.register_recognizer(is_nil, "is-nil", x);
    solver.register_recognizer(is_cons, "is-cons", x);

    solver
        .assert_false(is_nil)
        .expect("assert_false must not error");

    solver.push();
    solver
        .assert_false(is_cons)
        .expect("assert_false must not error");
    // Both constructors excluded inside the scope -> UNSAT.
    assert!(matches!(
        solver.check().expect("check must not error"),
        TheoryResult::Unsat(_)
    ));
    solver.pop();

    // After pop, only is-nil is excluded -> SAT (x could be cons).
    assert!(matches!(
        solver.check().expect("check must not error"),
        TheoryResult::Sat
    ));
}

#[test]
fn test_solver_same_variable_same_constructor() {
    // Test: x = Monday AND x = Monday should be SAT
    let mut solver = DatatypeSolver::new();

    let weekday = DatatypeDecl::enumeration("Weekday", &["Monday", "Tuesday"]);
    solver.register_datatype(weekday);

    let x = TermId::new(1);
    let monday1 = TermId::new(2);
    let monday2 = TermId::new(3);
    solver.register_constructor(monday1, "Monday", vec![]);
    solver.register_constructor(monday2, "Monday", vec![]);

    let reason1 = TermId::new(100);
    let reason2 = TermId::new(101);

    solver.assert_eq(x, monday1, reason1);
    solver.assert_eq(x, monday2, reason2);

    let result = solver.check();
    assert!(result.is_ok());
    assert!(
        matches!(result, Ok(TheoryResult::Sat)),
        "Expected SAT when same variable equals same constructor"
    );
}
