//! `tests`: tests for `solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_string_expr_concat() {
    let a = StringExpr::literal("hello");
    let b = StringExpr::literal(" world");
    let c = a.concat(b);
    assert_eq!(c.as_const(), Some("hello world"));
}

#[test]
fn test_string_expr_var_concat() {
    let a = StringExpr::var(0);
    let b = StringExpr::literal("!");
    let c = a.concat(b);
    assert_eq!(c.atoms.len(), 2);
}

#[test]
fn test_word_equation_solved() {
    let eq = WordEquation {
        lhs: StringExpr::literal("test"),
        rhs: StringExpr::literal("test"),
        origin: TermId(0),
    };
    assert!(eq.is_solved());
}

#[test]
fn test_word_equation_conflict() {
    let eq = WordEquation {
        lhs: StringExpr::literal("abc"),
        rhs: StringExpr::literal("def"),
        origin: TermId(0),
    };
    assert!(eq.has_conflict());
}

#[test]
fn test_solver_basic() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_equality(
        StringExpr::literal("hello"),
        StringExpr::literal("hello"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_solver_conflict() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_equality(
        StringExpr::literal("hello"),
        StringExpr::literal("world"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_solver_diseq() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_disequality(
        StringExpr::literal("hello"),
        StringExpr::literal("world"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_solver_diseq_conflict() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_disequality(
        StringExpr::literal("same"),
        StringExpr::literal("same"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_solver_prefix() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_prefix(
        StringExpr::literal("hello"),
        StringExpr::literal("hello world"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_solver_prefix_conflict() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_prefix(
        StringExpr::literal("world"),
        StringExpr::literal("hello"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_solver_suffix() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_suffix(
        StringExpr::literal("world"),
        StringExpr::literal("hello world"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_solver_contains() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_contains(
        StringExpr::literal("hello world"),
        StringExpr::literal("lo wo"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_solver_contains_conflict() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.add_contains(
        StringExpr::literal("hello"),
        StringExpr::literal("xyz"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_solver_regex() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign value
    solver.assignments.insert(var, "aaa".to_string());

    // Should match a+
    let regex = Regex::plus(Regex::char('a'));
    solver.add_regex_membership(var, regex, true, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_solver_regex_conflict() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign value
    solver.assignments.insert(var, "abc".to_string());

    // Should NOT match a+ (contains b and c)
    let regex = Regex::plus(Regex::char('a'));
    solver.add_regex_membership(var, regex, true, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_length_eq_violation_is_unsat() {
    // Regression (audit theories-p3): a string variable assigned "abc" with
    // len(s) = 2 asserted must be UNSAT, not silently dropped to SAT.
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let origin = TermId(77);
    let var = solver.get_or_create_var(term);

    solver.assignments.insert(var, "abc".to_string());
    solver.add_length_eq(var, 2, origin);

    let result = solver.check().expect("check must not error");
    match result {
        TheoryResult::Unsat(reasons) => {
            assert!(
                reasons.contains(&origin),
                "conflict must cite the length-constraint origin"
            );
        }
        other => panic!("expected Unsat for len(\"abc\") = 2, got {other:?}"),
    }
}

#[test]
fn test_length_eq_satisfied_is_sat() {
    // A matching length must remain SAT.
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    solver.assignments.insert(var, "abc".to_string());
    solver.add_length_eq(var, 3, TermId(88));

    let result = solver.check().expect("check must not error");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_length_eq_counts_chars_not_bytes() {
    // Multi-byte characters count as one each (SMT-LIB str.len semantics).
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // "café" is 4 characters but 5 UTF-8 bytes.
    solver.assignments.insert(var, "café".to_string());
    solver.add_length_eq(var, 4, TermId(99));

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Sat),
        "length must count characters, not bytes"
    );
}

#[test]
fn test_solver_push_pop() {
    let mut solver = StringSolver::new();
    let term = TermId(0);

    solver.push();

    solver.add_equality(
        StringExpr::literal("hello"),
        StringExpr::literal("world"),
        term,
    );

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));

    solver.pop();

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

// Audit regression (theories-string): `pop()` restored every piece of
// solver state EXCEPT `shared_equalities`, so a Nelson-Oppen equality
// derived (via `notify_equality`) inside a pushed scope survived a
// `pop()` and kept being reported to other theories via
// `get_shared_equalities()` even after the scope that produced it was
// retracted.
#[test]
fn audit_pop_restores_shared_equalities() {
    let mut solver = StringSolver::new();

    let a = TermId(1);
    let b = TermId(2);
    let c = TermId(3);
    let d = TermId(4);

    // A shared equality established BEFORE the push must survive pop.
    solver.get_or_create_var(a);
    solver.get_or_create_var(b);
    assert!(solver.notify_equality(EqualityNotification {
        lhs: a,
        rhs: b,
        reason: None,
    }));
    assert_eq!(solver.get_shared_equalities().len(), 1);

    solver.push();

    // A second shared equality established INSIDE the pushed scope
    // must NOT survive pop.
    solver.get_or_create_var(c);
    solver.get_or_create_var(d);
    assert!(solver.notify_equality(EqualityNotification {
        lhs: c,
        rhs: d,
        reason: None,
    }));
    assert_eq!(
        solver.get_shared_equalities().len(),
        2,
        "both equalities should be visible inside the pushed scope"
    );

    solver.pop();

    let remaining = solver.get_shared_equalities();
    assert_eq!(
        remaining.len(),
        1,
        "the equality derived inside the popped scope must be discarded"
    );
    assert_eq!(remaining[0].lhs, a);
    assert_eq!(remaining[0].rhs, b);
}

#[test]
fn test_strip_common_prefix() {
    let solver = StringSolver::new();
    let mut lhs = StringExpr::literal("hello world");
    let mut rhs = StringExpr::literal("hello there");
    solver.strip_common_prefix(&mut lhs, &mut rhs);
    assert_eq!(lhs.as_const(), Some("world"));
    assert_eq!(rhs.as_const(), Some("there"));
}

#[test]
fn test_theory_trait() {
    let mut solver = StringSolver::new();
    assert_eq!(solver.id(), TheoryId::Strings);
    assert_eq!(solver.name(), "Strings");

    let term = TermId(1);
    let result = solver
        .assert_true(term)
        .expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_str_to_int_valid() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign string value "42"
    solver.assignments.insert(var, "42".to_string());

    // Add constraint: int = str.to_int("42")
    solver.add_str_to_int(var, 42, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_str_to_int_invalid() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign string value "hello" (not a number)
    solver.assignments.insert(var, "hello".to_string());

    // Add constraint: int = str.to_int("hello"), should be -1
    solver.add_str_to_int(var, -1, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_str_to_int_conflict() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign string value "42"
    solver.assignments.insert(var, "42".to_string());

    // Add constraint: int = str.to_int("42"), but claim it's 99
    solver.add_str_to_int(var, 99, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_int_to_str_positive() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign string value "123"
    solver.assignments.insert(var, "123".to_string());

    // Add constraint: s = str.from_int(123)
    solver.add_int_to_str(var, 123, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_int_to_str_negative() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign empty string (negative numbers produce empty string)
    solver.assignments.insert(var, String::new());

    // Add constraint: s = str.from_int(-5), should be empty
    solver.add_int_to_str(var, -5, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn test_int_to_str_conflict() {
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);

    // Assign string value "99"
    solver.assignments.insert(var, "99".to_string());

    // Add constraint: s = str.from_int(123), but s is "99"
    solver.add_int_to_str(var, 123, term);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

// ========  ========
// Honesty (theories-string): `check()` must NOT report `Sat` while word
// equations or regex constraints on unassigned variables remain
// unresolved. Determinable equations are resolved (staying Sat/Unsat);
// genuinely-undecided ones yield `Unknown`.
// ========  ========

#[test]
fn audit_resolvable_var_suffix_equation_is_sat() {
    // x ++ "!" = "hello!"  is determinable (x = "hello"); must stay Sat
    // and record the forced assignment.
    let mut solver = StringSolver::new();
    let concat = StringExpr::var(0).concat(StringExpr::literal("!"));
    solver.add_equality(concat, StringExpr::literal("hello!"), TermId(0));

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Sat),
        "determinable word equation must remain Sat, got {result:?}"
    );
    assert_eq!(
        solver.assignments.get(&0).map(String::as_str),
        Some("hello")
    );
}

#[test]
fn audit_free_vars_equal_constant_is_sat() {
    // x ++ y = "helloworld" is satisfiable (x, y occur once); must be Sat.
    let mut solver = StringSolver::new();
    let concat = StringExpr::var(0).concat(StringExpr::var(1));
    solver.add_equality(concat, StringExpr::literal("helloworld"), TermId(0));

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Sat),
        "free-variable concatenation equal to a constant must be Sat, got {result:?}"
    );
}

#[test]
fn audit_free_var_with_length_constraint_is_not_false_unsat() {
    // Regression: (str.++ x y) = "helloworld" AND (str.len x) = 5.
    // The true answer is SAT (x = "hello", y = "world"). The occur-once
    // "free variable" rule must NOT eagerly commit an arbitrary witness
    // (x = "helloworld", y = "") here, because `x` also carries a length
    // constraint that the arbitrary witness (len 10 != 5) would violate,
    // producing a false Unsat. With the fix `x` is excluded from the
    // free-variable rule, so the equation stays unresolved and `check()`
    // returns Unknown -- never Unsat.
    let mut solver = StringSolver::new();
    let concat = StringExpr::var(0).concat(StringExpr::var(1));
    solver.add_equality(concat, StringExpr::literal("helloworld"), TermId(0));
    solver.add_length_eq(0, 5, TermId(1));

    let result = solver.check().expect("check must not error");
    assert!(
        !matches!(result, TheoryResult::Unsat(_)),
        "satisfiable constraint set must not be reported Unsat; got {result:?}"
    );
    assert!(
        matches!(result, TheoryResult::Unknown),
        "incomplete procedure must report Unknown for this fragment; got {result:?}"
    );
    // The arbitrary witness must not have been committed.
    assert_ne!(
        solver.assignments.get(&0).map(String::as_str),
        Some("helloworld"),
        "must not commit the length-violating arbitrary witness for x"
    );
}

#[test]
fn audit_free_var_no_constraint_still_resolves() {
    // Control: with NO extra constraint on the occur-once variables the
    // free-variable rule still fires and the constant split stays Sat.
    let mut solver = StringSolver::new();
    let concat = StringExpr::var(0).concat(StringExpr::var(1));
    solver.add_equality(concat, StringExpr::literal("helloworld"), TermId(0));

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Sat),
        "unconstrained free-variable split must remain Sat; got {result:?}"
    );
}

#[test]
fn audit_unresolved_word_equation_is_unknown() {
    // x ++ "a" = "b" ++ y : neither side is a lone variable nor an
    // all-free-variable side, and there is no constant prefix/suffix to
    // strip. This incomplete procedure cannot decide it, so `check()`
    // must return Unknown rather than a silent Sat.
    let mut solver = StringSolver::new();
    let lhs = StringExpr::var(0).concat(StringExpr::literal("a"));
    let rhs = StringExpr::literal("b").concat(StringExpr::var(1));
    solver.add_equality(lhs, rhs, TermId(0));

    let result = solver.check().expect("check must not error");
    assert!(
        matches!(result, TheoryResult::Unknown),
        "an undecided word equation must yield Unknown, not Sat; got {result:?}"
    );
}

#[test]
fn audit_resolved_regex_membership_unchanged() {
    // Once the variable is assigned, a regex membership is decided as
    // before (here: satisfied => Sat).
    let mut solver = StringSolver::new();
    let term = TermId(0);
    let var = solver.get_or_create_var(term);
    solver.assignments.insert(var, "aaa".to_string());
    let regex = Regex::plus(Regex::char('a'));
    solver.add_regex_membership(var, regex, true, term);

    let result = solver.check().expect("check must not error");
    assert!(matches!(result, TheoryResult::Sat));
}

#[test]
fn audit_strip_common_suffix_reduces_equation() {
    let solver = StringSolver::new();
    let mut lhs = StringExpr::var(0).concat(StringExpr::literal("world"));
    let mut rhs = StringExpr::literal("hello").concat(StringExpr::literal("world"));
    solver.strip_common_suffix(&mut lhs, &mut rhs);
    assert_eq!(lhs.as_var(), Some(0));
    assert_eq!(rhs.as_const(), Some("hello"));
}
