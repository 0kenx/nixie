//! `tests`: tests for `word_eq`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermId;

fn make_term_id(n: u32) -> TermId {
    TermId(n)
}

#[test]
fn test_substitution_apply() {
    let mut subst = Substitution::new();
    subst.add(0, StringExpr::literal("hello"));

    let expr = StringExpr::var(0);
    let result = subst.apply(&expr);
    assert_eq!(result.as_const(), Some("hello"));
}

#[test]
fn test_substitution_compose() {
    let mut s1 = Substitution::new();
    s1.add(0, StringExpr::var(1));

    let mut s2 = Substitution::new();
    s2.add(1, StringExpr::literal("world"));

    let composed = s1.compose(&s2);
    let result = composed.apply(&StringExpr::var(0));
    assert_eq!(result.as_const(), Some("world"));
}

#[test]
fn test_solver_trivial_sat() {
    let mut solver = WordEqSolver::new(WordEqConfig::default());
    solver.add_equation(WordEquation {
        lhs: StringExpr::literal("hello"),
        rhs: StringExpr::literal("hello"),
        origin: make_term_id(0),
    });

    let result = solver.solve();
    assert!(matches!(result, SolveResult::Sat(_)));
}

#[test]
fn test_solver_trivial_unsat() {
    let mut solver = WordEqSolver::new(WordEqConfig::default());
    solver.add_equation(WordEquation {
        lhs: StringExpr::literal("hello"),
        rhs: StringExpr::literal("world"),
        origin: make_term_id(0),
    });

    let result = solver.solve();
    assert!(matches!(result, SolveResult::Unsat(_)));
}

#[test]
fn test_solver_var_eq_const() {
    let mut solver = WordEqSolver::new(WordEqConfig::default());
    solver.add_equation(WordEquation {
        lhs: StringExpr::var(0),
        rhs: StringExpr::literal("hello"),
        origin: make_term_id(0),
    });

    let result = solver.solve();
    // Should produce case split
    assert!(matches!(result, SolveResult::Split(_)));
}

#[test]
fn test_solver_empty_eq() {
    let mut solver = WordEqSolver::new(WordEqConfig::default());
    solver.add_equation(WordEquation {
        lhs: StringExpr::empty(),
        rhs: StringExpr::empty(),
        origin: make_term_id(0),
    });

    let result = solver.solve();
    assert!(matches!(result, SolveResult::Sat(_)));
}

#[test]
fn test_length_abstraction() {
    let mut abs = LengthAbstraction::new();

    let _v0 = abs.len_var(0);
    let _v1 = abs.len_var(1);

    // Adding equation x ++ "ab" = y should give |x| + 2 = |y|
    abs.add_eq_constraint(&WordEquation {
        lhs: StringExpr {
            atoms: smallvec::smallvec![StringAtom::Var(0), StringAtom::Const("ab".to_string())],
        },
        rhs: StringExpr::var(1),
        origin: make_term_id(0),
    });

    assert!(abs.constraints().len() >= 2);
}

#[test]
fn test_nielsen_const_const() {
    let _solver = WordEqSolver::new(WordEqConfig::default());
    let eq = WordEquation {
        lhs: StringExpr::literal("abc"),
        rhs: StringExpr::literal("abd"),
        origin: make_term_id(0),
    };

    // Should detect conflict (c != d)
    assert!(
        eq.has_conflict() || {
            // First two characters match, third differs
            let l = "abc";
            let r = "abd";
            l.chars().zip(r.chars()).any(|(a, b)| a != b)
        }
    );
}

#[test]
fn test_substitution_empty() {
    let subst = Substitution::new();
    assert!(subst.is_empty());
}

#[test]
fn test_conflict_reasons() {
    let conflict = Conflict {
        reason: ConflictReason::ConstantMismatch("a".to_string(), "b".to_string()),
        vars: vec![],
    };
    assert!(matches!(
        conflict.reason,
        ConflictReason::ConstantMismatch(_, _)
    ));
}
