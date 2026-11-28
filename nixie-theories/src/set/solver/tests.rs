//! `tests`: tests for `solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_set_var_creation() {
    let mut solver = SetSolver::new();
    let s1 = solver.new_set_var("S1", SetSort::IntSet);
    let s2 = solver.new_set_var("S2", SetSort::IntSet);

    assert_eq!(s1.id(), 0);
    assert_eq!(s2.id(), 1);
    assert_eq!(solver.stats.num_vars, 2);
}

#[test]
fn test_membership_constraint() {
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("S", SetSort::IntSet);

    // Assert: 42 ∈ S
    let result = solver.add_member_constraint(42, &SetExpr::Var(s), true);
    assert!(result.is_ok());

    // Verify the element is in must_members
    let var = solver
        .get_var(s)
        .expect("environment variable should be set");
    assert!(var.must_members.contains(&42));
}

#[test]
fn test_membership_conflict() {
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("S", SetSort::IntSet);

    // Assert: 42 ∈ S
    solver
        .add_member_constraint(42, &SetExpr::Var(s), true)
        .expect("test operation should succeed");

    // Assert: 42 ∉ S (conflict)
    let result = solver.add_member_constraint(42, &SetExpr::Var(s), false);
    assert!(result.is_err());
}

#[test]
fn test_cardinality_bounds() {
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("S", SetSort::IntSet);

    // Assert: |S| ≤ 5
    solver
        .add_cardinality_constraint(&SetExpr::Var(s), CardConstraintKind::Le, 5)
        .expect("test operation should succeed");

    let var = solver
        .get_var(s)
        .expect("environment variable should be set");
    let (lower, upper) = var.cardinality_bounds();
    assert_eq!(lower, 0);
    assert_eq!(upper, Some(5));
}

#[test]
fn test_cardinality_conflict() {
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("S", SetSort::IntSet);

    // Assert: |S| ≥ 10
    solver
        .add_cardinality_constraint(&SetExpr::Var(s), CardConstraintKind::Ge, 10)
        .expect("test operation should succeed");

    // Assert: |S| ≤ 5 (conflict)
    let result = solver.add_cardinality_constraint(&SetExpr::Var(s), CardConstraintKind::Le, 5);
    assert!(result.is_err());
}

#[test]
fn test_subset_propagation() {
    let mut solver = SetSolver::new();
    let s1 = solver.new_set_var("S1", SetSort::IntSet);
    let s2 = solver.new_set_var("S2", SetSort::IntSet);

    // Assert: 42 ∈ S1
    solver
        .add_member_constraint(42, &SetExpr::Var(s1), true)
        .expect("test operation should succeed");

    // Assert: S1 ⊆ S2
    solver
        .add_subset_constraint(&SetExpr::Var(s1), &SetExpr::Var(s2), true)
        .expect("test operation should succeed");

    // Propagate: 42 should now be in S2
    solver.propagate().expect("test operation should succeed");

    let var2 = solver
        .get_var(s2)
        .expect("environment variable should be set");
    assert!(var2.must_members.contains(&42));
}

#[test]
fn test_empty_set() {
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("S", SetSort::IntSet);

    // Assert: |S| = 0
    solver
        .add_cardinality_constraint(&SetExpr::Var(s), CardConstraintKind::Equal, 0)
        .expect("test operation should succeed");

    let var = solver
        .get_var(s)
        .expect("environment variable should be set");
    assert!(var.is_definitely_empty());
}

#[test]
fn test_disjoint_sets() {
    let mut solver = SetSolver::new();
    let s1 = solver.new_set_var("S1", SetSort::IntSet);
    let s2 = solver.new_set_var("S2", SetSort::IntSet);

    // Assert: 42 ∈ S1
    solver
        .add_member_constraint(42, &SetExpr::Var(s1), true)
        .expect("test operation should succeed");

    // Assert: S1 ∩ S2 = ∅
    solver
        .add_disjoint_constraint(&SetExpr::Var(s1), &SetExpr::Var(s2))
        .expect("test operation should succeed");

    // 42 should not be in S2
    let var2 = solver
        .get_var(s2)
        .expect("environment variable should be set");
    assert!(var2.must_not_members.contains(&42));
}

#[test]
fn test_push_pop() {
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("S", SetSort::IntSet);

    solver.push();

    // Assert: 42 ∈ S
    solver
        .add_member_constraint(42, &SetExpr::Var(s), true)
        .expect("test operation should succeed");

    assert!(
        solver
            .get_var(s)
            .expect("environment variable should be set")
            .must_members
            .contains(&42)
    );

    solver.pop();

    // After pop, 42 should not be in must_members
    assert!(
        !solver
            .get_var(s)
            .expect("environment variable should be set")
            .must_members
            .contains(&42)
    );
}

#[test]
fn test_set_expr_vars() {
    let expr = SetExpr::union(
        SetExpr::Var(SetVarId(0)),
        SetExpr::intersection(SetExpr::Var(SetVarId(1)), SetExpr::Var(SetVarId(2))),
    );

    let vars = expr.get_vars();
    assert_eq!(vars.len(), 3);
    assert!(vars.contains(&SetVarId(0)));
    assert!(vars.contains(&SetVarId(1)));
    assert!(vars.contains(&SetVarId(2)));
}

#[test]
fn test_comprehension_identifies_with_body_set() {
    // {y | y in S} extracts to exactly S, so its membership is constrained
    // by the body rather than left free.
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("s", SetSort::IntSet);
    let comp = SetExpr::Comprehension {
        var: 0,
        formula: Box::new(SetExpr::Var(s)),
    };
    let extracted = solver
        .extract_var(&comp)
        .expect("comprehension over a set variable extracts");
    assert_eq!(extracted, s);
}

#[test]
fn test_comprehension_body_constrains_membership_regression() {
    // 5 in {y | y in S} together with 5 not in S is UNSAT. With the old
    // unconstrained-aux encoding the body was ignored and this was
    // fabricated as satisfiable (no conflict).
    let mut solver = SetSolver::new();
    let s = solver.new_set_var("s", SetSort::IntSet);

    solver
        .add_constraint(SetConstraint::Member {
            element: 5,
            set: SetExpr::Var(s),
            sign: false,
        })
        .expect("asserting 5 not in S is consistent on its own");

    let result = solver.add_constraint(SetConstraint::Member {
        element: 5,
        set: SetExpr::Comprehension {
            var: 0,
            formula: Box::new(SetExpr::Var(s)),
        },
        sign: true,
    });
    assert!(
        result.is_err(),
        "5 in {{y | y in S}} while 5 not in S must conflict, got {result:?}"
    );
}
