//! `objective_registration_tests`: tests for `optimize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use crate::WasmSolver;

#[test]
fn minimize_accepts_declared_int_constant() {
    let mut solver = WasmSolver::new();
    solver.set_logic("QF_LIA");
    solver
        .declare_const("x", "Int")
        .expect("declare_const should succeed");
    solver
        .assert_formula("(>= x 0)")
        .expect("assert_formula should succeed");
    solver
        .minimize("x")
        .expect("minimize on a declared Int constant should succeed");
}

#[test]
fn maximize_accepts_arithmetic_expression_over_declared_constants() {
    let mut solver = WasmSolver::new();
    solver.set_logic("QF_LIA");
    solver.declare_const("x", "Int").unwrap();
    solver.declare_const("y", "Int").unwrap();
    solver.assert_formula("(>= x 0)").unwrap();
    solver.assert_formula("(>= y 0)").unwrap();
    solver
        .maximize("(+ x y)")
        .expect("maximize over declared Int constants should succeed");
}

#[test]
fn assert_soft_accepts_declared_bool_constant() {
    let mut solver = WasmSolver::new();
    solver.set_logic("QF_UF");
    solver.declare_const("p", "Bool").unwrap();
    solver
        .assert_soft("p", "10")
        .expect("assertSoft on a declared Bool constant should succeed");
}

#[test]
fn multiple_objectives_accumulate_without_error() {
    let mut solver = WasmSolver::new();
    solver.set_logic("QF_LIA");
    solver.declare_const("x", "Int").unwrap();
    solver.declare_const("y", "Int").unwrap();
    solver.assert_formula("(>= x 0)").unwrap();
    solver.assert_formula("(>= y 0)").unwrap();
    solver.maximize("x").unwrap();
    solver.maximize("y").unwrap();
    solver.minimize("(+ x y)").unwrap();
}
