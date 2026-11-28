//! `tests`: tests for `solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::types::AtomKind;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

#[test]
fn test_solver_new() {
    let solver = NlsatSolver::new();
    assert_eq!(solver.num_clauses(), 0);
    assert_eq!(solver.num_atoms(), 0);
}

#[test]
fn test_solver_new_vars() {
    let mut solver = NlsatSolver::new();

    let b1 = solver.new_bool_var();
    let b2 = solver.new_bool_var();
    assert_eq!(b1, 0);
    assert_eq!(b2, 1);
    assert_eq!(solver.num_bool_vars(), 2);

    let x = solver.new_arith_var();
    let y = solver.new_arith_var();
    assert_eq!(x, 0);
    assert_eq!(y, 1);
    assert_eq!(solver.num_arith_vars(), 2);
}

#[test]
fn test_solver_add_clause() {
    let mut solver = NlsatSolver::new();

    let a = solver.new_bool_var();
    let b = solver.new_bool_var();

    // (a ∨ b)
    let id = solver.add_clause(vec![Literal::positive(a), Literal::positive(b)]);
    assert!(id.is_some());
    assert_eq!(solver.num_clauses(), 1);

    // Unit clause
    let id2 = solver.add_clause(vec![Literal::positive(a)]);
    assert!(id2.is_some());
    assert_eq!(solver.num_clauses(), 2);
}

#[test]
fn test_solver_tautology() {
    let mut solver = NlsatSolver::new();

    let a = solver.new_bool_var();

    // (a ∨ ~a) - tautology
    let id = solver.add_clause(vec![Literal::positive(a), Literal::negative(a)]);
    assert!(id.is_none()); // Tautology should return None
}

#[test]
fn test_solver_simple_sat() {
    let mut solver = NlsatSolver::new();

    let a = solver.new_bool_var();
    let b = solver.new_bool_var();

    // (a ∨ b) ∧ (~a ∨ b)
    solver.add_clause(vec![Literal::positive(a), Literal::positive(b)]);
    solver.add_clause(vec![Literal::negative(a), Literal::positive(b)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    // b should be true
    let model = solver.get_model().expect("SAT result should have a model");
    assert_eq!(model.bool_value(b), Some(true));
}

#[test]
fn test_solver_simple_unsat() {
    let mut solver = NlsatSolver::new();

    let a = solver.new_bool_var();

    // a ∧ ~a
    solver.add_clause(vec![Literal::positive(a)]);
    solver.add_clause(vec![Literal::negative(a)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat);
}

#[test]
fn test_solver_unit_propagation() {
    let mut solver = NlsatSolver::new();

    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let c = solver.new_bool_var();

    // a ∧ (~a ∨ b) ∧ (~b ∨ c)
    solver.add_clause(vec![Literal::positive(a)]);
    solver.add_clause(vec![Literal::negative(a), Literal::positive(b)]);
    solver.add_clause(vec![Literal::negative(b), Literal::positive(c)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model after unit propagation");
    assert_eq!(model.bool_value(a), Some(true));
    assert_eq!(model.bool_value(b), Some(true));
    assert_eq!(model.bool_value(c), Some(true));
}

#[test]
fn test_solver_ineq_atom() {
    let mut solver = NlsatSolver::new();

    // x > 0 where x is variable 0
    let x_var = 0;
    let x = Polynomial::from_var(x_var);
    let atom_id = solver.new_ineq_atom(x, AtomKind::Gt);

    assert_eq!(solver.num_atoms(), 1);
    assert_eq!(solver.num_arith_vars(), 1);

    // Add clause requiring x > 0
    let lit = solver.atom_literal(atom_id, true);
    solver.add_clause(vec![lit]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model for ineq atom");
    let x_val = model
        .arith_value(x_var)
        .expect("model should have arithmetic value for x");
    assert!(x_val.is_positive());
}

#[test]
fn test_solver_linear_constraints() {
    let mut solver = NlsatSolver::new();

    // x > 0 ∧ x - 2 < 0 (i.e., 0 < x < 2)
    let x = Polynomial::from_var(0);

    let gt_atom = solver.new_ineq_atom(x.clone(), AtomKind::Gt);
    let x_minus_2 = Polynomial::sub(&x, &Polynomial::constant(rat(2)));
    let lt_atom = solver.new_ineq_atom(x_minus_2, AtomKind::Lt);

    solver.add_clause(vec![solver.atom_literal(gt_atom, true)]);
    solver.add_clause(vec![solver.atom_literal(lt_atom, true)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model for linear constraints");
    let x_val = model
        .arith_value(0)
        .expect("model should have arithmetic value for x");
    assert!(x_val > &rat(0));
    assert!(x_val < &rat(2));
}

#[test]
fn test_integer_sqrt() {
    assert_eq!(integer_sqrt(&0.into()), Some(0.into()));
    assert_eq!(integer_sqrt(&1.into()), Some(1.into()));
    assert_eq!(integer_sqrt(&4.into()), Some(2.into()));
    assert_eq!(integer_sqrt(&9.into()), Some(3.into()));
    assert_eq!(integer_sqrt(&16.into()), Some(4.into()));
    assert_eq!(integer_sqrt(&100.into()), Some(10.into()));

    // Not perfect squares
    assert_eq!(integer_sqrt(&2.into()), None);
    assert_eq!(integer_sqrt(&3.into()), None);
    assert_eq!(integer_sqrt(&5.into()), None);
}

#[test]
fn test_find_linear_root() {
    let solver = NlsatSolver::new();

    // 2x + 4 = 0  =>  x = -2
    let x = Polynomial::from_var(0);
    let poly = Polynomial::add(&x.scale(&rat(2)), &Polynomial::constant(rat(4)));
    let roots = solver.find_linear_root(&poly);
    assert_eq!(roots, vec![rat(-2)]);
}

#[test]
fn test_find_quadratic_roots() {
    let solver = NlsatSolver::new();

    // x^2 - 4 = 0  =>  x = ±2
    let x = Polynomial::from_var(0);
    let x2 = Polynomial::mul(&x, &x);
    let poly = Polynomial::sub(&x2, &Polynomial::constant(rat(4)));

    let mut roots = solver.find_quadratic_roots(&poly);
    roots.sort();
    assert_eq!(roots, vec![rat(-2), rat(2)]);
}

#[test]
fn test_solver_quadratic_sat() {
    let mut solver = NlsatSolver::new();

    // x^2 - 4 > 0 (satisfied when x < -2 or x > 2)
    let x = Polynomial::from_var(0);
    let x2 = Polynomial::mul(&x, &x);
    let poly = Polynomial::sub(&x2, &Polynomial::constant(rat(4)));

    let atom_id = solver.new_ineq_atom(poly, AtomKind::Gt);
    solver.add_clause(vec![solver.atom_literal(atom_id, true)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model for quadratic constraint");
    let x_val = model
        .arith_value(0)
        .expect("model should have arithmetic value for x in quadratic");
    // Should be either < -2 or > 2
    let x2_minus_4 = x_val * x_val - rat(4);
    assert!(x2_minus_4.is_positive());
}

#[test]
fn test_solver_stats() {
    let mut solver = NlsatSolver::new();

    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let c = solver.new_bool_var();

    // Create a simple problem requiring decisions
    solver.add_clause(vec![Literal::positive(a), Literal::positive(b)]);
    solver.add_clause(vec![Literal::positive(b), Literal::positive(c)]);
    solver.add_clause(vec![Literal::negative(a), Literal::negative(c)]);

    solver.solve();

    // Should have some decisions and propagations
    let stats = solver.stats();
    assert!(stats.decisions > 0 || stats.propagations > 0);
}

#[test]
fn test_solver_unsat_core() {
    let mut solver = NlsatSolver::new();

    // Enable unsat core extraction
    solver.set_unsat_core_extraction(true);

    let a = solver.new_bool_var();

    // Create an unsatisfiable formula: a ∧ ¬a
    let c1 = solver.add_clause(vec![Literal::positive(a)]);
    let c2 = solver.add_clause(vec![Literal::negative(a)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat);

    // Get the unsat core
    let core = solver.get_unsat_core();

    // The core should contain both clauses
    assert!(!core.is_empty());
    assert!(core.contains(&c1.expect("c1 should have a clause id")));
    assert!(core.contains(&c2.expect("c2 should have a clause id")));
}

#[test]
fn test_solver_unsat_core_with_redundancy() {
    let mut solver = NlsatSolver::new();

    // Enable unsat core extraction
    solver.set_unsat_core_extraction(true);

    let a = solver.new_bool_var();
    let b = solver.new_bool_var();

    // Create an unsatisfiable formula with a redundant clause
    // Core: a ∧ ¬a
    // Redundant: (a ∨ b)
    let c1 = solver.add_clause(vec![Literal::positive(a)]);
    let c2 = solver.add_clause(vec![Literal::negative(a)]);
    let _c3 = solver.add_clause(vec![Literal::positive(a), Literal::positive(b)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat);

    // Get the unsat core
    let core = solver.get_unsat_core();

    // The core should contain at least the conflicting clauses
    assert!(!core.is_empty());
    assert!(core.contains(&c1.expect("c1 should have a clause id for redundancy test")));
    assert!(core.contains(&c2.expect("c2 should have a clause id for redundancy test")));
}

#[test]
fn test_solver_cubic_polynomial() {
    let mut solver = NlsatSolver::new();

    // x^3 - x = 0 has roots at -1, 0, 1
    let x = Polynomial::from_var(0);
    let x2 = Polynomial::mul(&x, &x);
    let x3 = Polynomial::mul(&x2, &x);
    let poly = Polynomial::sub(&x3, &x); // x^3 - x

    let atom_id = solver.new_ineq_atom(poly, AtomKind::Eq);
    solver.add_clause(vec![solver.atom_literal(atom_id, true)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model for cubic constraint");
    let x_val = model
        .arith_value(0)
        .expect("model should have arithmetic value for x in cubic");
    // Should be one of -1, 0, 1
    let x3_minus_x = x_val * x_val * x_val - x_val;
    assert_eq!(x3_minus_x, rat(0));
}

#[test]
fn test_solver_multiple_variables_simple() {
    let mut solver = NlsatSolver::new();

    // Simple multi-variable test: x > 0 ∧ y > 0
    let x = Polynomial::from_var(0);
    let y = Polynomial::from_var(1);

    let atom1 = solver.new_ineq_atom(x, AtomKind::Gt);
    let atom2 = solver.new_ineq_atom(y, AtomKind::Gt);

    solver.add_clause(vec![solver.atom_literal(atom1, true)]);
    solver.add_clause(vec![solver.atom_literal(atom2, true)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model for multi-variable test");
    let x_val = model
        .arith_value(0)
        .expect("model should have arithmetic value for x");
    let y_val = model
        .arith_value(1)
        .expect("model should have arithmetic value for y");

    // Both should be positive
    assert!(x_val.is_positive());
    assert!(y_val.is_positive());
}

#[test]
#[ignore] // Complex multi-variable constraints - may be challenging for solver
fn test_solver_circle_and_line() {
    let mut solver = NlsatSolver::new();

    // Circle: x^2 + y^2 = 25 (radius 5)
    // Line: y = x
    let x = Polynomial::from_var(0);
    let y = Polynomial::from_var(1);

    let x2 = Polynomial::mul(&x, &x);
    let y2 = Polynomial::mul(&y, &y);

    // x^2 + y^2 - 25 = 0
    let circle = Polynomial::sub(&Polynomial::add(&x2, &y2), &Polynomial::constant(rat(25)));

    // y - x = 0
    let line = Polynomial::sub(&y, &x);

    let atom1 = solver.new_ineq_atom(circle, AtomKind::Eq);
    let atom2 = solver.new_ineq_atom(line, AtomKind::Eq);

    solver.add_clause(vec![solver.atom_literal(atom1, true)]);
    solver.add_clause(vec![solver.atom_literal(atom2, true)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model for circle and line");
    let x_val = model
        .arith_value(0)
        .expect("model should have arithmetic value for x in circle");
    let y_val = model
        .arith_value(1)
        .expect("model should have arithmetic value for y in circle");

    // Should satisfy y = x
    assert_eq!(x_val, y_val);

    // Should satisfy x^2 + y^2 = 25, i.e., 2x^2 = 25
    let sum_of_squares = x_val.clone() * x_val.clone() + y_val.clone() * y_val.clone();
    assert_eq!(sum_of_squares, rat(25));
}

#[test]
fn test_solver_inequality_chain() {
    let mut solver = NlsatSolver::new();

    // Test: x > 0 ∧ x < 10
    let x = Polynomial::from_var(0);

    // x > 0
    let atom1 = solver.new_ineq_atom(x.clone(), AtomKind::Gt);

    // x - 10 < 0 (i.e., x < 10)
    let x_minus_10 = Polynomial::sub(&x, &Polynomial::constant(rat(10)));
    let atom2 = solver.new_ineq_atom(x_minus_10, AtomKind::Lt);

    solver.add_clause(vec![solver.atom_literal(atom1, true)]);
    solver.add_clause(vec![solver.atom_literal(atom2, true)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    let model = solver
        .get_model()
        .expect("SAT result should have a model for inequality chain");
    let x_val = model
        .arith_value(0)
        .expect("model should have arithmetic value for x in chain");

    // Should be in (0, 10)
    assert!(*x_val > rat(0));
    assert!(*x_val < rat(10));
}

#[test]
fn test_solver_unsatisfiable_bounds() {
    let mut solver = NlsatSolver::new();

    // Test: x > 10 ∧ x < 5 (unsatisfiable)
    let x = Polynomial::from_var(0);

    // x - 10 > 0
    let x_minus_10 = Polynomial::sub(&x, &Polynomial::constant(rat(10)));
    let atom1 = solver.new_ineq_atom(x_minus_10, AtomKind::Gt);

    // x - 5 < 0
    let x_minus_5 = Polynomial::sub(&x, &Polynomial::constant(rat(5)));
    let atom2 = solver.new_ineq_atom(x_minus_5, AtomKind::Lt);

    solver.add_clause(vec![solver.atom_literal(atom1, true)]);
    solver.add_clause(vec![solver.atom_literal(atom2, true)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat);
}
