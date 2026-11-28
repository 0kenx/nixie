//! `tests`: tests for `aig_builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_sat::SolverResult;

#[test]
fn test_aig_builder_basic() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);

    builder.new_bv(a, 4, "a");
    builder.new_bv(b, 4, "b");

    builder.assert_eq(a, b);

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_and() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    builder.new_bv(a, 4, "a");
    builder.new_bv(b, 4, "b");

    builder.bv_and(c, a, b, "c");

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_const() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);

    builder.assert_const(a, 5, 4); // a = 0b0101

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_stats() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    builder.new_bv(a, 4, "a");
    builder.new_bv(b, 4, "b");
    builder.bv_and(c, a, b, "c");

    let stats = builder.stats();
    assert_eq!(stats.num_inputs, 8); // 4 bits for a, 4 bits for b
    assert!(stats.num_and_gates >= 4); // At least 4 AND gates (one per bit)
}

#[test]
fn test_aig_builder_add() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    builder.assert_const(a, 3, 4); // a = 3
    builder.assert_const(b, 5, 4); // b = 5
    builder.bv_add(c, a, b, "c"); // c = a + b = 8

    // Assert c = 8
    builder.assert_const(TermId::new(4), 8, 4);
    builder.assert_eq(c, TermId::new(4));

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_sub() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let c = TermId::new(3);

    builder.assert_const(a, 7, 4); // a = 7
    builder.assert_const(b, 3, 4); // b = 3
    builder.bv_sub(c, a, b, "c"); // c = a - b = 4

    // Assert c = 4
    builder.assert_const(TermId::new(4), 4, 4);
    builder.assert_eq(c, TermId::new(4));

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_neg() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);

    builder.assert_const(a, 5, 4); // a = 5
    builder.bv_neg(b, a, "b"); // b = -5 = 11 in 4-bit unsigned

    // Assert b = 11
    builder.assert_const(TermId::new(3), 11, 4);
    builder.assert_eq(b, TermId::new(3));

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_ult() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);

    builder.assert_const(a, 3, 4); // a = 3
    builder.assert_const(b, 5, 4); // b = 5
    builder.assert_ult(a, b); // assert a < b (should be SAT)

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_ult_false() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);

    builder.assert_const(a, 7, 4); // a = 7
    builder.assert_const(b, 3, 4); // b = 3
    builder.assert_ult(a, b); // assert a < b (should be UNSAT since 7 >= 3)

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Unsat));
}

#[test]
fn test_aig_builder_neq() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);

    builder.assert_const(a, 3, 4); // a = 3
    builder.assert_const(b, 5, 4); // b = 5
    builder.assert_neq(a, b); // assert a != b (should be SAT)

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_builder_neq_false() {
    let mut builder = AigBvBuilder::new();
    let a = TermId::new(1);
    let b = TermId::new(2);

    builder.assert_const(a, 5, 4); // a = 5
    builder.assert_const(b, 5, 4); // b = 5
    builder.assert_neq(a, b); // assert a != b (should be UNSAT since a == b)

    let mut sat = SatSolver::new();
    builder.to_cnf(&mut sat);

    let result = sat.solve();
    assert!(matches!(result, SolverResult::Unsat));
}
