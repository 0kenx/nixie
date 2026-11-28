//! `tests`: tests for `aig`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_aig_constants() {
    let circuit = AigCircuit::new();
    let false_edge = circuit.false_edge();
    let true_edge = circuit.true_edge();

    assert!(!false_edge.is_inverted());
    assert!(true_edge.is_inverted());
    assert_eq!(false_edge.not(), true_edge);
    assert_eq!(true_edge.not(), false_edge);
}

#[test]
fn test_aig_input() {
    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());

    assert!(!x.is_inverted());
    assert_eq!(circuit.num_inputs(), 1);
}

#[test]
fn test_aig_and_gate() {
    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());
    let y = circuit.new_input("y".to_string());

    let z = circuit.and(x, y);
    assert_eq!(circuit.num_and_gates(), 1);

    // Same AND should reuse existing node
    let z2 = circuit.and(x, y);
    assert_eq!(z, z2);
    assert_eq!(circuit.num_and_gates(), 1);
}

#[test]
fn test_aig_constant_propagation() {
    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());

    // x AND 0 = 0
    let result = circuit.and(x, circuit.false_edge());
    assert_eq!(result, circuit.false_edge());

    // x AND 1 = x
    let result = circuit.and(x, circuit.true_edge());
    assert_eq!(result, x);

    // x AND x = x
    let result = circuit.and(x, x);
    assert_eq!(result, x);

    // x AND ~x = 0
    let not_x = circuit.not(x);
    let result = circuit.and(x, not_x);
    assert_eq!(result, circuit.false_edge());
}

#[test]
fn test_aig_or_gate() {
    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());
    let y = circuit.new_input("y".to_string());

    let _z = circuit.or(x, y);
    // OR is implemented as NOT(NOT(x) AND NOT(y))
    // Should create one AND gate
    assert!(circuit.num_and_gates() >= 1);
}

#[test]
fn test_aig_xor_gate() {
    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());
    let y = circuit.new_input("y".to_string());

    let _z = circuit.xor(x, y);
    // XOR requires multiple AND gates
    assert!(circuit.num_and_gates() >= 2);
}

#[test]
fn test_aig_mux() {
    let mut circuit = AigCircuit::new();
    let sel = circuit.new_input("sel".to_string());
    let t = circuit.new_input("t".to_string());
    let f = circuit.new_input("f".to_string());

    let result = circuit.mux(sel, t, f);
    circuit.add_output(result);

    assert_eq!(circuit.outputs().len(), 1);
    assert!(circuit.num_and_gates() >= 2);
}

#[test]
fn test_aig_structural_hashing() {
    let mut circuit = AigCircuit::new();
    let a = circuit.new_input("a".to_string());
    let b = circuit.new_input("b".to_string());
    let c = circuit.new_input("c".to_string());

    // (a AND b) should be same as (b AND a) due to normalization
    let ab1 = circuit.and(a, b);
    let ba1 = circuit.and(b, a);
    assert_eq!(ab1, ba1);
    assert_eq!(circuit.num_and_gates(), 1);

    // Creating another identical AND gate should reuse
    let ab2 = circuit.and(a, b);
    assert_eq!(ab1, ab2);
    assert_eq!(circuit.num_and_gates(), 1);

    // Different AND gate
    let _ac = circuit.and(a, c);
    assert_eq!(circuit.num_and_gates(), 2);
}

#[test]
fn test_aig_stats() {
    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());
    let y = circuit.new_input("y".to_string());

    let z = circuit.and(x, y);
    circuit.add_output(z);

    let stats = circuit.stats();
    assert_eq!(stats.num_inputs, 2);
    assert_eq!(stats.num_and_gates, 1);
    assert_eq!(stats.num_outputs, 1);
}

#[test]
fn test_aig_to_cnf() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());
    let y = circuit.new_input("y".to_string());

    // z = x AND y
    let z = circuit.and(x, y);
    circuit.add_output(z);

    // Convert to CNF
    let mut sat = SatSolver::new();
    let _node_to_var = circuit.to_cnf(&mut sat);

    // Should be satisfiable (x=1, y=1, z=1)
    let result = sat.solve();
    assert!(matches!(result, SolverResult::Sat));
}

#[test]
fn test_aig_to_cnf_unsat() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();
    let x = circuit.new_input("x".to_string());

    // Create contradiction: x AND ~x
    let not_x = circuit.not(x);
    let contradiction = circuit.and(x, not_x);
    circuit.add_output(contradiction);

    // Convert to CNF
    let mut sat = SatSolver::new();
    let _node_to_var = circuit.to_cnf(&mut sat);

    // Should be unsatisfiable
    let result = sat.solve();
    assert!(matches!(result, SolverResult::Unsat));
}

#[test]
fn test_aig_complex_circuit() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();
    let a = circuit.new_input("a".to_string());
    let b = circuit.new_input("b".to_string());
    let c = circuit.new_input("c".to_string());

    // (a XOR b) AND c
    let a_xor_b = circuit.xor(a, b);
    let result = circuit.and(a_xor_b, c);
    circuit.add_output(result);

    // Convert to CNF
    let mut sat = SatSolver::new();
    let _node_to_var = circuit.to_cnf(&mut sat);

    // Should be satisfiable
    let sat_result = sat.solve();
    assert!(matches!(sat_result, SolverResult::Sat));
}

#[test]
fn test_aig_half_adder() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();
    let a = circuit.new_input("a".to_string());
    let b = circuit.new_input("b".to_string());

    let (sum, carry) = circuit.half_adder(a, b);

    // Test case: a=0, b=0 => sum=0, carry=0
    let false_edge = circuit.false_edge();

    let check_a = circuit.iff(a, false_edge);
    let check_b = circuit.iff(b, false_edge);
    let check_sum = circuit.iff(sum, false_edge);
    let check_carry = circuit.iff(carry, false_edge);

    circuit.add_output(check_a);
    circuit.add_output(check_b);
    circuit.add_output(check_sum);
    circuit.add_output(check_carry);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    assert!(matches!(sat.solve(), SolverResult::Sat));
}

#[test]
fn test_aig_full_adder() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();
    let a = circuit.new_input("a".to_string());
    let b = circuit.new_input("b".to_string());
    let cin = circuit.new_input("cin".to_string());

    let (sum, cout) = circuit.full_adder(a, b, cin);

    // Test case: a=1, b=1, cin=1 => sum=1, cout=1
    circuit.add_output(a);
    circuit.add_output(b);
    circuit.add_output(cin);
    circuit.add_output(sum);
    circuit.add_output(cout);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    assert!(matches!(sat.solve(), SolverResult::Sat));
}

#[test]
fn test_aig_ripple_carry_adder() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();

    // Create 3-bit inputs: a=5 (0b101), b=3 (0b011)
    let a = circuit.constant_bitvector(5, 3);
    let b = circuit.constant_bitvector(3, 3);

    // Expected result: 5 + 3 = 8 (0b1000), but only 3 bits so 0 (0b000)
    let result = circuit.ripple_carry_adder(&a, &b);

    // Result should be 0b000 (overflow)
    let false_edge = circuit.false_edge();
    let checks: Vec<_> = result
        .iter()
        .map(|&bit| circuit.iff(bit, false_edge))
        .collect();

    for check in checks {
        circuit.add_output(check);
    }

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    assert!(matches!(sat.solve(), SolverResult::Sat));
}

#[test]
fn test_aig_unsigned_less_than() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();

    // Test: 3 < 5 should be true
    let a = circuit.constant_bitvector(3, 4); // 0b0011
    let b = circuit.constant_bitvector(5, 4); // 0b0101

    let lt = circuit.unsigned_less_than(&a, &b);
    circuit.add_output(lt);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    assert!(matches!(sat.solve(), SolverResult::Sat));
}

#[test]
fn test_aig_unsigned_less_than_false() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();

    // Test: 5 < 3 should be false
    let a = circuit.constant_bitvector(5, 4);
    let b = circuit.constant_bitvector(3, 4);

    let lt = circuit.unsigned_less_than(&a, &b);
    circuit.add_output(lt);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    // Should be unsat since we're asserting 5 < 3
    assert!(matches!(sat.solve(), SolverResult::Unsat));
}

#[test]
fn test_aig_equal() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();

    // Test: 7 == 7 should be true
    let a = circuit.constant_bitvector(7, 4);
    let b = circuit.constant_bitvector(7, 4);

    let eq = circuit.equal(&a, &b);
    circuit.add_output(eq);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    assert!(matches!(sat.solve(), SolverResult::Sat));
}

#[test]
fn test_aig_not_equal() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();

    // Test: 3 == 5 should be false
    let a = circuit.constant_bitvector(3, 4);
    let b = circuit.constant_bitvector(5, 4);

    let eq = circuit.equal(&a, &b);
    circuit.add_output(eq);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    // Should be unsat since we're asserting 3 == 5
    assert!(matches!(sat.solve(), SolverResult::Unsat));
}

#[test]
fn test_aig_negate_bitvector() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();

    // Test: -5 in 4-bit two's complement = 11 (0b1011)
    let a = circuit.constant_bitvector(5, 4); // 0b0101
    let neg_a = circuit.negate_bitvector(&a);

    // Expected: -5 = 0b1011 = 11 in unsigned
    let expected = circuit.constant_bitvector(11, 4);

    let eq = circuit.equal(&neg_a, &expected);
    circuit.add_output(eq);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    assert!(matches!(sat.solve(), SolverResult::Sat));
}

#[test]
fn test_aig_constant_bitvector() {
    use nixie_sat::{Solver as SatSolver, SolverResult};

    let mut circuit = AigCircuit::new();

    let bv = circuit.constant_bitvector(0b1010, 4);
    assert_eq!(bv.len(), 4);

    // Verify bits: LSB first
    let false_edge = circuit.false_edge();
    let true_edge = circuit.true_edge();

    let check0 = circuit.iff(bv[0], false_edge); // bit 0 = 0
    let check1 = circuit.iff(bv[1], true_edge); // bit 1 = 1
    let check2 = circuit.iff(bv[2], false_edge); // bit 2 = 0
    let check3 = circuit.iff(bv[3], true_edge); // bit 3 = 1

    circuit.add_output(check0);
    circuit.add_output(check1);
    circuit.add_output(check2);
    circuit.add_output(check3);

    let mut sat = SatSolver::new();
    circuit.to_cnf(&mut sat);

    assert!(matches!(sat.solve(), SolverResult::Sat));
}
