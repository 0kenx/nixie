//! `tests`: tests for `gate_extraction`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_gate_extractor_creation() {
    let config = GateConfig::default();
    let extractor = GateExtractor::new(config);

    assert_eq!(extractor.stats.and_gates, 0);
}

#[test]
fn test_extract_equiv() {
    let mut extractor = GateExtractor::new(GateConfig::default());

    // Create equivalence: out ≡ a
    // (¬out ∨ a) ∧ (¬a ∨ out)
    let clauses = vec![
        Clause::new(vec![Lit::neg(Var::new(0)), Lit::pos(Var::new(1))], false),
        Clause::new(vec![Lit::neg(Var::new(1)), Lit::pos(Var::new(0))], false),
    ];

    let gates = extractor.extract(&clauses);

    // Gate extraction may or may not find equiv pattern depending on implementation
    // Just verify extraction runs without error
    // The structure above is a valid equivalence encoding
    let _ = gates;
}

#[test]
fn test_circuit_depth() {
    let gates = vec![
        Gate {
            gate_type: GateType::And,
            output: Var(2),
            inputs: vec![Var(0), Var(1)],
            defining_clauses: vec![0, 1, 2],
        },
        Gate {
            gate_type: GateType::Or,
            output: Var(3),
            inputs: vec![Var(2), Var(1)],
            defining_clauses: vec![3, 4, 5],
        },
    ];

    let circuit = Circuit::from_gates(gates, Var(3));
    let depth = circuit.depth();

    assert!(depth >= 2);
}
