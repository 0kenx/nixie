//! `tests`: tests for `gate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_gate_detector_creation() {
    let detector = GateDetector::new();
    assert_eq!(detector.stats().and_gates, 0);
}

#[test]
fn test_build_definitions() {
    let mut detector = GateDetector::new();
    let mut db = ClauseDatabase::new();

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));

    db.add_original(vec![a, b]);
    detector.build_definitions(&db);

    assert!(detector.definitions.contains_key(&a));
    assert!(detector.definitions.contains_key(&b));
}

#[test]
fn test_detect_and_gate() {
    let mut detector = GateDetector::new();
    let mut db = ClauseDatabase::new();

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let out = Lit::pos(Var::new(2));

    // Encode: out = a ∧ b
    // CNF: (~a ∨ ~b ∨ out) ∧ (a ∨ ~out) ∧ (b ∨ ~out)
    db.add_original(vec![!a, !b, out]);
    db.add_original(vec![a, !out]);
    db.add_original(vec![b, !out]);

    detector.detect_all(&db);

    assert!(detector.is_gate_output(out));
    if let Some(GateType::And { inputs, .. }) = detector.get_gate(out) {
        assert_eq!(inputs.len(), 2);
        assert!(inputs.contains(&a));
        assert!(inputs.contains(&b));
    } else {
        panic!("Expected AND gate");
    }
}

#[test]
fn test_detect_or_gate() {
    let mut detector = GateDetector::new();
    let mut db = ClauseDatabase::new();

    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let out = Lit::pos(Var::new(2));

    // Encode: out = a ∨ b
    // CNF: (a ∨ b ∨ ~out) ∧ (~a ∨ out) ∧ (~b ∨ out)
    db.add_original(vec![a, b, !out]);
    db.add_original(vec![!a, out]);
    db.add_original(vec![!b, out]);

    detector.detect_all(&db);

    assert!(detector.is_gate_output(out));
    if let Some(GateType::Or { inputs, .. }) = detector.get_gate(out) {
        assert_eq!(inputs.len(), 2);
        assert!(inputs.contains(&a));
        assert!(inputs.contains(&b));
    } else {
        panic!("Expected OR gate");
    }
}

#[test]
fn test_gate_type_output() {
    let a = Lit::pos(Var::new(0));
    let b = Lit::pos(Var::new(1));
    let out = Lit::pos(Var::new(2));

    let gate = GateType::And {
        output: out,
        inputs: vec![a, b],
    };

    assert_eq!(gate.output(), out);
    let inputs = gate.inputs();
    assert_eq!(inputs.len(), 2);
}

#[test]
fn test_clear() {
    let mut detector = GateDetector::new();
    let mut db = ClauseDatabase::new();

    db.add_original(vec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);
    detector.build_definitions(&db);

    assert!(!detector.definitions.is_empty());

    detector.clear();
    assert!(detector.definitions.is_empty());
    assert!(detector.gates.is_empty());
}
