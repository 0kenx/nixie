//! `tests`: tests for `drat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_drat_proof_add() {
    let mut proof = DratProof::new();
    proof.add_clause(vec![1, 2, -3]);
    proof.add_clause(vec![4]);
    proof.add_clause(vec![]); // Empty clause (contradiction)

    let output = proof.to_string();
    assert!(output.contains("1 2 -3 0"));
    assert!(output.contains("4 0"));
    assert!(output.contains("0")); // Empty clause
}

#[test]
fn test_drat_proof_delete() {
    let mut proof = DratProof::new();
    proof.add_clause(vec![1, 2]);
    proof.delete_clause(vec![1, 2]);

    let output = proof.to_string();
    assert!(output.contains("1 2 0"));
    assert!(output.contains("d 1 2 0"));
}

#[test]
fn test_drat_proof_binary() {
    let mut proof = DratProof::binary();
    proof.add_clause(vec![1, -2]);
    proof.delete_clause(vec![3]);

    let mut buf = Vec::new();
    proof
        .write(&mut buf)
        .expect("test operation should succeed");

    // Check binary format starts with 'a' and 'd'
    assert_eq!(buf[0], b'a');
    // Find the 'd' for deletion
    assert!(buf.contains(&b'd'));
}

#[test]
fn test_drat_proof_clear() {
    let mut proof = DratProof::new();
    proof.add_clause(vec![1, 2]);
    assert!(!proof.is_empty());

    proof.clear();
    assert!(proof.is_empty());
}

#[test]
fn test_drat_lit_encoding() {
    let proof = DratProof::new();
    let mut buf = Vec::new();

    // Test encoding of small positive literal
    proof
        .write_lit_binary(&mut buf, 1)
        .expect("test operation should succeed");
    assert_eq!(buf, vec![2]); // 1 << 1 = 2

    buf.clear();
    proof
        .write_lit_binary(&mut buf, -1)
        .expect("test operation should succeed");
    assert_eq!(buf, vec![3]); // (1 << 1) | 1 = 3

    buf.clear();
    proof
        .write_lit_binary(&mut buf, 0)
        .expect("test operation should succeed");
    assert_eq!(buf, vec![0]); // Terminator

    buf.clear();
    proof
        .write_lit_binary(&mut buf, 64)
        .expect("test operation should succeed");
    // 64 << 1 = 128, needs 2 bytes: 0x80 | 0, 0x01
    assert_eq!(buf, vec![0x80, 0x01]);
}

#[test]
fn test_drat_proof_steps() {
    let mut proof = DratProof::new();
    proof.add_clause(vec![1, 2]);
    proof.delete_clause(vec![1]);
    proof.add_clause(vec![-3]);

    assert_eq!(proof.len(), 3);
    assert_eq!(proof.steps()[0], DratStep::Add(vec![1, 2]));
    assert_eq!(proof.steps()[1], DratStep::Delete(vec![1]));
    assert_eq!(proof.steps()[2], DratStep::Add(vec![-3]));
}
