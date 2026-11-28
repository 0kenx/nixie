//! `tests`: tests for `bv1_blast`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tactic_creation() {
    let tactic = Bv1BlastTactic::new();
    assert_eq!(tactic.stats().bitvectors_blasted, 0);
}

#[test]
fn test_blast_constant() {
    let mut tactic = Bv1BlastTactic::new();

    // Blast constant 5 (0b101) as 3-bit vector
    let bits = tactic.blast_constant(5, 3);

    assert_eq!(bits.len(), 3);
    assert_eq!(tactic.stats().bits_generated, 3);
}

#[test]
fn test_fresh_var() {
    let mut tactic = Bv1BlastTactic::new();

    let v1 = tactic.fresh_var();
    let v2 = tactic.fresh_var();

    assert_ne!(v1.var, v2.var);
}

#[test]
fn test_blast_add() {
    let mut tactic = Bv1BlastTactic::new();

    let a = tactic.blast_constant(3, 4); // 0011
    let b = tactic.blast_constant(5, 4); // 0101

    let result = tactic.blast_add(&a, &b); // Should be 1000 (8)

    assert_eq!(result.len(), 4);
}

#[test]
fn test_blast_extract() {
    let mut tactic = Bv1BlastTactic::new();

    let a = tactic.blast_constant(0b11010110, 8);

    // Extract bits [5:2] = 0b1001
    let extracted = tactic.blast_extract(&a, 5, 2);

    assert_eq!(extracted.len(), 4);
}

#[test]
fn test_blast_shl() {
    let mut tactic = Bv1BlastTactic::new();

    let a = tactic.blast_constant(0b0011, 4);

    // Shift left by 1: 0b0011 << 1 = 0b0110
    let shifted = tactic.blast_shl(&a, 1);

    assert_eq!(shifted.len(), 4);
}
