//! `tests`: tests for `simd`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_simd_compare_empty() {
    let a: &[TermId] = &[];
    let b: &[TermId] = &[];
    assert!(simd_compare_termids(a, b));
}

#[test]
fn test_simd_compare_different_lengths() {
    let a = &[TermId(1), TermId(2)];
    let b = &[TermId(1)];
    assert!(!simd_compare_termids(a, b));
}

#[test]
fn test_simd_compare_small_equal() {
    let a = &[TermId(1), TermId(2), TermId(3)];
    let b = &[TermId(1), TermId(2), TermId(3)];
    assert!(simd_compare_termids(a, b));
}

#[test]
fn test_simd_compare_small_different() {
    let a = &[TermId(1), TermId(2), TermId(3)];
    let b = &[TermId(1), TermId(2), TermId(4)];
    assert!(!simd_compare_termids(a, b));
}

#[test]
fn test_simd_compare_large_equal() {
    let a: Vec<TermId> = (0..100).map(TermId).collect();
    let b: Vec<TermId> = (0..100).map(TermId).collect();
    assert!(simd_compare_termids(&a, &b));
}

#[test]
fn test_simd_compare_large_different() {
    let a: Vec<TermId> = (0..100).map(TermId).collect();
    let mut b: Vec<TermId> = (0..100).map(TermId).collect();
    b[50] = TermId(999);
    assert!(!simd_compare_termids(&a, &b));
}

#[test]
fn test_simd_hash_empty() {
    let ids: &[TermId] = &[];
    let hash = simd_hash_termids(ids, 0);
    assert_eq!(hash, 0);
}

#[test]
fn test_simd_hash_deterministic() {
    let ids = &[TermId(1), TermId(2), TermId(3), TermId(4), TermId(5)];
    let hash1 = simd_hash_termids(ids, 42);
    let hash2 = simd_hash_termids(ids, 42);
    assert_eq!(hash1, hash2);
}

#[test]
fn test_simd_hash_different_inputs() {
    let ids1 = &[TermId(1), TermId(2), TermId(3)];
    let ids2 = &[TermId(1), TermId(2), TermId(4)];
    let hash1 = simd_hash_termids(ids1, 0);
    let hash2 = simd_hash_termids(ids2, 0);
    assert_ne!(hash1, hash2);
}

#[test]
fn test_simd_all_equal_empty() {
    let ids: &[TermId] = &[];
    assert!(simd_all_equal(ids, TermId(1)));
}

#[test]
fn test_simd_all_equal_small_true() {
    let ids = &[TermId(5), TermId(5), TermId(5)];
    assert!(simd_all_equal(ids, TermId(5)));
}

#[test]
fn test_simd_all_equal_small_false() {
    let ids = &[TermId(5), TermId(5), TermId(6)];
    assert!(!simd_all_equal(ids, TermId(5)));
}

#[test]
fn test_simd_all_equal_large_true() {
    let ids: Vec<TermId> = vec![TermId(42); 100];
    assert!(simd_all_equal(&ids, TermId(42)));
}

#[test]
fn test_simd_all_equal_large_false() {
    let mut ids: Vec<TermId> = vec![TermId(42); 100];
    ids[75] = TermId(99);
    assert!(!simd_all_equal(&ids, TermId(42)));
}

#[test]
fn test_simd_contains_empty() {
    let ids: &[TermId] = &[];
    assert!(!simd_contains(ids, TermId(1)));
}

#[test]
fn test_simd_contains_small_found() {
    let ids = &[TermId(1), TermId(2), TermId(3)];
    assert!(simd_contains(ids, TermId(2)));
}

#[test]
fn test_simd_contains_small_not_found() {
    let ids = &[TermId(1), TermId(2), TermId(3)];
    assert!(!simd_contains(ids, TermId(5)));
}

#[test]
fn test_simd_contains_large_found() {
    let ids: Vec<TermId> = (0..100).map(TermId).collect();
    assert!(simd_contains(&ids, TermId(42)));
}

#[test]
fn test_simd_contains_large_not_found() {
    let ids: Vec<TermId> = (0..100).map(TermId).collect();
    assert!(!simd_contains(&ids, TermId(200)));
}

#[test]
fn test_simd_compare_edge_cases() {
    // Test with exactly 4 elements (one SIMD chunk)
    let a = &[TermId(1), TermId(2), TermId(3), TermId(4)];
    let b = &[TermId(1), TermId(2), TermId(3), TermId(4)];
    assert!(simd_compare_termids(a, b));

    // Test with 5 elements (one SIMD chunk + 1 remainder)
    let a = &[TermId(1), TermId(2), TermId(3), TermId(4), TermId(5)];
    let b = &[TermId(1), TermId(2), TermId(3), TermId(4), TermId(5)];
    assert!(simd_compare_termids(a, b));

    // Test with 8 elements (two SIMD chunks)
    let a: Vec<TermId> = (1..=8).map(TermId).collect();
    let b: Vec<TermId> = (1..=8).map(TermId).collect();
    assert!(simd_compare_termids(&a, &b));
}
