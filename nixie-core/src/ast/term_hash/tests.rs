//! `tests`: tests for `term_hash`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::term::{TermId, TermKind};
use core::hash::Hash;
use smallvec::smallvec;

fn hash_one<T: Hash>(value: &T) -> u64 {
    let mut h = TermKindHasher::new();
    value.hash(&mut h);
    h.finish()
}

#[test]
fn test_different_discriminants_differ() {
    let h1 = hash_one(&TermKind::True);
    let h2 = hash_one(&TermKind::False);
    assert_ne!(h1, h2, "True and False should hash differently");
}

#[test]
fn test_same_kind_same_hash() {
    let h1 = hash_one(&TermKind::True);
    let h2 = hash_one(&TermKind::True);
    assert_eq!(h1, h2, "identical TermKind must produce identical hash");
}

#[test]
fn test_not_different_children() {
    let h1 = hash_one(&TermKind::Not(TermId(0)));
    let h2 = hash_one(&TermKind::Not(TermId(1)));
    assert_ne!(h1, h2, "Not(0) and Not(1) should hash differently");
}

#[test]
fn test_and_order_matters() {
    let h1 = hash_one(&TermKind::And(smallvec![TermId(0), TermId(1)]));
    let h2 = hash_one(&TermKind::And(smallvec![TermId(1), TermId(0)]));
    // Different ordering should yield different hashes
    assert_ne!(h1, h2);
}

#[test]
fn test_build_hasher() {
    let bh = BuildTermKindHasher;
    let mut h = bh.build_hasher();
    h.write_u64(42);
    let v = h.finish();
    assert_ne!(v, 0);
}

#[test]
fn test_collision_resistance_u32_sequence() {
    // Hash a range of small TermIds and check uniqueness
    let hashes: Vec<u64> = (0..256u32)
        .map(|i| hash_one(&TermKind::Not(TermId(i))))
        .collect();
    let unique: std::collections::HashSet<u64> = hashes.iter().copied().collect();
    // All 256 should be unique
    assert_eq!(
        unique.len(),
        256,
        "expected 256 unique hashes, got {}",
        unique.len()
    );
}

#[test]
fn test_term_hash_map_insert_lookup() {
    let mut map: TermHashMap<TermKind, TermId> = TermHashMap::default();
    let kind = TermKind::Not(TermId(42));
    map.insert(kind.clone(), TermId(100));
    assert_eq!(map.get(&kind), Some(&TermId(100)));
}

#[test]
fn test_hasher_write_bytes() {
    let mut h = TermKindHasher::new();
    h.write(b"hello world, this is a test string");
    let v = h.finish();
    assert_ne!(v, 0);
}
