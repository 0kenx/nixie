//! `initialization_tests`: tests for `memory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn poisoned_arena() -> ClauseArena {
    let mut arena = ClauseArena::new(1024);
    for word in arena.buffer.spare_capacity_mut() {
        word.write(0xa5a5_a5a5_a5a5_a5a5);
    }
    arena
}

fn assert_zero_padding(arena: &ClauseArena, offset: usize, len: usize) {
    let bytes: Vec<_> = arena.buffer.iter().flat_map(|w| w.to_ne_bytes()).collect();
    let payload_end = offset + HEADER_BYTES + len * core::mem::size_of::<Lit>();
    let slot_end = offset + slot_size(len);
    assert!(
        bytes[payload_end..slot_end].iter().all(|&b| b == 0),
        "slot padding was not initialized: {:?}",
        &bytes[payload_end..slot_end]
    );
}

#[test]
fn arena_alloc_initializes_padding_before_exposing_u64_elements() {
    let mut arena = poisoned_arena();
    for len in 1..=12 {
        let lits: Vec<_> = (0..len).map(|v| Lit::from_code(2 * v as u32)).collect();
        let r = arena.alloc(&lits, false);
        assert_zero_padding(&arena, r.byte_offset(), len);
        let clone = arena.clone();
        assert_eq!(clone.get(r).unwrap().lits, lits);
    }
}

#[test]
fn arena_compact_initializes_new_tombstone_padding() {
    let mut arena = poisoned_arena();
    let summary = arena.compact(&mut []);
    assert_eq!(summary.live, 0);
    assert_zero_padding(&arena, 0, 0);
    assert_eq!(arena.clone().buffer, arena.buffer);
}

#[test]
fn allocation_extent_rejects_overflow_and_reserves_tombstone() {
    let last_end = MAX_ARENA_BYTES - slot_size(0);
    let start = last_end - slot_size(2);
    assert_eq!(allocation_extent(start, 2).unwrap().1, last_end);
    assert!(allocation_extent(start + ALIGN, 2).is_none());
    assert!(allocation_extent(usize::MAX, 1).is_none());
    assert!(allocation_extent(0, usize::MAX).is_none());
    assert!(allocation_extent(0, u32::MAX as usize).is_none());
    for start in 1..ALIGN {
        assert!(allocation_extent(start, 1).is_none());
    }
    assert!(ClauseRef::from_byte_offset(MAX_ARENA_BYTES - ALIGN).is_none());
    assert!(ClauseRef::from_byte_offset(u32::MAX as usize).is_none());
}

#[test]
fn exhausted_allocation_panics_before_mutation() {
    let mut arena = poisoned_arena();
    // Exercise the actual release guard without allocating four GiB.
    arena.pos = MAX_ARENA_BYTES;
    let before = arena.clone();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        arena.alloc(&[Lit::from_code(0)], false);
    }));
    assert!(result.is_err());
    assert_eq!(arena.pos, before.pos);
    assert_eq!(arena.buffer, before.buffer);
    assert_eq!(arena.num_clauses, before.num_clauses);
}

#[test]
fn invalid_compaction_panics_before_rewriting_any_ref() {
    let mut arena = poisoned_arena();
    let r = arena.alloc(&[Lit::from_code(0), Lit::from_code(2)], true);
    for mut refs in [vec![r, ClauseRef::NULL], vec![r, r]] {
        let before_refs = refs.clone();
        let before = arena.clone();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            arena.compact(&mut refs);
        }));
        assert!(result.is_err());
        assert_eq!(refs, before_refs);
        assert_eq!(arena.buffer, before.buffer);
        assert_eq!(arena.pos, before.pos);
    }
}

#[test]
fn growth_shrink_compaction_and_clone_preserve_clause_contents() {
    let mut arena = poisoned_arena();
    let mut refs = Vec::new();
    let mut expected = Vec::new();
    for i in 0..256 {
        let lits: Vec<_> = (0..(i % 12 + 1))
            .map(|v| Lit::from_code(2 * (v + i)))
            .collect();
        let r = arena.alloc(&lits, i % 2 == 0);
        assert_zero_padding(&arena, r.byte_offset(), lits.len());
        arena.set_lbd(r, 7);
        arena.add_activity(r, i as f32 + 0.25);
        arena.bump_usage(r);
        refs.push(r);
        expected.push(lits);
    }
    for (i, &r) in refs.iter().enumerate() {
        if i % 3 == 0 {
            arena.delete(r);
        } else {
            let new_len = 1 + i % expected[i].len();
            expected[i].truncate(new_len);
            assert!(arena.shrink(r, &expected[i]));
        }
    }
    for _ in 0..3 {
        let summary = arena.compact(&mut refs);
        assert_zero_padding(&arena, summary.tombstone_offset as usize, 0);
        let clone = arena.clone();
        assert_eq!(clone.buffer, arena.buffer);
        for (i, &r) in refs.iter().enumerate() {
            let clause = clone.get(r).unwrap();
            if i % 3 == 0 {
                assert!(clause.deleted);
            } else {
                assert_eq!(clause.lits, expected[i]);
                assert_eq!(clause.learned, i % 2 == 0);
                assert_eq!(clause.activity.to_bits(), (i as f32 + 0.25).to_bits());
                assert_eq!(clause.usage_count, 1);
                assert_eq!(clause.lbd, 7.min((expected[i].len() - 1) as u32));
            }
        }
    }
}
