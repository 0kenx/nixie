//! `tests`: tests for `memory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn borrowed_propagation_clause_identity_survives_mutation_and_relocation() {
    let mut arena = ClauseArena::new(0);
    let mut refs = Vec::new();
    let mut expected = Vec::new();
    for len in [2, 3, 5, 64] {
        let lits: Vec<_> = (0..len).map(Lit::from_code).collect();
        refs.push(arena.alloc(&lits, false));
        expected.push(lits);
    }
    {
        let mut view = arena.propagation();
        assert!(view.live_clause(ClauseRef::NULL).is_none());
        for (id, (&r, literals)) in refs.iter().zip(&mut expected).enumerate() {
            let mut live = view.live_clause(r).expect("live allocated clause");
            assert_eq!(live.reason(), ClauseId::new(id as u32));
            // Keep the identity reference live across payload writes.
            // The two ranges share a u64 allocation word but no bytes.
            let LivePropagationClause {
                lits,
                identity,
                searched,
            } = &mut live;
            assert_eq!(**searched, 2);
            lits.reverse();
            literals.reverse();
            assert_eq!(**identity, id as u32);
            assert_eq!(*lits, literals.as_slice());
            assert_eq!(live.reason(), ClauseId::new(id as u32));
        }
    }
    arena.delete(refs[0]);
    expected[2].truncate(3);
    assert!(arena.shrink(refs[2], &expected[2]));
    let before = refs.clone();
    arena.compact(&mut refs);
    assert_ne!(refs[1], before[1], "the live clause was relocated");
    // Compaction shrinks the allocation; growth happens before reborrow.
    let extra: Vec<_> = (0..512).map(Lit::from_code).collect();
    refs.push(arena.alloc(&extra, true));
    expected.push(extra);
    {
        let mut view = arena.propagation();
        assert!(view.live_clause(refs[0]).is_none(), "deleted tombstone");
        for (id, (&r, literals)) in refs.iter().zip(&expected).enumerate().skip(1) {
            let mut live = view.live_clause(r).expect("relocated live clause");
            assert_eq!(live.lits(), literals.as_slice());
            assert_eq!(live.reason(), ClauseId::new(id as u32));
        }
    }
    for &r in &refs {
        arena.delete(r);
    }
    arena.compact(&mut refs);
    let mut view = arena.propagation();
    assert!(refs.iter().all(|&r| view.live_clause(r).is_none()));
}
use crate::literal::Var;

fn l(v: u32) -> Lit {
    Lit::pos(Var::new(v))
}

#[test]
fn alloc_then_read_roundtrip() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1), l(2)], false);
    let v = a.get(r).expect("clause readable");
    assert_eq!(v.lits, &[l(0), l(1), l(2)]);
    assert!(!v.learned);
    assert!(!v.deleted);
    assert_eq!(v.tier, ClauseTier::Local);
    assert_eq!(v.usage_count, 0);
}

#[test]
fn refs_are_stable_across_more_allocs() {
    let mut a = ClauseArena::new(0);
    let r1 = a.alloc(&[l(0)], true);
    let r2 = a.alloc(&[l(1), l(2), l(3), l(4)], true);
    let r3 = a.alloc(&[l(5), l(6)], false);
    assert_ne!(r1, r2);
    assert_ne!(r2, r3);
    // Append-only: earlier refs still read their own clauses.
    assert_eq!(a.get(r1).expect("r1").lits, &[l(0)]);
    assert!(!a.get(r3).expect("r3").learned);
}

#[test]
fn delete_flags_but_keeps_slot_readable() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1)], false);
    a.delete(r);
    let v = a.get(r).expect("deleted clauses remain readable");
    assert!(v.deleted);
    // Idempotent.
    a.delete(r);
    assert!(a.get(r).expect("still readable").deleted);
    // A ref is never reused: the next alloc gets a fresh slot.
    let r2 = a.alloc(&[l(9)], false);
    assert_ne!(r, r2);
    assert!(!a.get(r2).expect("r2 live").deleted);
}

#[test]
fn shrink_in_place_keeps_ref_and_refuses_growth() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1), l(2), l(3)], false);
    assert!(a.shrink(r, &[l(2), l(0)]));
    assert_eq!(a.get(r).expect("shrunk").lits, &[l(2), l(0)]);
    // Growth is refused, clause untouched.
    assert!(!a.shrink(r, &[l(1), l(2), l(3), l(4), l(5)]));
    assert_eq!(a.get(r).expect("untouched").lits, &[l(2), l(0)]);
    // Shrink on a deleted clause is refused.
    a.delete(r);
    assert!(!a.shrink(r, &[l(1)]));
}

#[test]
fn swap_lits_swaps() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1), l(2)], false);
    a.swap_lits(r, 0, 2);
    assert_eq!(a.get(r).expect("swapped").lits, &[l(2), l(1), l(0)]);
    // Out-of-range is a no-op, not a panic.
    a.swap_lits(r, 0, 7);
    assert_eq!(a.get(r).expect("unchanged").lits, &[l(2), l(1), l(0)]);
}

#[test]
fn metadata_roundtrip() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1)], true);
    a.set_lbd(r, 3);
    a.set_tier(r, ClauseTier::Core);
    a.set_activity(r, 12.5);
    assert_eq!(a.get(r).expect("meta").lbd, 3);
    assert_eq!(a.get(r).expect("meta").tier, ClauseTier::Core);
    assert_eq!(a.get(r).expect("meta").activity, 12.5);
    a.clear_learned(r);
    assert!(!a.get(r).expect("promoted").learned);
    assert_eq!(a.bump_usage(r), 1);
    assert_eq!(a.usage_count(r), 1);
}

#[test]
fn lits_mut_allows_in_place_sort() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(5), l(1), l(3)], false);
    let slice = a.lits_mut(r).expect("mutable lits");
    slice.sort_unstable_by_key(|x| x.code());
    assert_eq!(a.get(r).expect("sorted").lits, &[l(1), l(3), l(5)]);
}

#[test]
fn scale_activity_skips_deleted_and_shrunk_slots_stay_exact() {
    // Regression for the stride-desync corruption: alloc, shrink across
    // a stride boundary (4->3 literals: slot stride 32->24 *as computed
    // from len*, physical slot unchanged), then scale. The refs-driven
    // implementation must touch only true slots; the old len-walking
    // version "scaled" an activity 8 bytes past a bogus mid-slot offset
    // and zeroed a real clause's len field (denormal x 1e-20 underflow).
    let mut a = ClauseArena::new(0);
    let r1 = a.alloc(&[l(0), l(1), l(2), l(3)], false); // stride 32
    let r2 = a.alloc(&[l(4), l(5), l(6), l(7)], false); // stride 32
    let r3 = a.alloc(&[l(8), l(9), l(10), l(11)], false);
    let r4 = a.alloc(&[l(12), l(13)], false);

    a.set_activity(r1, 4.0);
    a.set_activity(r2, 4.0);
    a.set_activity(r3, 4.0);
    a.set_activity(r4, 4.0);

    // Shrink r1 across the stride boundary; its physical slot stays 32B
    // but len-based stride arithmetic would now say 24B.
    assert!(a.shrink(r1, &[l(2), l(0), l(1)]));
    a.delete(r4);

    // The desync poison factor: a tiny scale, exactly like the rescale.
    a.scale_activity(r1, 1e-20);
    a.scale_activity(r2, 1e-20);
    a.scale_activity(r3, 1e-20);
    a.scale_activity(r4, 1e-20);

    // Every clause keeps its true length; nothing was zeroed.
    assert_eq!(a.get(r1).unwrap().lits.len(), 3);
    assert_eq!(a.get(r2).unwrap().lits.len(), 4);
    assert_eq!(a.get(r3).unwrap().lits.len(), 4);
    assert_eq!(a.get(r4).unwrap().lits.len(), 2); // deleted but readable
}

#[test]
fn null_and_out_of_range_reads_refuse() {
    let mut a = ClauseArena::new(0);
    assert!(a.get(ClauseRef::null()).is_none());
    assert!(a.lits_mut(ClauseRef::null()).is_none());
    let r = a.alloc(&[l(0), l(1)], false);
    // Past the live region entirely.
    let past = ClauseRef::from_byte_offset(a.pos + 8).expect("constructible");
    assert!(a.get(past).is_none());
    // Deleting / mutating a bogus ref is a no-op, never a panic.
    a.delete(past);
    a.set_lbd(past, 3);
    assert!(!a.shrink(past, &[l(0)]));
    // A mid-slot offset (header of r is 12B; +8 is its middle) is
    // rejected by the length sanity check rather than trusted.
    let mid = ClauseRef::from_byte_offset(r.byte_offset() + 8).expect("constructible");
    assert!(
        a.get(mid).is_none(),
        "interior header has an invalid activity identity"
    );
    a.add_activity(mid, 100.0);
    a.set_activity(mid, 100.0);
    a.scale_activity(mid, 100.0);
    assert_eq!(a.get(r).expect("real clause survives").activity, 0.0);
}

#[test]
fn two_ternary_clauses_share_one_cache_line() {
    // Pins the f32-header density property: a 3-literal clause occupies
    // a 24-byte slot (12-byte header + 12 bytes of literals), so two
    // consecutive ternary clauses fit in a single 64-byte cache line
    // (2 x 24 = 48 <= 64). With the previous 16-byte f64 header the
    // slot was 28 raw bytes -> 32 after the 8-byte stride round, and
    // two ternaries needed 64 bytes exactly - only touching the line
    // by luck of the stride. If this test breaks, either the header
    // width or the slot arithmetic changed - revisit before shipping.
    let mut a = ClauseArena::new(0);
    let r1 = a.alloc(&[l(0), l(1), l(2)], false);
    let r2 = a.alloc(&[l(3), l(4), l(5)], false);

    assert_eq!(HEADER_BYTES, 12);
    assert_eq!(slot_size(3), 24);

    let line = |r: ClauseRef| r.byte_offset() / 64;
    assert_eq!(line(r1), line(r2), "two ternaries must share a cache line");

    // Both remain independently readable (line-sharing is layout, not
    // aliasing).
    assert_eq!(a.get(r1).unwrap().lits, &[l(0), l(1), l(2)]);
    assert_eq!(a.get(r2).unwrap().lits, &[l(3), l(4), l(5)]);
}

#[test]
fn five_literal_clause_fits_half_a_cache_line() {
    // The 12-byte f32 header is exactly what upgrades the half-line
    // capacity from 4 literals (16-byte f64 header: 32 - 16 = 16 bytes
    // = 4 lits) to 5 (32 - 12 = 20 bytes of literals; the 8-byte stride
    // round keeps the slot at exactly 32). 5 is near the median learned
    // clause length, so "two median clauses per line" is the common
    // case. 6 literals (36 -> 40 after stride) must NOT fit.
    let mut a = ClauseArena::new(0);
    let five: Vec<Lit> = (0..5).map(l).collect();
    let six: Vec<Lit> = (0..6).map(l).collect();

    assert_eq!(slot_size(5), 32);
    assert_eq!(slot_size(6), 40);
    assert!(slot_size(6) > 32);

    let r5 = a.alloc(&five, false);
    let r6 = a.alloc(&six, false);
    // The 5-literal slot stays within its own half: the next clause can
    // still start in the same line...
    assert_eq!(r5.byte_offset(), 0);
    assert_eq!(r6.byte_offset(), 32);
    // ...while a 6-literal slot pushes the next clause off the line.
    let r7 = a.alloc(&[l(100)], false);
    assert_eq!(
        r7.byte_offset(),
        72,
        "6-lit slot (40B) leaves the first line"
    );

    assert_eq!(a.get(r5).unwrap().lits, &five[..]);
    assert_eq!(a.get(r6).unwrap().lits, &six[..]);
    assert_eq!(a.get(r7).unwrap().lits, &[l(100)]);
}

#[test]
fn two_binary_clauses_share_one_cache_line() {
    // Pins the density property this arena exists for: a binary clause
    // occupies a 24-byte slot (12-byte header + 8 bytes of literals
    // after the 8-byte stride round), so two consecutive binary
    // clauses fit in a single 64-byte cache line with 16 bytes to
    // spare. The old `Vec<Clause>` layout spent 64 bytes *per* clause
    // (`#[repr(align(64))]`, SmallVec<[Lit; 8]>). If this test breaks,
    // either the header width or the slot arithmetic changed – revisit
    // the layout before shipping.
    let mut a = ClauseArena::new(0);
    let r1 = a.alloc(&[l(0), l(1)], false);
    let r2 = a.alloc(&[l(2), l(3)], false);
    let r3 = a.alloc(&[l(4), l(5)], false);

    assert_eq!(HEADER_BYTES, 12);
    assert_eq!(slot_size(2), 24);

    // Same 64-byte cache line iff floor(offset / 64) agrees.
    let line = |r: ClauseRef| r.byte_offset() / 64;
    assert_eq!(line(r1), line(r2), "binaries r1/r2 must share a cache line");
    // A third binary may or may not straddle (24*3 = 72 > 64) – but the
    // *first two* always fit, because slots are allocated from offset 0
    // in allocation order and 24 + 24 <= 64.
    assert!(line(r1) <= line(r3));

    // All three remain independently readable (the line-sharing is
    // layout, not aliasing).
    assert_eq!(a.get(r1).unwrap().lits, &[l(0), l(1)]);
    assert_eq!(a.get(r2).unwrap().lits, &[l(2), l(3)]);
    assert_eq!(a.get(r3).unwrap().lits, &[l(4), l(5)]);
}

#[test]
fn large_clause_spans_multiple_slots_correctly() {
    let mut a = ClauseArena::new(0);
    let many: Vec<Lit> = (0..37).map(l).collect();
    let r1 = a.alloc(&many, false);
    let r2 = a.alloc(&[l(100)], false);
    assert_eq!(a.get(r1).expect("37 lits").lits, &many[..]);
    assert_eq!(a.get(r2).expect("next slot").lits, &[l(100)]);
}

#[test]
fn header_is_twelve_bytes() {
    assert_eq!(core::mem::size_of::<ClauseHeader>(), 12);
    assert_eq!(core::mem::align_of::<ClauseHeader>(), 4);
    assert_eq!(core::mem::offset_of!(ClauseHeader, searched), 5);
    assert_eq!(core::mem::offset_of!(ClauseHeader, identity), 8);
}

#[test]
fn searched_starts_at_two_and_resets_when_shrink_drops_it() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1), l(2), l(3), l(4)], false);
    {
        let mut live = a.live_clause_hot(r).expect("live");
        assert_eq!(live.searched(), 2);
        live.set_searched(4);
    }
    assert_eq!(a.live_clause_hot(r).expect("kept").searched(), 4);
    assert!(a.shrink(r, &[l(0), l(1), l(2)]));
    assert_eq!(a.live_clause_hot(r).expect("shrunk").searched(), 2);
    assert!(a.shrink(r, &[l(0), l(1), l(2)]));
    assert_eq!(a.live_clause_hot(r).expect("same len").searched(), 2);
}

#[test]
fn saved_pos_tail_start_clamps_past_the_tail() {
    assert_eq!(saved_pos_tail_start(2, 5), 0);
    assert_eq!(saved_pos_tail_start(4, 5), 2);
    assert_eq!(saved_pos_tail_start(9, 5), 0);
    assert_eq!(saved_pos_tail_start(2, 0), 0);
    assert_eq!(saved_pos_store(0), 2);
    assert_eq!(saved_pos_store(300), 255);
    let tail = [l(10), l(11), l(12)];
    let hit = find_saved_pos_hit(&tail, 4, |lit| if lit == l(10) { 0 } else { -1 }, || {});
    assert_eq!(hit, Some((0, l(10), 0)));
}

#[test]
fn lbd_saturates_at_u8_max() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1)], true);
    a.set_lbd(r, 500_000);
    assert_eq!(a.get(r).expect("sat").lbd, u8::MAX as u32);
    a.set_lbd(r, 7);
    assert_eq!(a.get(r).expect("small").lbd, 7);
}

#[test]
fn usage_saturates_at_u8_max() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0)], true);
    for _ in 0..300 {
        a.bump_usage(r);
    }
    assert_eq!(a.usage_count(r), u8::MAX as u32);
}

#[test]
fn activity_is_f32_and_stays_finite_under_policy() {
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0)], false);
    assert_eq!(a.get(r).expect("f32").activity, 0.0);
    // The rescale policy guarantees activities stay below the
    // increment bound x 1/(1-decay); with the 1e20 bound and the
    // default 0.999 decay that ceiling is ~1e23, far inside f32's
    // 3.4e38. Bump far past a whole solver run's worth of increments
    // and confirm finiteness at the bound itself.
    for _ in 0..1000 {
        a.add_activity(r, 1e20_f32);
    }
    assert!(a.get(r).expect("bumped").activity.is_finite());
}

#[test]
fn compact_moves_live_and_tombstones_deleted() {
    let mut a = ClauseArena::new(0);
    let r1 = a.alloc(&[l(0), l(1), l(2)], false);
    let r2 = a.alloc(&[l(3), l(4)], true); // deleted
    let r3 = a.alloc(&[l(5), l(6), l(7), l(8)], false);
    a.set_lbd(r1, 4);
    a.set_tier(r1, ClauseTier::Core);
    a.bump_usage(r1);
    a.add_activity(r3, 7.5);
    a.delete(r2);

    let mut slots = vec![r1, r2, r3];
    let s = a.compact(&mut slots);

    assert_eq!(s.live, 2);
    assert_eq!(s.tombstoned, 1);
    assert!(s.new_bytes < s.old_bytes);

    // Deleted slot's entry became the tombstone (end of the compacted
    // region), which reads as a deleted clause (never dangles, never
    // names another clause).
    assert_eq!(slots[1].byte_offset(), s.tombstone_offset as usize);
    assert_eq!(slots[1].byte_offset(), slot_size(3) + slot_size(4));
    assert!(a.get(slots[1]).expect("tombstone readable").deleted);

    // Live clauses relocated in place (downward), contents and metadata
    // identical; the first live clause now sits at offset 0.
    assert_eq!(slots[0].byte_offset(), 0);
    let v1 = a.get(slots[0]).expect("r1 live");
    assert_eq!(v1.lits, &[l(0), l(1), l(2)]);
    assert_eq!(v1.lbd, 4);
    assert_eq!(v1.tier, ClauseTier::Core);
    assert_eq!(v1.usage_count, 1);
    assert!(!v1.deleted);
    let v3 = a.get(slots[2]).expect("r3 live");
    assert_eq!(v3.lits, &[l(5), l(6), l(7), l(8)]);
    assert_eq!(v3.activity, 7.5);

    // Counters: live + tombstone only.
    let st = a.stats();
    assert_eq!(st.num_clauses, 3);
    assert_eq!(st.num_deleted, 1);
    assert_eq!(st.compactions, 1);
    assert_eq!(st.wasted_bytes, 16);
    assert_eq!(st.used_bytes, slot_size(3) + slot_size(4) + 16);
}

#[test]
fn compact_reclaims_shrink_padding() {
    // A 4-literal slot (32 B) shrunk to 2 literals still occupies 32 B
    // until compaction re-tightens it to 24 B.
    let mut a = ClauseArena::new(0);
    let r = a.alloc(&[l(0), l(1), l(2), l(3)], false);
    assert!(a.shrink(r, &[l(2), l(0)]));
    let before = a.stats().used_bytes;
    assert_eq!(before, 32);

    let mut slots = vec![r];
    let s = a.compact(&mut slots);
    assert_eq!(a.stats().used_bytes, slot_size(2) + 16);
    assert_eq!(s.tombstone_offset as usize, slot_size(2));
    assert_eq!(a.get(slots[0]).expect("shrunk live").lits, &[l(2), l(0)]);
}

#[test]
fn compact_then_alloc_continues_fresh() {
    let mut a = ClauseArena::new(0);
    let r1 = a.alloc(&[l(0), l(1)], false);
    a.delete(r1);
    let mut slots = vec![r1];
    let s = a.compact(&mut slots);
    assert_eq!(slots[0].byte_offset(), s.tombstone_offset as usize);
    assert_eq!(s.tombstone_offset, 0, "no live clauses: tombstone at 0");

    // Post-compaction allocation lands after the tombstone-only region.
    let r2 = a.alloc(&[l(9), l(10), l(11)], true);
    assert_eq!(r2.byte_offset(), 16);
    assert_eq!(a.get(r2).expect("fresh").lits, &[l(9), l(10), l(11)]);
}

#[test]
fn compact_on_empty_arena_yields_tombstone_only() {
    let mut a = ClauseArena::new(0);
    let slots: &mut [ClauseRef] = &mut [];
    let s = a.compact(slots);
    assert_eq!(a.stats().used_bytes, 16);
    let tomb = ClauseRef::from_byte_offset(s.tombstone_offset as usize).expect("in range");
    assert!(a.get(tomb).expect("tombstone").deleted);
    assert!(a.get(tomb).expect("tombstone").lits.is_empty());
}

#[test]
fn trim_slack_gate_and_margin() {
    let mut a = ClauseArena::new(0);
    // Small arena: below the absolute floor, never trims even with
    // gross capacity slack.
    a.alloc(&[l(0), l(1)], false);
    a.buffer.reserve(10_000_000 / ALIGN); // ~10 MB slack, used ~16 B
    assert!(!a.should_trim_slack());
    a.trim_slack();
    assert!(a.buffer.capacity() * ALIGN > 10_000_000); // no-op below gate

    // Large arena with ≥ used/2 slack: gate fires, capacity lands at
    // used + used/8, contents byte-identical. (32 MB live + 100% slack
    // = 32 MB slack, comfortably past the 16 MiB floor.)
    let mut b = ClauseArena::new(0);
    let n = 2_000_000; // 2M × 16-byte slots = 32 MB live
    for i in 0..n {
        b.alloc(&[l(i), l(i), l(i)], false);
    }
    let used_words = b.buffer.len();
    let extra = used_words + used_words; // 100% slack ≫ used/2
    b.buffer.reserve(extra);
    assert!(b.should_trim_slack(), "slack of one full copy must fire");
    // But a small arena still must not: the absolute floor exists so
    // tiny solves never pay realloc churn.
    assert!(!a.should_trim_slack());
    b.trim_slack();
    let target = used_words + b.pos / (ALIGN * TRIM_MARGIN_DIV);
    assert_eq!(b.buffer.capacity(), target);
    for i in 0..n {
        let off: usize = i as usize * slot_size(3);
        let r = ClauseRef::from_byte_offset(off).expect("in range");
        assert!(b.get(r).is_some_and(|c| c.lits.len() == 3));
    }
    // (A small *slack* never fires – covered by `a` above; the floor
    // bounds the reclaim, not the arena size.)
}

#[test]
fn should_compact_gate_is_amortized() {
    let mut a = ClauseArena::new(0);
    // Tiny arena: below the absolute floor.
    let rs: Vec<_> = (0..10).map(|i| a.alloc(&[l(i), l(i + 1)], false)).collect();
    for r in rs {
        a.delete(r);
    }
    assert!(!a.should_compact());

    // Large arena, garbage < live/3: still no.
    let big: Vec<_> = (0..3000)
        .map(|i| a.alloc(&[l(i), l(i + 1), l(i + 2)], false))
        .collect();
    for r in big.iter().take(100) {
        a.delete(*r);
    }
    assert!(!a.should_compact());

    // Garbage >= live/3 and above the floor: fire.
    for r in big.iter() {
        a.delete(*r);
    }
    assert!(a.should_compact());
}

#[test]
fn compact_preserves_relative_order_and_interleaving() {
    // Live clauses must keep their relative order (ids and allocation
    // order stay aligned after relocation).
    let mut a = ClauseArena::new(0);
    let mut slots = Vec::new();
    for i in 0..8 {
        let r = a.alloc(&[l(i * 3), l(i * 3 + 1), l(i * 3 + 2)], false);
        slots.push(r);
        if i % 2 == 1 {
            a.delete(r); // delete every second clause
        }
    }
    let live_before: Vec<_> = slots
        .iter()
        .enumerate()
        .filter(|(i, _)| i % 2 == 0)
        .map(|(i, _)| a.get(slots[i]).expect("live").lits.to_vec())
        .collect();
    a.compact(&mut slots);
    let live_after: Vec<_> = slots
        .iter()
        .filter(|r| a.get(**r).is_some_and(|v| !v.deleted))
        .map(|r| a.get(*r).expect("live").lits.to_vec())
        .collect();
    assert_eq!(live_before, live_after);
    // Offsets of surviving entries are strictly ascending (refs-order
    // invariant preserved across compaction).
    let offs: Vec<usize> = slots
        .iter()
        .filter(|r| a.get(**r).is_some_and(|v| !v.deleted))
        .map(|r| r.byte_offset())
        .collect();
    assert!(offs.windows(2).all(|w| w[0] < w[1]));
}
