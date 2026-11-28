//! `tests`: tests for `clause`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::Var;

#[test]
fn test_clause_database() {
    let mut db = ClauseDatabase::new();

    let c1 = db.add_original([Lit::pos(Var::new(0)), Lit::neg(Var::new(1))]);
    let _c2 = db.add_learned([Lit::pos(Var::new(2))]);

    assert_eq!(db.len(), 2);
    assert_eq!(db.num_original(), 1);
    assert_eq!(db.num_learned(), 1);

    db.remove(c1);
    assert_eq!(db.len(), 1);
    assert_eq!(db.num_original(), 0);
}

#[test]
fn compact_flushes_deleted_watchers_and_records_tick_debt() {
    use crate::watched::{WatchLists, Watcher};
    let mut db = ClauseDatabase::new();
    let l0 = Lit::pos(Var::new(0));
    let l1 = Lit::pos(Var::new(1));
    let l2 = Lit::pos(Var::new(2));
    let keep = db.add_original([l0, l1, l2]);
    let drop = db.add_learned([l0, l1, Lit::pos(Var::new(3))]);
    let mut wl = WatchLists::new(4);
    for cid in [keep, drop] {
        let v = db.get(cid).expect("live");
        let r = db.ref_of(cid).expect("slot");
        wl.add(v.lits[0].negate(), Watcher::new(cid, r, v.lits[1]));
    }
    db.remove(drop);
    assert!(db.compact_arena_forced(&mut wl));
    assert_eq!(wl.get(l0.negate()).len(), 1);
    assert_eq!(wl.take_ghost_debt(l0.negate()), 1);
    assert_eq!(wl.take_ghost_debt(l0.negate()), 0);
    assert_eq!(wl.get(l0.negate())[0].reason(&db), keep);
}

#[test]
fn test_compact_arena_rewrites_refs_and_watchers() {
    use crate::watched::{WatchLists, Watcher};

    let mut db = ClauseDatabase::new();
    let c0 = db.add_original([
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ]);
    let c1 = db.add_learned([
        Lit::pos(Var::new(3)),
        Lit::pos(Var::new(4)),
        Lit::pos(Var::new(5)),
    ]);
    let c2 = db.add_original([
        Lit::pos(Var::new(6)),
        Lit::pos(Var::new(7)),
        Lit::pos(Var::new(8)),
    ]);
    db.set_lbd(c1, 3);
    db.record_usage(c1);
    db.record_usage(c1);
    db.record_usage(c1); // Local -> Mid

    // Watchers exactly as the solver attaches them (id + slot + blocker).
    let mut wl = WatchLists::new(9);
    for &cid in &[c0, c1, c2] {
        let v = db.get(cid).expect("live");
        let (l0, l1) = (v.lits[0], v.lits[1]);
        let r = db.ref_of(cid).expect("slot");
        wl.add(l0.negate(), Watcher::new(cid, r, l1));
        wl.add(l1.negate(), Watcher::new(cid, r, l0));
    }

    // Delete the middle clause; compact (forced: below the gate).
    db.remove(c1);
    assert!(db.compact_arena_forced(&mut wl));

    // Ids are stable; live clauses read identically (metadata too).
    let v0 = db.get(c0).expect("c0");
    assert_eq!(
        v0.lits,
        &[
            Lit::pos(Var::new(0)),
            Lit::pos(Var::new(1)),
            Lit::pos(Var::new(2))
        ]
    );
    assert!(!v0.deleted);
    let v2 = db.get(c2).expect("c2");
    assert_eq!(
        v2.lits,
        &[
            Lit::pos(Var::new(6)),
            Lit::pos(Var::new(7)),
            Lit::pos(Var::new(8))
        ]
    );
    // Deleted id reads as deleted through the tombstone.
    assert!(db.get(c1).expect("c1 tombstoned").deleted);

    // Watchers: live clauses at their new slot, deleted at the tombstone.
    for &cid in &[c0, c2] {
        assert_eq!(
            db.ref_of(cid),
            Some(wl.get(db.get(cid).expect("live").lits[0].negate())[0].r)
        );
    }
    assert!(db.check_watch_ref_consistency(&wl).is_ok());

    // Counters unchanged by compaction.
    assert_eq!(db.num_original(), 2);
    assert_eq!(db.num_learned(), 0);
    assert_eq!(db.len(), 2);

    // New allocations after compaction keep working and stay distinct.
    let c3 = db.add_learned([
        Lit::pos(Var::new(9)),
        Lit::pos(Var::new(10)),
        Lit::pos(Var::new(11)),
    ]);
    assert!(!db.get(c3).expect("fresh").deleted);
}

#[test]
fn direct_watch_identity_activity_and_ghosts_survive_repeated_compaction() {
    use crate::watched::Watcher;
    let mut db = ClauseDatabase::new();
    let mut watches = WatchLists::new(3);
    let lits = [Lit::from_code(0), Lit::from_code(2), Lit::from_code(4)];
    let mut ids = Vec::new();
    for round in 0..8 {
        let id = db.add_learned(lits);
        assert_eq!(id.index(), round);
        ids.push(id);
        db.bump_activity(id, round as f32 + 0.25);
        let r = db.ref_of(id).expect("slot");
        watches.add(!lits[0], Watcher::new(id, r, lits[1]));
        if round > 1 {
            db.mark_deleted_raw(ids[round - 2]);
        }
        db.compact_arena_forced(&mut watches);
        let live_ids: Vec<_> = ids
            .iter()
            .copied()
            .filter(|id| db.get(*id).is_some_and(|c| !c.deleted))
            .collect();
        assert_eq!(
            watches.get(!lits[0]).len(),
            live_ids.len(),
            "deleted watchers flushed at compact"
        );
        for (w, id) in watches.get(!lits[0]).iter().zip(&live_ids) {
            let clause = db.get(*id).expect("stable id");
            assert_eq!(Some(w.r), db.ref_of(*id));
            assert_eq!(w.reason(&db), *id);
            assert_eq!(clause.lits, lits);
        }
        let snapshot = watches.packed_snapshot();
        let newest = db.ref_of(id).expect("live");
        watches.remove_clause(!lits[0], newest);
        assert_eq!(watches.get(!lits[0]).len(), live_ids.len() - 1);
        watches.restore(snapshot);
        assert!(db.check_watch_ref_consistency(&watches).is_ok());
    }
    assert!(db.arena_stats().activity_bytes >= ids.len() * 4);
}

#[test]
fn invalid_watch_ref_aborts_collection_before_any_relocation() {
    use crate::watched::Watcher;
    let mut db = ClauseDatabase::new();
    let mut watches = WatchLists::new(3);
    let lits = [Lit::from_code(0), Lit::from_code(2), Lit::from_code(4)];
    let dead = db.add_original(lits);
    let live = db.add_original(lits);
    db.remove(dead);
    watches.add(
        !lits[0],
        Watcher::new(live, db.ref_of(live).expect("live"), lits[1]),
    );
    let mut other = ClauseArena::default();
    for _ in 0..8 {
        other.alloc(&lits, false);
    }
    let invalid = other.alloc(&lits, false);
    watches.add(!lits[0], Watcher::new(live, invalid, lits[1]));
    let old_refs = db.refs.clone();
    let old_watches = format!("{watches:?}");
    let old_bytes = db.arena_stats().used_bytes;
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        db.compact_arena_forced(&mut watches);
    }));
    assert!(outcome.is_err());
    assert_eq!(db.refs, old_refs);
    assert_eq!(format!("{watches:?}"), old_watches);
    assert_eq!(db.arena_stats().used_bytes, old_bytes);
    assert_eq!(db.get(live).expect("live").lits, lits);
}

#[test]
fn test_compact_arena_gate_off_below_threshold() {
    use crate::watched::WatchLists;
    let mut db = ClauseDatabase::new();
    let mut wl = WatchLists::new(2);
    let c = db.add_original([Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);
    db.remove(c);
    // Far below the 64 KiB / live-thirds gate.
    assert!(!db.compact_arena(&mut wl));
}

#[test]
fn test_clause_normalize() {
    let mut clause = Clause::original([
        Lit::pos(Var::new(2)),
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(2)), // duplicate
        Lit::pos(Var::new(1)),
    ]);

    let is_tautology = clause.normalize();
    assert!(!is_tautology);
    assert_eq!(clause.len(), 3); // duplicate removed
    // Check sorted order
    assert_eq!(clause.lits[0], Lit::pos(Var::new(0)));
    assert_eq!(clause.lits[1], Lit::pos(Var::new(1)));
    assert_eq!(clause.lits[2], Lit::pos(Var::new(2)));
}

#[test]
fn test_clause_normalize_tautology() {
    let mut clause = Clause::original([
        Lit::pos(Var::new(0)),
        Lit::neg(Var::new(0)), // tautology
        Lit::pos(Var::new(1)),
    ]);

    let is_tautology = clause.normalize();
    assert!(is_tautology);
}

#[test]
fn test_clause_subsumes() {
    let mut c1 = Clause::original([Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);
    let mut c2 = Clause::original([
        Lit::pos(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ]);

    c1.normalize();
    c2.normalize();

    assert!(c1.subsumes(&c2)); // c1 ⊆ c2
    assert!(!c2.subsumes(&c1)); // c2 ⊈ c1
}

#[test]
fn test_clause_self_subsuming_resolvent() {
    // C1: (a v b), C2: (~a v b v c)
    // C1 can strengthen C2 to (b v c) by removing ~a
    let mut c1 = Clause::original([Lit::pos(Var::new(0)), Lit::pos(Var::new(1))]);
    let mut c2 = Clause::original([
        Lit::neg(Var::new(0)),
        Lit::pos(Var::new(1)),
        Lit::pos(Var::new(2)),
    ]);

    c1.normalize();
    c2.normalize();

    if let Some(lit_to_remove) = c1.self_subsuming_resolvent(&c2) {
        assert_eq!(lit_to_remove, Lit::neg(Var::new(0)));
    } else {
        panic!("Expected self-subsuming resolvent");
    }
}
