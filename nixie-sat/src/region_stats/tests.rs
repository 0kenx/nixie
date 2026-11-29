//! `tests`: tests for `region_stats`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::{ConfigPreset, SolverResult, Var, watched::WatchLists};

fn lit(n: usize) -> Lit {
    Lit::pos(Var::new(n as u32))
}

fn and(db: &mut ClauseDatabase, output: Lit, a: Lit, b: Lit) -> [ClauseId; 3] {
    [
        db.add_original([output, a.negate(), b.negate()]),
        db.add_original([output.negate(), a]),
        db.add_original([output.negate(), b]),
    ]
}

fn collect(db: &ClauseDatabase, nvars: usize) -> Collector {
    match Collector::build(db, nvars, NonZeroU64::MIN, LIMIT) {
        Ok(c) => c,
        Err(e) => panic!("snapshot failed: {e}"),
    }
}

#[test]
fn certificates_match_truth_tables_for_every_signed_and_and_xor() {
    for signs in 0..8 {
        let ls: Vec<_> = (0..3)
            .map(|i| {
                if signs >> i & 1 == 1 {
                    lit(i).negate()
                } else {
                    lit(i)
                }
            })
            .collect();
        for xor in [false, true] {
            let mut db = ClauseDatabase::new();
            if xor {
                for pattern in [0u32, 3, 5, 6] {
                    db.add_original(
                        ls.iter()
                            .enumerate()
                            .rev()
                            .map(|(i, &l)| if pattern >> i & 1 == 1 { l.negate() } else { l }),
                    );
                }
            } else {
                and(&mut db, ls[0], ls[1], ls[2]);
            }
            let c = collect(&db, 3);
            assert_eq!((c.ands, c.xors), if xor { (0, 1) } else { (1, 0) });
            assert!(c.gates[0].valid(&db));
            for assignment in 0..8 {
                let value = |l: Lit| ((assignment >> l.var().index() & 1) == 1) == l.is_pos();
                let cnf = c.gates[0].sources.iter().all(|&(id, _)| {
                    db.get(id)
                        .is_some_and(|clause| clause.lits.iter().copied().any(value))
                });
                let expected = if xor {
                    value(ls[0]) ^ value(ls[1]) ^ value(ls[2])
                } else {
                    value(ls[0]) == (value(ls[1]) && value(ls[2]))
                };
                assert_eq!(
                    cnf, expected,
                    "signs={signs} xor={xor} assignment={assignment}"
                );
            }
        }
    }
}

#[test]
fn incomplete_and_duplicate_encodings_do_not_fabricate_gates() {
    for missing in 0..3 {
        let mut db = ClauseDatabase::new();
        let ids = and(&mut db, lit(0), lit(1), lit(2));
        db.remove(ids[missing]);
        assert!(collect(&db, 3).gates.is_empty());
    }
    let mut db = ClauseDatabase::new();
    and(&mut db, lit(0), lit(1), lit(2));
    and(&mut db, lit(0), lit(1), lit(2));
    assert_eq!(collect(&db, 3).ands, 1);
    let mut db = ClauseDatabase::new();
    for _ in 0..4 {
        db.add_original([lit(0), lit(1), lit(2)]);
    }
    assert!(collect(&db, 3).gates.is_empty());
    assert!(key(&[lit(0), lit(0)]).is_none());
    assert!(key(&[lit(0), lit(0).negate(), lit(1)]).is_none());
}

#[test]
fn changed_deleted_and_relocated_support_is_checked_exactly() {
    let mut db = ClauseDatabase::new();
    let ids = and(&mut db, lit(0), lit(1), lit(2));
    let c = collect(&db, 4);
    assert_eq!(c.class(&db, ids[0]), 1);
    db.swap_lits(ids[0], 0, 2);
    db.compact_arena_forced(&mut WatchLists::new(4));
    assert_eq!(c.class(&db, ids[0]), 1);
    assert!(db.shrink(ids[1], &[lit(0).negate(), lit(3)]));
    assert_eq!(c.class(&db, ids[0]), 2);
    assert!(db.shrink(ids[1], &[lit(0).negate(), lit(1)]));
    assert_eq!(c.class(&db, ids[0]), 1);
    db.remove(ids[2]);
    assert_eq!(c.class(&db, ids[0]), 2);
    assert_eq!(c.class(&db, ids[2]), 9);
    let fresh = db.add_original([lit(0).negate(), lit(2)]);
    assert_ne!(fresh, ids[2]);
    assert_eq!(c.class(&db, ids[0]), 2);
}

#[test]
fn candidate_components_and_boundary_traffic_have_distinct_classes() {
    let mut db = ClauseDatabase::new();
    let mut region_ids = Vec::new();
    for base in [0, 10] {
        for i in 0..4 {
            region_ids.extend(and(&mut db, lit(base + i), lit(base + 4), lit(base + 5)));
        }
    }
    let mut c = collect(&db, 22);
    assert_eq!((c.components, c.region_gates, c.region_vars), (2, 8, 12));
    for id in region_ids {
        assert_eq!(c.class(&db, id), 0);
    }
    for learned in [false, true] {
        for (lits, incidence) in [
            (vec![lit(0), lit(1)], 0),
            (vec![lit(0), lit(10)], 1),
            (vec![lit(0), lit(21)], 1),
            (vec![lit(20), lit(21)], 2),
            (vec![lit(22)], 2),
        ] {
            let id = if learned {
                db.add_learned(lits)
            } else {
                db.add_original(lits)
            };
            assert_eq!(
                c.class(&db, id),
                if learned {
                    6 + incidence
                } else {
                    3 + incidence
                }
            );
        }
    }
    assert!(!c.begin(false));
    assert!(c.begin(true));
    c.stride = match NonZeroU64::new(2) {
        Some(n) => n,
        None => panic!("positive stride"),
    };
    assert!(!c.begin(true));
    assert!(c.begin(true));
    assert_eq!((c.triggers, c.samples), (3, 2));
}

#[test]
fn capacity_errors_do_not_return_partial_snapshots() {
    let mut db = ClauseDatabase::new();
    and(&mut db, lit(0), lit(1), lit(2));
    assert!(Collector::build(&db, 3, NonZeroU64::MIN, 2).is_err());
    // Exhaust short-clause capacity with fewer variables than the limit.
    db.add_original([lit(0), lit(1)]);
    assert!(Collector::build(&db, 3, NonZeroU64::MIN, 3).is_err());
}

#[test]
fn popped_support_invalidates_fixed_snapshot_and_activation_resets_it() {
    let mut s = Solver::new();
    for _ in 0..3 {
        s.new_var();
    }
    s.add_clause([lit(0), lit(1).negate(), lit(2).negate()]);
    let Some(id) = s.clauses.iter_ids().next() else {
        panic!("original clause missing");
    };
    s.push();
    s.add_clause([lit(0).negate(), lit(1)]);
    s.add_clause([lit(0).negate(), lit(2)]);
    assert!(s.enable_region_stats(NonZeroU64::MIN).is_ok());
    assert_eq!(
        s.probes
            .region_stats
            .as_ref()
            .map(|c| c.class(&s.clauses, id)),
        Some(1)
    );
    s.pop();
    assert_eq!(
        s.probes
            .region_stats
            .as_ref()
            .map(|c| c.class(&s.clauses, id)),
        Some(2)
    );
    assert!(s.enable_region_stats(NonZeroU64::MIN).is_ok());
    assert_eq!(
        s.probes.region_stats.as_ref().map(|c| c.gates.len()),
        Some(0)
    );
}

#[test]
fn reset_discards_certificates_before_database_ids_are_reused() {
    let mut s = Solver::new();
    for _ in 0..3 {
        s.new_var();
    }
    s.add_clause([lit(0), lit(1).negate(), lit(2).negate()]);
    s.add_clause([lit(0).negate(), lit(1)]);
    s.add_clause([lit(0).negate(), lit(2)]);
    assert!(s.enable_region_stats(NonZeroU64::MIN).is_ok());
    assert_eq!(
        s.probes.region_stats.as_ref().map(|c| c.gates.len()),
        Some(1)
    );
    s.reset();
    assert!(
        s.probes
            .region_stats
            .as_ref()
            .is_none_or(|c| c.gates.is_empty() && c.regions.is_empty())
    );
    for _ in 0..3 {
        s.new_var();
    }
    s.add_clause([lit(0), lit(1), lit(2)]);
    assert!(s.enable_region_stats(NonZeroU64::MIN).is_ok());
    assert_eq!(
        s.probes
            .region_stats
            .as_ref()
            .map(|c| (c.gates.len(), c.triggers)),
        Some((0, 0))
    );
}

#[test]
fn sat_unsat_scope_state_and_lrat_transcripts_match() {
    for holes in [3, 4] {
        let mut outputs = Vec::new();
        for enabled in [false, true] {
            let mut s = Solver::with_config(ConfigPreset::CaDiCaL.config());
            s.probes.region_stats = None;
            let handle = s.enable_lrat_transcript();
            let vars: Vec<_> = (0..4 * holes).map(|_| s.new_var()).collect();
            for p in 0..4 {
                s.add_clause((0..holes).map(|h| Lit::pos(vars[p * holes + h])));
            }
            for h in 0..holes {
                for a in 0..4 {
                    for b in a + 1..4 {
                        s.add_clause([
                            Lit::neg(vars[a * holes + h]),
                            Lit::neg(vars[b * holes + h]),
                        ]);
                    }
                }
            }
            // Real candidate region, with independently constrained inputs.
            let gvars: Vec<_> = (0..6).map(|_| s.new_var()).collect();
            for &o in &gvars[..4] {
                s.add_clause([Lit::pos(o), Lit::neg(gvars[4]), Lit::neg(gvars[5])]);
                s.add_clause([Lit::neg(o), Lit::pos(gvars[4])]);
                s.add_clause([Lit::neg(o), Lit::pos(gvars[5])]);
            }
            if enabled {
                assert!(s.enable_region_stats(NonZeroU64::MIN).is_ok());
            }
            s.add_clause([Lit::pos(gvars[4])]);
            s.add_clause([Lit::pos(gvars[5])]);
            assert_eq!(
                s.solve(),
                if holes == 3 {
                    SolverResult::Unsat
                } else {
                    SolverResult::Sat
                }
            );
            if enabled {
                assert!(
                    s.probes
                        .region_stats
                        .as_ref()
                        .is_some_and(|c| c.counts.iter().any(|ch| ch[0][0] > 0))
                );
                let mut report = Vec::new();
                assert!(s.write_region_report(&mut report).is_ok());
                assert!(serde_json::from_slice::<serde_json::Value>(&report).is_ok());
            }
            let Ok(transcript) = handle.snapshot() else {
                panic!("missing LRAT transcript");
            };
            outputs.push((
                format!("{:?}", s.stats()),
                format!("{:?}", s.trail),
                s.model().to_vec(),
                format!("{transcript:?}"),
            ));
            s.push();
            s.pop();
            let repeated = s.solve();
            outputs.push((
                format!("{:?}", s.stats()),
                format!("{:?}", s.trail),
                s.model().to_vec(),
                format!("{repeated:?}"),
            ));
        }
        assert_eq!(outputs[0], outputs[2]);
        assert_eq!(outputs[1], outputs[3]);
    }
}
