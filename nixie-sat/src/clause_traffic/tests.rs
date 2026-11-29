//! `tests`: tests for `clause_traffic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::{ConfigPreset, Lit, SolverResult, Var};

fn lit(v: u32) -> Lit {
    Lit::pos(Var(v))
}

fn learned(db: &mut ClauseDatabase) -> ClauseId {
    db.add_learned([lit(0), lit(1), lit(2)])
}

fn collector() -> Option<Box<Collector>> {
    Some(Box::new(Collector::new(NonZeroU64::MIN, 0)))
}

#[test]
fn complete_selected_clause_events_and_epochs_are_distinct() {
    let mut db = ClauseDatabase::new();
    let id = learned(&mut db);
    db.set_lbd(id, 7);
    let mut c = collector();
    let event = visit(&mut c, &db, id, 1, 4095);
    for metric in [PAYLOAD, SCAN, SCAN, UNIT] {
        record(&mut c, event, metric);
    }
    analyze(&mut c, &db, id, 4095);
    let event = visit(&mut c, &db, id, 0, 4096);
    record(&mut c, event, HIT);
    let Some(c) = c else {
        panic!("missing collector");
    };
    assert_eq!(c.rows.len(), 2);
    assert_eq!(c.rows[0].counts[1], [1, 0, 1, 2, 1, 0, 1]);
    assert_eq!(c.rows[1].counts[0], [1, 1, 0, 0, 0, 0, 0]);
    assert_eq!((c.rows[0].epoch, c.rows[1].epoch), (0, 1));
    assert_eq!((c.rows[0].length, c.rows[0].glue), (3, 7));
}

#[test]
fn sampling_is_identity_based_and_ignores_visit_frequency() {
    let mut db = ClauseDatabase::new();
    let ids: Vec<_> = (0..1000).map(|_| learned(&mut db)).collect();
    let Some(stride) = NonZeroU64::new(16) else {
        panic!("positive stride");
    };
    let mut c = Some(Box::new(Collector::new(stride, 0)));
    for (i, &id) in ids.iter().enumerate() {
        for _ in 0..i % 17 + 1 {
            assert_eq!(visit(&mut c, &db, id, 1, 0).is_some(), selected(id, stride));
        }
    }
    let Some(c) = c else {
        panic!("missing collector");
    };
    assert_eq!(
        c.rows.len(),
        ids.iter().filter(|&&id| selected(id, stride)).count()
    );
    assert!(c.rows.len() > 30 && c.rows.len() < 100);
    for row in c.rows {
        assert_eq!(
            row.counts[1][0],
            ids.iter()
                .position(|&id| id == row.id)
                .map(|i| (i % 17 + 1) as u64)
                .unwrap_or(0)
        );
    }
}

#[test]
fn deleted_and_original_events_do_not_become_learned_rows() {
    let mut db = ClauseDatabase::new();
    let id = learned(&mut db);
    let original = db.add_original([lit(0), lit(1)]);
    let mut c = collector();
    let event = visit(&mut c, &db, id, 1, 0);
    record(&mut c, event, PAYLOAD);
    db.remove(id);
    let event = visit(&mut c, &db, id, 1, 1);
    record(&mut c, event, HIT);
    analyze(&mut c, &db, original, 1);
    let Some(c) = c else {
        panic!("missing collector");
    };
    assert_eq!(c.rows.len(), 1);
    assert_eq!(c.deleted[1], [1, 1, 0, 0, 0, 0, 0]);
    assert_eq!(c.original[0][ANALYZE], 1);
    let mut bytes = Vec::new();
    assert!(c.write(&db, 1, &mut bytes).is_ok());
    let Ok(report) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        panic!("invalid JSON");
    };
    assert_eq!(report["rows"][0]["final_status"], "deleted");
}

#[test]
fn capacity_overflow_and_clock_errors_are_explicit() {
    let mut db = ClauseDatabase::new();
    let id = learned(&mut db);
    let mut c = collector();
    let Some(stats) = &mut c else {
        panic!("missing collector");
    };
    stats.limit = 1;
    let first = visit(&mut c, &db, id, 1, 0);
    let omitted = visit(&mut c, &db, id, 1, EPOCH);
    record(&mut c, omitted, SCAN);
    let Some(stats) = &mut c else {
        panic!("missing collector");
    };
    assert_eq!(stats.omitted[1][0], 1);
    assert_eq!(stats.omitted[1][SCAN], 1);
    stats.rows[0].counts[1][HIT] = u64::MAX;
    record(&mut c, first, HIT);
    let Some(stats) = &mut c else {
        panic!("missing collector");
    };
    assert!(stats.overflow);
    stats.clear(100);
    let _ = visit(&mut c, &db, id, 1, 99);
    let Some(stats) = &c else {
        panic!("missing collector");
    };
    assert!(stats.overflow);
    assert!(stats.write(&db, 99, Vec::new()).is_err());
}

#[test]
fn nested_sessions_scope_changes_and_reset_preserve_lifecycle() {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<Solver>();
    let mut s = Solver::new();
    s.enable_clause_traffic(NonZeroU64::MIN);
    let outer = s.begin_clause_traffic_session();
    let id = learned(&mut s.clauses);
    let _ = visit(&mut s.probes.clause_traffic, &s.clauses, id, 1, 0);
    assert!(s.begin_clause_traffic_session().is_none());
    assert_eq!(
        s.probes.clause_traffic.as_ref().map(|c| c.rows.len()),
        Some(1)
    );
    drop(outer);
    let next = s.begin_clause_traffic_session();
    assert_eq!(
        s.probes.clause_traffic.as_ref().map(|c| c.rows.len()),
        Some(0)
    );
    drop(next);
    for reset in 0..3 {
        let _ = visit(&mut s.probes.clause_traffic, &s.clauses, id, 1, 0);
        match reset {
            0 => s.push(),
            1 => s.pop(),
            2 => s.reset(),
            _ => unreachable!(),
        }
        assert_eq!(
            s.probes.clause_traffic.as_ref().map(|c| c.rows.len()),
            Some(0)
        );
    }
    let reused = learned(&mut s.clauses);
    assert_eq!(id, reused);
    let _ = visit(&mut s.probes.clause_traffic, &s.clauses, reused, 1, 0);
    assert_eq!(
        s.probes.clause_traffic.as_ref().map(|c| c.rows.len()),
        Some(1)
    );
}

#[test]
fn sat_unsat_search_models_and_lrat_transcripts_are_identical() {
    for holes in [3, 4] {
        let mut outputs = Vec::new();
        for enabled in [false, true] {
            let mut config = ConfigPreset::CaDiCaL.config();
            config.enable_inprocessing = false;
            config.enable_bve = false;
            let mut s = Solver::with_config(config);
            let proof = s.enable_lrat_transcript();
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
            if enabled {
                s.enable_clause_traffic(NonZeroU64::MIN);
            }
            assert_eq!(
                s.solve(),
                if holes == 3 {
                    SolverResult::Unsat
                } else {
                    SolverResult::Sat
                }
            );
            if enabled {
                let Some(c) = &s.probes.clause_traffic else {
                    panic!("missing collector");
                };
                assert!(c.original.iter().flatten().any(|&v| v > 0));
                if holes == 3 {
                    assert!(
                        c.rows
                            .iter()
                            .any(|r| r.counts.iter().any(|ch| ch[ANALYZE] > 0))
                    );
                }
                assert!(!c.active.load(Ordering::Relaxed));
                let mut bytes = Vec::new();
                assert!(s.write_clause_traffic(&mut bytes).is_ok());
                assert!(serde_json::from_slice::<serde_json::Value>(&bytes).is_ok());
            }
            let Ok(transcript) = proof.snapshot() else {
                panic!("missing LRAT transcript");
            };
            outputs.push((
                format!("{:?}", s.stats()),
                format!("{:?}", s.trail),
                s.model().to_vec(),
                format!("{transcript:?}"),
            ));
        }
        assert_eq!(outputs[0], outputs[1]);
    }
}

#[test]
fn disabled_and_failed_writers_return_errors() {
    struct Failed;
    impl Write for Failed {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::Error::other("test writer failure"))
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let mut s = Solver::new();
    assert!(s.write_clause_traffic(Vec::new()).is_err());
    s.enable_clause_traffic(NonZeroU64::MIN);
    assert!(s.write_clause_traffic(Failed).is_err());
}
