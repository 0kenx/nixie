//! `csr_tests`: tests for `watched`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn csr_watch_build_roundtrip_preserves_order() {
    let v = |n: usize| Var::new(n as u32);
    let lits = [
        Lit::pos(v(0)),
        Lit::neg(v(0)),
        Lit::pos(v(1)),
        Lit::neg(v(1)),
    ];
    // Count: lit0 <- {A,B}, lit1 <- {C}, lit2 <- {D,A} (arrival order)
    let pairs = [
        (
            0usize,
            Watcher::new(ClauseId::new(1), ClauseRef::NULL, lits[2]),
        ),
        (0, Watcher::new(ClauseId::new(2), ClauseRef::NULL, lits[3])),
        (1, Watcher::new(ClauseId::new(3), ClauseRef::NULL, lits[0])),
        (2, Watcher::new(ClauseId::new(1), ClauseRef::NULL, lits[3])),
        (2, Watcher::new(ClauseId::new(4), ClauseRef::NULL, lits[0])),
    ];
    let mut csr = CsrWatchBuild::default();
    for (code, _) in &pairs {
        csr.count(Lit::from_code(*code as u32));
    }
    csr.layout(4);
    for (code, w) in &pairs {
        csr.fill(Lit::from_code(*code as u32), *w);
    }
    assert_eq!(csr.span(lits[0]).len(), 2);
    assert_eq!(csr.span(lits[1]).len(), 1);
    assert_eq!(csr.span(lits[2]).len(), 2);
    assert_eq!(csr.span(lits[3]).len(), 0);
    // Arrival order preserved within each span.
    assert_eq!(csr.span(lits[0])[0].blocker, lits[2]);
    assert_eq!(csr.span(lits[0])[1].blocker, lits[3]);
    #[cfg(any(
        feature = "bcp-groups",
        feature = "bcp-regions",
        feature = "clause-traffic"
    ))]
    {
        assert_eq!(csr.span(lits[2])[0].clause.0, 1);
        assert_eq!(csr.span(lits[2])[1].clause.0, 4);
    }
    // Order check independent of the clause-id field: the two spans'
    // blockers differ, so compare the arrival order via blockers.
    assert_eq!(csr.span(lits[2])[0].blocker, lits[3]);
    assert_eq!(csr.span(lits[2])[1].blocker, lits[0]);
}

#[test]
fn csr_shadow_compare_detects_divergence() {
    use super::*;
    let mut wl = WatchLists::new(2);
    let w = Watcher::new(ClauseId::new(7), ClauseRef::NULL, Lit::neg(Var::new(1)));
    wl.add(Lit::pos(Var::new(0)), w);
    // Matching CSR: zero mismatches.
    let mut csr = CsrWatchBuild::default();
    csr.count(Lit::pos(Var::new(0)));
    csr.layout(4);
    csr.fill(Lit::pos(Var::new(0)), w);
    let (lits, entries, bad) = wl.csr_shadow_compare(2, &csr);
    assert_eq!((lits, entries, bad), (4, 1, 0));
    // Divergent CSR (different entry): exactly one mismatched literal.
    let mut csr2 = CsrWatchBuild::default();
    csr2.count(Lit::pos(Var::new(0)));
    csr2.layout(4);
    // Diverge in the blocker (always compiled; the clause-id field is
    // feature-gated).
    csr2.fill(
        Lit::pos(Var::new(0)),
        Watcher::new(ClauseId::new(8), ClauseRef::NULL, Lit::pos(Var::new(1))),
    );
    let (_, _, bad2) = wl.csr_shadow_compare(2, &csr2);
    assert_eq!(bad2, 1);
}

/// A tiny deterministic LCG so the dual-write tests are reproducible.
struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn wk(code: u32, salt: u32) -> Watcher {
    // Distinct blockers per generation make order violations visible.
    Watcher::new(
        ClauseId::new(code),
        ClauseRef::NULL,
        Lit::from_code(code.wrapping_mul(31).wrapping_add(salt)),
    )
}

/// Reference model of the scan's list-level effect (the spec the
/// dual-write mirror implements): survivors in visit order (possibly
/// blocker-rewritten) followed by the unvisited tail.
fn model_scan(list: &[Watcher], script: &[Option<Option<Lit>>]) -> Vec<Watcher> {
    let mut out = Vec::new();
    let mut read = 0usize;
    for op in script {
        match op {
            Some(blocker) => {
                let mut w = list[read];
                if let Some(b) = blocker {
                    w.blocker = *b;
                }
                out.push(w);
                read += 1;
            }
            None => {
                read += 1;
                if read >= list.len() {
                    break; // ran past the list: callers never do this
                }
            }
        }
    }
    let unvisited = read.min(list.len());
    out.extend_from_slice(&list[unvisited..]);
    out
}

fn combined(csr: &CsrWatchLists, lit: Lit) -> Vec<Watcher> {
    let (p, o) = csr.spans(lit);
    p.iter().chain(o.iter()).copied().collect()
}

/// The dual-write mirror must reproduce the reference model's list
/// after arbitrary keep/remove sequences over a mixed primary/overflow
/// list – through many chained scans (drift chains) and early exits.
#[test]
fn csr_dual_write_scan_mirrors_reference_model() {
    use super::*;
    let v = |n: usize| Var::new(n as u32);
    let lit = Lit::pos(v(0));
    let mut rng = Lcg(0x5EED_1234);
    for trial in 0..200u32 {
        // Fresh CSR: 0..=5 primary entries, 0..=3 overflow entries.
        let n_prim = 1 + rng.below(5) as usize;
        let n_ovf = rng.below(4) as usize;
        let mut build = CsrWatchBuild::default();
        for i in 0..n_prim {
            build.count(lit);
            let _ = i;
        }
        build.layout(4);
        let mut genctr = 100 * trial;
        let mut reference: Vec<Watcher> = Vec::new();
        for _ in 0..n_prim {
            let w = wk(genctr, 0);
            genctr += 1;
            build.fill(lit, w);
            reference.push(w);
        }
        let mut csr = CsrWatchLists::default();
        csr.adopt_layout(build);
        for _ in 0..n_ovf {
            let w = wk(genctr, 0);
            genctr += 1;
            csr.push_overflow(lit, w);
            reference.push(w);
        }
        assert_eq!(combined(&csr, lit), reference, "baseline {trial}");

        // Chained scans: each notifies a scripted prefix then ends
        // (end == early exit, the conflict shape).
        for scan_round in 0..4u32 {
            csr.begin_scan(lit.index(), reference.len());
            let mut script: Vec<Option<Option<Lit>>> = Vec::new();
            let visits = if scan_round == 3 {
                reference.len() // full sweep on the last round
            } else {
                rng.below((reference.len() as u64) + 1) as usize
            };
            for _ in 0..visits {
                match rng.below(4) {
                    0 => {
                        csr.scan_remove(reference[script.len()].r);
                        script.push(None);
                    }
                    1 => {
                        csr.scan_keep(reference[script.len()], None);
                        script.push(Some(None));
                    }
                    _ => {
                        let b = Lit::from_code((rng.below(2000)) as u32);
                        csr.scan_keep(reference[script.len()], Some(b));
                        script.push(Some(Some(b)));
                    }
                }
            }
            csr.end_scan();
            reference = model_scan(&reference, &script);
            assert_eq!(
                combined(&csr, lit),
                reference,
                "trial {trial} scan {scan_round}"
            );
        }
    }
}

/// Watch moves append to the destination's overflow in arrival order,
/// and a mid-scan push into the scanned literal's own list is dropped
/// at `end_scan` – exactly what the `Vec` put-back overwrite does.
#[test]
fn csr_dual_write_moves_and_self_push_parity() {
    use super::*;
    let v = |n: usize| Var::new(n as u32);
    let a = Lit::pos(v(0));
    let b = Lit::neg(v(1));
    let mut build = CsrWatchBuild::default();
    build.count(a);
    build.count(a);
    build.layout(4);
    let w0 = wk(10, 0);
    let w1 = wk(11, 0);
    build.fill(a, w0);
    build.fill(a, w1);
    let mut csr = CsrWatchLists::default();
    csr.adopt_layout(build);

    // Scan of `a`: keep w0, move w1 out to `b`, then push a fresh entry
    // back into `a` mid-scan (the repair-can-target-self shape).
    csr.begin_scan(a.index(), 2);
    csr.scan_keep(w0, None);
    let moved = Watcher::new(ClauseId::new(99), ClauseRef::NULL, Lit::from_code(77));
    csr.scan_remove(w1.r); // w1 leaves the list
    csr.scan_push(b, moved); // ...and lands in b's overflow
    let self_push = Watcher::new(ClauseId::new(98), ClauseRef::NULL, Lit::from_code(78));
    csr.scan_push(a, self_push); // dropped by end_scan (put-back parity)
    csr.end_scan();

    assert_eq!(combined(&csr, a), vec![w0]);
    assert_eq!(combined(&csr, b), vec![moved]);

    // A second scan of `b` with an early exit keeps its unvisited tail.
    csr.begin_scan(b.index(), 1);
    csr.end_scan();
    assert_eq!(combined(&csr, b), vec![moved]);
}

/// `WatchLists`-level dual bookkeeping: `add`, `remove_clause` and the
/// scan delegators keep the shadow equal to the `Vec` lists, the
/// drifted comparison confirms it, and a fabricated divergence is
/// detected (the diagnostic must never silently pass).
#[test]
fn watch_lists_dual_write_drifted_compare_round_trip() {
    use super::*;
    let v = |n: usize| Var::new(n as u32);
    let l0 = Lit::pos(v(0));
    let l1 = Lit::neg(v(1));
    let mut wl = WatchLists::new(4);
    // Attach the shadow baseline the way the rebuild does.
    let mut build = CsrWatchBuild::default();
    build.count(l0);
    build.count(l0);
    build.layout(8);
    let w0 = wk(1, 0);
    let w1 = wk(2, 0);
    build.fill(l0, w0);
    build.fill(l0, w1);
    let mut csr = CsrWatchLists::default();
    csr.adopt_layout(build);
    wl.csr_set(csr);
    assert!(wl.csr_active());

    // Cold-path drift: attach (overflow append) – then a clause
    // deletion keyed by ref. All unit-test watchers share
    // `ClauseRef::NULL` (no arena here), so `remove_clause` drops every
    // NULL-ref entry under the literal: coarse, but it exercises the
    // mirrored retain in both segments (order-preserving).
    let w2 = wk(3, 0);
    wl.add(l1, w2);
    wl.remove_clause(l0, w1.r);
    assert!(wl.get(l0).is_empty());

    // Scan drift through the WatchLists delegators. The scan body
    // writes the `Vec` itself; the delegator mirrors the same keep.
    wl.shadow_begin_scan(l1, 1);
    let parked = Lit::from_code(5);
    wl.get_mut(l1)[0].blocker = parked;
    wl.shadow_scan_keep(w2, Some(parked));
    wl.shadow_end_scan();
    let mut w2b = w2;
    w2b.blocker = parked;
    assert_eq!(wl.get(l1), &[w2b]);

    let (lits, entries, bad) = wl.csr_drifted_compare(4);
    assert_eq!(bad, 0);
    assert_eq!(entries, 1);
    assert_eq!(lits, 8);

    // Snapshot/restore round-trips both representations.
    let snap = wl.packed_snapshot();
    let mut wl2 = WatchLists::new(4);
    wl2.restore(snap);
    assert_eq!(wl2.get(l1), &[w2b]);
    let (_, _, bad2) = wl2.csr_drifted_compare(4);
    assert_eq!(bad2, 0);

    // A fabricated divergence is detected: a Vec-only mutation
    // (bypassing `add`, exactly what a missed mirror hook would be).
    let mut wl3 = wl2.clone();
    wl3.get_mut(l0).push(wk(42, 0));
    let (_, _, bad3) = wl3.csr_drifted_compare(4);
    assert_eq!(bad3, 1);
}
