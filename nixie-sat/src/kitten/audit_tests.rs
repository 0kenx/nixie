//! `audit_tests`: tests for `kitten`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn elit(lit: i32) -> u32 {
    let var = lit.unsigned_abs() - 1;
    2 * var + u32::from(lit < 0)
}

/// `randomize_phases` must reproduce the C's 8×8-transposed bit
/// assignment: `phase[64k + 8m + j] = bit_k(k + 8j)` from draw `k`,
/// tail bits 0.. of the last draw (kitten.c `p[j] = (random >> j) & 0x0101..`).
#[test]
fn randomize_phases_matches_kissat_transposed_bits() {
    let mut k = Kitten::new();
    // 70 vars → 140 lits → capacity 256 lits → 128 phase slots:
    // two full 64-blocks, no tail.
    let lits: Vec<u32> = (1..=70).map(elit).collect();
    k.clause(&lits);
    assert!(k.size >= 256);
    let vars = k.size / 2;
    assert_eq!(vars % 64, 0);

    k.randomize_phases();

    // Replay the reference generator: a fresh kitten starts at
    // generator = initialized = 0, and randomize draws one value per
    // 64-block (the first before the block loop, the next after each
    // full block) – the port must consume identically.
    let mut generator = 0u64;
    for block in 0..vars / 64 {
        let random = next_random64(&mut generator);
        for n in 0..64 {
            let expected = ((random >> ((n / 8) + 8 * (n % 8))) & 1) as u8;
            assert_eq!(
                k.phases[block * 64 + n],
                expected,
                "phase[{}] in block {block}",
                block * 64 + n
            );
        }
    }
}

/// `randomize_phases` tail: positions past the last full block read
/// bits 0.. of the last draw.
#[test]
fn randomize_phases_tail_uses_last_draw_low_bits() {
    let mut k = Kitten::new();
    let lits: Vec<u32> = (1..=3).map(elit).collect();
    k.clause(&lits);
    // 3 vars → 6 lits → capacity 8 → 4 phase slots: no full block,
    // 4 tail bits from the first draw.
    assert_eq!(k.size, 8);
    k.randomize_phases();
    let mut generator = 0u64;
    let random = next_random64(&mut generator);
    for (i, &phase) in k.phases[..4].iter().enumerate() {
        assert_eq!(phase, ((random >> i) & 1) as u8);
    }
}

/// `shuffle_clauses` draws `j = pick_random(0, i)` – **exclusive**
/// upper bound (kitten.c `shuffle_unsigned_array`): `j ∈ [0, i-1]`,
/// a no-op only at `i == 0`. The resulting watch/units order must
/// match a simulation of exactly those draws, and the shuffled
/// lists must be permutations of the originals (no watch lost – the
/// compaction rewrite could have dropped entries).
#[test]
fn shuffle_clauses_matches_kissat_draws() {
    let mut k = Kitten::new();
    // 6 binaries (i, 7): every watch list involved holds one entry
    // per clause touching it, in insertion order.
    for i in 1..=6u32 {
        k.binary(elit(i as i32), elit(7));
    }
    let watches_before: Vec<Vec<(u32, u32, bool)>> = k
        .watches
        .iter()
        .map(|l| l.iter().map(|w| (w.blit, w.reference, w.binary)).collect())
        .collect();
    let units_before: Vec<u32> = k.units.clone();
    let generator_before = k.generator;

    k.shuffle_clauses();

    // Replay the reference draw sequence: queue shuffle first (one
    // draw per variable), then each watch list, then the units.
    let mut sim_gen = generator_before;
    let vars = (k.lits / 2) as u32;
    for _ in 0..vars {
        let _ = pick_random(&mut sim_gen, 0, vars);
    }
    let mut sim: Vec<Vec<(u32, u32, bool)>> = watches_before.clone();
    for list in sim.iter_mut() {
        for i in 0..list.len() {
            let j = pick_random(&mut sim_gen, 0, i as u32) as usize;
            if i > 0 && j != i {
                list.swap(i, j);
            }
        }
    }
    let mut sim_units = units_before.clone();
    for i in 0..sim_units.len() {
        let j = pick_random(&mut sim_gen, 0, i as u32) as usize;
        if i > 0 && j != i {
            sim_units.swap(i, j);
        }
    }
    assert_eq!(
        k.watches
            .iter()
            .map(|l| l
                .iter()
                .map(|w| (w.blit, w.reference, w.binary))
                .collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        sim,
        "watch lists must match the reference draws"
    );
    assert_eq!(k.units, sim_units, "units must match the reference draws");
}

/// After a solve that flushed root-level units off the trail
/// (`flush_trail` in `decide` keeps their values), a complete
/// backtrack must unassign them too – via the units list, exactly
/// like kitten.c. Otherwise root values persist across solves and
/// every later solve hot-starts.
#[test]
fn completely_backtrack_clears_flushed_root_units() {
    let mut k = Kitten::new();
    k.unit(elit(1)); // root unit
    k.clause(&[elit(1), elit(2)]); // needs a decision for x2 → flush fires
    assert_eq!(k.solve(), KittenResult::Satisfied);
    // The root trail was flushed by `decide` (values kept, trail
    // emptied) – the model value must be present before backtracking.
    assert_ne!(k.value(elit(1)), 0, "model value present before backtrack");
    k.completely_backtrack_to_root_level();
    for (i, &value) in k.values[..k.lits].iter().enumerate() {
        assert_eq!(value, 0, "all values cleared at root, lit {i}");
    }
    assert_eq!(k.unassigned as usize, k.lits / 2);
}

/// `traverse_core_ids` reports the caller-tagged ids of exactly the
/// original core clauses; `shrink_to_clausal_core` keeps only those,
/// and the shrunken formula still solves Inconsistent.
#[test]
fn core_ids_and_shrink_to_clausal_core_round() {
    let mut k = Kitten::new();
    k.track_antecedents();
    // (1∨2)(¬1∨2)(¬2) is unsat on its own; (5∨6) is not in the core.
    k.clause_with_id_and_exception(10, &[elit(1), elit(2)], INVALID);
    k.clause_with_id_and_exception(11, &[elit(-1), elit(2)], INVALID);
    k.clause_with_id_and_exception(12, &[elit(-2)], INVALID);
    k.clause_with_id_and_exception(13, &[elit(5), elit(6)], INVALID);
    assert_eq!(k.solve(), KittenResult::Inconsistent);
    let mut learned = 0u64;
    let original = k.compute_clausal_core(&mut learned);
    let mut ids: Vec<u32> = Vec::new();
    k.traverse_core_ids(|id| ids.push(id));
    ids.sort_unstable();
    assert_eq!(ids, vec![10, 11, 12]);
    assert_eq!(original as usize, ids.len());

    let arena_before = k.klauses.len();
    k.shrink_to_clausal_core();
    assert_eq!(k.status(), 0, "shrink resets to unsolved");
    assert!(k.klauses.len() < arena_before, "learned + non-core dropped");
    // The shrunken core is unsat and re-solves to Inconsistent.
    assert_eq!(k.solve(), KittenResult::Inconsistent);
    // And its core is now exactly the surviving originals.
    let mut learned2 = 0u64;
    let original2 = k.compute_clausal_core(&mut learned2);
    let mut ids2: Vec<u32> = Vec::new();
    k.traverse_core_ids(|id| ids2.push(id));
    assert_eq!(original2 as usize, ids2.len());
    assert_eq!(ids2.len(), 3);
}

/// Ref-space exhaustion (kissat fatals) latches `solve` to Unknown;
/// `clear` resets it and solving works again.
#[test]
fn exhausted_ref_space_is_unknown_until_clear() {
    let mut k = Kitten::new();
    k.unit(elit(1));
    k.exhausted = true;
    assert_eq!(k.solve(), KittenResult::Unknown);
    // Further clauses are refused (weaker formula – sound)…
    k.clause(&[elit(2), elit(3)]);
    assert_eq!(k.solve(), KittenResult::Unknown);
    // …and a clear restores a working solver.
    k.clear();
    k.unit(elit(1));
    assert_eq!(k.solve(), KittenResult::Satisfied);
}

/// The cooperative termination flag aborts the next decision as
/// Unknown (kissat `TERMINATED(kitten_terminated_1)`).
#[test]
fn termination_flag_aborts_solve_as_unknown() {
    let mut k = Kitten::new();
    // A formula needing decisions (free vars over binaries).
    for i in 1..=30u32 {
        let a = 2 * i;
        let b = 2 * (i + 1);
        k.clause(&[a, b]);
        k.clause(&[a ^ 1, b ^ 1]);
    }
    let flag = Arc::new(AtomicBool::new(false));
    k.set_termination(flag.clone());
    assert_eq!(k.solve(), KittenResult::Satisfied);
    flag.store(true, Ordering::Relaxed);
    k.assume(elit(-1)); // re-enter solving; decide must abort
    assert_eq!(k.solve(), KittenResult::Unknown);
    flag.store(false, Ordering::Relaxed);
    assert_eq!(k.solve(), KittenResult::Satisfied);
}

/// Release-mode contract guards: wrong-status API calls are honest
/// no-ops (0 / false / nothing), never fabricated answers. The
/// `debug_assert!`s fire on debug builds, so the misuse path is only
/// exercised when `debug_assertions` is off.
#[test]
fn contract_guards_are_honest_noops_in_release() {
    if cfg!(debug_assertions) {
        return;
    }
    let mut k = Kitten::new();
    k.clause(&[elit(1), elit(2)]);
    // Unsolved kitten: value/flip failed silently and honestly.
    assert_eq!(k.value(elit(1)), 0);
    assert!(!k.failed(elit(1)));
    assert!(!k.flip_literal(elit(1)));
    // compute/traverse without an inconsistent solve: no core.
    let mut learned = 0u64;
    assert_eq!(k.compute_clausal_core(&mut learned), 0);
    assert_eq!(learned, 0);
    let mut seen = 0;
    k.traverse_core_clauses(|_, _| seen += 1);
    assert_eq!(seen, 0);
    // …and the solver still answers correctly afterwards.
    assert_eq!(k.solve(), KittenResult::Satisfied);
}
