//! `stamped_lbd_equivalence`: tests for `conflict`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// The stamped hot-path LBD must agree with the reference
/// `contains`-scan implementation on *every* input, including repeated
/// calls (generation-counter reuse), level-0 literals, duplicate
/// literals, and level indices at/above the table's initial size.
#[test]
fn stamped_lbd_matches_reference_over_randomized_calls() {
    // Deterministic LCG so the property is reproducible.
    let mut state = 0x2545F4914F6CDD1Du64;
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state >> 33
    };

    for case in 0..200 {
        let n_vars = 2 + (next() % 40) as usize;
        let mut trail = Trail::new(n_vars);
        // Random number of decision levels; vars assigned in order.
        let n_levels = 1 + (next() % (n_vars as u64 + 3)) as usize;
        for _ in 0..n_levels {
            trail.new_decision_level();
            let vars_here = next() % 3;
            for k in 0..vars_here {
                let v = Var::new(((next() % n_vars as u64) as u32).min(n_vars as u32 - 1));
                let lit = if k % 2 == 0 { Lit::pos(v) } else { Lit::neg(v) };
                if !trail.is_assigned(v) {
                    trail.assign_decision(lit);
                }
            }
        }
        // NOTE: `n_levels` can exceed the number of *populated* levels;
        // assigning a literal at level L makes `trail.level` return L for
        // its var. Vars never assigned report level 0 and are excluded by
        // both implementations.

        let mut level_marks: Vec<u32> = Vec::new();
        let mut mark: u32 = 0;
        for _ in 0..5 {
            // Interleave calls of varying sizes; the stamp must survive
            // reuse across calls with overlapping level sets.
            let n_lits = 1 + (next() % 24) as usize;
            let mut lits: SmallVec<[Lit; 32]> = SmallVec::new();
            for _ in 0..n_lits {
                let v = Var::new((next() % n_vars as u64) as u32);
                let lit = if next() % 2 == 0 {
                    Lit::pos(v)
                } else {
                    Lit::neg(v)
                };
                lits.push(lit);
                // Occasional duplicate literal (allowed in raw walks).
                if next() % 4 == 0 {
                    lits.push(lit);
                }
            }
            let reference = super::tests::compute_lbd_from_literals(&lits, &trail);
            let stamped = compute_lbd_stamped(&mut level_marks, &mut mark, &lits, &trail);
            assert_eq!(
                reference, stamped,
                "case {case}: stamped LBD diverged from reference \
                     (n_vars={n_vars}, lits={n_lits})"
            );
        }
    }
}

/// The generation counter must be reusable after `u32` wraparound: the
/// wrapped value is simply a fresh id, and correctness never depends on
/// ordering.
#[test]
fn stamped_lbd_survives_mark_wraparound() {
    let n = 3;
    let mut trail = Trail::new(n);
    trail.new_decision_level();
    trail.assign_decision(Lit::pos(Var::new(0)));
    trail.new_decision_level();
    trail.assign_decision(Lit::pos(Var::new(1)));

    let lits = [Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];
    let mut level_marks: Vec<u32> = vec![0; 2];
    let mut mark = u32::MAX;
    let first = compute_lbd_stamped(&mut level_marks, &mut mark, &lits, &trail);
    assert_eq!(first, 2);
    let second = compute_lbd_stamped(&mut level_marks, &mut mark, &lits, &trail);
    assert_eq!(second, 2, "recount after wraparound must still be 2");
}
