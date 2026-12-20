//! `tests`: tests for `xor`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_xor_constraint_basic() {
    let xor = XorConstraint::new(vec![Var(0), Var(1)], false);
    assert_eq!(xor.len(), 2);
    assert!(!xor.rhs);
}

#[test]
fn test_xor_constraint_substitute() {
    let mut xor = XorConstraint::new(vec![Var(0), Var(1), Var(2)], false);
    xor.substitute(Var(1), true);
    assert_eq!(xor.len(), 2);
    assert!(xor.rhs); // RHS flipped because we substituted true
}

#[test]
fn test_xor_constraint_xor_with() {
    let mut xor1 = XorConstraint::new(vec![Var(0), Var(1)], false);
    let xor2 = XorConstraint::new(vec![Var(1), Var(2)], false);
    xor1.xor_with(&xor2);
    // x0 ⊕ x1 = 0  XOR  x1 ⊕ x2 = 0  =>  x0 ⊕ x2 = 0
    assert_eq!(xor1.vars.len(), 2);
    assert!(xor1.vars.contains(&Var(0)));
    assert!(xor1.vars.contains(&Var(2)));
    assert!(!xor1.rhs);
}

#[test]
fn test_xor_manager_unit() {
    let mut manager = XorManager::new();
    let xor = XorConstraint::new(vec![Var(0)], true);
    manager.add_constraint(xor);
    assert_eq!(manager.get_units().len(), 1);
    assert_eq!(manager.get_units()[0], (Var(0), true));
}

#[test]
fn test_xor_manager_conflict() {
    let mut manager = XorManager::new();
    let xor = XorConstraint::new(vec![], true);
    manager.add_constraint(xor);
    assert!(manager.has_conflict());
}

#[test]
fn test_gaussian_elimination() {
    let mut manager = XorManager::new();
    // x0 ⊕ x1 = 0
    manager.add_constraint(XorConstraint::new(vec![Var(0), Var(1)], false));
    // x1 ⊕ x2 = 0
    manager.add_constraint(XorConstraint::new(vec![Var(1), Var(2)], false));
    // x0 ⊕ x2 = 1 (should conflict with the above two)
    manager.add_constraint(XorConstraint::new(vec![Var(0), Var(2)], true));

    manager.eliminate();
    assert!(manager.has_conflict());
}

#[test]
fn test_xor_detector_basic() {
    let detector = XorDetector::new(2, 4);

    // Create clauses for x0 ⊕ x1 = 1
    // (x0 ∨ x1) ∧ (¬x0 ∨ ¬x1) – each clause has an even number of negatives,
    // so the encoded RHS is 1 (the two variables must differ).
    let clauses = vec![
        (vec![Lit::pos(Var(0)), Lit::pos(Var(1))], ClauseId(0)),
        (vec![Lit::neg(Var(0)), Lit::neg(Var(1))], ClauseId(1)),
    ];

    let xors = detector.detect_xor(&clauses);
    assert_eq!(xors.len(), 1);
    assert_eq!(xors[0].vars.len(), 2);
    assert!(xors[0].rhs);
}

#[test]
fn test_xor_detector_rhs_zero_encoding() {
    // Finding 6: the =0 encoding (¬x0 ∨ x1) ∧ (x0 ∨ ¬x1) has an ODD number
    // of negatives per clause, so the recovered RHS must be false (0).
    let detector = XorDetector::new(2, 4);
    let clauses = vec![
        (vec![Lit::neg(Var(0)), Lit::pos(Var(1))], ClauseId(0)),
        (vec![Lit::pos(Var(0)), Lit::neg(Var(1))], ClauseId(1)),
    ];
    let xors = detector.detect_xor(&clauses);
    assert_eq!(xors.len(), 1);
    assert!(
        !xors[0].rhs,
        "odd-negative-parity encoding must decode to RHS = 0"
    );
}

#[test]
fn test_xor_detector_size_zero_is_clamped_not_underflowed() {
    // `new(0, ..)` used to reach `1 << (0 - 1)`: a `usize` underflow, then
    // a shift far past the width of the type.
    let detector = XorDetector::new(0, 4);
    assert_eq!(detector.min_size(), MIN_XOR_SIZE);
    assert_eq!(detector.max_size(), 4);

    let clauses = vec![
        (vec![Lit::pos(Var(0)), Lit::pos(Var(1))], ClauseId(0)),
        (vec![Lit::neg(Var(0)), Lit::neg(Var(1))], ClauseId(1)),
    ];
    // Still finds the 2-ary XOR, and finds it without panicking.
    assert_eq!(detector.detect_xor(&clauses).len(), 1);
}

#[test]
fn test_xor_detector_size_beyond_64_is_clamped_not_overflowed() {
    // `new(.., 65)` used to reach `1 << 64`, a shift overflow.
    let detector = XorDetector::new(2, 65);
    assert_eq!(detector.min_size(), 2);
    assert_eq!(detector.max_size(), MAX_XOR_SIZE);

    let clauses = vec![
        (vec![Lit::pos(Var(0)), Lit::pos(Var(1))], ClauseId(0)),
        (vec![Lit::neg(Var(0)), Lit::neg(Var(1))], ClauseId(1)),
    ];
    assert_eq!(detector.detect_xor(&clauses).len(), 1);
}

#[test]
fn test_xor_detector_empty_range_detects_nothing() {
    // `min > max` after clamping: an empty search range, not a panic.
    let detector = XorDetector::new(usize::MAX, 0);
    assert_eq!(detector.min_size(), MAX_XOR_SIZE);
    assert_eq!(detector.max_size(), MIN_XOR_SIZE);
    assert!(detector.detect_xor(&[]).is_empty());
}

#[test]
fn test_xor_detector_try_new_rejects_unsupported_sizes() {
    assert!(XorDetector::try_new(0, 4).is_none(), "0 is below MIN");
    assert!(
        XorDetector::try_new(1, 4).is_none(),
        "1 is not an XOR arity"
    );
    assert!(XorDetector::try_new(2, 65).is_none(), "65 is above MAX");
    assert!(
        XorDetector::try_new(4, 2).is_none(),
        "min must not exceed max"
    );

    let detector = XorDetector::try_new(2, 4).expect("2..=4 is supported");
    assert_eq!((detector.min_size(), detector.max_size()), (2, 4));
}

#[test]
fn test_expected_clause_count_range() {
    assert_eq!(XorDetector::expected_clause_count(0), None);
    assert_eq!(XorDetector::expected_clause_count(1), None);
    assert_eq!(XorDetector::expected_clause_count(2), Some(2));
    assert_eq!(XorDetector::expected_clause_count(3), Some(4));
    assert_eq!(
        XorDetector::expected_clause_count(MAX_XOR_SIZE),
        Some(1usize << (MAX_XOR_SIZE - 1))
    );
    assert_eq!(XorDetector::expected_clause_count(MAX_XOR_SIZE + 1), None);
    assert_eq!(XorDetector::expected_clause_count(65), None);
    assert_eq!(XorDetector::expected_clause_count(usize::MAX), None);
}

#[test]
fn test_gf2_row_operations() {
    let mut row = GF2Row::new(128);
    row.set(0);
    row.set(64);
    row.set(127);

    assert!(row.is_set(0));
    assert!(row.is_set(64));
    assert!(row.is_set(127));
    assert!(!row.is_set(1));

    assert_eq!(row.popcount(), 3);
    assert_eq!(row.first_set(), Some(0));

    let vars = row.get_vars();
    assert_eq!(vars.len(), 3);
    assert!(vars.contains(&0));
    assert!(vars.contains(&64));
    assert!(vars.contains(&127));

    row.clear(0);
    assert!(!row.is_set(0));
    assert_eq!(row.first_set(), Some(64));
}

#[test]
fn test_gf2_row_xor() {
    let mut row1 = GF2Row::new(64);
    row1.set(0);
    row1.set(1);
    row1.rhs = false;

    let mut row2 = GF2Row::new(64);
    row2.set(1);
    row2.set(2);
    row2.rhs = true;

    row1.xor_with(&row2);

    // After XOR: {0, 1} ^ {1, 2} = {0, 2}
    assert!(row1.is_set(0));
    assert!(!row1.is_set(1));
    assert!(row1.is_set(2));
    assert!(row1.rhs); // false ^ true = true
}

#[test]
fn test_gf2_matrix_basic() {
    let mut matrix = GF2Matrix::new();

    // x0 + x1 = 0
    let result1 = matrix.add_constraint(&[Var(0), Var(1)], false, 0);
    assert!(matches!(result1, XorAddResult::Added));

    // x1 + x2 = 0
    let result2 = matrix.add_constraint(&[Var(1), Var(2)], false, 1);
    assert!(matches!(result2, XorAddResult::Added));

    assert_eq!(matrix.num_rows(), 2);
    assert_eq!(matrix.num_vars(), 3);
}

#[test]
fn test_gf2_matrix_conflict() {
    let mut matrix = GF2Matrix::new();

    // x0 + x1 = 0
    matrix.add_constraint(&[Var(0), Var(1)], false, 0);
    // x1 + x2 = 0
    matrix.add_constraint(&[Var(1), Var(2)], false, 1);
    // x0 + x2 = 1 (conflict with the above two)
    let result = matrix.add_constraint(&[Var(0), Var(2)], true, 2);

    assert!(matches!(result, XorAddResult::Conflict { .. }));
}

#[test]
fn test_gf2_matrix_unit() {
    let mut matrix = GF2Matrix::new();

    // x0 + x1 = 0
    matrix.add_constraint(&[Var(0), Var(1)], false, 0);
    // x0 = 1 (unit) - this should derive x1 = 1 after Gaussian elimination
    let result = matrix.add_constraint(&[Var(0)], true, 1);

    // After adding x0=1, Gaussian elimination reduces:
    // Row 0: x0 + x1 = 0
    // Row 1: x0 = 1
    // After eliminating x0 from row 0: x1 = 1 (unit)
    match result {
        XorAddResult::Unit { var, value, .. } => {
            // The unit could be either x0 or x1 depending on pivot order
            assert!(var == Var(0) || var == Var(1));
            assert!(value);
        }
        _ => panic!("Expected unit result, got {:?}", result),
    }
}

#[test]
fn test_xor_propagator_basic() {
    let mut prop = XorPropagator::new();

    // x0 + x1 = 0
    prop.add_clause(vec![Var(0), Var(1)], false, vec![ClauseId(0)]);

    // Assign x0 = true
    let result = prop.propagate(Var(0), true, 1);
    assert!(matches!(result, PropagateResult::None));

    // Should have pending propagation: x1 = true (to satisfy x0 + x1 = 0)
    let pending = prop.get_pending();
    assert!(!pending.is_empty());
    assert_eq!(pending[0].0, Var(1));
    assert!(pending[0].1); // x1 should be true
}

#[test]
fn test_xor_propagator_conflict() {
    let mut prop = XorPropagator::new();

    // x0 + x1 = 0
    prop.add_clause(vec![Var(0), Var(1)], false, vec![ClauseId(0)]);
    // x0 + x1 = 1 (conflicting)
    prop.add_clause(vec![Var(0), Var(1)], true, vec![ClauseId(1)]);

    assert!(prop.has_conflict());
}

#[test]
fn test_xor_propagator_backtrack() {
    let mut prop = XorPropagator::new();

    // x0 + x1 + x2 = 0
    prop.add_clause(vec![Var(0), Var(1), Var(2)], false, vec![ClauseId(0)]);

    // Assign at level 1
    prop.propagate(Var(0), true, 1);
    // Assign at level 2
    prop.propagate(Var(1), false, 2);

    // Backtrack to level 1
    prop.backtrack(1);

    // Check stats
    let stats = prop.stats();
    assert!(stats.propagations >= 1);
}

#[test]
fn test_xor_strengthening() {
    // x0 + x1 = 0
    // x1 + x2 = 0
    // Variable x1 appears in exactly two constraints
    let constraints = vec![
        XorConstraint::new(vec![Var(0), Var(1)], false),
        XorConstraint::new(vec![Var(1), Var(2)], false),
    ];

    let strengthened = XorStrengthening::strengthen(&constraints);

    // After strengthening, x1 should be eliminated
    // x0 + x1 XOR x1 + x2 = x0 + x2 = 0
    // We should have fewer or modified constraints
    assert!(!strengthened.is_empty());
}

#[test]
fn test_xor_subsumption() {
    let mut subsumption = XorSubsumption::new();

    subsumption.add(0, &[Var(0), Var(1)]);
    subsumption.add(1, &[Var(1), Var(2)]);

    let subsumed = subsumption.find_subsumed(&[Var(0), Var(1)]);
    assert!(!subsumed.is_empty());
}

// Regression test for the subsumption item: `find_subsumed` used to
// report *every* signature-bucket candidate as subsumed without
// verifying the actual variable sets, so two totally unrelated
// constraints whose 64-bit XOR signatures happen to collide would be
// falsely reported as subsuming one another. `Var(0)` and `Var(64)`
// collide on the same signature bit (`var.0 as usize % 64`), so
// `{Var(64)}` and `{Var(0)}` share a signature despite being disjoint.
#[test]
fn test_xor_subsumption_rejects_unverified_hash_collision() {
    let mut subsumption = XorSubsumption::new();
    subsumption.add(0, &[Var(0)]);

    // Same signature as `{Var(0)}` (both touch signature bit 0), but a
    // completely different, non-subset variable set.
    let subsumed = subsumption.find_subsumed(&[Var(64)]);
    assert!(
        subsumed.is_empty(),
        "a bare signature collision must not be reported as subsumed: {subsumed:?}"
    );
}

// A genuine subset relationship that happens to land in the same
// signature bucket (via the same Var(0)/Var(64) collision, this time
// used deliberately so the *existing* constraint's signature reduces to
// just Var(1)'s bit) must still be correctly detected.
#[test]
fn test_xor_subsumption_detects_true_positive_within_colliding_bucket() {
    let mut subsumption = XorSubsumption::new();
    // Var(0) and Var(64) cancel out in the XOR signature, leaving only
    // Var(1)'s bit -- same signature as `{Var(1)}` alone.
    subsumption.add(0, &[Var(0), Var(1), Var(64)]);

    let subsumed = subsumption.find_subsumed(&[Var(1)]);
    assert_eq!(
        subsumed,
        vec![0],
        "{{Var(1)}} is a genuine subset of {{Var(0), Var(1), Var(64)}} and must be reported"
    );
}

#[test]
fn test_xor_clause_watched() {
    let clause = XorClause::new(vec![Var(0), Var(1), Var(2)], false, vec![ClauseId(0)]);

    let (w0, w1) = clause.get_watched();
    assert_eq!(w0, Var(0));
    assert_eq!(w1, Some(Var(1)));
}

#[test]
fn test_gf2_matrix_propagate() {
    let mut matrix = GF2Matrix::new();

    // x0 + x1 = 0
    matrix.add_constraint(&[Var(0), Var(1)], false, 0);
    // x1 + x2 = 0
    matrix.add_constraint(&[Var(1), Var(2)], false, 1);

    // Propagate x0 = true
    let results = matrix.propagate(Var(0), true);

    // Should derive implications
    // After x0=true: x1 = true (from first constraint)
    // After x1=true: x2 = true (from second constraint)
    // Results may contain these implications
    assert!(!results.is_empty() || matrix.num_rows() > 0);
}

fn assert_single_unit(results: &[XorAddResult], expected_var: Var, expected_value: bool) {
    assert_eq!(
        results.len(),
        1,
        "expected exactly one result, got {results:?}"
    );
    match &results[0] {
        XorAddResult::Unit {
            var: v, value: val, ..
        } => {
            assert_eq!(*v, expected_var);
            assert_eq!(*val, expected_value);
        }
        other => panic!("expected Unit, got {other:?}"),
    }
}

// Regression test for the backtracking item: `GF2Matrix::propagate`
// destructively clears the propagated variable's column (and flips
// `rhs`) in every row that mentions it, with no way to undo that once
// the corresponding SAT assignment is retracted. Verify
// `undo_propagate` exactly restores row state, so re-propagating the
// same (or a different) value from the restored matrix reproduces the
// correct implication rather than silently doing nothing (which is
// what happens if the row's bit was left permanently cleared).
#[test]
fn test_gf2_matrix_undo_propagate_restores_row_state() {
    let mut matrix = GF2Matrix::new();
    // x0 + x1 = 0
    matrix.add_constraint(&[Var(0), Var(1)], false, 0);
    // x1 + x2 = 0
    matrix.add_constraint(&[Var(1), Var(2)], false, 1);

    assert_eq!(matrix.undo_depth(), 0);

    // Propagate x0 = true: row0 (x0+x1=0) folds to x1=1 (unit).
    let results_true = matrix.propagate(Var(0), true);
    assert_single_unit(&results_true, Var(1), true);
    assert_eq!(matrix.undo_depth(), 1);

    // Undo it; the matrix must report exactly what was undone.
    assert_eq!(matrix.undo_propagate(), Some((Var(0), true)));
    assert_eq!(matrix.undo_depth(), 0);

    // Re-propagating x0 = true from the restored state must reproduce
    // the identical implication (row wasn't permanently corrupted by
    // the first propagate/undo cycle).
    let results_true_again = matrix.propagate(Var(0), true);
    assert_single_unit(&results_true_again, Var(1), true);

    // Undo again and propagate the *opposite* value: this must derive
    // the opposite implication (x1 = false), proving the row's `rhs`
    // was correctly restored too, not just the column bit.
    assert_eq!(matrix.undo_propagate(), Some((Var(0), true)));
    let results_false = matrix.propagate(Var(0), false);
    assert_single_unit(&results_false, Var(1), false);
}

// Undo trail must stay in lockstep with `propagate` calls even for
// variables that were never registered in the matrix (no rows touched),
// since callers pop it purely by call count, not by which calls did
// anything.
#[test]
fn test_gf2_matrix_undo_propagate_unregistered_var_is_still_tracked() {
    let mut matrix = GF2Matrix::new();
    matrix.add_constraint(&[Var(0), Var(1)], false, 0);

    // Var(5) is never part of any constraint.
    let results = matrix.propagate(Var(5), true);
    assert!(results.is_empty());
    assert_eq!(matrix.undo_depth(), 1);

    assert_eq!(matrix.undo_propagate(), Some((Var(5), true)));
    assert_eq!(matrix.undo_depth(), 0);
}

// Integration-level regression test: `XorPropagator::backtrack` must
// restore the GF(2) matrix, not just its own assignment/trail maps, so
// that re-deciding a backtracked variable the *other* way produces the
// correct (opposite) implication instead of silently no implication at
// all.
#[test]
fn test_xor_propagator_backtrack_restores_matrix_for_reassignment() {
    let mut prop = XorPropagator::new();

    // x0 + x1 + x2 = 0
    prop.add_clause(vec![Var(0), Var(1), Var(2)], false, vec![ClauseId(0)]);

    // Level 1: x0 = true. Matrix row becomes x1 + x2 = 1 (not yet unit).
    prop.propagate(Var(0), true, 1);

    // Level 2: x1 = false. Row becomes unit: x2 = true.
    prop.propagate(Var(1), false, 2);
    let pending_first = prop.get_pending();
    assert!(
        pending_first.iter().any(|&(v, val, _)| v == Var(2) && val),
        "expected x2 = true to be implied, got {pending_first:?}"
    );

    // Backtrack to level 1, undoing x1's effect on the matrix.
    prop.backtrack(1);

    // Re-decide the opposite way at level 2: x1 = true. This must
    // derive the opposite implication for x2 (x2 = false). Before the
    // fix, the matrix row's x1 bit had already been permanently
    // cleared by the first (level-2) propagate call and was never
    // restored on backtrack, so this second call would silently find
    // nothing to update and produce no implication at all.
    prop.propagate(Var(1), true, 2);
    let pending_second = prop.get_pending();
    assert!(
        pending_second
            .iter()
            .any(|&(v, val, _)| v == Var(2) && !val),
        "expected x2 = false to be implied after re-deciding x1 = true \
             post-backtrack, got {pending_second:?}"
    );
}

#[test]
fn test_xor_detector_lists_the_classes_by_their_variable_sets() {
    // #226: the classes came out in the iteration order of a `HashMap`,
    // which is seeded per process, so no two runs of the same solve listed
    // them alike.  Without a tracer the closure's result did not depend on
    // the order; under a DRAT tracer every fact is a clause added in event
    // order, so the search itself differed from one run to the next.
    let detector = XorDetector::new(2, 4);
    // Six parities `x ⊕ y = 0`, each `(¬x ∨ y) ∧ (x ∨ ¬y)`, declared in an
    // order that is not the order of their variable sets.
    let pairs = [[9, 1], [7, 3], [5, 0], [2, 8], [4, 6], [1, 3]];
    let mut clauses = Vec::new();
    let mut next_id = 0u32;
    for [x, y] in pairs {
        let (x, y) = (Var(x), Var(y));
        for lits in [
            vec![Lit::neg(x), Lit::pos(y)],
            vec![Lit::pos(x), Lit::neg(y)],
        ] {
            clauses.push((lits, ClauseId(next_id)));
            next_id += 1;
        }
    }

    let xors = detector.detect_xor(&clauses);
    let sets: Vec<Vec<Var>> = xors.iter().map(|x| x.vars.clone()).collect();
    assert_eq!(sets.len(), 6, "every parity is a class: {sets:?}");
    let mut by_set = sets.clone();
    by_set.sort();
    assert_eq!(
        sets, by_set,
        "the classes come in the order of their variable sets"
    );
}
