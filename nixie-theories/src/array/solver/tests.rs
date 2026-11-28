//! `tests`: tests for `solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_array_basic() {
    let mut solver = ArraySolver::new();

    // Create an array and some indices
    let a = solver.intern_array(TermId::new(1));
    let i = solver.intern(TermId::new(2));
    let v = solver.intern(TermId::new(3));

    // store(a, i, v)
    let a_store = solver.intern_store(TermId::new(10), a, i, v);

    // select(store(a, i, v), i) should equal v
    let select = solver.intern_select(TermId::new(11), a_store, i);

    let result = solver.check().expect("test operation should succeed");
    // Result may be Sat or Propagate (propagating the equality)
    assert!(!matches!(result, TheoryResult::Unsat(_)));

    // After processing lemmas, select should be equal to v
    assert!(solver.are_equal(select, v));
}

#[test]
fn test_array_read_different_index() {
    let mut solver = ArraySolver::new();

    // Create an array and indices
    let a = solver.intern_array(TermId::new(1));
    let i = solver.intern(TermId::new(2));
    let j = solver.intern(TermId::new(3));
    let v = solver.intern(TermId::new(4));

    // Assert i != j
    solver.assert_diseq(i, j, TermId::new(100));

    // store(a, i, v)
    let a_store = solver.intern_store(TermId::new(10), a, i, v);

    // select(a, j) - original array at j
    let select_a_j = solver.intern_select(TermId::new(11), a, j);

    // select(store(a, i, v), j) - should equal select(a, j)
    let select_store_j = solver.intern_select(TermId::new(12), a_store, j);

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Sat));

    // After read-over-write-diff lemma, selects should be equal
    assert!(solver.are_equal(select_a_j, select_store_j));
}

#[test]
fn test_array_conflict() {
    let mut solver = ArraySolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));

    // Assert a != b
    solver.assert_diseq(a, b, TermId::new(100));

    // Then merge a = b
    solver
        .merge(a, b, TermId::new(101))
        .expect("test operation should succeed");

    let result = solver.check().expect("test operation should succeed");
    assert!(matches!(result, TheoryResult::Unsat(_)));
}

#[test]
fn test_array_push_pop() {
    let mut solver = ArraySolver::new();

    let a = solver.intern_array(TermId::new(1));
    let i = solver.intern(TermId::new(2));
    let v = solver.intern(TermId::new(3));

    solver.push();

    let _a_store = solver.intern_store(TermId::new(10), a, i, v);
    assert_eq!(solver.stores.len(), 1);

    solver.pop();

    assert_eq!(solver.stores.len(), 0);
}

#[test]
fn test_incremental_merge_undo() {
    let mut solver = ArraySolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    // Before merge, a and b are different
    assert!(!solver.are_equal(a, b));

    solver.push();

    // Merge a and b
    solver
        .merge(a, b, TermId::new(100))
        .expect("test operation should succeed");
    assert!(solver.are_equal(a, b));

    solver.push();

    // Merge b and c
    solver
        .merge(b, c, TermId::new(101))
        .expect("test operation should succeed");
    assert!(solver.are_equal(a, c));

    // Pop should undo b=c but keep a=b
    solver.pop();
    assert!(solver.are_equal(a, b));
    assert!(!solver.are_equal(a, c));

    // Pop should undo a=b
    solver.pop();
    assert!(!solver.are_equal(a, b));
}

#[test]
fn test_incremental_with_pending_lemmas() {
    let mut solver = ArraySolver::new();

    let a = solver.intern_array(TermId::new(1));
    let i = solver.intern(TermId::new(2));
    let v = solver.intern(TermId::new(3));

    solver.push();

    // Create store which adds a pending lemma
    let _a_store = solver.intern_store(TermId::new(10), a, i, v);
    let initial_lemmas = solver.pending_lemmas.len();
    assert!(initial_lemmas > 0);

    solver.push();

    // Add another store
    let j = solver.intern(TermId::new(4));
    let w = solver.intern(TermId::new(5));
    let _a_store2 = solver.intern_store(TermId::new(11), a, j, w);
    assert!(solver.pending_lemmas.len() > initial_lemmas);

    // Pop should restore lemmas count
    solver.pop();
    assert_eq!(solver.pending_lemmas.len(), initial_lemmas);

    solver.pop();
    assert_eq!(solver.pending_lemmas.len(), 0);
}

// Audit regression (theories-array): the read-over-write-DIFFERENT
// axiom (`select(store(a,i,v),j) = select(a,j)` when `i != j`) used to
// fire whenever the indices were merely "not currently known equal"
// (`!self.are_equal(...)`), rather than PROVEN disequal. Indices with
// no asserted relationship at all must NOT trigger this axiom, since
// they could still become equal later.
#[test]
fn audit_read_over_write_diff_requires_proven_disequal() {
    let mut solver = ArraySolver::new();

    let a = solver.intern_array(TermId::new(1));
    let i = solver.intern(TermId::new(2));
    let j = solver.intern(TermId::new(3));
    let v = solver.intern(TermId::new(4));

    // No relationship asserted between `i` and `j` at all.
    let a_store = solver.intern_store(TermId::new(10), a, i, v);
    let select_a_j = solver.intern_select(TermId::new(11), a, j);
    let select_store_j = solver.intern_select(TermId::new(12), a_store, j);

    let result = solver.check().expect("check should succeed");
    assert!(matches!(result, TheoryResult::Sat));

    // Must NOT have been merged: `i` and `j` are not proven disequal,
    // so asserting `select(store(a,i,v),j) = select(a,j)` would be
    // unsound if `i` and `j` later turn out equal (where the correct
    // value is `v`, not `select(a,j)`).
    assert!(
        !solver.are_equal(select_a_j, select_store_j),
        "read-over-write-diff must not fire without a proven disequality"
    );

    // Once `i != j` is actually proven, the axiom (queued eagerly at
    // `intern_select` time) must fire on the next `check()`.
    solver.assert_diseq(i, j, TermId::new(100));
    // Re-trigger axiom discovery: a fresh select forces
    // `check_read_over_write` to re-scan with the new disequality
    // in place (the original selects were queued before the
    // disequality existed).
    let _ = solver.intern_select(TermId::new(13), a_store, j);
    let result2 = solver.check().expect("check should succeed");
    assert!(matches!(result2, TheoryResult::Sat));
    assert!(
        solver.are_equal(select_a_j, select_store_j),
        "read-over-write-diff must fire once the indices are proven disequal"
    );
}

// Audit regression (theories-array): conflict explanations only cited
// the single merge reason that happened to trigger the check plus the
// disequality's own reason, omitting every OTHER merge in the chain
// that actually makes the two sides equal -- an over-strong (unsound)
// learned clause. The full chain must now be included.
#[test]
fn audit_conflict_includes_full_equality_chain() {
    let mut solver = ArraySolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let d = solver.intern(TermId::new(4));

    let r_ab = TermId::new(101);
    let r_bc = TermId::new(102);
    let r_cd = TermId::new(103);
    let r_diseq = TermId::new(200);

    // a != d
    solver.assert_diseq(a, d, r_diseq);

    // Chain: a = b = c = d (each an independent merge with its own
    // reason), which transitively forces a = d, contradicting a != d.
    solver.merge(a, b, r_ab).expect("merge should succeed");
    solver.merge(b, c, r_bc).expect("merge should succeed");
    solver.merge(c, d, r_cd).expect("merge should succeed");

    let result = solver.check().expect("check should succeed");
    match result {
        TheoryResult::Unsat(conflict) => {
            for r in [r_ab, r_bc, r_cd, r_diseq] {
                assert!(
                    conflict.contains(&r),
                    "conflict {conflict:?} must include every reason in the \
                         equality chain plus the disequality, missing {r:?}"
                );
            }
        }
        other => panic!("expected Unsat, got {other:?}"),
    }
}
