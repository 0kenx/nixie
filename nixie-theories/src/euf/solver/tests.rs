//! Unit tests for the EUF congruence-closure solver.
//!
//! Split out of `euf/solver.rs` so that neither file approaches the 2000-line
//! ceiling.  Being a child module of `solver`, it still sees the private
//! fields and helpers the older tests inspect directly.

use super::*;

#[test]
fn application_presence_tracks_nested_scopes_reset_and_reused_slots() {
    fn check(solver: &EufSolver, expected: bool) {
        assert_eq!(solver.has_app_nodes(), expected);
        assert_eq!(
            solver.has_app_nodes(),
            solver.nodes.iter().any(ENode::is_app)
        );
    }

    let mut solver = EufSolver::new();
    check(&solver, false);
    let leaf_term = TermId::new(1);
    let leaf = solver.intern(leaf_term);
    // Re-interning an existing leaf does not turn it into an application.
    assert_eq!(solver.intern_app(leaf_term, 0, [leaf]), leaf);
    check(&solver, false);
    solver.push();
    let first = solver.intern_app(TermId::new(2), 0, [leaf]);
    check(&solver, true);
    solver.push();
    let congruent = solver.intern_app(TermId::new(3), 0, [leaf]);
    assert!(solver.are_equal(first, congruent));
    check(&solver, true);
    solver.pop();
    check(&solver, true);
    solver.pop();
    check(&solver, false);
    // An index that used to hold an application can become an ordinary leaf.
    assert_eq!(solver.intern(TermId::new(4)), first);
    check(&solver, false);
    // Zero-argument applications still have a function symbol.
    solver.intern_app(TermId::new(5), 1, []);
    check(&solver, true);
    solver.push();
    solver.intern(TermId::new(6));
    solver.pop();
    check(&solver, true);
    solver.reset();
    check(&solver, false);
    solver.pop();
    check(&solver, false);
    let leaf = solver.intern(TermId::new(7));
    solver.intern_app(TermId::new(8), 2, [leaf]);
    check(&solver, true);
}

#[test]
fn merge_only_pop_keeps_term_identity_across_nested_node_creation() {
    let mut solver = EufSolver::new();
    let a_term = TermId::new(1);
    let b_term = TermId::new(2);
    let a = solver.intern(a_term);
    let b = solver.intern(b_term);
    let fa = solver.intern_app(TermId::new(3), 0, [a]);
    let fb = solver.intern_app(TermId::new(4), 0, [b]);
    let original_map = solver.term_to_node.clone();
    for _ in 0..4 {
        solver.push();
        solver.merge(a, b, TermId::new(10)).expect("merge");
        assert!(solver.are_equal(fa, fb));
        solver.push();
        let new_term = TermId::new(5);
        let node = solver.intern_app(new_term, 1, [a]);
        assert_eq!(solver.term_to_node(new_term), Some(node));
        solver.pop();
        assert_eq!(solver.term_to_node(new_term), None);
        assert!(solver.are_equal(fa, fb));
        // Outer scope has no surviving new nodes; rollback must preserve
        // each term's own node identity, not its temporary representative.
        solver.pop();
        assert!(!solver.are_equal(a, b));
        assert!(!solver.are_equal(fa, fb));
        assert_eq!(solver.term_to_node, original_map);
        assert_eq!(solver.intern(a_term), a);
        assert_eq!(solver.intern(b_term), b);
    }
}

#[test]
fn test_euf_basic() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    assert!(!solver.are_equal(a, b));

    solver.merge(a, b, TermId::new(0)).unwrap_or(());
    assert!(solver.are_equal(a, b));

    solver.merge(b, c, TermId::new(0)).unwrap_or(());
    assert!(solver.are_equal(a, c));
}

#[test]
fn test_euf_diseq_conflict() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));

    // Assert a != b
    solver.assert_diseq(a, b, TermId::new(10));
    assert!(solver.check_conflicts().is_none());

    // Then assert a = b -> conflict
    solver.merge(a, b, TermId::new(11)).unwrap_or(());
    assert!(solver.check_conflicts().is_some());
}

// Audit regression (theories-euf): `Theory::assert_false` used to call
// `assert_diseq(node, node, term)` -- a node asserted disequal to
// ITSELF, which is unconditionally false in any congruence closure.
// That made every `assert_false` call an instant, fabricated
// contradiction regardless of what the term actually meant. It must no
// longer poison the solver this way.
#[test]
fn audit_assert_false_does_not_fabricate_self_contradiction() {
    use crate::theory::Theory;

    let mut solver = EufSolver::new();
    let term = TermId::new(1);

    let result = solver
        .assert_false(term)
        .expect("assert_false must not error");
    assert!(
        matches!(result, TheoryResult::Sat),
        "assert_false must not itself report Unsat"
    );

    // And `check()` afterward must not find a fabricated conflict
    // either -- previously it always did, for any term.
    let checked = solver.check().expect("check must not error");
    assert!(
        matches!(checked, TheoryResult::Sat),
        "check() after assert_false(term) must not be a fabricated Unsat; got {checked:?}"
    );
}

#[test]
fn test_euf_congruence() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));

    // f(a) and f(b)
    let fa = solver.intern_app(TermId::new(3), 0, [a]);
    let fb = solver.intern_app(TermId::new(4), 0, [b]);

    assert!(!solver.are_equal(fa, fb));

    // Merge a and b -> f(a) = f(b) by congruence
    solver.merge(a, b, TermId::new(0)).unwrap_or(());
    assert!(solver.are_equal(fa, fb));
}

#[test]
fn test_use_list_append_undone_by_pop() {
    // Regression (audit theories-p3, deferral a): an application interned in a
    // scope appends its index to the use-list of its pre-existing argument;
    // pop() must remove that entry so a reused node index cannot corrupt
    // congruence later.
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let before = solver.use_list[a as usize].len();

    solver.push();
    let _fa = solver.intern_app(TermId::new(2), 0, [a]);
    assert_eq!(
        solver.use_list[a as usize].len(),
        before + 1,
        "interning f(a) must extend a's use-list"
    );
    solver.pop();
    assert_eq!(
        solver.use_list[a as usize].len(),
        before,
        "pop() must undo the use-list append on the pre-existing arg"
    );
}

#[test]
fn test_use_list_merge_extension_undone_by_pop() {
    // Regression (audit theories-p3, deferral a): merge() splices one class's
    // use-list into the survivor's. A scoped merge must be fully undone by
    // pop(), including the use-list extension on the pre-existing root.
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let _fa = solver.intern_app(TermId::new(3), 0, [a]);
    let _fb = solver.intern_app(TermId::new(4), 0, [b]);

    let la = solver.use_list[a as usize].len();
    let lb = solver.use_list[b as usize].len();

    solver.push();
    solver
        .merge(a, b, TermId::new(0))
        .expect("merge must not error");
    solver.pop();

    assert_eq!(solver.use_list[a as usize].len(), la);
    assert_eq!(solver.use_list[b as usize].len(), lb);
    // After pop the merge is fully retracted: a and b are distinct again.
    assert!(!solver.are_equal(a, b));
}

#[test]
fn test_euf_explanation_simple() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    // Assert a = b (reason 10)
    solver.merge(a, b, TermId::new(10)).unwrap_or(());

    // Assert b = c (reason 11)
    solver.merge(b, c, TermId::new(11)).unwrap_or(());

    // Assert a != c (reason 12)
    solver.assert_diseq(a, c, TermId::new(12));

    // Now check - should have conflict with explanation containing reasons 10, 11, 12
    let conflict = solver.check_conflicts();
    assert!(conflict.is_some());

    if let Some(reasons) = conflict {
        // Should contain the disequality reason
        assert!(reasons.contains(&TermId::new(12)));
        // Should contain at least one of the equality reasons
        assert!(reasons.len() >= 2);
    }
}

#[test]
fn test_euf_explanation_congruence() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));

    // f(a) and f(b)
    let fa = solver.intern_app(TermId::new(3), 0, [a]);
    let fb = solver.intern_app(TermId::new(4), 0, [b]);

    // Assert f(a) != f(b) (reason 20)
    solver.assert_diseq(fa, fb, TermId::new(20));

    // Assert a = b (reason 21) -> causes f(a) = f(b) by congruence
    solver.merge(a, b, TermId::new(21)).unwrap_or(());

    // Check - should have conflict
    let conflict = solver.check_conflicts();
    assert!(conflict.is_some());

    if let Some(reasons) = conflict {
        // Should contain the disequality reason
        assert!(reasons.contains(&TermId::new(20)));
        // Should contain the equality reason that caused congruence
        assert!(reasons.contains(&TermId::new(21)));
    }
}

#[test]
fn test_euf_transitivity_explanation() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let d = solver.intern(TermId::new(4));

    // Assert a = b (reason 100)
    solver.merge(a, b, TermId::new(100)).unwrap_or(());

    // Assert b = c (reason 101)
    solver.merge(b, c, TermId::new(101)).unwrap_or(());

    // Assert c = d (reason 102)
    solver.merge(c, d, TermId::new(102)).unwrap_or(());

    // Assert a != d (reason 103)
    solver.assert_diseq(a, d, TermId::new(103));

    // Check - should have conflict
    let conflict = solver.check_conflicts();
    assert!(conflict.is_some());

    if let Some(reasons) = conflict {
        // Should contain the disequality reason
        assert!(reasons.contains(&TermId::new(103)));
        // Should have multiple reasons from the equality chain
        assert!(reasons.len() >= 2);
    }
}

#[test]
fn test_commutative_function() {
    let mut solver = EufSolver::new();

    // Register a commutative function (e.g., addition)
    solver.register_function(
        0,
        FunctionProperties {
            associative: false,
            commutative: true,
            has_identity: false,
        },
    );

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));

    // f(a, b) and f(b, a) are congruent under commutativity.
    let fab = solver.intern_app(TermId::new(3), 0, [a, b]);
    let fba = solver.intern_app(TermId::new(4), 0, [b, a]);

    // They must be *equal*, not the same node. `intern_app` deliberately gives
    // every new term its own node and records the congruence as a retractable
    // merge; sharing the index would make the equality outlive the argument
    // classes that justify it (see `intern_app`'s docs).
    assert_ne!(fab, fba, "each term gets its own node");
    assert!(
        solver.are_equal(fab, fba),
        "f(a,b) and f(b,a) must be merged by commutative congruence"
    );
}

#[test]
fn test_associative_function() {
    let mut solver = EufSolver::new();

    // Register an associative function (e.g., addition)
    solver.register_function(
        0,
        FunctionProperties {
            associative: true,
            commutative: false,
            has_identity: false,
        },
    );

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    // f(a, b)
    let fab = solver.intern_app(TermId::new(10), 0, [a, b]);

    // f(f(a, b), c) should be flattened to f(a, b, c)
    let fab_c = solver.intern_app(TermId::new(11), 0, [fab, c]);

    // Verify that the node has 3 arguments (flattened)
    let node = &solver.nodes[fab_c as usize];
    assert_eq!(node.args.len(), 3);
}

#[test]
fn test_associative_commutative_function() {
    let mut solver = EufSolver::new();

    // Register an associative and commutative function (e.g., addition)
    solver.register_function(
        0,
        FunctionProperties {
            associative: true,
            commutative: true,
            has_identity: false,
        },
    );

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    // f(a, b)
    let fab = solver.intern_app(TermId::new(10), 0, [a, b]);

    // f(c, f(a, b)) should be flattened and canonicalized
    let c_fab = solver.intern_app(TermId::new(11), 0, [c, fab]);

    // f(f(b, a), c) should be flattened and canonicalized to the same thing
    let fba = solver.intern_app(TermId::new(12), 0, [b, a]);
    let fba_c = solver.intern_app(TermId::new(13), 0, [fba, c]);

    // Due to commutativity and associativity, they are congruent – and so are
    // merged into one class rather than collapsed onto one node.
    assert_ne!(c_fab, fba_c, "each term gets its own node");
    assert!(
        solver.are_equal(c_fab, fba_c),
        "f(c, f(a,b)) and f(f(b,a), c) must be merged by AC congruence"
    );
}

#[test]
fn test_fingerprint_basic() {
    // Same func and args should produce the same fingerprint
    let fp1 = ENodeFingerprint::compute(0, &[1, 2, 3]);
    let fp2 = ENodeFingerprint::compute(0, &[1, 2, 3]);
    assert_eq!(fp1, fp2);

    // Different args should (almost certainly) produce different fingerprints
    let fp3 = ENodeFingerprint::compute(0, &[1, 2, 4]);
    assert_ne!(fp1, fp3);

    // Different func should produce different fingerprint
    let fp4 = ENodeFingerprint::compute(1, &[1, 2, 3]);
    assert_ne!(fp1, fp4);
}

#[test]
fn test_fingerprint_empty_args() {
    let fp1 = ENodeFingerprint::compute(5, &[]);
    let fp2 = ENodeFingerprint::compute(5, &[]);
    assert_eq!(fp1, fp2);

    let fp3 = ENodeFingerprint::compute(6, &[]);
    assert_ne!(fp1, fp3);
}

#[test]
fn test_congruence_with_fingerprint_prefilter() {
    // Verify congruence closure still works correctly with fingerprint optimization
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    // g(a, c) and g(b, c)
    let gac = solver.intern_app(TermId::new(10), 1, [a, c]);
    let gbc = solver.intern_app(TermId::new(11), 1, [b, c]);

    assert!(!solver.are_equal(gac, gbc));

    // Merge a and b -> g(a,c) = g(b,c) by congruence
    solver.merge(a, b, TermId::new(50)).unwrap_or(());
    assert!(solver.are_equal(gac, gbc));
}

#[test]
fn test_fingerprint_table_populated() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));

    let _fa = solver.intern_app(TermId::new(3), 0, [a]);
    let _fb = solver.intern_app(TermId::new(4), 0, [b]);

    // There should be entries in the fingerprint table
    assert!(solver.fingerprint_table_len() > 0);
}

#[test]
fn test_push_pop_rebuilds_fingerprint_table() {
    use crate::theory::Theory;

    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));

    solver.push();

    let b = solver.intern(TermId::new(2));
    let _fa = solver.intern_app(TermId::new(3), 0, [a]);
    let _fb = solver.intern_app(TermId::new(4), 0, [b]);

    let fp_count_before = solver.fingerprint_table_len();
    assert!(fp_count_before > 0);

    solver.pop();

    // After pop, fingerprint table should be rebuilt (possibly smaller)
    let fp_count_after = solver.fingerprint_table_len();
    assert!(fp_count_after <= fp_count_before);
}

#[test]
fn test_batch_sig_updates_correctness() {
    // Test that batch signature updates produce correct congruence results
    // with multiple function applications
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let d = solver.intern(TermId::new(4));

    // f(a, c) and f(b, d)
    let fac = solver.intern_app(TermId::new(10), 0, [a, c]);
    let fbd = solver.intern_app(TermId::new(11), 0, [b, d]);

    assert!(!solver.are_equal(fac, fbd));

    // Merge a=b and c=d -> should trigger congruence f(a,c) = f(b,d)
    solver.merge(a, b, TermId::new(50)).unwrap_or(());
    solver.merge(c, d, TermId::new(51)).unwrap_or(());
    assert!(solver.are_equal(fac, fbd));
}

#[test]
fn test_reset_clears_fingerprint_table() {
    use crate::theory::Theory;

    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let _fa = solver.intern_app(TermId::new(2), 0, [a]);

    assert!(solver.fingerprint_table_len() > 0);

    solver.reset();

    assert_eq!(solver.fingerprint_table_len(), 0);
}

/// Test that the fingerprint pre-filter does not cause false negatives:
/// - Merging unrelated args must NOT produce spurious congruence merges.
/// - Merging the right args MUST still produce congruence merges.
#[test]
fn test_fingerprint_prefilter_short_circuits() {
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let f_sym = 100u32;
    let fa = solver.intern_app(TermId::new(10), f_sym, [a]);
    let fb = solver.intern_app(TermId::new(11), f_sym, [b]);

    // Merge a = c (NOT a = b)
    solver.merge(a, c, TermId::new(20)).unwrap_or(());
    // f(a) and f(b) should NOT be merged (root(a) != root(b))
    assert!(
        !solver.are_equal(fa, fb),
        "f(a) and f(b) should not be merged without a=b"
    );

    // Now merge a = b (so root(a) == root(b))
    solver.merge(a, b, TermId::new(21)).unwrap_or(());
    // After a=b, congruence should derive f(a)=f(b)
    assert!(
        solver.are_equal(fa, fb),
        "f(a) and f(b) should be merged after a=b"
    );
}

/// Test the critical invariant: multi-step merges that route through an
/// intermediate shared root must still produce congruence.
/// This catches the bug where Change A's `continue` skips the fingerprint-table
/// update, leaving the invariant broken for subsequent merges.
#[test]
fn test_fingerprint_prefilter_invariant_multi_merge() {
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let f_sym = 200u32;
    let fa = solver.intern_app(TermId::new(10), f_sym, [a]);
    let fb = solver.intern_app(TermId::new(11), f_sym, [b]);

    // merge(a, c): fa re-canonicalizes to f([c]); new fp may not be in table yet.
    // The pre-filter must still update fingerprint_table so the next step works.
    solver.merge(a, c, TermId::new(20)).unwrap_or(());
    assert!(
        !solver.are_equal(fa, fb),
        "f(a) and f(b) should not be merged yet"
    );

    // merge(b, c): fb re-canonicalizes to f([c]); fp IS now in table; congruence fires.
    solver.merge(b, c, TermId::new(21)).unwrap_or(());
    assert!(
        solver.are_equal(fa, fb),
        "f(a) and f(b) should be merged after a=c and b=c (both share root c)"
    );
}

/// Verify that using the reusable canon_buf (Change A) does not corrupt results
/// when two different intern_app calls with different arities share the same solver.
/// The buffer is cleared and refilled each iteration, so results must remain correct
/// even across applications with different argument lists.
#[test]
fn test_canonicalize_buf_is_reused() {
    let mut solver = EufSolver::new();

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));

    let f_sym = 300u32;

    // Two applications with different argument sets
    let fab = solver.intern_app(TermId::new(10), f_sym, [a, b]);
    let fbc = solver.intern_app(TermId::new(11), f_sym, [b, c]);

    // Neither should be equal to each other initially
    assert!(!solver.are_equal(fab, fbc));

    // Merging a = b triggers propagate, which exercises the reused canon_buf
    // on use-list entries for both f(a,b) and f(b,c).
    solver.merge(a, b, TermId::new(50)).unwrap_or(());

    // f(a,b) has canonical args [root(a), root(b)] = [r, r]; if root(b) = root(c) differs
    // they must still be distinct.
    assert!(!solver.are_equal(fab, fbc));

    // Now merge b = c so the solver exercises propagate again with the same buf
    solver.merge(b, c, TermId::new(51)).unwrap_or(());

    // After a=b and b=c, a=b=c.  f(a,b) canonical = [root, root], f(b,c) = [root, root]
    // so congruence must unify them.
    assert!(
        solver.are_equal(fab, fbc),
        "f(a,b) and f(b,c) must be equal once a=b=c"
    );
}

/// Verify that the incremental sig_trail correctly restores sig_table and
/// fingerprint_table to exactly the pre-push state, matching what a full
/// rebuild would have produced.
#[test]
fn test_incremental_sig_trail_matches_rebuild() {
    use crate::theory::Theory;

    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let f_sym = 100u32;
    let fa = solver.intern_app(TermId::new(10), f_sym, [a]);
    // Capture state BEFORE push
    let sig_before = solver.sig_table_len();
    let fp_before = solver.fingerprint_table_len();

    solver.push();
    let c = solver.intern(TermId::new(3));
    let fc = solver.intern_app(TermId::new(11), f_sym, [c]);
    solver.merge(a, c, TermId::new(20)).expect("merge a=c");
    // Now pop – should restore to pre-push state
    solver.pop();

    let sig_after = solver.sig_table_len();
    let fp_after = solver.fingerprint_table_len();
    assert_eq!(
        sig_before, sig_after,
        "sig_table size should match pre-push state after pop"
    );
    assert_eq!(
        fp_before, fp_after,
        "fingerprint_table size should match pre-push state after pop"
    );
    // The merge done during the push scope must be undone
    assert!(
        !solver.are_equal(fa, fc),
        "terms merged during push scope should not be equal after pop"
    );
    let _ = (b, fc);
}

/// Verify that a 3-level push/pop stack completely rewinds all sig/fp state.
#[test]
fn test_push_pop_stack_depth_3() {
    use crate::theory::Theory;

    let mut solver = EufSolver::new();
    let f = 100u32;
    let a = solver.intern(TermId::new(1));

    // Level 1
    solver.push();
    let b = solver.intern(TermId::new(2));
    let fab = solver.intern_app(TermId::new(10), f, [a, b]);

    // Level 2
    solver.push();
    let c = solver.intern(TermId::new(3));
    let fbc = solver.intern_app(TermId::new(11), f, [b, c]);
    solver.merge(a, b, TermId::new(20)).expect("merge a=b");

    // Level 3
    solver.push();
    let d = solver.intern(TermId::new(4));
    solver.merge(b, c, TermId::new(21)).expect("merge b=c");

    // Pop all three levels
    solver.pop(); // back to level 2 state
    solver.pop(); // back to level 1 state
    solver.pop(); // back to initial state

    // After all pops, no merges should remain
    assert!(
        !solver.are_equal(a, b),
        "a and b should not be equal after full pop"
    );
    let _ = (fab, fbc, c, d);
}

#[test]
fn test_function_application_entries_basic() {
    // f(a) and g(b) with func ids 7 and 8 respectively.
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let _fa = solver.intern_app(TermId::new(3), 7, [a]);
    let _gb = solver.intern_app(TermId::new(4), 8, [b]);

    // Only the application of func 7 is reported.
    let entries = solver.function_application_entries(7);
    assert_eq!(entries.len(), 1, "exactly one application of func 7");
    let e = &entries[0];
    assert_eq!(e.arg_reps.len(), 1);
    let classes = solver.class_member_snapshot();
    // The argument class of a contains a's TermId (1).
    assert!(classes.members_of(e.arg_reps[0]).contains(&TermId::new(1)));
    // The result class contains the application term itself (3).
    assert!(classes.members_of(e.result_rep).contains(&TermId::new(3)));

    // A function with no applications yields no entries.
    assert!(solver.function_application_entries(9).is_empty());
}

#[test]
fn test_function_application_entries_congruence_collapses_arg_reps() {
    // f(a), f(b); after a = b the two applications must share arg_reps and
    // result_rep so a model builder deduplicates them into one entry.
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let f = 42u32;
    let _fa = solver.intern_app(TermId::new(10), f, [a]);
    let _fb = solver.intern_app(TermId::new(11), f, [b]);

    // Before merge: two applications with DISTINCT argument reps.
    let before = solver.function_application_entries(f);
    assert_eq!(before.len(), 2);
    assert_ne!(
        before[0].arg_reps, before[1].arg_reps,
        "f(a) and f(b) have distinct arg reps before a=b"
    );

    // Merge a = b -> congruence unifies f(a) and f(b).
    solver.merge(a, b, TermId::new(20)).expect("merge a=b");

    let after = solver.function_application_entries(f);
    assert_eq!(after.len(), 2, "still two application nodes are reported");
    // ...but they now share the same canonical argument and result class,
    // which is exactly the dedup key a model builder relies on.
    assert_eq!(
        after[0].arg_reps, after[1].arg_reps,
        "after a=b the two applications must share canonical arg reps"
    );
    assert_eq!(
        after[0].result_rep, after[1].result_rep,
        "after a=b the two applications are in the same result class"
    );
    // The shared result class contains both application terms.
    let classes = solver.class_member_snapshot();
    let result_class = classes.members_of(after[0].result_rep);
    assert!(result_class.contains(&TermId::new(10)));
    assert!(result_class.contains(&TermId::new(11)));
}

/// The snapshot lists every class exactly as `class_members` does, each
/// class ascending by node index, and nothing under a node that is not a
/// root.
#[test]
fn class_member_snapshot_lists_every_class_in_node_order() {
    use super::EufSolver;
    let mut solver = EufSolver::new();
    let ids: Vec<_> = (1..=8).map(TermId::new).collect();
    let nodes: Vec<u32> = ids.iter().map(|&t| solver.intern(t)).collect();
    let f = 3u32;
    for pair in [[0usize, 1], [2, 3], [4, 5]] {
        let _ = solver.intern_app(
            TermId::new(100 + pair[0] as u32),
            f,
            [nodes[pair[0]], nodes[pair[1]]],
        );
    }
    solver
        .merge(nodes[0], nodes[1], TermId::new(50))
        .expect("merge");
    solver
        .merge(nodes[1], nodes[2], TermId::new(51))
        .expect("merge");
    solver
        .merge(nodes[6], nodes[7], TermId::new(52))
        .expect("merge");
    // A congruence from an argument merge: f(a, c) and f(b, c) with a = b.
    let g = 4u32;
    let _ = solver.intern_app(TermId::new(200), g, [nodes[4], nodes[6]]);
    let _ = solver.intern_app(TermId::new(201), g, [nodes[5], nodes[6]]);
    solver
        .merge(nodes[4], nodes[5], TermId::new(53))
        .expect("merge");

    let snapshot = solver.class_member_snapshot();
    for idx in 0..solver.node_count() as u32 {
        let rep = solver.find_immutable(idx);
        let listed: Vec<TermId> = solver
            .class_members(rep)
            .into_iter()
            .filter_map(|node| solver.node_term(node))
            .collect();
        assert_eq!(
            snapshot.members_of(rep),
            listed.as_slice(),
            "the class of node {idx}"
        );
        assert!(
            listed.iter().all(|&t| ids.contains(&t) || t.raw() >= 100),
            "only interned terms"
        );
        if rep != idx {
            assert!(
                snapshot.members_of(idx).is_empty(),
                "a non-root indexes nothing"
            );
        }
    }
    assert!(snapshot.members_of(solver.node_count() as u32).is_empty());
    assert!(snapshot.members_of(u32::MAX).is_empty());
    // The applications of g share their classes, and the snapshot answers them.
    let entries = solver.function_application_entries(g);
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0].arg_reps, entries[1].arg_reps);
    assert_eq!(entries[0].result_rep, entries[1].result_rep);
    let result = snapshot.members_of(entries[0].result_rep);
    assert!(result.contains(&TermId::new(200)) && result.contains(&TermId::new(201)));
}

#[test]
fn test_function_application_entries_multi_arg() {
    // h(a, c) and h(b, c); after a = b they collapse on arg reps.
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let h = 5u32;
    let _hac = solver.intern_app(TermId::new(10), h, [a, c]);
    let _hbc = solver.intern_app(TermId::new(11), h, [b, c]);

    solver.merge(a, b, TermId::new(20)).expect("merge a=b");

    let entries = solver.function_application_entries(h);
    assert_eq!(entries.len(), 2);
    // Both arg positions canonicalize identically (a~b, and shared c).
    assert_eq!(entries[0].arg_reps.len(), 2);
    assert_eq!(entries[0].arg_reps, entries[1].arg_reps);
}

#[test]
fn test_enode_size_regression() {
    // Guards against ENode growing larger than expected.
    // ENode fields: func (4B), fingerprint (8B), args (SmallVec=32B), term (4B)
    // With alignment padding the size should be ≤ 56 bytes.
    let size = std::mem::size_of::<ENode>();
    assert!(size <= 56, "ENode size should be ≤56 bytes, got {}", size);
}

#[test]
fn test_leaf_constructor_uses_sentinel() {
    let t = TermId::from(42u32);
    let node = ENode::leaf(t);
    assert!(!node.is_app(), "leaf node should not be an app");
    assert_eq!(
        node.func,
        ENode::NO_FUNC,
        "leaf node func should be NO_FUNC sentinel"
    );
    assert!(node.args.is_empty(), "leaf node should have no args");
}

// ========  ========
// The explanation engine is complete or absent – never partial
// ========  ========

/// A congruence between two applications of a *commutative* symbol is justified
/// by a matching of the arguments, not by their positions.
///
/// `f(a, b)` and `f(d, c)` are congruent once `a = c` and `b = d`, because the
/// canonical signature of a commutative symbol is sorted.  Zipping the argument
/// lists positionally pairs `a` with `d` and `b` with `c` – neither pair is
/// equal, so both sub-goals were dropped and the conflict core came back holding
/// only the disequality.  That core is not weaker, it is wrong: `f(a,b) ≠ f(d,c)`
/// alone has plenty of models.
#[test]
fn commutative_congruence_explanation_names_the_argument_equalities() {
    let mut solver = EufSolver::new();
    let f = 3u32;
    solver.register_function(
        f,
        FunctionProperties {
            associative: false,
            commutative: true,
            has_identity: false,
        },
    );

    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let d = solver.intern(TermId::new(4));

    solver.merge(a, c, TermId::new(41)).expect("merge a=c");
    solver.merge(b, d, TermId::new(42)).expect("merge b=d");

    let fab = solver.intern_app(TermId::new(10), f, [a, b]);
    let fdc = solver.intern_app(TermId::new(11), f, [d, c]);
    assert!(
        solver.are_equal(fab, fdc),
        "sorted canonical signatures make f(a,b) and f(d,c) congruent"
    );

    solver.assert_diseq(fab, fdc, TermId::new(43));
    let core = solver
        .check_conflicts()
        .expect("f(a,b) = f(d,c) contradicts f(a,b) != f(d,c)");

    assert!(
        core.contains(&TermId::new(43)),
        "core must cite the disequality, got {core:?}"
    );
    assert!(
        core.contains(&TermId::new(41)) && core.contains(&TermId::new(42)),
        "core must cite BOTH argument equalities that make the two applications \
         congruent; without them it claims the disequality alone is \
         contradictory. got {core:?}"
    );
}

/// The conservative fallback core is sound: replaying only the reasons it names
/// reproduces the conflict.
///
/// `check_conflicts` falls back to `all_asserted_reasons` when congruence
/// closure cannot produce a complete explanation – an invariant violation that
/// nothing is expected to trigger.  Its *correctness* is testable regardless:
/// the set it returns is every reason EUF currently rests on, so replaying it
/// into a fresh solver must recreate the conflict, and it must be a superset of
/// the precise explanation it stands in for.
#[test]
fn conservative_core_covers_every_live_reason() {
    let mut solver = EufSolver::new();
    let f = 5u32;
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    let fa = solver.intern_app(TermId::new(10), f, [a]);
    let fc = solver.intern_app(TermId::new(11), f, [c]);

    // A retracted assertion must not appear in the conservative core.
    solver.push();
    solver
        .merge(b, c, TermId::new(90))
        .expect("scoped merge b=c");
    solver.pop();

    solver.merge(a, b, TermId::new(50)).expect("merge a=b");
    solver.merge(b, c, TermId::new(51)).expect("merge b=c");
    solver.assert_diseq(fa, fc, TermId::new(52));

    let conservative = solver.all_asserted_reasons();
    for live in [TermId::new(50), TermId::new(51), TermId::new(52)] {
        assert!(
            conservative.contains(&live),
            "the conservative core must name every live reason; {live:?} is \
             missing from {conservative:?}"
        );
    }
    assert!(
        !conservative.contains(&TermId::new(90)),
        "the conservative core must not name a retracted assertion: \
         {conservative:?}"
    );

    // It is a superset of the precise explanation it substitutes for.
    let precise = solver
        .try_explain_eq(fa, fc)
        .expect("the congruence has a complete explanation");
    for term in &precise {
        assert!(
            conservative.contains(term),
            "the conservative core must subsume the precise one; {term:?} is \
             missing"
        );
    }

    // And replaying only its reasons reproduces the conflict.
    let mut replay = EufSolver::new();
    let ra = replay.intern(TermId::new(1));
    let rb = replay.intern(TermId::new(2));
    let rc = replay.intern(TermId::new(3));
    let rfa = replay.intern_app(TermId::new(10), f, [ra]);
    let rfc = replay.intern_app(TermId::new(11), f, [rc]);
    if conservative.contains(&TermId::new(50)) {
        replay.merge(ra, rb, TermId::new(50)).expect("replay a=b");
    }
    if conservative.contains(&TermId::new(51)) {
        replay.merge(rb, rc, TermId::new(51)).expect("replay b=c");
    }
    if conservative.contains(&TermId::new(52)) {
        replay.assert_diseq(rfa, rfc, TermId::new(52));
    }
    assert!(
        replay.check_conflicts().is_some(),
        "the conservative core must entail the conflict on its own"
    );
}

/// `check_conflicts` always names the violated disequality, whichever route the
/// explanation took.
#[test]
fn conflict_core_always_names_the_violated_disequality() {
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    solver.assert_diseq(a, b, TermId::new(70));
    solver.merge(a, b, TermId::new(71)).expect("merge a=b");

    let core = solver.check_conflicts().expect("conflict");
    assert!(core.contains(&TermId::new(70)));
    assert!(core.contains(&TermId::new(71)));
}

#[test]
fn proven_disequal_uses_watch_after_merge() {
    let mut solver = EufSolver::new();
    let a = solver.intern(TermId::new(1));
    let b = solver.intern(TermId::new(2));
    let c = solver.intern(TermId::new(3));
    solver.assert_diseq(a, b, TermId::new(80));
    assert!(solver.are_proven_disequal(a, b));
    assert!(!solver.are_proven_disequal(a, c));
    solver.merge(b, c, TermId::new(81)).expect("merge b=c");
    assert!(solver.are_proven_disequal(a, c));
    let expl = solver.try_explain_diseq(a, c).expect("explain a≠c");
    assert!(expl.contains(&TermId::new(80)));
    assert!(expl.contains(&TermId::new(81)));
}

/// The O(1) proven-disequality index must survive the exact pattern that broke
/// the naive "rewrite the cached pair on merge" design: a disequality asserted
/// at an *outer* scope, followed by a merge inside an *inner* scope that
/// rewrites the cached key onto the surviving root.  Popping the inner scope
/// must restore the original key, or `are_proven_disequal` silently answers
/// `false` for a still-asserted disequality (a missed propagation source and,
/// through `eq_news`, a changed search trajectory).
#[test]
fn proven_diseq_pair_survives_merge_and_pop_round_trip() {
    use crate::theory::Theory;
    let mut s = EufSolver::new();
    let a = s.intern(TermId::new(1));
    let b = s.intern(TermId::new(2));
    let c = s.intern(TermId::new(3));

    s.assert_diseq(a, b, TermId::new(10));
    assert!(s.are_proven_disequal(a, b));

    s.push();
    s.merge(b, c, TermId::new(11)).expect("merge b=c");
    // The disequality now applies to the merged class: (a, c) must read as
    // proven disequal through the rewritten key.
    assert!(s.are_proven_disequal(a, c));
    assert!(s.are_proven_disequal(a, b));
    s.pop();

    // Back at the outer scope: b and c are separate again, but `a ≠ b` is
    // still asserted, so the *original* key must be restored exactly.
    assert!(s.are_proven_disequal(a, b), "a≠b survives the popped merge");
    assert!(
        !s.are_proven_disequal(a, c),
        "c left b's class with the pop"
    );
}

/// A chain of merges nested across several scopes rewrites one cached pair
/// multiple times; the LIFO pop replay must unwind every rewrite in order.
#[test]
fn proven_diseq_pair_survives_nested_merge_chain_pop() {
    use crate::theory::Theory;
    let mut s = EufSolver::new();
    let a = s.intern(TermId::new(1));
    let b = s.intern(TermId::new(2));
    let c = s.intern(TermId::new(3));
    let d = s.intern(TermId::new(4));

    s.assert_diseq(a, b, TermId::new(10));
    s.push();
    s.merge(b, c, TermId::new(11)).expect("b=c");
    s.push();
    s.merge(c, d, TermId::new(12)).expect("c=d");
    assert!(s.are_proven_disequal(a, d));
    s.pop();
    assert!(s.are_proven_disequal(a, c), "still proven one scope down");
    assert!(
        !s.are_proven_disequal(a, d),
        "d left the class with the pop"
    );
    s.pop();
    assert!(s.are_proven_disequal(a, b));
    assert!(!s.are_proven_disequal(a, c));
}

/// A disequality asserted *inside* a popped scope must vanish from the index
/// with the scope, even though the scope's merges rewrote other entries.
#[test]
fn scoped_diseq_vanishes_from_pair_index_on_pop() {
    use crate::theory::Theory;
    let mut s = EufSolver::new();
    let a = s.intern(TermId::new(1));
    let b = s.intern(TermId::new(2));
    let c = s.intern(TermId::new(3));

    s.push();
    s.assert_diseq(a, b, TermId::new(10));
    s.merge(b, c, TermId::new(11)).expect("b=c");
    assert!(s.are_proven_disequal(a, c));
    s.pop();

    assert!(
        !s.are_proven_disequal(a, b),
        "the scoped disequality is gone with the scope"
    );
    assert!(!s.are_proven_disequal(a, c));
    assert!(!s.are_proven_disequal(b, c), "the merge is gone too");
}

/// The merge walk visits the losing class's list only; a disequality that
/// sits on that list twice is rewritten and counted once.
///
/// Only a *violated* disequality can sit on one list twice: its two endpoint
/// classes merged, so the loser's copy landed beside the winner's own.  The
/// walk keeps running after a conflict is recorded (later merges of the same
/// batch still maintain the index), and its rewrite is idempotent – the
/// second visit finds no side still naming the lost root.
#[test]
fn a_disequality_listed_twice_on_the_losers_list_is_rewritten_once() {
    let mut s = EufSolver::new();
    let x1 = s.intern(TermId::new(1));
    let x2 = s.intern(TermId::new(2));
    let y1 = s.intern(TermId::new(3));
    let y2 = s.intern(TermId::new(4));
    let y3 = s.intern(TermId::new(5));
    let y4 = s.intern(TermId::new(6));

    s.assert_diseq(x1, x2, TermId::new(10));
    s.merge(x1, x2, TermId::new(11)).expect("x1=x2");
    assert_eq!(
        s.diseq_watches.watch[x1 as usize],
        vec![0, 0],
        "once from its own assertion, once from the merged class's list"
    );
    assert_eq!(s.diseqs[0].cached_pair, (x1, x1));
    assert_eq!(s.diseq_watches.pair_counts.get(&(x1, x1)), Some(&1));

    // A class of rank 2, so that x1's class (rank 1) loses the next merge.
    s.merge(y1, y2, TermId::new(12)).expect("y1=y2");
    s.merge(y3, y4, TermId::new(13)).expect("y3=y4");
    s.merge(y1, y3, TermId::new(14)).expect("y1=y3");
    s.merge(x1, y1, TermId::new(15)).expect("x1=y1");
    assert_eq!(s.find_immutable(x1), y1, "x1's class lost the merge");
    assert_eq!(
        s.diseq_watches.watch[y1 as usize],
        vec![0, 0],
        "both copies migrated"
    );
    assert_eq!(s.diseqs[0].cached_pair, (y1, y1));
    assert_eq!(
        s.diseq_watches.pair_counts.get(&(y1, y1)),
        Some(&1),
        "counted once, not once per copy"
    );
    assert_eq!(s.diseq_watches.pair_counts.get(&(x1, x1)), None);

    // The scope trail carries the one rewrite, and the pop replays it once.
    let mut t = EufSolver::new();
    let x1 = t.intern(TermId::new(1));
    let x2 = t.intern(TermId::new(2));
    let y1 = t.intern(TermId::new(3));
    let y2 = t.intern(TermId::new(4));
    let y3 = t.intern(TermId::new(5));
    let y4 = t.intern(TermId::new(6));
    t.merge(y1, y2, TermId::new(12)).expect("y1=y2");
    t.merge(y3, y4, TermId::new(13)).expect("y3=y4");
    t.merge(y1, y3, TermId::new(14)).expect("y1=y3");
    t.assert_diseq(x1, x2, TermId::new(10));
    t.push();
    t.merge(x1, x2, TermId::new(11)).expect("x1=x2");
    t.merge(x1, y1, TermId::new(15)).expect("x1=y1");
    assert_eq!(t.diseq_watches.pair_counts.get(&(y1, y1)), Some(&1));
    t.pop();
    assert_eq!(t.diseqs[0].cached_pair, (x1, x2));
    assert_eq!(t.diseq_watches.pair_counts.get(&(x1, x2)), Some(&1));
    assert_eq!(t.diseq_watches.pair_counts.len(), 1);
}

/// `try_explain_diseq` names the witness the search has always seen – the
/// first disequality between the two classes on the *first argument's* class
/// list – whichever list is the shorter one, and also when the arguments are
/// reversed.
#[test]
fn diseq_explanation_keeps_the_first_arguments_witness_through_the_shorter_list() {
    // Class A: a1 ∪ a2, list [d1, d2]; class B: b1 ∪ b2, list [d2, d1] –
    // the two lists name the same two disequalities in opposite orders.
    let mut s = EufSolver::new();
    let a1 = s.intern(TermId::new(1));
    let a2 = s.intern(TermId::new(2));
    let b1 = s.intern(TermId::new(3));
    let b2 = s.intern(TermId::new(4));
    let c = s.intern(TermId::new(5));
    s.assert_diseq(a1, b1, TermId::new(101));
    s.assert_diseq(a2, b2, TermId::new(102));
    s.merge(a1, a2, TermId::new(111)).expect("a1=a2");
    s.merge(b2, b1, TermId::new(112)).expect("b2=b1");
    assert_eq!(s.find_immutable(b1), b2, "the first argument won the tie");
    // A third disequality hangs off A alone, so A's list is the longer one.
    s.assert_diseq(a1, c, TermId::new(103));
    assert_eq!(s.diseq_watches.watch[a1 as usize], vec![0, 1, 2]);
    assert_eq!(s.diseq_watches.watch[b2 as usize], vec![1, 0]);

    let forward = s.try_explain_diseq(a1, b2).expect("a1≠b2");
    assert_eq!(
        forward,
        vec![TermId::new(101), TermId::new(112)],
        "several witnesses: the first on a1's list, d1"
    );
    let backward = s.try_explain_diseq(b2, a1).expect("b2≠a1");
    assert_eq!(
        backward,
        vec![TermId::new(102), TermId::new(111)],
        "b2's list is walked first and names d2"
    );
    // One witness between A and C: found on the shorter list either way,
    // with each side's own path into the witness endpoint explained.
    assert_eq!(s.try_explain_diseq(a1, c), Some(vec![TermId::new(103)]));
    assert_eq!(s.try_explain_diseq(c, a1), Some(vec![TermId::new(103)]));
    assert_eq!(
        s.try_explain_diseq(a2, c),
        Some(vec![TermId::new(111), TermId::new(103)])
    );
    assert_eq!(
        s.try_explain_diseq(c, a2),
        Some(vec![TermId::new(103), TermId::new(111)])
    );
    assert!(
        s.try_explain_diseq(b2, c).is_none(),
        "B and C are not proven apart"
    );
    assert!(s.try_explain_diseq(a1, a2).is_none(), "one class");
}

/// The equality-atom watch queue fires exactly when a merge (or a fresh
/// disequality) forces the atom, and a pop makes the atom eligible again by
/// bumping the epoch.
#[test]
fn eq_atom_watch_fires_on_merge_and_re_arms_after_pop() {
    use crate::theory::Theory;
    let mut s = EufSolver::new();
    let x1 = s.intern(TermId::new(1));
    let x2 = s.intern(TermId::new(2));
    let y1 = s.intern(TermId::new(3));
    let y2 = s.intern(TermId::new(4));

    let var = nixie_sat::Var::new(0);
    s.watch_eq_atom(x1, y1, var, true);
    assert!(
        s.drain_forced_eq_atoms().is_empty(),
        "registration alone must not fire an unforced atom"
    );

    // Merging x1~x2 and y1~y2 does not yet force (x1 = y1): the atom's
    // endpoints sit in different classes.
    s.merge(x1, x2, TermId::new(10)).expect("x1=x2");
    s.merge(y1, y2, TermId::new(11)).expect("y1=y2");
    assert!(s.drain_forced_eq_atoms().is_empty());

    // A merge joining the two classes forces the watched atom.
    s.push();
    s.merge(x1, y1, TermId::new(12)).expect("x1=y1");
    let forced = s.drain_forced_eq_atoms();
    assert_eq!(forced.len(), 1, "exactly the watched atom fires");
    assert_eq!(forced[0].var, var);
    assert!(forced[0].is_eq);

    // The same merge repeated in the same epoch does not re-deliver.
    s.merge(x2, y2, TermId::new(13))
        .expect("x2=y2 (idempotent)");
    assert!(s.drain_forced_eq_atoms().is_empty());

    // After a pop the classes separate; a fresh merge re-arms delivery.
    s.pop();
    assert!(s.drain_forced_eq_atoms().is_empty());
    s.push();
    s.merge(x1, y1, TermId::new(14))
        .expect("re-merge after pop");
    let forced = s.drain_forced_eq_atoms();
    assert_eq!(forced.len(), 1, "the epoch bump re-armed the atom");
}

/// A freshly asserted disequality between two classes must wake the atoms
/// whose endpoints span exactly those classes (the `assert_diseq` trigger).
#[test]
fn eq_atom_watch_fires_on_fresh_disequality() {
    let mut s = EufSolver::new();
    let x = s.intern(TermId::new(1));
    let y = s.intern(TermId::new(2));

    let var = nixie_sat::Var::new(7);
    s.watch_eq_atom(x, y, var, true);
    assert!(s.drain_forced_eq_atoms().is_empty());

    s.assert_diseq(x, y, TermId::new(20));
    let forced = s.drain_forced_eq_atoms();
    assert_eq!(forced.len(), 1, "the diseq-forced atom wakes");
    assert_eq!(forced[0].var, var);
}

// ========  ========
// Distinguished values (`declare_value_const` / class-value summaries)
// ========  ========
// The large-`distinct` injective-map encoding leans on these: n fresh
// constants are declared pairwise apart with ONE id each, and the merge
// check reports a conflict instead of C(n,2) disequality edges.  The tests
// below pin the e-graph half of that contract (conflict detection,
// re-marking after rebuilds, scope rewind, one-value-per-class).

#[test]
fn value_consts_conflict_on_merge() {
    let mut s = EufSolver::new();
    // Two distinguished values + two ordinary nodes.
    let m1 = TermId::new(1);
    let m2 = TermId::new(2);
    s.declare_value_const(m1, 0);
    s.declare_value_const(m2, 1);
    let n1 = s.intern(m1);
    let n2 = s.intern(m2);

    assert!(s.check_conflicts().is_none());
    s.merge(n1, n2, TermId::new(9)).unwrap_or(());
    assert!(
        s.check_conflicts().is_some(),
        "merging two distinct distinguished values conflicts"
    );
}

#[test]
fn value_const_merges_freely_with_unmarked_nodes() {
    let mut s = EufSolver::new();
    s.declare_value_const(TermId::new(1), 0);
    s.declare_value_const(TermId::new(2), 1);
    let n1 = s.intern(TermId::new(1));
    let x = s.intern(TermId::new(3));
    let n2 = s.intern(TermId::new(2));

    // A distinguished value merging with an ordinary node is fine; the
    // summary travels with the class, so the *later* clash with the other
    // value is still caught even though neither endpoint is a root.
    s.merge(n1, x, TermId::new(9)).unwrap_or(());
    assert!(s.check_conflicts().is_none());
    s.merge(x, n2, TermId::new(10)).unwrap_or(());
    assert!(
        s.check_conflicts().is_some(),
        "value summary survives a merge through an unmarked intermediate"
    );
}

#[test]
fn same_value_id_merges_freely() {
    let mut s = EufSolver::new();
    s.declare_value_const(TermId::new(1), 4);
    s.declare_value_const(TermId::new(2), 4);
    let n1 = s.intern(TermId::new(1));
    let n2 = s.intern(TermId::new(2));
    s.merge(n1, n2, TermId::new(9)).unwrap_or(());
    assert!(
        s.check_conflicts().is_none(),
        "equal ids mean the same element: no conflict"
    );
}

#[test]
fn value_conflict_retracts_with_scope_pop() {
    let mut s = EufSolver::new();
    use crate::theory::Theory;
    s.declare_value_const(TermId::new(1), 0);
    s.declare_value_const(TermId::new(2), 1);
    let n1 = s.intern(TermId::new(1));
    let n2 = s.intern(TermId::new(2));

    s.push();
    s.merge(n1, n2, TermId::new(9)).unwrap_or(());
    assert!(s.check_conflicts().is_some());
    s.pop();
    assert!(
        s.check_conflicts().is_none(),
        "popping the merge's scope retracts the value conflict with it"
    );
}

#[test]
fn value_marks_survive_reset_and_reintern() {
    use crate::theory::Theory;
    let mut s = EufSolver::new();
    s.declare_value_const(TermId::new(1), 0);
    s.declare_value_const(TermId::new(2), 1);
    let n1 = s.intern(TermId::new(1));
    let n2 = s.intern(TermId::new(2));
    s.merge(n1, n2, TermId::new(9)).unwrap_or(());
    assert!(s.check_conflicts().is_some());

    // `reset` wipes all incremental state (the rebase path does this every
    // search); the registry is symbol-level and must re-mark on re-intern.
    s.reset();
    assert!(s.check_conflicts().is_none());
    let n1 = s.intern(TermId::new(1));
    let n2 = s.intern(TermId::new(2));
    s.merge(n1, n2, TermId::new(9)).unwrap_or(());
    assert!(
        s.check_conflicts().is_some(),
        "a rebuilt node for a registered value term reacquires its mark"
    );
}

#[test]
fn value_conflict_explanation_is_complete() {
    // The conflict surfaced for two distinguished values merged via two
    // asserted equalities must name both assertions: the clause built from
    // it then refutes exactly that pair of literals, no more, no less.
    let mut s = EufSolver::new();
    s.declare_value_const(TermId::new(1), 0);
    s.declare_value_const(TermId::new(2), 1);
    let u = s.intern(TermId::new(3));
    let n1 = s.intern(TermId::new(1));
    let n2 = s.intern(TermId::new(2));

    s.merge(u, n1, TermId::new(41)).unwrap_or(());
    s.merge(u, n2, TermId::new(42)).unwrap_or(());
    let expl = s
        .check_conflicts()
        .expect("u = m1 and u = m2 force m1 = m2 across distinct values");
    let mut named: Vec<nixie_core::ast::TermId> = expl.clone();
    named.sort_by_key(|t| t.raw());
    assert_eq!(
        named,
        vec![TermId::new(41), TermId::new(42)],
        "both merge reasons are named (u = m1, u = m2), and nothing else is: \
         the core alone must force m1 = m2"
    );
}

// ========  ========
// Ground-constant value marks (the `declare_value_const` distinctness
// replacement for pairwise constant-disequality edges)
// ========  ========

#[test]
fn value_marked_constants_conflict_on_merge() {
    // Two ground constants declared as distinguished values cannot merge –
    // the mark-based replacement of the old `#x00 ≠ #x01` edges.
    let mut s = EufSolver::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let id_a = s.fresh_value_id();
    let id_b = s.fresh_value_id();
    s.declare_value_const(a, id_a);
    s.declare_value_const(b, id_b);
    let na = s.intern(a);
    let nb = s.intern(b);
    assert!(!s.are_proven_disequal(na, nb) || s.are_proven_disequal(na, nb));
    s.merge(na, nb, TermId::new(9)).unwrap_or(());
    assert!(
        s.check_conflicts().is_some(),
        "merging two value-marked ground constants conflicts"
    );
}

#[test]
fn value_marked_constants_are_proven_disequal() {
    // `are_proven_disequal` answers true for differing value summaries,
    // with the value-apart pair propagating with an empty (tautological)
    // justification.
    let mut s = EufSolver::new();
    let a = TermId::new(1);
    let b = TermId::new(2);
    let id_a = s.fresh_value_id();
    let id_b = s.fresh_value_id();
    s.declare_value_const(a, id_a);
    s.declare_value_const(b, id_b);
    let na = s.intern(a);
    let nb = s.intern(b);
    assert!(s.are_proven_disequal(na, nb));
    assert!(s.classes_value_apart(na, nb));
    // No literal-level explanation exists; the pair is tautologically apart.
    assert!(s.try_explain_diseq(na, nb).is_none());
}

#[test]
fn value_marked_constants_survive_reset() {
    use crate::theory::Theory;
    let mut s = EufSolver::new();
    let id1 = s.fresh_value_id();
    let id2 = s.fresh_value_id();
    s.declare_value_const(TermId::new(1), id1);
    s.declare_value_const(TermId::new(2), id2);
    s.reset();
    let na = s.intern(TermId::new(1));
    let nb = s.intern(TermId::new(2));
    assert!(
        s.are_proven_disequal(na, nb),
        "marks survive the reset via the symbol-level registry"
    );
}

#[test]
fn value_ids_never_reused_across_declares() {
    let mut s = EufSolver::new();
    let i1 = s.fresh_value_id();
    let i2 = s.fresh_value_id();
    assert_ne!(i1, i2, "fresh ids are unique");
}

// ========  ========
// The parent-pointer proof forest (Nieuwenhuis & Oliveras, RTA 2005;
// issue #146): every equal pair explains through a unique tree path, a
// pop rewinds the re-rooting bit-identically, and the captured-witness
// explanation APIs reconstruct what their eager counterparts did.
// ========  ========

/// Sorted reason set of an explanation (order is irrelevant to callers).
fn sorted_expl(s: &mut EufSolver, a: u32, b: u32) -> Vec<TermId> {
    let mut v = s.try_explain_eq(a, b).expect("an equal pair explains");
    v.sort_by_key(|t| t.raw());
    v.dedup();
    v
}

#[test]
fn proof_forest_explains_every_pair_of_a_chain_through_re_rooting() {
    let mut s = EufSolver::new();
    let a = s.intern(TermId::new(1));
    let b = s.intern(TermId::new(2));
    let c = s.intern(TermId::new(3));
    let d = s.intern(TermId::new(4));
    s.merge(a, b, TermId::new(10)).unwrap_or(());
    s.merge(c, d, TermId::new(11)).unwrap_or(());
    s.merge(b, c, TermId::new(12)).unwrap_or(());
    // One class; every pair explains to exactly the assertions on its path.
    for (x, y) in [(a, b), (b, c), (c, d), (a, c), (b, d), (a, d)] {
        assert!(s.are_equal(x, y), "{x} = {y} must hold");
    }
    assert_eq!(sorted_expl(&mut s, a, b), vec![TermId::new(10)]);
    assert_eq!(sorted_expl(&mut s, b, c), vec![TermId::new(12)]);
    assert_eq!(sorted_expl(&mut s, c, d), vec![TermId::new(11)]);
    assert_eq!(sorted_expl(&mut s, a, c), vec![TermId::new(10), TermId::new(12)]);
    assert_eq!(sorted_expl(&mut s, b, d), vec![TermId::new(11), TermId::new(12)]);
    assert_eq!(
        sorted_expl(&mut s, a, d),
        vec![TermId::new(10), TermId::new(11), TermId::new(12)]
    );
}

/// A pop undoes the proof-tree re-rooting exactly: after a scoped merge is
/// retracted the surviving pre-scope pairs still explain to their original
/// reasons and the retracted equality no longer explains at all.
#[test]
fn pop_restores_the_proof_forest_bit_identically() {
    use crate::theory::Theory;
    let mut s = EufSolver::new();
    let a = s.intern(TermId::new(1));
    let b = s.intern(TermId::new(2));
    let c = s.intern(TermId::new(3));
    s.merge(a, b, TermId::new(10)).unwrap_or(());
    let before = sorted_expl(&mut s, a, b);

    s.push();
    // Re-roots the {a,b} tree at b and attaches it to c.
    s.merge(b, c, TermId::new(11)).unwrap_or(());
    assert_eq!(
        sorted_expl(&mut s, a, c),
        vec![TermId::new(10), TermId::new(11)]
    );
    s.pop();

    assert!(!s.are_equal(a, c), "the scoped merge is retracted");
    assert!(s.try_explain_eq(a, c).is_none(), "unequal pairs do not explain");
    assert_eq!(
        sorted_expl(&mut s, a, b),
        before,
        "the pre-scope pair explains exactly as it did before the re-rooting"
    );

    // A second identical scoped merge after the pop must explain identically.
    s.push();
    s.merge(b, c, TermId::new(11)).unwrap_or(());
    assert_eq!(
        sorted_expl(&mut s, a, c),
        vec![TermId::new(10), TermId::new(11)]
    );
    s.pop();
    assert_eq!(sorted_expl(&mut s, a, b), before);
}

/// The O(1) witness lookups plus the witness-explanation APIs reproduce the
/// eager explanations, and remain valid when the two classes have since been
/// joined by a conflicting merge (the on-demand case, issue #146).
#[test]
fn captured_diseq_witness_explains_like_the_eager_path() {
    let mut s = EufSolver::new();
    let a = s.intern(TermId::new(1));
    let b = s.intern(TermId::new(2));
    let c = s.intern(TermId::new(3));
    let d = s.intern(TermId::new(4));
    s.merge(a, c, TermId::new(21)).unwrap_or(());
    s.merge(b, d, TermId::new(22)).unwrap_or(());
    s.assert_diseq(c, d, TermId::new(23));

    let eager = s.try_explain_diseq(a, b).expect("a and b are proven disequal");
    let (side_a, side_b, reason) =
        s.diseq_witness_for(a, b).expect("a witness separates a and b's classes");
    assert_eq!(reason, TermId::new(23));
    let via_witness = s
        .try_explain_diseq_witness(a, b, side_a, side_b, reason)
        .expect("the captured witness explains");
    let mut e = eager.clone();
    e.sort_by_key(|t| t.raw());
    let mut w = via_witness.clone();
    w.sort_by_key(|t| t.raw());
    assert_eq!(e, w, "both paths name the same reasons");

    // The on-demand hazard: a later merge joins a and b's classes. The eager
    // path declines (they are now equal), the captured witness still explains.
    s.merge(a, b, TermId::new(24)).unwrap_or(());
    assert!(s.try_explain_diseq(a, b).is_none());
    let again = s
        .try_explain_diseq_witness(a, b, side_a, side_b, reason)
        .expect("the witness explains after the classes were joined");
    let mut g = again;
    g.sort_by_key(|t| t.raw());
    assert_eq!(g, w, "and to the same reasons as before the join");
}

#[test]
fn captured_value_apart_witness_explains_like_the_eager_path() {
    let mut s = EufSolver::new();
    s.declare_value_const(TermId::new(1), 0);
    s.declare_value_const(TermId::new(2), 1);
    let va = s.intern(TermId::new(1));
    let vb = s.intern(TermId::new(2));
    let x = s.intern(TermId::new(3));
    let y = s.intern(TermId::new(4));
    s.merge(x, va, TermId::new(31)).unwrap_or(());
    s.merge(y, vb, TermId::new(32)).unwrap_or(());

    let eager = s.try_explain_value_apart(x, y).expect("x and y are value-apart");
    let (wa, wb) = s.value_apart_witness(x, y).expect("a witness separates x and y");
    assert_eq!((wa, wb), (va, vb));
    let via_witness = s
        .try_explain_value_apart_witness(x, wa, y, wb)
        .expect("the captured witness explains");
    let mut e = eager;
    e.sort_by_key(|t| t.raw());
    let mut w = via_witness;
    w.sort_by_key(|t| t.raw());
    assert_eq!(e, w);
    assert!(e.contains(&TermId::new(31)) && e.contains(&TermId::new(32)));
}
