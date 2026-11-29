//! `blastable_memo_isolation_tests`: tests for `dispatch_pure_bv`, kept in a file of their own so the
//! production module holds no test code (issue #64).

//! The memo must be solver-owned, never thread-local: TermIds are
//! manager-relative, so two solvers on one thread reuse ids for
//! unrelated terms.  With a `thread_local!` memo, solver A's proven
//! positives read as positives in solver B – the exact id-collision
//! shape reproduced below (A's id-0 term is a BV constant, B's id-0
//! term is an uninterpreted application).  A leaked positive keeps
//! `all_assertions_bv_fragment` up on assertions the pure-BV dispatch
//! cannot encode.

use super::*;

#[test]
fn memo_is_per_solver_not_per_thread() {
    // Solver A: a blastable term at the *first* interned ids.
    let a = Solver::new();
    let mut mgr_a = nixie_core::ast::TermManager::new();
    let a_const = mgr_a.mk_bitvec(1u32, 8);
    let a_term = mgr_a.mk_bv_add(a_const, a_const);
    assert!(
        term_in_blastable_fragment(&a.bv_route.blastable_memo, a_term, &mgr_a),
        "a BV addition is in the fragment"
    );
    // A's memo now holds the ids A interned (the const and the add).
    assert!(!a.bv_route.blastable_memo.borrow().is_empty());

    // Solver B, same thread, fresh manager: ids restart at zero, so
    // B's *first* interned terms land on the ids A just proved.  B's
    // low ids are an uninterpreted application – unblastable.
    let b = Solver::new();
    let mut mgr_b = nixie_core::ast::TermManager::new();
    let bv_sort_b = mgr_b.sorts.bitvec(8);
    let b_arg = mgr_b.mk_bitvec(1u32, 8);
    let b_app = mgr_b.mk_apply("f", [b_arg], bv_sort_b);

    // With the solver-owned memo, B's verdict comes from B's own
    // (empty) memo and the structural walk: the application is not
    // in the fragment, even though A proved "its" id blastable.
    assert!(
        !term_in_blastable_fragment(&b.bv_route.blastable_memo, b_app, &mgr_b),
        "solver B read solver A's memo: an uninterpreted application \
             was reported blastable (thread-local TermId collision)"
    );
    assert!(b.bv_route.blastable_memo.borrow().is_empty());
}
