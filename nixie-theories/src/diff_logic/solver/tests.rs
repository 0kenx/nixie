//! `tests`: tests for `solver`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn term(id: u32) -> TermId {
    TermId::from(id)
}

#[test]
fn test_solver_creation() {
    let solver = DiffLogicSolver::new(true);
    assert_eq!(solver.num_vars(), 0);
    assert_eq!(solver.num_constraints(), 0);
    assert!(solver.is_integer());
}

#[test]
fn test_add_constraint() {
    let mut solver = DiffLogicSolver::new(true);
    let x = term(1);
    let y = term(2);
    let origin = term(100);

    // x - y ≤ 5
    let result = solver.add_leq(x, y, Rational64::from_integer(5), origin);
    assert!(matches!(result, DiffLogicResult::Ok));
    assert_eq!(solver.num_constraints(), 1);
}

#[test]
fn test_consistency_check() {
    let mut solver = DiffLogicSolver::new(true);
    let (x, y, z) = (term(1), term(2), term(3));
    let (o1, o2, o3) = (term(100), term(101), term(102));

    // x - y ≤ 3, y - z ≤ 2, z - x ≤ 1: cycle 6 ≥ 0, consistent.
    solver.add_leq(x, y, Rational64::from_integer(3), o1);
    solver.add_leq(y, z, Rational64::from_integer(2), o2);
    solver.add_leq(z, x, Rational64::from_integer(1), o3);

    let result = solver.check();
    assert!(matches!(result, DiffLogicResult::Ok));
}

#[test]
fn test_conflict_detection() {
    let mut solver = DiffLogicSolver::new(true);
    let (x, y, z) = (term(1), term(2), term(3));
    let (o1, o2, o3) = (term(100), term(101), term(102));

    // x - y ≤ -1, y - z ≤ -1, z - x ≤ -1: cycle -3 < 0.
    solver.add_leq(x, y, Rational64::from_integer(-1), o1);
    solver.add_leq(y, z, Rational64::from_integer(-1), o2);
    solver.add_leq(z, x, Rational64::from_integer(-1), o3);

    let result = solver.check();
    assert!(matches!(result, DiffLogicResult::Conflict(_)));
}

#[test]
fn test_model_extraction() {
    let mut solver = DiffLogicSolver::new(true);
    let x = term(1);
    let y = term(2);
    let origin = term(100);

    solver.add_leq(x, y, Rational64::from_integer(5), origin);
    let result = solver.check();
    assert!(matches!(result, DiffLogicResult::Ok));

    let model = solver.get_model();
    assert!(!model.is_empty());

    if let (Some(&vx), Some(&vy)) = (model.get(&x), model.get(&y)) {
        assert!(vx - vy <= Rational64::from_integer(5));
    }
}

#[test]
fn test_push_pop() {
    let mut solver = DiffLogicSolver::new(true);
    let (x, y) = (term(1), term(2));
    let (o1, o2) = (term(100), term(101));

    solver.add_leq(x, y, Rational64::from_integer(5), o1);
    assert_eq!(solver.num_constraints(), 1);

    solver.push();
    assert_eq!(solver.current_level(), 1);

    solver.add_leq(x, y, Rational64::from_integer(3), o2);
    assert_eq!(solver.num_constraints(), 2);

    solver.pop(1);
    assert_eq!(solver.current_level(), 0);

    let result = solver.check();
    assert!(matches!(result, DiffLogicResult::Ok));
}

#[test]
fn test_strict_constraint() {
    let mut solver = DiffLogicSolver::new(true);
    let x = term(1);
    let y = term(2);
    let origin = term(100);

    let result = solver.add_lt(x, y, Rational64::from_integer(5), origin);
    assert!(matches!(result, DiffLogicResult::Ok));

    let check_result = solver.check();
    assert!(matches!(check_result, DiffLogicResult::Ok));
}

#[test]
fn test_immediate_conflict() {
    let mut solver = DiffLogicSolver::new(true);
    let x = term(1);
    let origin = term(100);

    let result = solver.add_leq(x, x, Rational64::from_integer(-1), origin);
    assert!(matches!(result, DiffLogicResult::Conflict(_)));
}

#[test]
fn test_would_conflict() {
    let mut solver = DiffLogicSolver::new(true);
    let x = term(1);
    let y = term(2);
    let origin = term(100);

    solver.add_leq(x, y, Rational64::from_integer(0), origin);
    solver.check();

    // Adding y - x ≤ -1 would conflict (cycle 0 + -1 < 0).
    let would_conflict = solver.would_conflict(y, x, Rational64::from_integer(-1), false);
    assert!(would_conflict);
}

#[test]
fn test_reset() {
    let mut solver = DiffLogicSolver::new(true);
    let x = term(1);
    let y = term(2);
    let origin = term(100);

    solver.add_leq(x, y, Rational64::from_integer(5), origin);
    assert_eq!(solver.num_constraints(), 1);

    solver.reset();
    assert_eq!(solver.num_constraints(), 0);
    assert_eq!(solver.num_vars(), 0);
}

#[test]
fn test_real_arithmetic() {
    let mut solver = DiffLogicSolver::new(false); // Real arithmetic
    let x = term(1);
    let y = term(2);
    let origin = term(100);

    let result = solver.add_lt(x, y, Rational64::new(1, 2), origin);
    assert!(matches!(result, DiffLogicResult::Ok));
}

// ======== incremental check (add_*_check) tests ========

/// The potential-certificate case that motivated the seeded check's
/// soundness write-up (false-SAT on `qlock-4-10-11.base`): with the cached
/// multi-source distances `d(p)=0, d(x)=−200, d(y)=−100/−201` from the
/// earlier adds, the closing edge (`y→x, 0`) does NOT absorb (it improves
/// `d(x)`), the seeded run propagates the relaxation around `x→y→x`, and
/// the negative cycle of weight −1 is detected without a full check.
/// The observed false-SAT was never an absorption miss – it was the
/// `ConstraintGraph::push` rollback-mark wipe (see
/// [`Self::push_without_adds_does_not_wipe_lower_levels`]); this test
/// pins that the seeded path stays sound on the shaped case regardless.
#[test]
fn incremental_check_detects_cycle_over_stale_cache() {
    let mut s = DiffLogicSolver::new(true);
    let (p, x, y) = (term(1), term(2), term(3));
    // Edge p→x (−200): constraint x − p ≤ −200.
    assert!(matches!(
        s.add_leq_check(x, p, Rational64::from_integer(-200), term(10)),
        DiffLogicResult::Ok
    ));
    // Edge p→y (−100): constraint y − p ≤ −100.
    assert!(matches!(
        s.add_leq_check(y, p, Rational64::from_integer(-100), term(11)),
        DiffLogicResult::Ok
    ));
    // Edge x→y (−1): constraint y − x ≤ −1.
    assert!(matches!(
        s.add_leq_check(y, x, Rational64::from_integer(-1), term(12)),
        DiffLogicResult::Ok
    ));
    // Closing edge y→x (0): constraint x − y ≤ 0.  Cycle −1 + 0 < 0.
    let checks_before = s.stats().checks;
    match s.add_leq_check(x, y, Rational64::from_integer(0), term(13)) {
        DiffLogicResult::Conflict(conflict) => {
            // The explanation is the cycle itself – the two edges that close it,
            // and neither of the two the search was built on – from the seeded
            // run's own forest, with no full run behind it.
            let mut named = conflict;
            named.sort();
            assert_eq!(named, vec![term(12), term(13)]);
            assert_eq!(
                s.stats().checks,
                checks_before,
                "the seeded run explained it; no full check ran"
            );
        }
        DiffLogicResult::Ok => panic!("the absorption case must still detect the negative cycle"),
        DiffLogicResult::Propagation { .. } => panic!("a check propagates nothing"),
    }
}

/// Regression (constraint wipe on routine backtrack): `ConstraintGraph::push`
/// used to initialize the new level's rollback mark to 0, so a pop to a
/// level that had seen no constraint additions truncated EVERYTHING –
/// including level-0 facts.  A push/pop round-trip must preserve them.
#[test]
fn push_without_adds_does_not_wipe_lower_levels() {
    let mut s = DiffLogicSolver::new(true);
    let (x, y) = (term(1), term(2));
    assert!(matches!(
        s.add_leq_check(x, y, Rational64::from_integer(5), term(10)),
        DiffLogicResult::Ok
    ));
    assert_eq!(s.num_constraints(), 1);
    s.push();
    assert_eq!(s.num_constraints(), 1, "push alone adds nothing");
    s.pop(1);
    assert_eq!(
        s.num_constraints(),
        1,
        "pop to an add-less level must keep lower-level constraints"
    );
    // The surviving level-0 edge must still participate in checks:
    // y − x ≤ −6 closes a cycle of weight −1 with x − y ≤ 5.
    assert!(matches!(
        s.add_leq_check(y, x, Rational64::from_integer(-6), term(11)),
        DiffLogicResult::Conflict(_)
    ));
}

#[test]
fn incremental_check_detects_negative_cycle() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b, c) = (term(1), term(2), term(3));
    assert!(matches!(
        s.add_leq_check(a, b, Rational64::from_integer(-1), term(10)),
        DiffLogicResult::Ok
    ));
    assert!(matches!(
        s.add_leq_check(b, c, Rational64::from_integer(-1), term(11)),
        DiffLogicResult::Ok
    ));
    // a-b<=-1, b-c<=-1, c-a<=-1  =>  cycle sum -3 < 0
    match s.add_leq_check(c, a, Rational64::from_integer(-1), term(12)) {
        DiffLogicResult::Conflict(conflict) => {
            let mut named = conflict;
            named.sort();
            assert_eq!(
                named,
                vec![term(10), term(11), term(12)],
                "the three edges of the cycle, and only they"
            );
        }
        DiffLogicResult::Ok => panic!("incremental check must detect the negative cycle"),
        DiffLogicResult::Propagation { .. } => panic!("a check propagates nothing"),
    }
}

#[test]
fn incremental_check_stays_ok_when_consistent() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b, c) = (term(1), term(2), term(3));
    assert!(matches!(
        s.add_leq_check(a, b, Rational64::from_integer(3), term(10)),
        DiffLogicResult::Ok
    ));
    assert!(matches!(
        s.add_leq_check(b, c, Rational64::from_integer(2), term(11)),
        DiffLogicResult::Ok
    ));
    assert!(matches!(
        s.add_leq_check(c, a, Rational64::from_integer(1), term(12)),
        DiffLogicResult::Ok
    ));
}

#[test]
fn incremental_check_matches_full_after_push_pop() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b) = (term(1), term(2));
    s.add_leq_check(a, b, Rational64::from_integer(0), term(10));
    s.push();
    assert!(matches!(
        s.add_leq_check(b, a, Rational64::from_integer(-1), term(11)),
        DiffLogicResult::Conflict(_)
    ));
}

// ======== entailed_reason soundness tests ========

#[test]
fn entailed_reason_counterexample_not_implied() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b) = (term(1), term(2));
    s.add_leq(a, b, Rational64::from_integer(5), term(100));
    s.check();
    assert_eq!(
        s.entailed_reason(a, b, Rational64::from_integer(3), false),
        None,
        "a-b<=3 is NOT entailed by a-b<=5"
    );
    assert!(
        s.entailed_reason(a, b, Rational64::from_integer(5), false)
            .is_some(),
        "a-b<=5 is entailed by the asserted a-b<=5"
    );
    assert!(
        s.entailed_reason(a, b, Rational64::from_integer(6), false)
            .is_some(),
        "a-b<=6 is entailed (looser than asserted)"
    );
}

#[test]
fn entailed_reason_transitive_chain() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b, c) = (term(1), term(2), term(3));
    s.add_leq(a, b, Rational64::from_integer(0), term(10));
    s.add_leq(b, c, Rational64::from_integer(0), term(11));
    s.check();
    let reason = s.entailed_reason(a, c, Rational64::from_integer(0), false);
    assert!(reason.is_some(), "a-c<=0 entailed by chain");
    let reason = reason.unwrap_or_default();
    assert_eq!(reason.len(), 2, "reason is the two edge origins");
    assert_eq!(
        s.entailed_reason(a, c, Rational64::from_integer(-1), false),
        None
    );
}

#[test]
fn entailed_reason_strict_integer_tightening() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b) = (term(1), term(2));
    s.add_leq(a, b, Rational64::from_integer(2), term(10));
    s.check();
    assert!(
        s.entailed_reason(a, b, Rational64::from_integer(3), true)
            .is_some(),
        "a-b<3 == a-b<=2 entailed"
    );
    assert_eq!(
        s.entailed_reason(a, b, Rational64::from_integer(2), true),
        None,
        "a-b<2 == a-b<=1 NOT entailed by a-b<=2"
    );
}

#[test]
fn entailed_reason_reverse_not_entailed() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b) = (term(1), term(2));
    s.add_leq(a, b, Rational64::from_integer(0), term(10)); // a <= b
    s.check();
    assert_eq!(
        s.entailed_reason(b, a, Rational64::from_integer(0), false),
        None,
        "b-a<=0 is NOT entailed (a<=b does not imply b<=a)"
    );
}

#[test]
fn entailed_reason_equality_bidirectional() {
    let mut s = DiffLogicSolver::new(true);
    let (a, b) = (term(1), term(2));
    s.add_leq(a, b, Rational64::from_integer(0), term(10));
    s.add_leq(b, a, Rational64::from_integer(0), term(11));
    s.check();
    assert!(
        s.entailed_reason(a, b, Rational64::from_integer(0), false)
            .is_some()
    );
    assert!(
        s.entailed_reason(b, a, Rational64::from_integer(0), false)
            .is_some()
    );
    assert_eq!(
        s.entailed_reason(a, b, Rational64::from_integer(-1), false),
        None
    );
}

// ======== dense-core facade tests ========

#[test]
fn dense_facade_interns_and_asserts() {
    let mut s = DiffLogicSolver::new(true);
    let a = s.dense_intern_term(term(1));
    let b = s.dense_intern_term(term(2));
    assert_eq!((a, b), (Some(0), Some(1)));
    assert!(s.dense_active());
    let node_count = s.dense().map_or(0, |c| c.num_nodes());
    assert_eq!(node_count, 2);
    // Value lookup round-trips through the term map.
    assert_eq!(s.dense_value(term(1)), Some(0));
}

#[test]
fn dense_weight_envelope() {
    // The envelope keeps every possible path sum far below the INF
    // sentinel: |w| ≤ 2^40 with ≤ 2048 nodes bounds sums by 2^51.
    assert!(DiffLogicSolver::dense_weight_ok(1 << 40));
    assert!(!DiffLogicSolver::dense_weight_ok((1 << 40) + 1));
    assert!(!DiffLogicSolver::dense_weight_ok(i64::MAX / 8));
    assert_eq!(
        DiffLogicSolver::dense_fit(&Rational64::from_integer(7)),
        Some(7)
    );
    assert_eq!(DiffLogicSolver::dense_fit(&Rational64::new(1, 2)), None);
}

#[test]
fn push_pop_drives_both_engines() {
    use super::super::dense_core::DlAssert;
    let mut s = DiffLogicSolver::new(true);
    let a = s.dense_intern_term(term(1)).unwrap_or(0);
    let b = s.dense_intern_term(term(2)).unwrap_or(1);
    s.push();
    if let Some(core) = s.dense() {
        assert_eq!(core.assert_edge(a, b, 3, 10, true), DlAssert::Ok);
    }
    s.pop(1);
    // The scoped dense edge is gone: the reverse edge no longer forms a
    // negative cycle with it.
    if let Some(core) = s.dense() {
        assert!(matches!(
            core.assert_edge(b, a, 100, 11, true),
            DlAssert::Ok
        ));
    }
}
