//! `tests`: tests for `nia_cdcl`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;

/// Regression (wrong-unsat, gate-variable aliasing): every Tseitin gate
/// used to share one content-addressed `(zero, zero, Tru)` atom, so the
/// nested `(and (= rfc0 0) (or (= rfc0 0)))` gate and the outer `and`
/// gate collapsed onto the same SAT variable and their gate clauses
/// contradicted at level 0.  Reduced from VeryMax `459.smt2` (Z3: sat,
/// nixie reported unsat).  Must never answer `Unsat`.
#[test]
fn gate_aliasing_never_claims_unsat_on_sat_goal() {
    let mut m = TermManager::new();
    let rfc0 = m.mk_var("rfc0", m.sorts.int_sort);
    let v2 = m.mk_var("V2", m.sorts.int_sort);
    let zero = m.mk_int(0);
    let minus_one = m.mk_int(-1);
    // (and (not (= rfc0 0))
    //      (or (>= rfc0 (* -1 V2))
    //          (and (= rfc0 0) (or (= rfc0 0)))))
    let eq = m.mk_eq(rfc0, zero);
    let neg_v2 = m.mk_mul([minus_one, v2]);
    let ge = m.mk_ge(rfc0, neg_v2);
    let inner_or = m.mk_or([eq]);
    let inner_and = m.mk_and([eq, inner_or]);
    let outer_or = m.mk_or([ge, inner_and]);
    let not_eq = m.mk_not(eq);
    let goal = m.mk_and([not_eq, outer_or]);
    let r = cdcl_nia_search(&[goal], &[goal], &mut m, &crate::Knobs::default());
    assert_ne!(
        r,
        Some(NlDispatchResult::Unsat),
        "sat goal (rfc0 = 1, V2 = 0) must never be reported unsat"
    );
}

/// Regression (simplex frame leak): `theory_check` used to leave its
/// imposed constraints in the tableau on the feasible path; retracted
/// atoms stayed enforced across backtracks until level 0 became
/// infeasible on satisfiable goals (wrong `Unsat` under the fuzz
/// harness).  This infeasible-then-feasible cycle must stay consistent.
#[test]
fn theory_frame_leak_cycle_stays_sound() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let one = m.mk_int(1);
    let two = m.mk_int(2);
    // (and (>= x 2) (<= x 1)) is genuinely unsat.
    let g = m.mk_ge(x, two);
    let l = m.mk_le(x, one);
    let unsat_goal = m.mk_and([g, l]);
    assert_eq!(
        cdcl_nia_search(
            &[unsat_goal],
            &[unsat_goal],
            &mut m,
            &crate::Knobs::default()
        ),
        Some(NlDispatchResult::Unsat)
    );
    // A fresh satisfiable goal over the same variable must not inherit
    // the previous run's level (each call builds a fresh solver, but the
    // assertion guards against future shared-state regressions).
    let three = m.mk_int(3);
    let g2 = m.mk_ge(x, two);
    let l2 = m.mk_le(x, three);
    let sat_goal = m.mk_and([g2, l2]);
    let r = cdcl_nia_search(&[sat_goal], &[sat_goal], &mut m, &crate::Knobs::default());
    assert_ne!(r, Some(NlDispatchResult::Unsat));
}

type CdclState = (Vec<i8>, Vec<u32>, Vec<Option<usize>>, Vec<i32>, u32);

/// Helper: build CDCL state arrays. `trail_lits` are assigned in order;
/// `(var, lvl, reason)` triples give each variable's level and reason.
fn state(trail_lits: &[i32], info: &[(i32, u32, Option<usize>)]) -> CdclState {
    let n = info
        .iter()
        .map(|(v, _, _)| (*v).unsigned_abs() as usize)
        .max()
        .unwrap_or(0)
        + 1;
    let mut value = vec![0i8; n];
    let mut level = vec![0u32; n];
    let mut reason = vec![None; n];
    for &(v, lvl, r) in info {
        let var = v.unsigned_abs() as usize;
        value[var] = if v > 0 { 1 } else { -1 };
        level[var] = lvl;
        reason[var] = r;
    }
    let current = info.iter().map(|(_, l, _)| *l).max().unwrap_or(0);
    (value, level, reason, trail_lits.to_vec(), current)
}

/// Linear implication chain, single current level:
///   level 0: x4 = true (unit)
///   level 1: decide x1; clause {-1,2} -> x2; clause {-2,3} -> x3
///   conflict: {-3, -4}  (x3 true, x4 true -> both false)
/// 1-UIP at level 1 is x3 (the only level-1 lit on the conflict slice after
/// dropping the level-0 literal); learnt = {-3}, backtrack to 0.
#[test]
fn linear_chain_single_uip() {
    // clauses: 0={-1,2}, 1={-2,3}, 2={-3,-4}
    let clauses: Vec<Vec<i32>> = vec![vec![-1, 2], vec![-2, 3], vec![-3, -4]];
    let (value, level, reason, trail, current) = state(
        &[4, 1, 2, 3],
        &[(4, 0, None), (1, 1, None), (2, 1, Some(0)), (3, 1, Some(1))],
    );
    let (learnt, bt) = analyze_1uip(&clauses, &value, &level, &reason, &trail, current, 2);
    // The asserting literal is -3; the level-0 literal -4 is dropped.
    assert_eq!(learnt, vec![-3]);
    assert_eq!(bt, 0);
}

/// Two current-level literals, resolve one:
///   level 1: decide x1; {-1,2} -> x2; {-2,3} -> x3
///   level 2: decide x4; {-4,5} -> x5
///   conflict: {-3, -5}  (x3 true, x5 true)
/// At level 2 the only level-2 lit is x5 -> first UIP = x5.
/// learnt = {-5, -3}, backtrack to level 1.
#[test]
fn two_levels_first_uip() {
    let clauses: Vec<Vec<i32>> = vec![vec![-1, 2], vec![-2, 3], vec![-4, 5], vec![-3, -5]];
    let (value, level, reason, trail, current) = state(
        &[1, 2, 3, 4, 5],
        &[
            (1, 1, None),
            (2, 1, Some(0)),
            (3, 1, Some(1)),
            (4, 2, None),
            (5, 2, Some(2)),
        ],
    );
    let (learnt, bt) = analyze_1uip(&clauses, &value, &level, &reason, &trail, current, 3);
    assert_eq!(learnt, vec![-5, -3]);
    assert_eq!(bt, 1);
}

/// Conflict clause with two level-2 lits: resolve the propagated one (x5)
/// to reach the decision (x4) as UIP.
///   conflict: {-3, -5, -4}  (x3 lvl1, x5 lvl2 prop, x4 lvl2 decision)
/// learnt = {-4, -3}, backtrack to level 1.
#[test]
fn resolve_to_decision_uip() {
    let clauses: Vec<Vec<i32>> = vec![vec![-1, 2], vec![-2, 3], vec![-4, 5], vec![-3, -5, -4]];
    let (value, level, reason, trail, current) = state(
        &[1, 2, 3, 4, 5],
        &[
            (1, 1, None),
            (2, 1, Some(0)),
            (3, 1, Some(1)),
            (4, 2, None),
            (5, 2, Some(2)),
        ],
    );
    let (learnt, bt) = analyze_1uip(&clauses, &value, &level, &reason, &trail, current, 3);
    assert_eq!(learnt, vec![-4, -3]);
    assert_eq!(bt, 1);
}

/// Level-0 conflict (no level>0 literal in the conflict clause) -> empty.
#[test]
fn level_zero_conflict() {
    let clauses: Vec<Vec<i32>> = vec![vec![-1, -2]];
    let (value, level, reason, trail, current) = state(&[1, 2], &[(1, 0, None), (2, 0, None)]);
    let (learnt, _bt) = analyze_1uip(&clauses, &value, &level, &reason, &trail, current, 0);
    assert!(learnt.is_empty());
}
