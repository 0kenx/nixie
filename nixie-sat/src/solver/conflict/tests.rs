//! `tests`: tests for `conflict`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::trail::Trail;

pub(super) fn compute_lbd_from_literals(literals: &[Lit], trail: &Trail) -> u32 {
    let mut levels: SmallVec<[u32; 32]> = SmallVec::new();
    for &lit in literals {
        let level = trail.level(lit.var());
        if level > 0 && !levels.contains(&level) {
            levels.push(level);
        }
    }
    levels.len() as u32
}

// ========  ========
// Tests for compute_lbd_from_literals
// ========  ========

#[test]
fn test_compute_lbd_all_same_level() {
    // Three literals whose vars are all assigned at level 3 → LBD = 1.
    let n = 4;
    let mut trail = Trail::new(n);
    // Level 0 is implicit; push 3 levels.
    trail.new_decision_level(); // → level 1
    trail.new_decision_level(); // → level 2
    trail.new_decision_level(); // → level 3

    let v0 = Var::new(0);
    let v1 = Var::new(1);
    let v2 = Var::new(2);
    trail.assign_decision(Lit::pos(v0));
    trail.assign_decision(Lit::pos(v1));
    trail.assign_decision(Lit::pos(v2));

    let lits = [Lit::pos(v0), Lit::neg(v1), Lit::pos(v2)];
    let lbd = compute_lbd_from_literals(&lits, &trail);
    assert_eq!(lbd, 1, "all literals at same level → LBD should be 1");
}

#[test]
fn test_compute_lbd_distinct_levels() {
    // Three literals at levels 1, 2, 3 → LBD = 3.
    let n = 4;
    let mut trail = Trail::new(n);

    let v0 = Var::new(0);
    let v1 = Var::new(1);
    let v2 = Var::new(2);

    trail.new_decision_level(); // → level 1
    trail.assign_decision(Lit::pos(v0));

    trail.new_decision_level(); // → level 2
    trail.assign_decision(Lit::pos(v1));

    trail.new_decision_level(); // → level 3
    trail.assign_decision(Lit::pos(v2));

    let lits = [Lit::pos(v0), Lit::pos(v1), Lit::neg(v2)];
    let lbd = compute_lbd_from_literals(&lits, &trail);
    assert_eq!(lbd, 3, "literals at levels 1, 2, 3 → LBD should be 3");
}

#[test]
fn test_compute_lbd_excludes_level_zero() {
    // Literals: one var at level 0 (unit prop), two at level 2 → LBD = 1.
    // Level-0 variables must not be counted.
    let n = 4;
    let mut trail = Trail::new(n);

    let v0 = Var::new(0); // Will be at level 0
    let v1 = Var::new(1); // Will be at level 2
    let v2 = Var::new(2); // Will be at level 2

    // Assign v0 at level 0 (root decision level, no new_decision_level call).
    trail.assign_decision(Lit::pos(v0));

    trail.new_decision_level(); // → level 1 (unused)
    trail.new_decision_level(); // → level 2
    trail.assign_decision(Lit::pos(v1));
    trail.assign_decision(Lit::pos(v2));

    let lits = [Lit::pos(v0), Lit::pos(v1), Lit::pos(v2)];
    let lbd = compute_lbd_from_literals(&lits, &trail);
    assert_eq!(
        lbd, 1,
        "level-0 var must be excluded; only level-2 vars count → LBD = 1"
    );
}

#[test]
fn test_compute_lbd_mixed_duplicates_and_zero() {
    // v0 @ level 0 (excluded), v1 @ level 2, v2 @ level 4, v3 @ level 2 (duplicate)
    // → distinct non-zero levels: {2, 4} → LBD = 2.
    let n = 5;
    let mut trail = Trail::new(n);

    let v0 = Var::new(0);
    let v1 = Var::new(1);
    let v2 = Var::new(2);
    let v3 = Var::new(3);

    trail.assign_decision(Lit::pos(v0)); // level 0

    trail.new_decision_level(); // → 1
    trail.new_decision_level(); // → 2
    trail.assign_decision(Lit::pos(v1));
    trail.assign_decision(Lit::pos(v3));

    trail.new_decision_level(); // → 3
    trail.new_decision_level(); // → 4
    trail.assign_decision(Lit::pos(v2));

    let lits = [Lit::pos(v0), Lit::pos(v1), Lit::neg(v2), Lit::pos(v3)];
    let lbd = compute_lbd_from_literals(&lits, &trail);
    assert_eq!(lbd, 2, "levels {{2, 4}} → LBD = 2");
}

#[test]
fn test_compute_lbd_empty_literals() {
    // Empty literal set → LBD = 0.
    let trail = Trail::new(0);
    let lits: [Lit; 0] = [];
    let lbd = compute_lbd_from_literals(&lits, &trail);
    assert_eq!(lbd, 0, "empty literal set → LBD = 0");
}

// ========  ========
// Integration test: conflict analysis passes LBD to the external hook
// ========  ========

/// Restore the pre-2026-09-21 default trajectory for tests that
/// assert on search-internal events (conflict hooks, LBD): the
/// composed stack (now default-on) answers their small formulas in
/// the pre-search fold, so no conflict analysis ever runs.
fn legacy_search_only() {
    crate::test_knobs::set_ssr_binaries(Some(false));
    crate::test_knobs::set_els_presearch(Some(false));
    crate::test_knobs::set_gate_subsume(Some(false));
}

#[test]
fn test_conflict_analysis_passes_lbd_to_hook() {
    legacy_search_only();
    // Solve PHP(3,2) – the same UNSAT formula used in the external_branching tests.
    // A ConflictLbdRecordingHeuristic records all LBD values received via
    // on_conflict_var_with_lbd.  After solving, assert:
    //   1. at least one call was made (conflicts happened)
    //   2. all recorded LBD values are > 0 (no degenerate LBD-0 passed through)
    use crate::solver::heuristic::BranchingHeuristic;
    use crate::{Solver, SolverConfig, SolverResult};
    use std::sync::{Arc, Mutex};

    struct ConflictLbdRecordingHeuristic {
        lbd_values: Arc<Mutex<Vec<u32>>>,
    }

    impl BranchingHeuristic for ConflictLbdRecordingHeuristic {
        fn select(&mut self, _candidates: &[Var], _scores: &[f64]) -> Option<Var> {
            None // always defer – VSIDS drives the solve
        }

        fn on_conflict_var_with_lbd(&mut self, _var: Var, lbd: u32) {
            self.lbd_values
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push(lbd);
        }
    }

    let lbd_values: Arc<Mutex<Vec<u32>>> = Arc::new(Mutex::new(Vec::new()));
    let heuristic = Arc::new(Mutex::new(ConflictLbdRecordingHeuristic {
        lbd_values: Arc::clone(&lbd_values),
    }));

    let config = SolverConfig {
        external_branching: Some(heuristic),
        ..SolverConfig::default()
    };
    let mut solver = Solver::with_config(config);
    // The sweep (default on) pre-solves PHP(3,2) via backbone units,
    // defeating this test's purpose (conflicts must happen).
    solver.set_sweep_enabled(false);

    // PHP(3,2): 6 variables
    for _ in 0..6 {
        solver.new_var();
    }
    // Each pigeon must be in at least one hole
    solver.add_clause_dimacs(&[1, 2]);
    solver.add_clause_dimacs(&[3, 4]);
    solver.add_clause_dimacs(&[5, 6]);
    // At most one pigeon per hole
    solver.add_clause_dimacs(&[-1, -3]);
    solver.add_clause_dimacs(&[-1, -5]);
    solver.add_clause_dimacs(&[-3, -5]);
    solver.add_clause_dimacs(&[-2, -4]);
    solver.add_clause_dimacs(&[-2, -6]);
    solver.add_clause_dimacs(&[-4, -6]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat, "PHP(3,2) must be UNSAT");

    let values = lbd_values.lock().unwrap_or_else(|e| e.into_inner());
    assert!(
        !values.is_empty(),
        "on_conflict_var_with_lbd must have been called at least once"
    );
    for &lbd in values.iter() {
        assert!(
            lbd > 0,
            "LBD passed to hook must be > 0 (got {lbd}); level-0 vars should be excluded"
        );
    }
}

#[test]
fn test_lbd_matches_learned_clause_glue() {
    legacy_search_only();
    // The LBD passed to the hook must be the glue score of the ACTUAL learned
    // (1-UIP) clause – i.e. the distinct decision-level count of `self.learnt` –
    // NOT the distinct-level count of the larger `vars_to_bump` union.
    //
    // We solve a crafted UNSAT instance with clause deletion effectively disabled
    // so every learned clause persists. The hook records the set of LBD values it
    // receives; the solver stores `clause.lbd` (computed independently in
    // learn.rs::compute_lbd from the same final clause). Since a 1-UIP learned
    // clause never contains level-0 literals, the two definitions coincide, so the
    // set of hook LBDs must be a SUBSET of the stored learned-clause LBD set
    // (plus 1 for unit learned clauses, whose single literal sits at the current
    // decision level). The old `vars_to_bump` proxy would routinely report values
    // ABSENT from any stored clause's LBD, so a subset relation is decisive.
    use crate::solver::heuristic::BranchingHeuristic;
    use crate::{Solver, SolverConfig, SolverResult};
    use std::collections::BTreeSet;
    use std::sync::{Arc, Mutex};

    struct SetRecordingHeuristic {
        lbd_set: Arc<Mutex<BTreeSet<u32>>>,
    }

    impl BranchingHeuristic for SetRecordingHeuristic {
        fn select(&mut self, _candidates: &[Var], _scores: &[f64]) -> Option<Var> {
            None
        }

        fn on_conflict_var_with_lbd(&mut self, _var: Var, lbd: u32) {
            self.lbd_set
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(lbd);
        }
    }

    let lbd_set: Arc<Mutex<BTreeSet<u32>>> = Arc::new(Mutex::new(BTreeSet::new()));
    let heuristic = Arc::new(Mutex::new(SetRecordingHeuristic {
        lbd_set: Arc::clone(&lbd_set),
    }));

    let config = SolverConfig {
        external_branching: Some(heuristic),
        // Disable clause deletion so every learned clause survives for inspection.
        clause_deletion_threshold: usize::MAX,
        ..SolverConfig::default()
    };
    let mut solver = Solver::with_config(config);
    // The sweep (default on) pre-solves PHP(3,2) via backbone units,
    // defeating this test's purpose (conflicts must happen).
    solver.set_sweep_enabled(false);

    // PHP(3,2): 6 variables, UNSAT, produces multi-level conflicts.
    for _ in 0..6 {
        solver.new_var();
    }
    solver.add_clause_dimacs(&[1, 2]);
    solver.add_clause_dimacs(&[3, 4]);
    solver.add_clause_dimacs(&[5, 6]);
    solver.add_clause_dimacs(&[-1, -3]);
    solver.add_clause_dimacs(&[-1, -5]);
    solver.add_clause_dimacs(&[-3, -5]);
    solver.add_clause_dimacs(&[-2, -4]);
    solver.add_clause_dimacs(&[-2, -6]);
    solver.add_clause_dimacs(&[-4, -6]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat, "PHP(3,2) must be UNSAT");

    // Gather the LBD of every surviving learned clause from the solver's
    // internal database (these fields are crate-visible). Unit learned clauses
    // (len == 1) keep the default lbd 0 but their hook LBD is 1, so we add 1 for
    // every unit clause to the allowed set.
    let mut stored_lbds: BTreeSet<u32> = BTreeSet::new();
    for &cid in &solver.reduction.learned_clause_ids {
        if let Some(clause) = solver.clauses.get(cid) {
            if clause.lits.len() == 1 {
                stored_lbds.insert(1);
            } else {
                stored_lbds.insert(clause.lbd);
            }
        }
    }

    let hook_lbds = lbd_set.lock().unwrap_or_else(|e| e.into_inner());
    assert!(!hook_lbds.is_empty(), "hook must have received LBD values");

    // Decisive check: every LBD the hook reported is the glue score of a real
    // learned clause (subset relation). With the old vars_to_bump proxy this
    // would fail because vars_to_bump-derived LBDs exceed any stored clause's LBD.
    for &lbd in hook_lbds.iter() {
        assert!(
            stored_lbds.contains(&lbd),
            "hook LBD {lbd} must match the glue score of an actual learned clause; \
                 stored learned-clause LBDs = {stored_lbds:?}"
        );
    }
}

#[test]
fn test_lbd_le_clause_size() {
    // The LBD of a learned clause can never exceed its literal count: each literal
    // contributes at most one distinct decision level. The fix computes LBD from
    // the actual learned clause, so this invariant must hold for the value handed
    // to the hook (unlike the old vars_to_bump proxy, which could exceed the clause
    // length). We verify it on every surviving learned clause and also confirm the
    // hook never reported an LBD larger than the largest learned clause.
    use crate::solver::heuristic::BranchingHeuristic;
    use crate::{Solver, SolverConfig, SolverResult};
    use std::sync::{Arc, Mutex};

    struct MaxRecordingHeuristic {
        max_lbd: Arc<Mutex<u32>>,
    }

    impl BranchingHeuristic for MaxRecordingHeuristic {
        fn select(&mut self, _candidates: &[Var], _scores: &[f64]) -> Option<Var> {
            None
        }

        fn on_conflict_var_with_lbd(&mut self, _var: Var, lbd: u32) {
            let mut m = self.max_lbd.lock().unwrap_or_else(|e| e.into_inner());
            if lbd > *m {
                *m = lbd;
            }
        }
    }

    let max_lbd: Arc<Mutex<u32>> = Arc::new(Mutex::new(0));
    let heuristic = Arc::new(Mutex::new(MaxRecordingHeuristic {
        max_lbd: Arc::clone(&max_lbd),
    }));

    let config = SolverConfig {
        external_branching: Some(heuristic),
        clause_deletion_threshold: usize::MAX,
        ..SolverConfig::default()
    };
    let mut solver = Solver::with_config(config);

    // PHP(4,3): 12 variables, UNSAT, deeper search → larger learned clauses.
    for _ in 0..12 {
        solver.new_var();
    }
    // Each of 4 pigeons in at least one of 3 holes (pigeon p, hole h → var 3*(p-1)+h).
    solver.add_clause_dimacs(&[1, 2, 3]);
    solver.add_clause_dimacs(&[4, 5, 6]);
    solver.add_clause_dimacs(&[7, 8, 9]);
    solver.add_clause_dimacs(&[10, 11, 12]);
    // At most one pigeon per hole (for each hole h, no two pigeons share it).
    for hole in 0..3 {
        let h = hole + 1;
        let occupants = [h, h + 3, h + 6, h + 9];
        for i in 0..occupants.len() {
            for j in (i + 1)..occupants.len() {
                solver.add_clause_dimacs(&[-occupants[i], -occupants[j]]);
            }
        }
    }

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat, "PHP(4,3) must be UNSAT");

    // Invariant on every surviving learned clause: lbd <= number of literals.
    let mut max_learnt_len: usize = 0;
    for &cid in &solver.reduction.learned_clause_ids {
        if let Some(clause) = solver.clauses.get(cid) {
            let len = clause.lits.len();
            max_learnt_len = max_learnt_len.max(len);
            // Unit clauses store the default lbd 0; the invariant lbd <= len is
            // trivially satisfied. For len >= 2 the stored lbd was computed from
            // the clause literals and must not exceed the literal count.
            assert!(
                clause.lbd as usize <= len,
                "learned clause LBD {} exceeds its literal count {len}",
                clause.lbd
            );
        }
    }

    let observed_max = *max_lbd.lock().unwrap_or_else(|e| e.into_inner());
    assert!(observed_max > 0, "hook must have received a positive LBD");
    assert!(
        observed_max as usize <= max_learnt_len,
        "max hook LBD {observed_max} must not exceed the largest learned clause length \
             {max_learnt_len} – proves LBD is computed from the learned clause, not vars_to_bump"
    );
}

// ========  ========
// Regression: conflict clause whose literals all sit BELOW the current
// decision level (an on-the-fly / theory-lemma-style clause).
// ========  ========

/// Root cause of the disjunctive-LIA wrong-UNSAT: `analyze` used to anchor
/// its 1-UIP resolution at `trail.decision_level()`. When the conflict
/// clause contains NO literal at that level (its highest literal is at a
/// strictly lower level – as happens for theory reason/lemma clauses added
/// mid-search), the pivot-level counter starts at 0, the trail walk
/// underflows it, and the asserting literal comes out at or below the
/// computed backtrack level. Backtracking then fails to unassign the
/// asserting variable and the clause-learning step re-assigns it in place,
/// corrupting the trail.
///
/// We reconstruct exactly that state by hand and assert the fixed invariant:
/// the asserting literal `learnt[0]` must live strictly above the backtrack
/// level, so a subsequent backtrack unassigns it.
#[test]
fn test_analyze_conflict_below_current_level_is_asserting() {
    use crate::Solver;

    let mut solver = Solver::new();
    let v0 = solver.new_var();
    let v1 = solver.new_var();
    let v2 = solver.new_var();

    // Level 1: decide v0 = false.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::neg(v0));

    // Level 1: propagate v1 = false with reason clause (¬v1 ∨ v0).
    // With v0 false, this clause forces ¬v1.
    let r1 = solver.clauses.add_learned([Lit::neg(v1), Lit::pos(v0)]);
    solver.trail.assign_propagation(Lit::neg(v1), r1);

    // Level 2: an UNRELATED decision v2 = true, lifting the trail's
    // decision level to 2 while the impending conflict lives entirely at
    // level 1.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(v2));

    assert_eq!(solver.trail.decision_level(), 2);

    // Conflict clause (v0 ∨ v1): both literals are FALSE (v0 = false,
    // v1 = false), so the clause is falsified. Its highest literal level is
    // 1 – strictly below the current decision level 2.
    let conflict = solver.clauses.add_learned([Lit::pos(v0), Lit::pos(v1)]);

    let (backtrack_level, learnt) = solver.analyze(conflict);

    assert!(!learnt.is_empty(), "learned clause must not be empty");

    let uip = learnt[0];
    let uip_level = solver.trail.level(uip.var());

    // The genuine conflict level is 1, so the asserting literal must be at
    // level 1 and the backtrack level must be strictly below it (0 here).
    assert_eq!(
        uip_level, 1,
        "asserting literal must sit at the true conflict level (1), not the \
             stale decision level (2)"
    );
    assert!(
        backtrack_level < uip_level,
        "backtrack level {backtrack_level} must be strictly below the asserting \
             literal's level {uip_level}; otherwise backtracking leaves the variable \
             assigned and clause learning corrupts the trail by re-assigning it"
    );

    // Every non-asserting literal must be unassigned or restorable at the
    // backtrack target (i.e. at a level <= backtrack_level).
    for &lit in learnt.iter().skip(1) {
        assert!(
            solver.trail.level(lit.var()) <= backtrack_level,
            "non-asserting literal at level {} exceeds backtrack level {backtrack_level}",
            solver.trail.level(lit.var())
        );
    }
}

/// End-to-end guard: a normal (current-level) conflict must be unaffected by
/// the conflict-level anchoring – the asserting literal still sits at the
/// current decision level and the backtrack level below it.
#[test]
fn test_analyze_normal_current_level_conflict_unaffected() {
    use crate::Solver;

    let mut solver = Solver::new();
    let v0 = solver.new_var();
    let v1 = solver.new_var();
    let v2 = solver.new_var();

    // Level 1: decide v0 = true.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(v0));

    // Level 2: decide v1 = true.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(v1));

    // Level 2: propagate v2 = true with reason (¬v1 ∨ v2).
    let r = solver.clauses.add_learned([Lit::neg(v1), Lit::pos(v2)]);
    solver.trail.assign_propagation(Lit::pos(v2), r);

    // Conflict clause (¬v0 ∨ ¬v1 ∨ ¬v2): all three literals false at their
    // levels; the highest is v2/v1 at level 2 == current decision level.
    let conflict = solver
        .clauses
        .add_learned([Lit::neg(v0), Lit::neg(v1), Lit::neg(v2)]);

    let (backtrack_level, learnt) = solver.analyze(conflict);
    assert!(!learnt.is_empty());
    let uip_level = solver.trail.level(learnt[0].var());
    assert_eq!(uip_level, 2, "asserting literal at current level");
    assert!(
        backtrack_level < uip_level,
        "backtrack level {backtrack_level} must be below asserting level {uip_level}"
    );
}

// ========  ========
// Regression: theory conflict clause containing an UNASSIGNED literal.
//
// The MBQI / quantifier-instantiation path builds its conflict clause from a
// per-atom polarity map that is not pruned on every SAT backtrack (notably a
// restart). It can therefore hand `analyze_theory_conflict` a "conflict" whose
// clause still lists a variable that has since been unassigned – its
// `VarInfo.level` left stale at the level it last held. Two Nixie z3-parity
// reproducers (`injective_unsat.smt2`, `nested_quantifiers.smt2`) drove
// exactly this and panicked at the theory trail-consistency `debug_assert`
// ("asserting literal must be above the backtrack level"): the stale level
// became a bogus `current_level`, the 1-UIP counter was charged for a literal
// absent from the trail, and the asserting literal was duplicated at the
// backtrack level (`backtrack_level == uip_level`). In release the same trail
// corruption produced a wrong top-level UNSAT on a SAT instance.
//
// The fix recognizes such a clause as an *asserting theory lemma* (unit under
// the current assignment) and propagates its one open literal, keeping the
// whole (valid) lemma. These tests reconstruct the exact trail shape by hand.
// ========  ========

#[test]
fn test_theory_conflict_stale_unassigned_literal_is_asserting() {
    use crate::Solver;

    let mut solver = Solver::new();
    let v0 = solver.new_var(); // becomes a false literal @ level 3
    let v1 = solver.new_var(); // the stale, now-unassigned literal
    let v2 = solver.new_var(); // becomes a false literal @ level 1

    // Level 1: decide ¬v2, so the positive literal v2 is FALSE at level 1.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::neg(v2));

    // Levels 2 and 3.
    solver.trail.new_decision_level(); // level 2
    solver.trail.new_decision_level(); // level 3
    // Propagate ¬v0 at level 3, so the positive literal v0 is FALSE at level 3.
    let r = solver.clauses.add_learned([Lit::neg(v0), Lit::pos(v2)]);
    solver.trail.assign_propagation(Lit::neg(v0), r);

    // Levels 4 and 5: assign v1, then backtrack it away so it becomes
    // UNASSIGNED while `VarInfo.level` stays stale at 5.
    solver.trail.new_decision_level(); // level 4
    solver.trail.new_decision_level(); // level 5
    solver.trail.assign_decision(Lit::pos(v1));
    assert_eq!(solver.trail.decision_level(), 5);

    solver.trail.backtrack_to(3);
    assert_eq!(solver.trail.decision_level(), 3);
    assert!(!solver.trail.is_assigned(v1), "v1 must be unassigned");
    // `Trail::backtrack_to_with_callback` now resets the full `VarInfo`
    // (level included) on unassignment, so an unassigned variable reports
    // level 0 rather than its pre-backtrack level. Previously `level` was
    // left stale (5 here), which forced `analyze_theory_conflict` to route
    // unassigned-literal lemmas through a dedicated handler keyed on
    // `lit_value == Undef`; that routing still applies, but the stale level
    // is no longer there to mislead a naive level-based computation.
    assert_eq!(
        solver.trail.level(v1),
        0,
        "v1's level must be reset to 0 after backtrack (no longer stale)"
    );

    // Theory conflict clause: all three are meant to be the (false) clause
    // literals, but v1 is now unassigned. Pre-fix this panicked / corrupted.
    let conflict_lits = [Lit::pos(v0), Lit::pos(v1), Lit::pos(v2)];
    let (backtrack_level, learnt) = solver.analyze_theory_conflict(&conflict_lits);

    assert!(!learnt.is_empty(), "learned clause must not be empty");

    // The asserting literal (index 0) is the unassigned one – the clause is
    // unit and will propagate it – so backtracking never leaves it assigned.
    assert_eq!(
        learnt[0].var(),
        v1,
        "the unassigned literal must be the asserting (index-0) literal"
    );
    assert!(
        !solver.trail.is_assigned(learnt[0].var()),
        "the asserting literal must be unassigned"
    );

    // Backtrack level is the max level among the *assigned* (false) literals –
    // never the unassigned literal's stale level 5.
    assert_eq!(
        backtrack_level, 3,
        "backtrack level must be the max assigned (false) level, not the stale 5"
    );

    // Soundness: the full theory lemma is preserved – every original literal is
    // present exactly once, none dropped (dropping would strengthen the clause
    // and could be unsound).
    let mut got: Vec<Lit> = learnt.to_vec();
    got.sort_by_key(|l| l.code());
    let mut want = vec![Lit::pos(v0), Lit::pos(v1), Lit::pos(v2)];
    want.sort_by_key(|l| l.code());
    assert_eq!(
        got, want,
        "learned clause must be the full deduplicated lemma"
    );

    // Every non-asserting literal is assigned and at a level <= backtrack level,
    // so after backtracking the clause stays unit on the asserting literal.
    for &lit in learnt.iter().skip(1) {
        assert!(
            solver.trail.is_assigned(lit.var()),
            "non-asserting literal {lit:?} must be assigned"
        );
        assert!(
            solver.trail.level(lit.var()) <= backtrack_level,
            "non-asserting literal level {} exceeds backtrack level {backtrack_level}",
            solver.trail.level(lit.var())
        );
    }
}

#[test]
fn test_theory_conflict_two_unassigned_literals_no_panic() {
    // Defensive: a lemma with more than one open literal is not unit, but the
    // handler must still produce a valid, non-corrupting result (an unassigned
    // asserting literal, a backtrack level drawn only from assigned literals).
    use crate::Solver;

    let mut solver = Solver::new();
    let v0 = solver.new_var(); // false @ level 2
    let v1 = solver.new_var(); // unassigned, stale level 4
    let v2 = solver.new_var(); // unassigned, stale level 3

    // Level 1 (unused), level 2: v0 false via a decision on ¬v0.
    solver.trail.new_decision_level(); // 1
    solver.trail.new_decision_level(); // 2
    solver.trail.assign_decision(Lit::neg(v0));

    // Levels 3, 4: assign v2 then v1, then backtrack both away (stale levels).
    solver.trail.new_decision_level(); // 3
    solver.trail.assign_decision(Lit::pos(v2));
    solver.trail.new_decision_level(); // 4
    solver.trail.assign_decision(Lit::pos(v1));

    solver.trail.backtrack_to(2);
    assert_eq!(solver.trail.decision_level(), 2);
    assert!(!solver.trail.is_assigned(v1));
    assert!(!solver.trail.is_assigned(v2));

    let conflict_lits = [Lit::pos(v0), Lit::pos(v1), Lit::pos(v2)];
    let (backtrack_level, learnt) = solver.analyze_theory_conflict(&conflict_lits);

    // No panic; the asserting literal is one of the unassigned vars; the
    // backtrack level is the only assigned literal's level (2), never a stale
    // level (3 or 4).
    assert!(!learnt.is_empty());
    assert!(
        !solver.trail.is_assigned(learnt[0].var()),
        "asserting literal must be unassigned"
    );
    assert_eq!(
        backtrack_level, 2,
        "backtrack level must come from the single assigned literal (level 2)"
    );
    // The full lemma is preserved (all three vars, once each).
    let vars: std::collections::BTreeSet<u32> =
        learnt.iter().map(|l| l.var().index() as u32).collect();
    assert_eq!(vars.len(), 3, "all three distinct vars must be present");
}

#[test]
fn test_theory_conflict_all_false_still_uses_1uip() {
    // Regression guard: a genuine, fully-falsified theory conflict must keep
    // going through the 1-UIP path (asserting literal strictly above the
    // backtrack level), unaffected by the unassigned-literal branch.
    use crate::Solver;

    let mut solver = Solver::new();
    let v0 = solver.new_var();
    let v1 = solver.new_var();
    let v2 = solver.new_var();

    // Level 1: decide v0 = true.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(v0));
    // Level 2: decide v1 = true.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(v1));
    // Level 2: propagate v2 = true with reason (¬v1 ∨ v2).
    let r = solver.clauses.add_learned([Lit::neg(v1), Lit::pos(v2)]);
    solver.trail.assign_propagation(Lit::pos(v2), r);

    // Conflict clause (¬v0 ∨ ¬v1 ∨ ¬v2): every literal is FALSE (assigned).
    let conflict_lits = [Lit::neg(v0), Lit::neg(v1), Lit::neg(v2)];
    let (backtrack_level, learnt) = solver.analyze_theory_conflict(&conflict_lits);

    assert!(!learnt.is_empty());
    let uip_level = solver.trail.level(learnt[0].var());
    assert!(
        solver.trail.is_assigned(learnt[0].var()),
        "for an all-false conflict the 1-UIP asserting literal is assigned"
    );
    assert!(
        uip_level > backtrack_level,
        "1-UIP asserting literal level {uip_level} must be strictly above the \
             backtrack level {backtrack_level}"
    );
}
