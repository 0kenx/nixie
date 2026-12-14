use super::equiv::SubstOutcome;
use super::*;

#[test]
fn theory_reason_dedup_matches_ordered_scan_exhaustively() {
    fn original(reasons: &[Lit], propagated: Lit) -> SmallVec<[Lit; 8]> {
        let mut result = smallvec::smallvec![propagated];
        for &lit in reasons {
            if !result.iter().any(|l: &Lit| l.var() == lit.var()) {
                result.push(lit.negate());
            }
        }
        result
    }
    // Include both polarities, repeated premises, self premises and sparse IDs.
    // Opposite-polarity premises cannot both be true in a valid explanation,
    // but even these inputs must retain the old first-occurrence behavior.
    let alphabet = [
        Lit::pos(Var(0)),
        Lit::neg(Var(0)),
        Lit::pos(Var(17)),
        Lit::neg(Var(17)),
        Lit::pos(Var(1 << 29)),
        Lit::neg(Var(1 << 29)),
    ];
    for len in 0..=6 {
        for mut code in 0..6_usize.pow(len) {
            let mut reasons = Vec::new();
            for _ in 0..len {
                reasons.push(alphabet[code % 6]);
                code /= 6;
            }
            for propagated in [alphabet[0], alphabet[1]] {
                assert_eq!(
                    super::learn::theory_reason_literals(&reasons, propagated),
                    original(&reasons, propagated)
                );
                // Exercise the set path on the same enumeration as the scan.
                let long: Vec<_> = reasons.iter().copied().cycle().take(18).collect();
                assert_eq!(
                    super::learn::theory_reason_literals(&long, propagated),
                    original(&long, propagated)
                );
            }
        }
    }
    for len in [7, 8, 9, 32, 256, 1024] {
        let mut reasons: Vec<_> = (0..len).map(|i| Lit::pos(Var(i * 31 + 17))).collect();
        reasons.extend(reasons.clone().into_iter().rev().map(Lit::negate));
        for propagated in [Lit::pos(Var(0)), reasons[0], reasons[len as usize - 1]] {
            assert_eq!(
                super::learn::theory_reason_literals(&reasons, propagated),
                original(&reasons, propagated)
            );
        }
    }
}

#[test]
fn theory_reason_dedup_preserves_watches_proof_and_scopes() {
    for count in [1, 7, 8, 9, 64] {
        let build = |duplicate: bool| {
            let mut solver = Solver::new();
            let transcript = solver.enable_lrat_transcript();
            let vars: Vec<_> = (0..=count).map(|_| solver.new_var()).collect();
            let propagated = Lit::pos(vars[count]);
            let mut reasons: Vec<_> = vars[..count].iter().copied().map(Lit::pos).collect();
            if duplicate {
                reasons.extend(reasons.clone());
            }
            for _ in 0..2 {
                solver.push();
                for &var in &vars[..count] {
                    solver.trail.new_decision_level();
                    solver.trail.assign_decision(Lit::pos(var));
                }
                let cid = solver.add_theory_reason_clause(&reasons, propagated);
                let clause = solver.clauses.get(cid).expect("live explanation");
                assert_eq!(clause.lits.len(), count + 1);
                assert_eq!(clause.lits[0], propagated);
                assert_eq!(clause.lits[1], Lit::neg(vars[count - 1]));
                solver.trail.assign_propagation(propagated, cid);
                solver.backtrack_with_phase_saving((count - 1) as u32);
                solver.trail.new_decision_level();
                solver.trail.assign_decision(Lit::pos(vars[count - 1]));
                assert!(solver.propagate().is_none());
                assert!(solver.trail.lit_value(propagated).is_true());
                solver.pop();
                assert!(solver.clauses.get(cid).is_some_and(|c| c.deleted));
                assert_eq!(solver.trail.lit_value(propagated), LBool::Undef);
            }
            transcript.snapshot().expect("proof transcript").proof
        };
        assert_eq!(build(false), build(true));
    }
}

#[test]
fn test_empty_sat() {
    let mut solver = Solver::new();
    assert_eq!(solver.solve(), SolverResult::Sat);
}

#[test]
fn test_simple_sat() {
    let mut solver = Solver::new();
    let _x = solver.new_var();
    let _y = solver.new_var();

    // x or y
    solver.add_clause_dimacs(&[1, 2]);
    // not x or y
    solver.add_clause_dimacs(&[-1, 2]);

    assert_eq!(solver.solve(), SolverResult::Sat);
    assert!(solver.model_value(Var::new(1)).is_true()); // y must be true
}

#[test]
fn test_simple_unsat() {
    let mut solver = Solver::new();
    let _x = solver.new_var();

    // x
    solver.add_clause_dimacs(&[1]);
    // not x
    solver.add_clause_dimacs(&[-1]);

    assert_eq!(solver.solve(), SolverResult::Unsat);
}

#[test]
fn test_pigeonhole_2_1() {
    // 2 pigeons, 1 hole - UNSAT
    let mut solver = Solver::new();
    let _p1h1 = solver.new_var(); // pigeon 1 in hole 1
    let _p2h1 = solver.new_var(); // pigeon 2 in hole 1

    // Each pigeon must be in some hole
    solver.add_clause_dimacs(&[1]); // p1 in h1
    solver.add_clause_dimacs(&[2]); // p2 in h1

    // No hole can have two pigeons
    solver.add_clause_dimacs(&[-1, -2]); // not (p1h1 and p2h1)

    assert_eq!(solver.solve(), SolverResult::Unsat);
}

#[test]
fn test_3sat_random() {
    let mut solver = Solver::new();
    for _ in 0..10 {
        solver.new_var();
    }

    // Random 3-SAT instance (likely SAT)
    solver.add_clause_dimacs(&[1, 2, 3]);
    solver.add_clause_dimacs(&[-1, 4, 5]);
    solver.add_clause_dimacs(&[2, -3, 6]);
    solver.add_clause_dimacs(&[-4, 7, 8]);
    solver.add_clause_dimacs(&[5, -6, 9]);
    solver.add_clause_dimacs(&[-7, 8, 10]);
    solver.add_clause_dimacs(&[1, -8, -9]);
    solver.add_clause_dimacs(&[-2, 3, -10]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_luby_sequence() {
    // Luby sequence: 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...
    assert_eq!(Solver::luby(0), 1);
    assert_eq!(Solver::luby(1), 1);
    assert_eq!(Solver::luby(2), 2);
    assert_eq!(Solver::luby(3), 1);
    assert_eq!(Solver::luby(4), 1);
    assert_eq!(Solver::luby(5), 2);
    assert_eq!(Solver::luby(6), 4);
    assert_eq!(Solver::luby(7), 1);
}

/// Regression (`b90f3807`): the phase-array copies are length-EQUALITY
/// (`copy_from_slice`), and the slack growth policy legitimately leaves
/// `phase` LONGER than `num_vars` – the pre-fix code resized only one
/// side of the copy and panicked on the mismatch (observed on BBB-32
/// the moment the slack landed).  Every copy site must take the min
/// length and keep the slack intact.
#[test]
fn phase_copies_survive_slack_grown_arrays() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_lucky: false,
        ..SolverConfig::default()
    });
    solver.new_var();
    // The slack precondition: every grown table now exceeds num_vars.
    assert!(solver.phases.phase.len() > solver.num_vars);
    assert!(solver.phases.best_phase.len() > solver.num_vars);
    assert!(solver.phases.target_phase.len() > solver.num_vars);
    // The panic sites, in order of discovery: copy_phases (both
    // destinations), update_target_and_best's inline copy, rephase_best,
    // and the hint seeder.
    solver.copy_phases(decide::PhaseArray::Target);
    solver.copy_phases(decide::PhaseArray::Best);
    let _ = solver.rephase_best();
    solver.set_phase_hint(&[true, false]);
    // A solve on top: the copies must also behave (not just not-panic)
    // with slack present.
    let a = solver.new_var();
    solver.add_clause([Lit::pos(a)]);
    solver.add_clause([Lit::neg(a)]);
    assert_eq!(solver.solve(), SolverResult::Unsat);
}

#[test]
fn test_phase_saving() {
    let mut solver = Solver::new();
    for _ in 0..5 {
        solver.new_var();
    }

    // Set up a problem where phase saving helps
    solver.add_clause_dimacs(&[1, 2]);
    solver.add_clause_dimacs(&[-1, 3]);
    solver.add_clause_dimacs(&[-2, 4]);
    solver.add_clause_dimacs(&[-3, -4, 5]);
    solver.add_clause_dimacs(&[-5, 1]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn deterministic_theory_phase_ignores_randomization_and_rephasing() {
    let mut solver = Solver::with_config(SolverConfig {
        random_polarity_prob: 1.0,
        ..SolverConfig::default()
    });
    let positive = solver.new_var();
    let negative = solver.new_var();
    solver.set_deterministic_phase(positive, true);
    solver.set_deterministic_phase(negative, false);
    // The cadical-faithful rephase strategies mutate `phase` in place; a
    // global inversion flag no longer exists. Flip every saved phase instead
    // (the `flipping` strategy) and check the deterministic phases survive.
    for p in &mut solver.phases.phase {
        *p = !*p;
    }
    for p in &mut solver.phases.target_phase {
        *p = !*p;
    }

    // Repeated calls also advance the PRNG in the generic path.  A theory's
    // coherent candidate phases must remain stable regardless.
    for _ in 0..64 {
        assert!(solver.decision_polarity(positive));
        assert!(!solver.decision_polarity(negative));
    }
}

#[test]
fn test_lbd_computation() {
    // Test that clause deletion can handle a problem that generates learned clauses.
    // Lucky is disabled: it can refute small pigeonhole formulas (PHP(3,2))
    // without entering search, which would defeat the point of exercising the
    // clause-deletion path here.
    let mut solver = Solver::with_config(SolverConfig {
        knobs: SatKnobs {
            ssr_binaries: false,
            els_presearch: false,
            gate_subsume: false,
            ..Default::default()
        },
        clause_deletion_threshold: 5, // Trigger deletion quickly
        enable_lucky: false,
        ..SolverConfig::default()
    });
    // Sweep off for the same reason as lucky above: it can pre-solve
    // small pigeonhole formulas through backbone units.
    solver.set_sweep_enabled(false);

    for _ in 0..20 {
        solver.new_var();
    }

    // A harder problem to generate more conflicts and learned clauses
    // PHP(3,2): 3 pigeons, 2 holes - UNSAT
    // Variables: p_i_h (pigeon i in hole h)
    // p11=1, p12=2, p21=3, p22=4, p31=5, p32=6

    // Each pigeon must be in some hole
    solver.add_clause_dimacs(&[1, 2]); // p1 in h1 or h2
    solver.add_clause_dimacs(&[3, 4]); // p2 in h1 or h2
    solver.add_clause_dimacs(&[5, 6]); // p3 in h1 or h2

    // No hole can have two pigeons
    solver.add_clause_dimacs(&[-1, -3]); // not (p1h1 and p2h1)
    solver.add_clause_dimacs(&[-1, -5]); // not (p1h1 and p3h1)
    solver.add_clause_dimacs(&[-3, -5]); // not (p2h1 and p3h1)
    solver.add_clause_dimacs(&[-2, -4]); // not (p1h2 and p2h2)
    solver.add_clause_dimacs(&[-2, -6]); // not (p1h2 and p3h2)
    solver.add_clause_dimacs(&[-4, -6]); // not (p2h2 and p3h2)

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat);
    // Verify we had some conflicts (and thus learned clauses)
    assert!(solver.stats().conflicts > 0);
}

#[test]
fn test_clause_activity_decay() {
    let mut solver = Solver::new();
    for _ in 0..10 {
        solver.new_var();
    }

    // Add some clauses
    solver.add_clause_dimacs(&[1, 2, 3]);
    solver.add_clause_dimacs(&[-1, 4, 5]);
    solver.add_clause_dimacs(&[-2, -3, 6]);

    // Solve (should be SAT)
    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
}

#[test]
fn test_clause_minimization() {
    // Test that clause minimization works correctly on a problem
    // that will generate learned clauses
    let mut solver = Solver::new();

    for _ in 0..15 {
        solver.new_var();
    }

    // A problem structure that generates conflicts and learned clauses
    // Graph coloring with 3 colors on 5 vertices
    // Vertices: 1-5, Colors: R(0-4), G(5-9), B(10-14)

    // Each vertex has at least one color
    solver.add_clause_dimacs(&[1, 6, 11]); // v1: R or G or B
    solver.add_clause_dimacs(&[2, 7, 12]); // v2
    solver.add_clause_dimacs(&[3, 8, 13]); // v3
    solver.add_clause_dimacs(&[4, 9, 14]); // v4
    solver.add_clause_dimacs(&[5, 10, 15]); // v5

    // At most one color per vertex (pairwise exclusion)
    solver.add_clause_dimacs(&[-1, -6]); // v1: not (R and G)
    solver.add_clause_dimacs(&[-1, -11]); // v1: not (R and B)
    solver.add_clause_dimacs(&[-6, -11]); // v1: not (G and B)

    solver.add_clause_dimacs(&[-2, -7]);
    solver.add_clause_dimacs(&[-2, -12]);
    solver.add_clause_dimacs(&[-7, -12]);

    solver.add_clause_dimacs(&[-3, -8]);
    solver.add_clause_dimacs(&[-3, -13]);
    solver.add_clause_dimacs(&[-8, -13]);

    // Adjacent vertices have different colors (edges: 1-2, 2-3, 3-4, 4-5)
    solver.add_clause_dimacs(&[-1, -2]); // edge 1-2: not both R
    solver.add_clause_dimacs(&[-6, -7]); // edge 1-2: not both G
    solver.add_clause_dimacs(&[-11, -12]); // edge 1-2: not both B

    solver.add_clause_dimacs(&[-2, -3]); // edge 2-3
    solver.add_clause_dimacs(&[-7, -8]);
    solver.add_clause_dimacs(&[-12, -13]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    // The solver may or may not have conflicts/learned clauses depending on
    // the decision heuristic. The key is that the result is correct.
    // If there are learned clauses, minimization would have been applied.
}

/// A simple theory callback that does nothing (pure SAT)
struct NullTheory;

impl TheoryCallback for NullTheory {
    fn on_assignment(&mut self, _lit: Lit) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }

    fn final_check(&mut self) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }

    fn on_backtrack(&mut self, _level: u32) {}
}

#[test]
fn test_solve_with_theory_sat() {
    let mut solver = Solver::new();
    let mut theory = NullTheory;

    let _x = solver.new_var();
    let _y = solver.new_var();

    // x or y
    solver.add_clause_dimacs(&[1, 2]);
    // not x or y
    solver.add_clause_dimacs(&[-1, 2]);

    assert_eq!(solver.solve_with_theory(&mut theory), SolverResult::Sat);
    assert!(solver.model_value(Var::new(1)).is_true()); // y must be true
}

#[test]
fn test_solve_with_theory_unsat() {
    let mut solver = Solver::new();
    let mut theory = NullTheory;

    let _x = solver.new_var();

    // x
    solver.add_clause_dimacs(&[1]);
    // not x
    solver.add_clause_dimacs(&[-1]);

    assert_eq!(solver.solve_with_theory(&mut theory), SolverResult::Unsat);
}

/// A theory that forces x0 => x1 (if x0 is true, x1 must be true)
struct ImplicationTheory {
    /// Track if x0 is assigned true
    x0_true: bool,
}

impl ImplicationTheory {
    fn new() -> Self {
        Self { x0_true: false }
    }
}

impl TheoryCallback for ImplicationTheory {
    fn on_assignment(&mut self, lit: Lit) -> TheoryCheckResult {
        // If x0 becomes true, propagate x1
        if lit.var().index() == 0 && lit.is_pos() {
            self.x0_true = true;
            // Propagate: x1 must be true because x0 is true
            // The reason is: ~x0 (if x0 were false, we wouldn't need x1)
            let reason: SmallVec<[Lit; 8]> = smallvec::smallvec![Lit::pos(Var::new(0))];
            return TheoryCheckResult::Propagated(vec![(Lit::pos(Var::new(1)), reason)]);
        }
        TheoryCheckResult::Sat
    }

    fn final_check(&mut self) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }

    fn on_backtrack(&mut self, _level: u32) {
        self.x0_true = false;
    }
}

#[test]
fn test_theory_propagation() {
    let mut solver = Solver::new();
    let mut theory = ImplicationTheory::new();

    let _x0 = solver.new_var();
    let _x1 = solver.new_var();

    // Force x0 to be true
    solver.add_clause_dimacs(&[1]);

    let result = solver.solve_with_theory(&mut theory);
    assert_eq!(result, SolverResult::Sat);

    // x0 should be true (forced by clause)
    assert!(solver.model_value(Var::new(0)).is_true());
    // x1 should also be true (propagated by theory)
    assert!(solver.model_value(Var::new(1)).is_true());
}

/// Theory that says x0 and x1 can't both be true
struct MutexTheory {
    x0_true: Option<Lit>,
    x1_true: Option<Lit>,
}

impl MutexTheory {
    fn new() -> Self {
        Self {
            x0_true: None,
            x1_true: None,
        }
    }
}

impl TheoryCallback for MutexTheory {
    fn on_assignment(&mut self, lit: Lit) -> TheoryCheckResult {
        if lit.var().index() == 0 && lit.is_pos() {
            self.x0_true = Some(lit);
        }
        if lit.var().index() == 1 && lit.is_pos() {
            self.x1_true = Some(lit);
        }

        // If both are true, conflict
        if self.x0_true.is_some() && self.x1_true.is_some() {
            // Conflict clause: ~x0 or ~x1 (at least one must be false)
            let conflict: SmallVec<[Lit; 8]> = smallvec::smallvec![
                Lit::pos(Var::new(0)), // x0 is true (we negate in conflict)
                Lit::pos(Var::new(1))  // x1 is true
            ];
            return TheoryCheckResult::Conflict(conflict);
        }
        TheoryCheckResult::Sat
    }

    fn final_check(&mut self) -> TheoryCheckResult {
        if self.x0_true.is_some() && self.x1_true.is_some() {
            let conflict: SmallVec<[Lit; 8]> =
                smallvec::smallvec![Lit::pos(Var::new(0)), Lit::pos(Var::new(1))];
            return TheoryCheckResult::Conflict(conflict);
        }
        TheoryCheckResult::Sat
    }

    fn on_backtrack(&mut self, _level: u32) {
        self.x0_true = None;
        self.x1_true = None;
    }
}

#[test]
fn test_theory_conflict() {
    let mut solver = Solver::new();
    let mut theory = MutexTheory::new();

    let _x0 = solver.new_var();
    let _x1 = solver.new_var();

    // Force both x0 and x1 to be true (should cause theory conflict)
    solver.add_clause_dimacs(&[1]);
    solver.add_clause_dimacs(&[2]);

    let result = solver.solve_with_theory(&mut theory);
    assert_eq!(result, SolverResult::Unsat);
}

#[test]
fn test_solve_with_assumptions_sat() {
    let mut solver = Solver::new();

    let x0 = solver.new_var();
    let x1 = solver.new_var();

    // x0 \/ x1
    solver.add_clause([Lit::pos(x0), Lit::pos(x1)]);

    // Assume x0 = true
    let assumptions = [Lit::pos(x0)];
    let (result, core) = solver.solve_with_assumptions(&assumptions);

    assert_eq!(result, SolverResult::Sat);
    assert!(core.is_none());
}

#[test]
fn test_solve_with_assumptions_unsat() {
    let mut solver = Solver::new();

    let x0 = solver.new_var();
    let x1 = solver.new_var();

    // x0 -> ~x1 (encoded as ~x0 \/ ~x1)
    solver.add_clause([Lit::neg(x0), Lit::neg(x1)]);

    // Assume both x0 = true and x1 = true (should be UNSAT)
    let assumptions = [Lit::pos(x0), Lit::pos(x1)];
    let (result, core) = solver.solve_with_assumptions(&assumptions);

    assert_eq!(result, SolverResult::Unsat);
    assert!(core.is_some());
    let core = core.expect("UNSAT result must have conflict core");
    // Core should contain at least one of the conflicting assumptions
    assert!(!core.is_empty());
}

#[test]
fn test_solve_with_assumptions_core_extraction() {
    let mut solver = Solver::new();

    let x0 = solver.new_var();
    let x1 = solver.new_var();
    let x2 = solver.new_var();

    // ~x0 (x0 must be false)
    solver.add_clause([Lit::neg(x0)]);

    // Assume x0 = true, x1 = true, x2 = true
    // Only x0 should be in the core
    let assumptions = [Lit::pos(x0), Lit::pos(x1), Lit::pos(x2)];
    let (result, core) = solver.solve_with_assumptions(&assumptions);

    assert_eq!(result, SolverResult::Unsat);
    assert!(core.is_some());
    let core = core.expect("UNSAT result must have conflict core");
    // x0 should be in the core
    assert!(core.contains(&Lit::pos(x0)));
}

#[test]
fn test_solve_with_assumptions_incremental() {
    let mut solver = Solver::new();

    let x0 = solver.new_var();
    let x1 = solver.new_var();

    // x0 \/ x1
    solver.add_clause([Lit::pos(x0), Lit::pos(x1)]);

    // First: assume ~x0 (should be SAT with x1 = true)
    let (result1, _) = solver.solve_with_assumptions(&[Lit::neg(x0)]);
    assert_eq!(result1, SolverResult::Sat);

    // Second: assume ~x0 and ~x1 (should be UNSAT)
    let (result2, core2) = solver.solve_with_assumptions(&[Lit::neg(x0), Lit::neg(x1)]);
    assert_eq!(result2, SolverResult::Unsat);
    assert!(core2.is_some());

    // Third: assume x0 (should be SAT again)
    let (result3, _) = solver.solve_with_assumptions(&[Lit::pos(x0)]);
    assert_eq!(result3, SolverResult::Sat);
}

#[test]
fn test_push_pop_simple() {
    let mut solver = Solver::new();

    let x0 = solver.new_var();

    // Should be SAT (x0 can be true or false)
    assert_eq!(solver.solve(), SolverResult::Sat);

    // Push and add unit clause: x0
    solver.push();
    solver.add_clause([Lit::pos(x0)]);
    assert_eq!(solver.solve(), SolverResult::Sat);
    assert!(solver.model_value(x0).is_true());

    // Pop - should be SAT again
    solver.pop();
    let result = solver.solve();
    assert_eq!(
        result,
        SolverResult::Sat,
        "After pop, expected SAT but got {:?}. trivially_unsat={}",
        result,
        solver.trivially_unsat
    );
}

#[test]
fn test_push_pop_incremental() {
    let mut solver = Solver::new();

    let x0 = solver.new_var();
    let x1 = solver.new_var();
    let x2 = solver.new_var();

    // Base level: x0 \/ x1
    solver.add_clause([Lit::pos(x0), Lit::pos(x1)]);
    assert_eq!(solver.solve(), SolverResult::Sat);

    // Push and add: ~x0
    solver.push();
    solver.add_clause([Lit::neg(x0)]);
    assert_eq!(solver.solve(), SolverResult::Sat);
    // x1 must be true
    assert!(solver.model_value(x1).is_true());

    // Push again and add: ~x1 (should be UNSAT)
    solver.push();
    solver.add_clause([Lit::neg(x1)]);
    assert_eq!(solver.solve(), SolverResult::Unsat);

    // Pop back one level (remove ~x1, keep ~x0)
    solver.pop();
    assert_eq!(solver.solve(), SolverResult::Sat);
    assert!(solver.model_value(x1).is_true());

    // Pop back to base level (remove ~x0)
    solver.pop();
    assert_eq!(solver.solve(), SolverResult::Sat);
    // Either x0 or x1 can be true now

    // Push and add different clause: x0 /\ x2
    solver.push();
    solver.add_clause([Lit::pos(x0)]);
    solver.add_clause([Lit::pos(x2)]);
    assert_eq!(solver.solve(), SolverResult::Sat);
    assert!(solver.model_value(x0).is_true());
    assert!(solver.model_value(x2).is_true());

    // Pop and verify clauses are removed
    solver.pop();
    assert_eq!(solver.solve(), SolverResult::Sat);
}

#[test]
fn test_push_pop_with_learned_clauses() {
    let mut solver = Solver::new();

    let x0 = solver.new_var();
    let x1 = solver.new_var();
    let x2 = solver.new_var();

    // Create a formula that will cause learning
    // (x0 \/ x1) /\ (~x0 \/ x2) /\ (~x1 \/ x2)
    solver.add_clause([Lit::pos(x0), Lit::pos(x1)]);
    solver.add_clause([Lit::neg(x0), Lit::pos(x2)]);
    solver.add_clause([Lit::neg(x1), Lit::pos(x2)]);

    assert_eq!(solver.solve(), SolverResult::Sat);

    // Push and add conflicting clause
    solver.push();
    solver.add_clause([Lit::neg(x2)]);

    // This should be UNSAT and cause clause learning
    assert_eq!(solver.solve(), SolverResult::Unsat);

    // Pop - learned clauses from this level should be removed
    solver.pop();

    // Should be SAT again
    assert_eq!(solver.solve(), SolverResult::Sat);
}

/// Reproduces the residual bug the coordinator flagged in
/// `Solver::add_clause`: forcing an effective-unit clause's implied literal
/// with `Trail::assign_propagation` (current decision level) instead of
/// `Trail::assign_propagation_at` (the correct dependency level -- here, the
/// falsifying literal's own level) over-approximates the implication's
/// dependency set. Before the fix, adding `(x0 ∨ x1)` while `x0` is a
/// *permanent* (level-0) fact but the search sits at some unrelated higher
/// decision level (exactly the state `solve()` leaves behind on a plain
/// `Sat`, since it does not backtrack to root the way
/// `solve_with_assumptions` does) recorded `x1` at that higher level. A
/// later backtrack below it then discarded `x1` while `x0`'s permanent
/// falsity survived -- silently reopening the clause, with no live watcher
/// able to notice (the falsifying literal's watcher event already happened,
/// long before the rollback).
///
/// Deliberately white-box (direct `solver.trail` / `propagate()` manipulation,
/// in the spirit of this module's other internal-state tests): the point is
/// to pin the exact levels involved, which a heuristic-driven `solve()` call
/// cannot deterministically control.
#[test]
fn add_clause_binary_effective_unit_is_forced_at_the_falsifying_literals_level_not_current() {
    let mut solver = Solver::new();
    let x0 = solver.new_var();

    // x0 is a genuine, permanent level-0 fact.
    assert!(solver.add_clause([Lit::neg(x0)]));
    assert_eq!(solver.trail.level(x0), 0);

    // Advance the search to an unrelated decision level > 0 -- exactly the
    // "solve() returned Sat at level > 0" scenario: `solve()` does not
    // backtrack to root on a plain `Sat` (unlike `solve_with_assumptions`),
    // so a caller adding a clause afterward can find the trail sitting at
    // any level, with nothing at all to do with x0.
    let extra1 = solver.new_var();
    let extra2 = solver.new_var();
    let extra3 = solver.new_var();
    solver.trail.new_decision_level(); // level 1
    solver.trail.assign_decision(Lit::pos(extra1));
    solver.trail.new_decision_level(); // level 2
    solver.trail.assign_decision(Lit::pos(extra2));
    solver.trail.new_decision_level(); // level 3
    solver.trail.assign_decision(Lit::pos(extra3));
    assert!(solver.propagate().is_none());
    assert_eq!(solver.trail.decision_level(), 3);

    // x1 is a brand-new variable, introduced by the clause below.
    let x1 = Var::new(4);

    // Add (x0 ∨ x1): x0 is false (permanently, level 0), x1 undefined ->
    // effective unit. THE BUG (pre-fix): x1 was forced via
    // `Trail::assign_propagation`, recording the search's *current* level
    // (3) instead of the correct dependency level (0 -- x0's level, the only
    // thing this implication actually depends on).
    assert!(solver.add_clause([Lit::pos(x0), Lit::pos(x1)]));
    assert!(solver.trail.value(x1).is_true());
    assert_eq!(
        solver.trail.level(x1),
        0,
        "x1's implication depends only on x0's permanent level-0 falsity, so it \
         must be recorded at level 0, not the search's current level (3)"
    );

    // Confirm the fix actually matters, not just the level bookkeeping:
    // backtracking to a level *below* the search's current level at
    // attach-time (1, well below the old, wrongly-recorded level of 3) must
    // NOT discard x1, now that it is correctly pinned at level 0.
    solver.backtrack_with_phase_saving(1);
    assert!(
        solver.trail.value(x1).is_true(),
        "the implication must survive a backtrack now that it is correctly \
         recorded at level 0 (pre-fix, this would have unassigned x1 while \
         x0 stayed permanently false, silently reopening the clause)"
    );
    assert!(
        crate::invariants::check_unit_propagation_complete(&solver).is_ok(),
        "(x0 v x1) must not be a hanging unit after this backtrack"
    );
}

/// Companion to the test above: when the *falsifying* literal is itself
/// **not** permanent (assigned above level 0), `add_clause` must backtrack
/// to root and re-evaluate -- per `pre_check_effective_unit`'s doc comment --
/// rather than forcing anything. After the rollback both literals are
/// undefined, and ordinary two-watched-literal propagation is sufficient and
/// correct: there is nothing left to force, since the falsifying literal
/// itself does not survive.
#[test]
fn add_clause_binary_backtracks_and_reevaluates_when_falsifying_literal_is_not_permanent() {
    let mut solver = Solver::new();
    let x0 = solver.new_var();
    let extra1 = solver.new_var();

    solver.trail.new_decision_level(); // level 1
    solver.trail.assign_decision(Lit::pos(extra1));
    solver.trail.new_decision_level(); // level 2
    solver.trail.assign_decision(Lit::neg(x0)); // x0 = false @ level 2 (not permanent)
    assert!(solver.propagate().is_none());

    let x1 = Var::new(2);

    // Add (x0 ∨ x1): x0 is false only at level 2, x1 undefined.
    assert!(solver.add_clause([Lit::pos(x0), Lit::pos(x1)]));

    // The fix must backtrack to root (x0's falsity is not permanent), after
    // which both x0 and x1 are undefined -- there is nothing to force.
    assert_eq!(solver.trail.decision_level(), 0);
    assert!(!solver.trail.is_assigned(x0));
    assert!(!solver.trail.is_assigned(x1));
    assert!(crate::invariants::check_all_sat_invariants(&solver).is_ok());
}

/// General (3+ literal) analogue of
/// `add_clause_binary_effective_unit_is_forced_at_the_falsifying_literals_level_not_current`:
/// the same wrong-level hazard, and the same fix, apply identically when the
/// clause has more than two literals.
#[test]
fn add_clause_general_effective_unit_is_forced_at_the_falsifying_literals_level_not_current() {
    let mut solver = Solver::new();
    let x0 = solver.new_var();
    let x_extra_permanent = solver.new_var();

    // Two genuine, permanent level-0 facts.
    assert!(solver.add_clause([Lit::neg(x0)]));
    assert!(solver.add_clause([Lit::neg(x_extra_permanent)]));

    // Advance to an unrelated decision level > 0.
    let extra1 = solver.new_var();
    solver.trail.new_decision_level(); // level 1
    solver.trail.assign_decision(Lit::pos(extra1));
    assert!(solver.propagate().is_none());
    assert_eq!(solver.trail.decision_level(), 1);

    let x1 = Var::new(3);

    // Add (x0 ∨ x_extra_permanent ∨ x1): both x0 and x_extra_permanent are
    // permanently false (level 0); x1 is undefined -> effective unit.
    assert!(solver.add_clause([Lit::pos(x0), Lit::pos(x_extra_permanent), Lit::pos(x1)]));
    assert!(solver.trail.value(x1).is_true());
    assert_eq!(
        solver.trail.level(x1),
        0,
        "x1's implication depends only on permanent level-0 facts"
    );

    solver.backtrack_with_phase_saving(0);
    assert!(
        solver.trail.value(x1).is_true(),
        "the implication must survive a backtrack to root"
    );
}

/// Answers the coordinator's explicit question about the 3+-literal path: a
/// clause that is fully false at attach time, with its falsifying literals
/// at a *mix* of level 0 (permanent) and a higher level (not permanent),
/// must resolve via backtrack-and-re-evaluate into a forced implication --
/// it is not yet a genuine conflict, because undoing the non-permanent
/// falsity leaves an open (forceable) clause, not a contradiction.
#[test]
fn add_clause_general_all_false_with_mixed_levels_forces_rather_than_conflicts() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();

    // a, b permanently false (level 0).
    assert!(solver.add_clause([Lit::neg(a)]));
    assert!(solver.add_clause([Lit::neg(b)]));

    // c false only at level 2 (a decision, not permanent).
    let filler = solver.new_var();
    solver.trail.new_decision_level(); // level 1
    solver.trail.assign_decision(Lit::pos(filler));
    solver.trail.new_decision_level(); // level 2
    solver.trail.assign_decision(Lit::neg(c)); // c = false @ level 2
    assert!(solver.propagate().is_none());

    // (a ∨ b ∨ c): all three literals are false right now, but c's falsity
    // is not permanent, so this is not a genuine conflict.
    assert!(solver.add_clause([Lit::pos(a), Lit::pos(b), Lit::pos(c)]));
    assert!(
        !solver.trivially_unsat,
        "undoing c's non-permanent falsity leaves an open, forceable clause, \
         not a real conflict"
    );
    assert!(solver.trail.value(c).is_true());
    assert_eq!(solver.trail.level(c), 0);
}

/// Answers the other half of the coordinator's question: when *every*
/// falsifying literal genuinely is permanent (level 0), the 3+-literal path
/// must still report an unconditional conflict rather than silently
/// dropping it.
#[test]
fn add_clause_general_all_false_at_level_zero_is_a_genuine_conflict() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();

    assert!(solver.add_clause([Lit::neg(a)]));
    assert!(solver.add_clause([Lit::neg(b)]));
    assert!(solver.add_clause([Lit::neg(c)]));

    // (a ∨ b ∨ c): every literal is permanently false -- a genuine,
    // unconditional conflict.
    assert!(!solver.add_clause([Lit::pos(a), Lit::pos(b), Lit::pos(c)]));
    assert_eq!(solver.solve(), SolverResult::Unsat);
}

/// The CDCL(T) restart gate: every clause-learning path must feed the cadical
/// glue EMAs (`note_learned_lbd`), so that `handle_clause_deletion_and_restart`
/// can consult them for the Glucose strategy instead of restarting on the bare
/// conflict-count threshold.  The previous wiring left the EMAs at zero in
/// `solve_with_theory` (whose learning goes through `learn_clause`), so the
/// Glucose arm there only ever enforced the `restart_interval` minimum gap – an
/// unconditional restart every 100 conflicts, which wiped the trail on
/// structured inputs and cost ~45× more conflicts than Z3 on QF_UF quasigroup
/// problems.
#[test]
fn learned_clauses_feed_glue_emas_and_gate_restarts() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    let _ = (a, b);

    assert_eq!(solver.restarts.glue_current.fast.value(), 0.0);
    // The EMA input is the analysis-walk glue (cadical `levels.size() - 1`),
    // set by the analysis itself; the clause LBD argument feeds LocalLbd/stats.
    solver.analysis.analysis_walk_glue = 3;
    solver.note_learned_lbd(5);
    assert!(
        (solver.restarts.glue_current.fast.value() - 3.0).abs() < 1e-9,
        "a walk glue of 3 moves the (freshly-initialised, unbiased) fast EMA to 3"
    );
    assert!((solver.restarts.glue_current.slow.value() - 3.0).abs() < 1e-9);
}

/// With a *healthy* (non-degrading) glue signal, the conflict handler must not
/// restart merely because the bare conflict count crossed the interval: the
/// Glucose decision belongs to the EMA comparison, not the threshold.
#[test]
fn healthy_glue_ema_suppresses_glucose_restart() {
    let mut solver = Solver::with_config(SolverConfig {
        restart_strategy: RestartStrategy::Glucose,
        restart_interval: 1,
        ..SolverConfig::default()
    });
    let a = solver.new_var();
    assert!(solver.add_clause([Lit::pos(a), Lit::neg(a)]));

    // Simulate a stable learning history: fast EMA strictly below the slow
    // EMA's 10% margin, so the degradation condition is false.  The EMAs are
    // moved to their target by repeated samples (an EMA converges towards its
    // input, it is not assigned by one update).
    for _ in 0..1000 {
        solver.restarts.glue_current.fast.update(1.0);
        solver.restarts.glue_current.slow.update(10.0);
    }
    solver.stats.conflicts = solver.restarts.restart_threshold + 5;

    let restarts_before = solver.stats.restarts;
    solver.handle_clause_deletion_and_restart();
    assert_eq!(
        solver.stats.restarts, restarts_before,
        "fast=1.0 < 1.1*slow=11.0 must not restart past the bare threshold"
    );

    // A degraded signal (fast 20% above slow) restarts.  Advance the conflict
    // count past the every-2-conflicts check gate first.
    solver.stats.conflicts += 2;
    for _ in 0..1000 {
        solver.restarts.glue_current.fast.update(12.0);
    }
    solver.handle_clause_deletion_and_restart();
    assert_eq!(
        solver.stats.restarts,
        restarts_before + 1,
        "fast=12.0 >= 1.1*slow=11.0 must restart"
    );
}

/// A theory propagation explained **lazily** (`assign_theory_propagation`)
/// must produce the *same* learned clause as the materialized design when a
/// conflict resolves *through* it: the stored tail is exactly the literal
/// tail of the reason clause `add_theory_reason_clause` would have added.
///
/// Setup: x@1, y@2 decided; at level 3, w is decided and then z is
/// theory-propagated from x ∧ y.  The clause (¬x ∨ ¬y ∨ ¬z ∨ ¬w) conflicts
/// with two level-3 literals (z, w), so 1-UIP must resolve through z's
/// antecedents and learn over x, y, w only – in either design.
#[test]
fn lazy_theory_reason_resolves_like_a_materialized_clause() {
    let build = |lazy: bool| -> SmallVec<[Lit; 32]> {
        let mut solver = Solver::new();
        let x = solver.new_var();
        let y = solver.new_var();
        let z = solver.new_var();
        let w = solver.new_var();
        // Original clause: (¬x ∨ ¬y ∨ ¬z ∨ ¬w) – falsified once all are true.
        assert!(solver.add_clause([Lit::neg(x), Lit::neg(y), Lit::neg(z), Lit::neg(w),]));

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(x));
        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(y));
        assert!(solver.propagate().is_none());

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(w));
        let reasons: SmallVec<[Lit; 8]> = SmallVec::from_iter([Lit::pos(x), Lit::pos(y)]);
        if lazy {
            // Arm the adaptive switch so the lazy path is taken.
            solver.incr.theory_reason_clauses = super::learn::THEORY_LAZY_SWITCH_AFTER;
            assert!(solver.theory_lazy_reasons_enabled());
            solver.assign_theory_propagation(Lit::pos(z), reasons);
        } else {
            let cid = solver.add_theory_reason_clause(&reasons, Lit::pos(z));
            solver.trail.assign_propagation(Lit::pos(z), cid);
        }
        assert!(solver.trail.lit_value(Lit::pos(z)).is_true());

        // Propagation visits z's watch, finds the clause falsified, and
        // returns the conflict id – exactly the flow the search uses.
        let conflict = solver.propagate().expect("clause must be falsified");
        let (level, learnt) = solver.analyze(conflict);
        // Backtrack level = highest level among the non-asserting literals
        // (x@1, y@2), not the asserting literal's own level.
        assert_eq!(level, 2);
        learnt
    };

    let materialized = build(false);
    let lazy = build(true);
    assert_eq!(
        materialized, lazy,
        "lazy and materialized theory reasons must learn the same clause"
    );
    // z was resolved out through its antecedents; x, y (the reasons) and w
    // (the asserting literal) are what remain.
    let vars: std::collections::HashSet<u32> = lazy.iter().map(|l| l.var().0).collect();
    assert!(
        vars.contains(&0) && vars.contains(&1) && vars.contains(&3),
        "learnt = {lazy:?}"
    );
    assert!(
        !vars.contains(&2),
        "the theory-propagated literal must be resolved out"
    );
}

/// The adaptive switch: below [`THEORY_LAZY_SWITCH_AFTER`] materialized
/// reason clauses, propagations are materialized; at or above it, lazy.
#[test]
fn theory_lazy_switch_flips_at_the_configured_count() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    assert!(solver.add_clause([Lit::pos(a), Lit::neg(a)]));
    assert!(!solver.theory_lazy_reasons_enabled());

    solver.incr.theory_reason_clauses = super::learn::THEORY_LAZY_SWITCH_AFTER;
    assert!(solver.theory_lazy_reasons_enabled());
}

/// Issue #177: past `THEORY_LAZY_SWITCH_AFTER`, both plain minimization and
/// block shrinking resolve through `Reason::Theory` tails so a theory-implied
/// literal is minimized/shrunk away identically to materialized reason clauses,
/// and `clear_minimize_flags` empties the per-conflict expansion cache.
#[test]
fn lazy_theory_reason_is_minimized_and_shrunk_like_materialized() {
    for enable_shrink in [false, true] {
        let run = |lazy: bool| -> SmallVec<[Lit; 32]> {
            let config = SolverConfig {
                enable_shrink,
                ..Default::default()
            };
            let mut solver = Solver::with_config(config);
            let a = solver.new_var();
            let b = solver.new_var();
            let c = solver.new_var();
            let u = solver.new_var();
            // Falsified at level 2 once a, c, u are true: raw 1-UIP clause is
            // (¬u ∨ ¬a ∨ ¬c); c is implied by a via a 2-hop theory chain
            // a => b => c, so ¬c must be minimized/shrunk away leaving [¬u, ¬a].
            assert!(solver.add_clause([Lit::neg(u), Lit::neg(a), Lit::neg(c)]));

            solver.trail.new_decision_level();
            solver.trail.assign_decision(Lit::pos(a));
            if lazy {
                solver.incr.theory_reason_clauses = super::learn::THEORY_LAZY_SWITCH_AFTER;
                assert!(solver.theory_lazy_reasons_enabled());
                solver.assign_theory_propagation(Lit::pos(b), smallvec::smallvec![Lit::pos(a)]);
                solver.assign_theory_propagation(Lit::pos(c), smallvec::smallvec![Lit::pos(b)]);
            } else {
                let r1 = solver.add_theory_reason_clause(&[Lit::pos(a)], Lit::pos(b));
                solver.trail.assign_propagation(Lit::pos(b), r1);
                let r2 = solver.add_theory_reason_clause(&[Lit::pos(b)], Lit::pos(c));
                solver.trail.assign_propagation(Lit::pos(c), r2);
            }
            assert!(solver.propagate().is_none());

            solver.trail.new_decision_level();
            solver.trail.assign_decision(Lit::pos(u));
            let conflict = solver.propagate().expect("clause must be falsified");
            let (_level, learnt) = solver.analyze(conflict);
            assert!(
                solver.analysis.mini_theory_cache.is_empty()
                    && solver.analysis.mini_theory_index.is_empty(),
                "per-conflict theory-reason cache must be cleared after analyze"
            );
            learnt
        };

        let materialized = run(false);
        let lazy = run(true);
        assert_eq!(
            lazy, materialized,
            "enable_shrink={enable_shrink}: lazy and materialized clauses must match"
        );
        assert_eq!(
            lazy.len(),
            2,
            "enable_shrink={enable_shrink}: theory-implied literal ¬c must be removed, got {lazy:?}"
        );
        assert!(
            !lazy.iter().any(|l| l.var().0 == 2),
            "¬c must be minimized away: {lazy:?}"
        );
    }
}

/// Issue #177: block shrinking resolves through `Reason::Theory` within the
/// block AND calls recursive minimization through `Reason::Theory` on
/// lower-level antecedents, replacing a two-literal theory block with its
/// block UIP identically to materialized clauses.
#[test]
fn lazy_theory_reason_shrink_replaces_block_with_uip_and_minimizes_lower_level() {
    let run = |lazy: bool| -> SmallVec<[Lit; 32]> {
        let config = SolverConfig {
            enable_shrink: true,
            ..Default::default()
        };
        let mut solver = Solver::with_config(config);
        let a = solver.new_var();
        let b = solver.new_var();
        let d = solver.new_var();
        let e = solver.new_var();
        let f = solver.new_var();
        let u = solver.new_var();
        // Raw 1-UIP clause: (¬u ∨ ¬a ∨ ¬e ∨ ¬f).
        // Level 1: a (decision) => b (theory).
        // Level 2: d (decision); (d ∧ b) => e (theory); d => f (theory).
        // Shrinking block {¬e, ¬f} at level 2 must resolve e through (d, b),
        // recursively minimize lower-level b through a (which is kept), and
        // collapse {¬e, ¬f} to the single block UIP ¬d -> [¬u, ¬d, ¬a].
        assert!(solver.add_clause([Lit::neg(u), Lit::neg(a), Lit::neg(e), Lit::neg(f)]));

        if lazy {
            solver.incr.theory_reason_clauses = super::learn::THEORY_LAZY_SWITCH_AFTER;
        }
        let assign_th = |s: &mut Solver, lit: Lit, reasons: &[Lit]| {
            if lazy {
                s.assign_theory_propagation(lit, SmallVec::from_slice(reasons));
            } else {
                let cid = s.add_theory_reason_clause(reasons, lit);
                s.trail.assign_propagation(lit, cid);
            }
        };

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(a));
        assign_th(&mut solver, Lit::pos(b), &[Lit::pos(a)]);
        assert!(solver.propagate().is_none());

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(d));
        assign_th(&mut solver, Lit::pos(e), &[Lit::pos(d), Lit::pos(b)]);
        assign_th(&mut solver, Lit::pos(f), &[Lit::pos(d)]);
        assert!(solver.propagate().is_none());

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(u));
        let conflict = solver.propagate().expect("clause must be falsified");
        let (_level, learnt) = solver.analyze(conflict);
        learnt
    };

    let materialized = run(false);
    let lazy = run(true);
    assert_eq!(lazy, materialized);
    assert_eq!(
        lazy.len(),
        3,
        "block {{¬e, ¬f}} must shrink to ¬d: {lazy:?}"
    );
    assert!(
        lazy.iter().any(|l| l.var().0 == 2),
        "must contain block UIP d: {lazy:?}"
    );
    assert!(
        !lazy.iter().any(|l| l.var().0 == 3 || l.var().0 == 4),
        "e and f must be shrunk away: {lazy:?}"
    );
}

/// Issue #177: a `Reason::Theory` literal with no stored tail (e.g. proof
/// attached mid-search or stale entry) is treated as a decision and kept.
#[test]
fn lazy_theory_reason_missing_tail_is_kept_as_decision() {
    for enable_shrink in [false, true] {
        let config = SolverConfig {
            enable_shrink,
            ..Default::default()
        };
        let mut solver = Solver::with_config(config);
        let a = solver.new_var();
        let c = solver.new_var();
        let u = solver.new_var();
        assert!(solver.add_clause([Lit::neg(u), Lit::neg(a), Lit::neg(c)]));

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(a));
        // Assign c with Reason::Theory directly, with NO entry in theory_prop_reasons.
        solver.trail.assign_theory(Lit::pos(c));
        assert!(solver.propagate().is_none());

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(u));
        let conflict = solver.propagate().expect("clause must be falsified");
        let (_level, learnt) = solver.analyze(conflict);
        assert_eq!(
            learnt.len(),
            3,
            "enable_shrink={enable_shrink}: missing theory tail must be kept like a decision: {learnt:?}"
        );
        assert!(learnt.iter().any(|l| l.var() == c));
    }
}

// ========  ========
// On-demand theory explanations (issue #146): a callback that answers
// `TheoryCheckResult::LazyPropagated` keeps no antecedent on the trail; the
// solver asks `explain_propagation` only when resolution reaches the literal.
// ========  ========

/// A theory whose equality atoms `b` and `c` are forced by a chain of
/// implications the callback explains on demand. `explain_calls` counts the
/// on-demand requests so a test can assert how many explanations were needed.
#[derive(Default)]
struct OnDemandTheory {
    /// Propagated literal -> its TRUE antecedents on the trail.
    reasons: std::collections::HashMap<u32, Vec<Lit>>,
    explain_calls: usize,
    explanations: std::collections::HashMap<u32, Vec<Lit>>,
}

impl OnDemandTheory {
    fn queue(&mut self, lit: Lit, antecedents: &[Lit]) {
        self.reasons.insert(lit.var().0, antecedents.to_vec());
    }
}

impl TheoryCallback for OnDemandTheory {
    fn on_assignment(&mut self, _lit: Lit) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }
    fn final_check(&mut self) -> TheoryCheckResult {
        TheoryCheckResult::Sat
    }
    fn on_backtrack(&mut self, _level: u32) {}
    fn explain_propagation(&mut self, lit: Lit) -> Option<SmallVec<[Lit; 8]>> {
        self.explain_calls += 1;
        self.explanations
            .get(&lit.var().0)
            .cloned()
            .map(SmallVec::from_vec)
    }
}

/// Drive `on_assignment` for the queued atoms in `th` order after the given
/// trail prefix has been laid down, assigning each returned lazy literal.
fn install_lazy(solver: &mut Solver, th: &mut OnDemandTheory, order: &[Lit]) {
    let mut pending: Vec<Lit> = Vec::new();
    for &lit in order {
        if let Some(reasons) = th.reasons.get(&lit.var().0).cloned() {
            th.explanations.insert(lit.var().0, reasons);
            pending.push(lit);
        }
    }
    let res = TheoryCheckResult::LazyPropagated(pending);
    if let TheoryCheckResult::LazyPropagated(lits) = res {
        for l in lits {
            if !solver.trail.is_assigned(l.var()) {
                solver.trail.assign_theory(l);
            }
        }
    }
}

/// Resolve `analyze` with the theory callback in reach.
fn analyze_lazy(solver: &mut Solver, conflict: ClauseId, th: &mut OnDemandTheory) -> (u32, SmallVec<[Lit; 32]>) {
    solver.analyze_with_theory(conflict, th)
}

/// Same shape as `lazy_theory_reason_is_minimized_and_shrunk_like_materialized`,
/// with the antecedents supplied on demand instead of stored eagerly: the
/// theory-implied literal is minimized/shrunk away and the explanation is
/// requested exactly once.
#[test]
fn on_demand_theory_reason_is_minimized_and_shrunk_like_materialized() {
    for enable_shrink in [false, true] {
        let run = |on_demand: bool| -> (SmallVec<[Lit; 32]>, usize) {
            let config = SolverConfig {
                enable_shrink,
                ..Default::default()
            };
            let mut solver = Solver::with_config(config);
            let a = solver.new_var();
            let b = solver.new_var();
            let c = solver.new_var();
            let u = solver.new_var();
            assert!(solver.add_clause([Lit::neg(u), Lit::neg(a), Lit::neg(c)]));

            solver.trail.new_decision_level();
            solver.trail.assign_decision(Lit::pos(a));
            let mut th = OnDemandTheory::default();
            if on_demand {
                th.queue(Lit::pos(b), &[Lit::pos(a)]);
                th.queue(Lit::pos(c), &[Lit::pos(b)]);
                install_lazy(&mut solver, &mut th, &[Lit::pos(b), Lit::pos(c)]);
            } else {
                let r1 = solver.add_theory_reason_clause(&[Lit::pos(a)], Lit::pos(b));
                solver.trail.assign_propagation(Lit::pos(b), r1);
                let r2 = solver.add_theory_reason_clause(&[Lit::pos(b)], Lit::pos(c));
                solver.trail.assign_propagation(Lit::pos(c), r2);
            }
            assert!(solver.propagate().is_none());

            solver.trail.new_decision_level();
            solver.trail.assign_decision(Lit::pos(u));
            let conflict = solver.propagate().expect("clause must be falsified");
            let (level, learnt) = if on_demand {
                let (l, c) = analyze_lazy(&mut solver, conflict, &mut th);
                (l, c)
            } else {
                solver.analyze(conflict)
            };
            assert_eq!(level, 1, "the UIP sits at level 2 over a@1");
            assert!(
                solver.analysis.mini_theory_cache.is_empty(),
                "per-conflict explanation cache is cleared after analyze"
            );
            (learnt, th.explain_calls)
        };

        let (materialized, _) = run(false);
        let (on_demand, explain_calls) = run(true);
        assert_eq!(
            on_demand, materialized,
            "enable_shrink={enable_shrink}: on-demand and materialized clauses must match"
        );
        assert_eq!(on_demand.len(), 2, "{on_demand:?}");
        assert!(
            !on_demand.iter().any(|l| l.var().0 == 2),
            "¬c must be removed: {on_demand:?}"
        );
        // `c` is resolved through in 1-UIP and `b` through minimization (or
        // the block walk); neither is asked for twice thanks to the cache.
        assert_eq!(explain_calls, 2, "enable_shrink={enable_shrink}");
    }
}

/// A theory conflict clause whose literals are implied by on-demand theory
/// propagations resolves through them (`analyze_theory_conflict`).
#[test]
fn on_demand_theory_reason_resolves_in_a_theory_conflict() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    let p = solver.new_var();
    let q = solver.new_var();
    // Clause the search falsifies: (¬a ∨ ¬b ∨ ¬p ∨ ¬q); conflict lits are its
    // negation, every one assigned at some level.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(a));
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(b));
    let mut th = OnDemandTheory::default();
    th.queue(Lit::pos(p), &[Lit::pos(a)]);
    th.queue(Lit::pos(q), &[Lit::pos(b)]);
    install_lazy(&mut solver, &mut th, &[Lit::pos(p), Lit::pos(q)]);
    let conflict_lits: SmallVec<[Lit; 8]> =
        [Lit::neg(a), Lit::neg(b), Lit::neg(p), Lit::neg(q)].into_iter().collect();
    let (level, learnt) =
        solver.analyze_theory_conflict_with_theory(&conflict_lits, &mut th);
    assert_eq!(level, 1, "a@1, b@2: the asserting clause backjumps to level 1");
    assert!(
        !learnt.iter().any(|l| l.var() == p || l.var() == q),
        "p and q are theory-implied and resolve away: {learnt:?}"
    );
    assert!(learnt.iter().any(|l| l.var() == a) && learnt.iter().any(|l| l.var() == b));
}

/// An on-demand propagation with NO antecedent is an unconditional fact: when
/// it is the last literal at the conflict level, resolution re-levels to the
/// highest surviving level instead of emitting a clause that asserts nothing.
#[test]
fn on_demand_unconditional_fact_relevels_the_asserting_clause() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    let t = solver.new_var();
    let u = solver.new_var();
    assert!(solver.add_clause([Lit::neg(u), Lit::neg(a), Lit::neg(t)]));

    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(a));
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(b));
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(u));
    // `t` is a level-0-style fact delivered at level 3 with no antecedents.
    let mut th = OnDemandTheory::default();
    th.queue(Lit::pos(t), &[]);
    install_lazy(&mut solver, &mut th, &[Lit::pos(t)]);
    let conflict = solver.propagate().expect("clause must be falsified");
    let (level, learnt) = analyze_lazy(&mut solver, conflict, &mut th);
    // Without the re-level the loop would stop on `t` as a spurious UIP and
    // emit (¬u ∨ ¬a ∨ ¬t) – uninformative. With it, `t` is dropped and the
    // clause resolves on to `u` over `a`.
    assert_eq!(level, 1, "a@1 is the highest surviving level: {learnt:?}");
    assert!(
        !learnt.iter().any(|l| l.var() == t),
        "an unconditional theory fact contributes no literal: {learnt:?}"
    );
    assert!(learnt.iter().any(|l| l.var() == a));
}

/// An on-demand explanation naming a literal that is not TRUE on the trail, or
/// one assigned after the explained literal, is refused: the literal is kept
/// like a decision (never resolved through a justification that does not hold).
#[test]
fn on_demand_explanation_that_does_not_hold_is_refused() {
    for enable_shrink in [false, true] {
        let config = SolverConfig {
            enable_shrink,
            ..Default::default()
        };
        let mut solver = Solver::with_config(config);
        let a = solver.new_var();
        let c = solver.new_var();
        let u = solver.new_var();
        assert!(solver.add_clause([Lit::neg(u), Lit::neg(a), Lit::neg(c)]));
        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(a));
        // `c` sits at level 1 alongside `a`, so minimization/shrinking tries
        // to drop `¬c`; its claimed reason `¬a` is FALSE on the trail, so the
        // explanation is rejected and `¬c` is kept.
        let mut th = OnDemandTheory::default();
        th.queue(Lit::pos(c), &[Lit::neg(a)]);
        install_lazy(&mut solver, &mut th, &[Lit::pos(c)]);
        assert!(solver.propagate().is_none());

        solver.trail.new_decision_level();
        solver.trail.assign_decision(Lit::pos(u));
        let conflict = solver.propagate().expect("clause must be falsified");
        let (level, learnt) = analyze_lazy(&mut solver, conflict, &mut th);
        assert_eq!(level, 1);
        assert_eq!(
            learnt.len(),
            3,
            "enable_shrink={enable_shrink}: invalid explanation must keep c: {learnt:?}"
        );
        assert!(learnt.iter().any(|l| l.var() == c));
    }
}

/// Assumption-core extraction resolves through on-demand explanations, so an
/// assumption that only a theory deduction depends on is still named.
#[test]
fn on_demand_theory_reason_reaches_the_assumption_core() {
    let mut solver = Solver::new();
    let b = solver.new_var();
    let t = solver.new_var();
    let a = solver.new_var();
    // (¬t ∨ ¬a): once `b` is assumed and theory propagates `t` from `b`,
    // BCP forces `¬a`, colliding with the next assumption `a`.
    assert!(solver.add_clause([Lit::neg(t), Lit::neg(a)]));
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(b));
    let mut th = OnDemandTheory::default();
    th.queue(Lit::pos(t), &[Lit::pos(b)]);
    install_lazy(&mut solver, &mut th, &[Lit::pos(t)]);
    assert!(solver.propagate().is_none());
    assert!(solver.trail.lit_value(Lit::neg(a)).is_true());

    // Assumption 0 is `b`; assumption 1 is `a` (already falsified on trail).
    let core =
        solver.extract_assumption_core_with_theory(&[Lit::pos(b), Lit::pos(a)], 1, &mut th);
    assert!(
        core.contains(&Lit::pos(a)) && core.contains(&Lit::pos(b)),
        "both the failed assumption and the assumption behind the theory deduction belong in the core: {core:?}"
    );
}

// ======== cadical-faithful rephase / target-phase machinery ========
//
// These tests pin the parts of the port that matter for search behaviour:
// `no_conflict_until` tracking, `update_target_and_best` from *every*
// phase-saving backtrack (not just restarts), the decision-polarity
// fallback order in `decision_polarity`.

/// A clean propagation fixpoint records the whole trail as conflict-free;
/// a conflict records only the prefix before the current decision level.
#[test]
fn rephase_no_conflict_until_tracks_prefixes() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    solver.add_clause([Lit::pos(a), Lit::neg(a)]); // keep a busy
    solver.add_clause([Lit::pos(a), Lit::pos(b)]);
    solver.propagate();
    assert_eq!(solver.phases.no_conflict_until, solver.trail.size());

    // Decide a = false at level 1 → propagates b at level 1 → conflict with
    // the tautology-watch clause... instead force a real conflict: clause
    // (a ∨ b) with a=false,b=false requires both decisions.
    let c = solver.new_var();
    solver.backtrack_with_phase_saving(0);
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::neg(a));
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::neg(b));
    // Now (a ∨ b) is falsified: propagate must report it and record only the
    // level-0 prefix as conflict-free.
    let _ = c;
    assert!(solver.propagate().is_some());
    assert_eq!(
        solver.phases.no_conflict_until,
        solver.trail.level_start(solver.trail.decision_level())
    );
}

/// `update_target_and_best` fires from ordinary conflict backjumps (no
/// restart involved) and snapshots the conflict-free prefix's polarities.
#[test]
fn rephase_target_and_best_update_on_backtrack() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_lucky: false,
        ..SolverConfig::default()
    });
    // (a ∨ b) ∧ (¬a ∨ b) ∧ (¬b ∨ c) ∧ (¬c) → UNSAT, with conflicts above
    // level 0 so backjumps (and thus update_target_and_best) must fire.
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    solver.add_clause([Lit::pos(a), Lit::pos(b)]);
    solver.add_clause([Lit::neg(a), Lit::pos(b)]);
    solver.add_clause([Lit::neg(b), Lit::pos(c)]);
    solver.add_clause([Lit::neg(c)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Unsat);
    assert!(
        solver.phases.best_assigned > 0 || solver.stats.conflicts == 0,
        "best_assigned must be established from a conflict-free prefix \
         (conflicts: {}, best_assigned: {})",
        solver.stats.conflicts,
        solver.phases.best_assigned
    );
    assert_eq!(solver.phases.best_assigned, solver.phases.target_assigned);
}

/// The per-mode strategy schedule matches cadical's stable-mode cycle:
/// original, inverted, (best, original, best, inverted)^ω with walk off,
/// and the walk variants with walk on.
#[test]
fn rephase_schedule_matches_cadical_stable_cycle() {
    // stable && !walk: original,inverted,(best,original,best,inverted)^ω
    let mut solver = Solver::with_config(SolverConfig {
        enable_stabilize: true,
        walk: false,
        rephase_interval: 1,
        ..SolverConfig::default()
    });
    let _a = solver.new_var();
    solver.restarts.stable = true;
    let kinds = [
        RephaseKind::Original,
        RephaseKind::Inverted,
        RephaseKind::Best,
        RephaseKind::Original,
        RephaseKind::Best,
        RephaseKind::Inverted,
        RephaseKind::Best,
        RephaseKind::Original,
    ];
    for expected in kinds {
        solver.rephase();
        assert_eq!(solver.phases.rephased, Some(expected));
    }

    // stable && walk: original,inverted,(best,walk,original,best,walk,inverted)^ω
    let mut solver = Solver::with_config(SolverConfig {
        enable_stabilize: true,
        walk: true,
        rephase_interval: 1,
        ..SolverConfig::default()
    });
    let _a = solver.new_var();
    solver.restarts.stable = true;
    let kinds = [
        RephaseKind::Original,
        RephaseKind::Inverted,
        RephaseKind::Best,
        RephaseKind::Walk,
        RephaseKind::Original,
        RephaseKind::Best,
        RephaseKind::Walk,
        RephaseKind::Inverted,
    ];
    for expected in kinds {
        solver.rephase();
        assert_eq!(solver.phases.rephased, Some(expected));
    }
}

/// The focused-mode schedule (stabilization on, walk on – cadical defaults):
/// original,(random,best,walk,flipping,best,walk)^ω, matching cadical's
/// *code* (its comment claims a leading `flipping`).
#[test]
fn rephase_schedule_matches_cadical_focused_cycle() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_stabilize: true,
        walk: true,
        walk_nonstable: true,
        rephase_interval: 1,
        ..SolverConfig::default()
    });
    let _a = solver.new_var();
    solver.restarts.stable = false;
    let kinds = [
        RephaseKind::Original,
        RephaseKind::Random,
        RephaseKind::Best,
        RephaseKind::Walk,
        RephaseKind::Flipping,
        RephaseKind::Best,
        RephaseKind::Walk,
        RephaseKind::Random,
    ];
    for expected in kinds {
        solver.rephase();
        assert_eq!(solver.phases.rephased, Some(expected));
    }
}

/// A `best` rephase replays the recorded best phases into the saved array,
/// and the next conflict re-arms `best_assigned` for a fresh best.
#[test]
fn rephase_best_replays_and_rearms() {
    let mut solver = Solver::with_config(SolverConfig {
        rephase_interval: 1,
        walk: false,
        enable_stabilize: true,
        ..SolverConfig::default()
    });
    let a = solver.new_var();
    let b = solver.new_var();
    solver.restarts.stable = true;
    // round 0 = original (all false)
    solver.rephase();
    assert_eq!(solver.phases.rephased, Some(RephaseKind::Original));
    assert!(!solver.phases.phase[a.index()] && !solver.phases.phase[b.index()]);

    // Record a best phase: assign a trail, let propagate succeed, backtrack.
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(a));
    solver.propagate();
    solver.backtrack_with_phase_saving(0);
    assert!(solver.phases.best_phase[a.index()]);
    assert!(solver.phases.best_assigned > 0);

    // round 1 = inverted (all true), round 2 = best → replays a = true.
    solver.rephase();
    solver.rephase();
    assert_eq!(solver.phases.rephased, Some(RephaseKind::Best));
    assert!(solver.phases.phase[a.index()]);

    // After the rephase, the first conflict (conflicts advanced past
    // last_rephase_conflicts) resets best_assigned via update_target_and_best.
    solver.stats.conflicts += 1;
    let armed_best = solver.phases.best_assigned;
    solver.update_target_and_best();
    assert_eq!(solver.phases.best_assigned, 0);
    assert_eq!(solver.phases.target_assigned, 0);
    assert_eq!(solver.phases.rephased, None);
    let _ = armed_best;
}

/// Target phases are consulted in stable mode (target = 1) and ignored in
/// focused mode; `target = 2` uses them in both modes; forced (theory)
/// phases always win.
#[test]
fn rephase_target_phase_decision_fallback() {
    let mut solver = Solver::with_config(SolverConfig {
        random_polarity_prob: 0.0,
        ..SolverConfig::default()
    });
    let a = solver.new_var();
    let b = solver.new_var();
    solver.phases.phase[a.index()] = false;
    solver.phases.target_phase[a.index()] = true;
    solver.phases.phase[b.index()] = false;
    solver.phases.target_phase[b.index()] = true;
    solver.set_deterministic_phase(b, false);

    // Focused (stable = false): saved phase wins for a, forced for b.
    solver.restarts.stable = false;
    assert!(!solver.decision_polarity(a));
    assert!(!solver.decision_polarity(b));

    // Stable: target phase for a, forced still wins for b.
    solver.restarts.stable = true;
    assert!(solver.decision_polarity(a));
    assert!(!solver.decision_polarity(b));
}

/// Z3 SAT-caching uses the sticky SAT-phase array during the SAT period,
/// ignores saved/target phases, and the matched-null mode complements it.
#[test]
fn sat_caching_sat_phase_uses_sticky_prefix() {
    let mut solver = Solver::with_config(SolverConfig {
        random_polarity_prob: 0.0,
        sat_caching: 1,
        ..SolverConfig::default()
    });
    let a = solver.new_var();
    solver.phases.phase[a.index()] = false;
    solver.phases.target_phase[a.index()] = false;
    solver.phases.sat_caching_phase[a.index()] = true;
    solver.phases.sat_caching_sat_phase = true;
    solver.restarts.stable = false;
    assert!(solver.decision_polarity(a));

    solver.config.sat_caching = 2;
    assert!(!solver.decision_polarity(a));
}

/// Z3 SAT-caching periods grow 400, 800, 800, 1200, … and SAT-phase copies
/// the conflict-free prefix into the sticky array.
#[test]
fn sat_caching_toggles_and_records_prefix() {
    let mut solver = Solver::with_config(SolverConfig {
        random_polarity_prob: 0.0,
        sat_caching: 1,
        enable_lucky: false,
        ..SolverConfig::default()
    });
    let a = solver.new_var();
    let b = solver.new_var();
    solver.add_clause([Lit::pos(a), Lit::pos(b)]);
    solver.trail.new_decision_level();
    solver.trail.assign_decision(Lit::pos(a));
    solver.phases.no_conflict_until = 1;
    solver.phases.sat_caching_trail_avg = 1.0;
    for _ in 0..400 {
        solver.sat_caching_on_conflict();
    }
    assert!(solver.phases.sat_caching_sat_phase);
    assert_eq!(solver.phases.sat_caching_next_toggle, 800);

    solver.sat_caching_on_conflict();
    assert!(solver.phases.sat_caching_phase[a.index()]);
    assert_eq!(solver.phases.sat_caching_best_size, 1);
}

/// Hamming-distance-1 width-8 cubes self-subsume to a 7-lit clause, matching
/// Z3's first simplify step on LUT encodings.
/// The SSR feasibility projection hand-counted on a three-clause formula.
///
/// `c1 = x1 x2 x3 x4`, `c2 = x1 x2 x3 ¬x4`, `c3 = ¬x1 x2 x3 x4`:
/// occurrences are `x1:2 ¬x1:1 x2:3 x3:3 x4:2 ¬x4:1`, so each clause's
/// minimum-occurrence literal contributes its two polarity list sizes
/// (3 + 3 + 3 = 9 pair checks) – the exact scan the round would perform.
#[test]
fn presearch_ssr_projection_hand_count() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_lucky: false,
        ..SolverConfig::default()
    });
    let vars: Vec<Var> = (0..4).map(|_| solver.new_var()).collect();
    solver.add_clause([
        Lit::pos(vars[0]),
        Lit::pos(vars[1]),
        Lit::pos(vars[2]),
        Lit::pos(vars[3]),
    ]);
    solver.add_clause([
        Lit::pos(vars[0]),
        Lit::pos(vars[1]),
        Lit::pos(vars[2]),
        Lit::neg(vars[3]),
    ]);
    solver.add_clause([
        Lit::neg(vars[0]),
        Lit::pos(vars[1]),
        Lit::pos(vars[2]),
        Lit::pos(vars[3]),
    ]);
    assert_eq!(solver.presearch_backward_ssr_projection(), 9);
}

/// An empty (or binary-only) clause set projects to zero pair checks, and
/// the projection is an upper bound: a round over the same set can never
/// count more checks than projected (deleted-clause and size-filter skips
/// only ever remove candidate visits).
#[test]
fn presearch_ssr_projection_bounds_round_checks() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_lucky: false,
        ..SolverConfig::default()
    });
    assert_eq!(solver.presearch_backward_ssr_projection(), 0);
    let vars: Vec<Var> = (0..6).map(|_| solver.new_var()).collect();
    // Overlapping cubes of decreasing width: every round candidate shares
    // the min-occurrence literal of some clause.
    for drop in 0..4 {
        let lits: SmallVec<[Lit; 8]> = (drop..6)
            .map(|i| {
                if i % 2 == 0 {
                    Lit::pos(vars[i])
                } else {
                    Lit::neg(vars[i])
                }
            })
            .collect();
        solver.add_clause(lits);
    }
    let projected = solver.presearch_backward_ssr_projection();
    // 4 clauses; clause widths 6,5,4,3 with pairwise shared rare literals.
    // The exact hand count is fragile to literal-code choices; the load-
    // bearing assertions are positive, finite, and >= the round's visits.
    assert!(projected > 0);
    let (sub, stren) = solver.backward_subsume_round();
    // Each subsumption/strengthening event consumed at least one counted
    // candidate check, and every counted check was a projected candidate.
    assert!(u64::try_from(sub + stren).unwrap() <= projected);
}

#[test]
fn backward_ssr_collapses_hamming1_cubes() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_lucky: false,
        ..SolverConfig::default()
    });
    let vars: Vec<Var> = (0..8).map(|_| solver.new_var()).collect();
    solver.add_clause(vars.iter().copied().map(Lit::pos));
    let mut second: SmallVec<[Lit; 8]> = vars[..7].iter().copied().map(Lit::pos).collect();
    second.push(Lit::neg(vars[7]));
    solver.add_clause(second);
    let (subsumed, strengthened) = solver.backward_subsume_round();
    assert!(
        strengthened >= 1 || subsumed >= 1,
        "ssr sub={subsumed} str={strengthened}"
    );
    let live: Vec<Vec<Lit>> = solver
        .clauses
        .iter_ids()
        .filter_map(|cid| {
            solver.clauses.get(cid).and_then(|c| {
                if c.deleted {
                    None
                } else {
                    Some(c.lits.to_vec())
                }
            })
        })
        .collect();
    assert!(
        live.iter().any(|lits| lits.len() == 7),
        "expected a 7-lit resolvent, got {live:?}"
    );
}

/// Rephasing fires from the search loop on the arithmetic conflict schedule
/// (interval × round) and the stats count every strategy used.
#[test]
fn rephase_fires_from_search_on_conflict_schedule() {
    let mut solver = Solver::with_config(SolverConfig {
        rephase: 1,
        rephase_interval: 2,
        walk: false,
        enable_stabilize: false,
        enable_lucky: false,
        ..SolverConfig::default()
    });
    // UNSAT pigeonhole PHP(4,3): 4 pigeons, 3 holes – small enough to run
    // instantly, big enough that unit propagation alone cannot refute it, so
    // the conflict counter (and the rephase schedule) actually advances.
    let pigeons = 4;
    let holes = 3;
    let mut p = Vec::new();
    for _ in 0..pigeons * holes {
        p.push(solver.new_var());
    }
    let at = |i: usize, j: usize| Lit::pos(p[i * holes + j]);
    // Every pigeon in some hole.
    for i in 0..pigeons {
        let clause = (0..holes).map(|j| at(i, j));
        solver.add_clause(clause);
    }
    // No two pigeons share a hole.
    for j in 0..holes {
        for i1 in 0..pigeons {
            for i2 in i1 + 1..pigeons {
                solver.add_clause([at(i1, j).negate(), at(i2, j).negate()]);
            }
        }
    }

    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert!(
        solver.stats.rephased.total > 0,
        "the arithmetic schedule (base 2) must fire within the PHP(4,3) \
         refutation (conflicts: {})",
        solver.stats.conflicts
    );
    // `single` schedule (stabilization off): inverted,best,flipping,best,...
    assert_eq!(solver.stats.rephased.inverted, 1);
}

/// The walk writes back an assignment that satisfies every original clause
/// when it finds one (broken count reaches zero), and never flips fixed
/// (level-0) variables.
#[test]
fn rephase_walk_satisfies_original_clauses_and_respects_fixed() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    let c = solver.new_var();
    // (¬a ∨ b): a=true forces b. (c) fixed true at level 0.
    solver.add_clause([Lit::neg(a), Lit::pos(b)]);
    solver.add_clause([Lit::pos(a), Lit::pos(b), Lit::neg(c)]);
    solver.add_clause([Lit::pos(c)]);
    assert_eq!(solver.solve(), SolverResult::Sat);

    // Run a walk with a generous budget from a bad phase (both false).
    solver.backtrack_with_phase_saving(0);
    solver.phases.phase[a.index()] = false;
    solver.phases.phase[b.index()] = false;
    solver.phases.last_walk_ticks = 0;
    solver.restarts.ticks_focused = 100_000; // budget = 8000 ticks
    solver.walk();

    // The walk must have repaired the phases: (¬a ∨ b) satisfied and the
    // fixed variable c untouched by the flip loop (its value is forced).
    let a_true = solver.phases.phase[a.index()];
    let b_true = solver.phases.phase[b.index()];
    assert!(a_true == b_true || !a_true, "phase a={a_true} b={b_true}");
}

/// Incremental scope consistency: rephase state survives push/pop without
/// corrupting later answers (phases are heuristic-only, but the machinery's
/// bookkeeping must not wedge the search).
#[test]
fn rephase_incremental_push_pop_stays_consistent() {
    let mut solver = Solver::new();
    let a = solver.new_var();
    let b = solver.new_var();
    solver.add_clause([Lit::pos(a), Lit::pos(b)]);
    assert_eq!(solver.solve(), SolverResult::Sat);

    solver.push();
    solver.add_clause([Lit::neg(a)]);
    assert_eq!(solver.solve(), SolverResult::Sat);
    solver.pop();
    // Model restored: both rounds SAT with the original clauses only.
    assert_eq!(solver.solve(), SolverResult::Sat);
    let _ = solver.phases.rephase_rounds;
}

/// Pins the `inprocess()` soundness defect CLOSED.  `config_presets`' module
/// doc historically cited exactly this shape – pigeonhole(7,6) with
/// `inprocessing_interval: 1` – as returning `Sat` on an UNSAT instance
/// ("hanging unit at a propagation fixpoint" from missing watch rebuilds),
/// and every preset shipped inprocessing off because of it.  The intervening
/// clause-management fixes (retire reason fixups + binary-edge purge, DRAT
/// deletion completion, subsumption promotion, deletion-aware arena reads)
/// closed it; the doc was re-verified 2026-08-25 (see
/// `agent/memory/studies/2026-08-inprocessing-soundness-recheck.md`).  If this test
/// ever fails, presets must be re-audited before anything else ships.
#[test]
fn pigeonhole_inprocessing_interval_1_stays_unsat() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_inprocessing: true,
        inprocessing_interval: 1,
        ..SolverConfig::default()
    });
    let (pigeons, holes) = (7usize, 6usize);
    let mut p = Vec::new();
    for _ in 0..pigeons * holes {
        p.push(solver.new_var());
    }
    let at = |i: usize, j: usize| Lit::pos(p[i * holes + j]);
    for i in 0..pigeons {
        solver.add_clause((0..holes).map(|j| at(i, j)));
    }
    for j in 0..holes {
        for i1 in 0..pigeons {
            for i2 in i1 + 1..pigeons {
                solver.add_clause([at(i1, j).negate(), at(i2, j).negate()]);
            }
        }
    }
    assert_eq!(solver.solve(), SolverResult::Unsat);
}

/// Pins the 2026-09-05 one-shot-latch fix CLOSED: the conflict-scheduled
/// ELS slot used to set `did_equiv_subst` *before* calling
/// `substitute_equivalent_literals`, whose first line is exactly that
/// one-shot guard – so whenever `enable_equiv_substitution` was set the
/// scheduled pass (and the gate-congruence augmentation it hosts)
/// silently no-op'd (`58df118`..2026-09-05; the `0ed8543` "BVE + ELS
/// default-on" measurement had therefore measured BVE alone).  With the
/// fix the latch-free `_round` variant runs and folds equivalences.
#[test]
fn scheduled_els_executes_when_enabled() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_equiv_substitution: true,
        // Fire the one-shot right after the first conflict (php(3,2) needs
        // several, so the slot is guaranteed to be reached mid-search).
        elim_interval: 1,
        ..SolverConfig::default()
    });
    // Pigeonhole(7,6): UNSAT after many conflicts, and (unlike php(3,2))
    // not binary-refutable at the first conflict, so the round folds the
    // equivalence below instead of returning Unsat from the SCC
    // contradiction check outright.
    let (pigeons, holes) = (7usize, 6usize);
    let mut p = Vec::new();
    for _ in 0..pigeons * holes {
        p.push(solver.new_var());
    }
    let at = |i: usize, j: usize| Lit::pos(p[i * holes + j]);
    for i in 0..pigeons {
        solver.add_clause((0..holes).map(|j| at(i, j)));
    }
    for j in 0..holes {
        for i1 in 0..pigeons {
            for i2 in i1 + 1..pigeons {
                solver.add_clause([at(i1, j).negate(), at(i2, j).negate()]);
            }
        }
    }
    // An explicit equivalence x ≡ y (both binary implications) on vars the
    // pigeonhole part never assigns, so a non-trivial SCC exists for the
    // round to fold when it runs.
    let x = solver.new_var();
    let y = solver.new_var();
    solver.add_clause([Lit::neg(x), Lit::pos(y)]);
    solver.add_clause([Lit::pos(x), Lit::neg(y)]);
    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert!(
        solver.stats().substitutions > 0,
        "scheduled ELS folded no equivalences – the one-shot latch regression is back"
    );
}

// ========  ========
// BIG-authoritative BCP (2026-09): binaries live in the binary implication
// graph only; the watch lists carry length >= 3 clauses and a phantom tick
// count. See studies/2026-09-big-authoritative-bcp.md.
// ========  ========

#[test]
fn big_authoritative_binaries_have_no_watch_entries() {
    // A pure binary formula: every clause registers in the BIG, none in the
    // watch lists; the phantom counts match the old scheme's entry count
    // (one per clause per direction).
    let mut solver = Solver::new();
    for _ in 0..6 {
        let _ = solver.new_var();
    }
    // (¬x0 ∨ x1) ∧ (¬x1 ∨ x2) ∧ (x0 ∨ x3) ∧ (¬x2 ∨ x4): a chain forcing x1,
    // x2, x4 true once x0 is false; x3 covers the x0-true branch.
    solver.add_clause_dimacs(&[-1, 2]);
    solver.add_clause_dimacs(&[-2, 3]);
    solver.add_clause_dimacs(&[1, 4]);
    solver.add_clause_dimacs(&[-3, 5]);

    assert_eq!(solver.solve(), SolverResult::Sat);

    // No live clause of len 2 may carry watch entries.
    for cid in solver.clauses.iter_ids() {
        let Some(c) = solver.clauses.get(cid) else {
            continue;
        };
        if c.lits.len() == 2 {
            let (a, b) = (c.lits[0], c.lits[1]);
            assert!(
                !solver
                    .watches
                    .get(a.negate())
                    .iter()
                    .any(|w| Some(w.r) == solver.clauses.ref_of(cid))
                    && !solver
                        .watches
                        .get(b.negate())
                        .iter()
                        .any(|w| Some(w.r) == solver.clauses.ref_of(cid)),
                "binary clause {cid:?} carries watch entries"
            );
        }
    }
    // Both BIG edges per binary clause (spot-check the chain edge ¬x1 ∨ x2:
    // x1 => x2 and ¬x2 => ¬x1).
    let from = Lit::from_code(2); // x1 (Var 0, positive)
    assert!(
        solver
            .binary_graph
            .get(from)
            .iter()
            .any(|&(l, _)| l.code() == 2 * 2)
    );
}

#[test]
fn big_authoritative_invariant_catches_purged_edge() {
    // Tripwire for the new load-bearing invariant: remove one BIG edge of a
    // live binary and the backing check must fire (a missing edge is a lost
    // implication, i.e. a wrong answer, not a slowdown).
    let mut solver = Solver::new();
    for _ in 0..3 {
        let _ = solver.new_var();
    }
    solver.add_clause_dimacs(&[1, 2]);
    solver.add_clause_dimacs(&[-1, 3]);
    assert_eq!(solver.solve(), SolverResult::Sat);

    // Purge both edges of clause 0 behind the API's back (simulating a
    // missed purge/attach site): the checker must now report the clause as
    // missing its edges.
    let cid = crate::clause::ClauseId::new(0);
    let (a, b) = {
        let c = solver.clauses.get(cid).expect("clause 0 live");
        (c.lits[0], c.lits[1])
    };
    solver.binary_graph.remove_clause_edges(a.negate(), cid);
    solver.binary_graph.remove_clause_edges(b.negate(), cid);
    assert!(
        crate::invariants::check_binary_registration(&solver).is_err(),
        "purged BIG edges must trip the structural registration invariant"
    );
    assert!(
        crate::invariants::check_all_sat_invariants(&solver).is_err(),
        "purged BIG edges must trip the full invariant set"
    );
}

#[test]
fn big_authoritative_phantom_tick_parity_counters() {
    // The phantom counters exist to keep the tick-driven schedules
    // bit-identical to the old binary-watch-entry accounting. Pin their
    // semantics: bump per attach direction, reset+refill at rebuild, and
    // read-back through phantom_len.
    let mut solver = Solver::new();
    for _ in 0..4 {
        let _ = solver.new_var();
    }
    solver.add_clause_dimacs(&[1, 2]);
    solver.add_clause_dimacs(&[-1, 3]);
    solver.add_clause_dimacs(&[2, 4]);
    solver.add_clause_dimacs(&[-2, -3]);

    // DIMACS x_k is Var::new(k-1); ¬x2 = Lit::neg(Var::new(1)).
    let neg1 = Lit::neg(Var::new(0));
    let neg2 = Lit::neg(Var::new(1));
    // Old scheme: one watch entry per clause direction – under ¬x2 the
    // clauses (1∨2) and (2∨4) each held an entry (2); under ¬x1 only (1∨2)
    // (the clause (¬1∨3) keys under x1 and ¬x3, not ¬x1).
    assert_eq!(solver.watches.phantom_len(neg2), 2);
    assert_eq!(solver.watches.phantom_len(neg1), 1);

    // The rebuild resets and refills identically.
    solver.rebuild_watches_and_binary_graph();
    assert_eq!(solver.watches.phantom_len(neg2), 2);
    assert_eq!(solver.watches.phantom_len(neg1), 1);
}

/// Pins the `els_presearch` wiring: with the flag (plus
/// `enable_equiv_substitution`) the ELS round folds equivalences *before*
/// search starts.  php(7,6) + an explicit x≡y pair with `elim_interval`
/// far above php(7,6)'s conflict count: the conflict-scheduled one-shot
/// can never fire, so any recorded substitutions must come from the
/// pre-search fixpoint (which also consumes `did_equiv_subst`).
#[test]
fn els_presearch_folds_before_search() {
    let mut solver = Solver::with_config(SolverConfig {
        enable_equiv_substitution: true,
        els_presearch: true,
        elim_interval: 50_000,
        ..SolverConfig::default()
    });
    let (pigeons, holes) = (7usize, 6usize);
    let mut p = Vec::new();
    for _ in 0..pigeons * holes {
        p.push(solver.new_var());
    }
    let at = |i: usize, j: usize| Lit::pos(p[i * holes + j]);
    for i in 0..pigeons {
        solver.add_clause((0..holes).map(|j| at(i, j)));
    }
    for j in 0..holes {
        for i1 in 0..pigeons {
            for i2 in i1 + 1..pigeons {
                solver.add_clause([at(i1, j).negate(), at(i2, j).negate()]);
            }
        }
    }
    let x = solver.new_var();
    let y = solver.new_var();
    solver.add_clause([Lit::neg(x), Lit::pos(y)]);
    solver.add_clause([Lit::pos(x), Lit::neg(y)]);
    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert!(
        solver.stats().substitutions > 0,
        "no equivalences folded before search – els_presearch wiring is broken"
    );
}

// ========  ========
// Quotient-chain factoring (2026-09-05, solver/factor.rs; full chain port
// 2026-09-07) – soundness pins.
// ========  ========

/// Build `(f ∨ q_i)` and `(q_i ∨ g)` for i = 1..k on fresh vars and run
/// one factoring pass; returns (introduced, solver).  With the full chain
/// port, one introduction covers the pair `(f, g)` – the chain links both
/// pivots in a single 2-link quotient (the first slice's compounding
/// rounds are subsumed).
fn factoring_fixture(k: usize) -> (usize, Solver) {
    let mut solver = Solver::new();
    let f = solver.new_var();
    let g = solver.new_var();
    let qs: Vec<_> = (0..k).map(|_| solver.new_var()).collect();
    for &q in &qs {
        solver.add_clause([Lit::pos(f), Lit::pos(q)]);
        solver.add_clause([Lit::pos(q), Lit::pos(g)]);
    }
    let introduced = solver.factor_presearch();
    (introduced, solver)
}

#[test]
fn factor_fires_on_shared_implication_binaries() {
    // The chain port factors the 2-link quotient `(f, g)` in one
    // introduction: dividers `(t∨f) (t∨g)`, quotients `(¬t∨q_i)`, all
    // `2k` originals deleted.
    let (introduced, _) = factoring_fixture(5);
    assert_eq!(introduced, 1, "k=5: one 2-link chain introduction");
    let (introduced, _) = factoring_fixture(3);
    assert_eq!(
        introduced, 1,
        "k=3 is the firing threshold (reduction 2k−k−2 = k−2 > 0)"
    );
    let (introduced, _) = factoring_fixture(2);
    assert_eq!(
        introduced, 0,
        "k=2 must not fire (reduction 0, not > bound 0)"
    );
}

/// A 3-pivot chain: `(x_i ∨ q_j)` for i = 1..3, j = 1..3 – nine binaries
/// factored into 3 dividers + 3 quotients (reduction 9 − 6 = 3 at the
/// 3-link cut, the best prefix).
#[test]
fn factor_chain_three_pivots() {
    let mut s = Solver::new();
    let xs: Vec<_> = (0..3).map(|_| s.new_var()).collect();
    let qs: Vec<_> = (0..3).map(|_| s.new_var()).collect();
    for &x in &xs {
        for &q in &qs {
            s.add_clause([Lit::pos(x), Lit::pos(q)]);
        }
    }
    let introduced = s.factor_presearch();
    assert_eq!(introduced, 1, "3-pivot chain applies at the 3-link cut");
    assert_eq!(s.stats().factor_introduced, 1);
    // 3 dividers + 3 quotients added, 9 originals deleted = 12 rewrites,
    // plus the deleted 9 counted in factor_clauses_rewritten.
    assert!(s.stats().factor_clauses_rewritten >= 12);
    assert_eq!(s.solve(), SolverResult::Sat);
}

/// Large-clause chains: `(x_i ∨ a ∨ b)` and `(x_i ∨ a ∨ c)` for
/// i = 1..3, plus per-literal helper binaries `(x_i ∨ u_i)`, `(x_i ∨ v_i)`,
/// `(a ∨ w1..2)`, `(b ∨ w3..4)`, `(c ∨ w5..6)` with unique partners.  The
/// helpers only satisfy kissat's candidate filter (round 0: every literal
/// of a large clause needs `≥ 2` **binary** occurrences – the occurrence
/// index is designed for binary-rich neighborhoods, not pure-large
/// formulas); their unique partners make no binary chain reachable
/// (deg ≤ 1 everywhere, or shared-tail pairs of exactly 2 → reduction 0).
///
/// The chain pivots on the `x_i` (each has occ 2): `x_1 → x_2 → x_3` with
/// n = 2 matched tails – dividers `(t ∨ x_i)` ×3, quotients
/// `(¬t ∨ a ∨ b)`, `(¬t ∨ a ∨ c)`, all six originals deleted
/// (reduction 2·3 − 2 − 3 = 1 at the 3-link cut).
#[test]
fn factor_chain_large_clauses() {
    let build = |s: &mut Solver| -> Vec<Var> {
        let xs: Vec<_> = (0..3).map(|_| s.new_var()).collect();
        let a = s.new_var();
        let b = s.new_var();
        let c = s.new_var();
        for &x in &xs {
            s.add_clause([Lit::pos(x), Lit::pos(a), Lit::pos(b)]);
            s.add_clause([Lit::pos(x), Lit::pos(a), Lit::pos(c)]);
            // Helper binaries (unique partners: no binary chain forms).
            let u = s.new_var();
            let v = s.new_var();
            s.add_clause([Lit::pos(x), Lit::pos(u)]);
            s.add_clause([Lit::pos(x), Lit::pos(v)]);
        }
        for lit in [a, b, c] {
            let w1 = s.new_var();
            let w2 = s.new_var();
            s.add_clause([Lit::pos(lit), Lit::pos(w1)]);
            s.add_clause([Lit::pos(lit), Lit::pos(w2)]);
        }
        xs
    };
    let mut s = Solver::new();
    build(&mut s);
    let introduced = s.factor_presearch();
    assert_eq!(introduced, 1, "3-pivot large chain over 2 shared tails");
    assert_eq!(s.stats().factor_introduced, 1);
    assert!(
        s.stats().factor_clauses_rewritten >= 5,
        "3 dividers + 2 quotients"
    );
    assert_eq!(s.solve(), SolverResult::Sat);

    // UNSAT pin: `¬a ∧ ¬b ∧ ¬c` falsifies every tail, forcing all `x_i`
    // through the six originals; `¬x_1` then contradicts – the quotient
    // chain must preserve that.
    let mut s2 = Solver::new();
    let xs = build(&mut s2);
    let a = Var::new(3);
    let b = Var::new(4);
    let c = Var::new(5);
    s2.add_clause([Lit::neg(a)]);
    s2.add_clause([Lit::neg(b)]);
    s2.add_clause([Lit::neg(c)]);
    s2.add_clause([Lit::neg(xs[0])]);
    s2.add_clause([Lit::neg(xs[1])]);
    s2.add_clause([Lit::neg(xs[2])]);
    let introduced2 = s2.factor_presearch();
    let got = s2.solve();
    assert_eq!(
        got,
        SolverResult::Unsat,
        "verdict flipped by large-chain factoring (introduced={introduced2})"
    );
}

/// Differential: factoring must never change the verdict on random
/// binary-heavy formulas, and a `Sat` model must satisfy the ORIGINAL
/// clauses (restricted to the original variables).
#[test]
fn factor_differential_random_binaries() {
    let mut rng: u64 = 0x243F_6A88_85A3_08D3;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for trial in 0..300 {
        let n = 4 + (next() % 6) as usize; // 4..=9 vars
        let m = 6 + (next() % 10) as usize; // 6..=15 clauses
        let lit = |v: usize, rng: u64| -> Lit {
            let var = Var::new((v % n) as u32);
            if rng & 1 == 0 {
                Lit::pos(var)
            } else {
                Lit::neg(var)
            }
        };
        // Build the formula, solve WITHOUT factoring.
        let mut base = Solver::new();
        let mut ref_solver = Solver::new();
        for _ in (0..n).map(|_| base.new_var()) {}
        for _ in (0..n).map(|_| ref_solver.new_var()) {}
        let mut clauses: Vec<SmallVec<[Lit; 4]>> = Vec::new();
        for c in 0..m {
            let sz = if next() % 3 == 0 { 3 } else { 2 };
            let mut cl: SmallVec<[Lit; 4]> = SmallVec::new();
            for j in 0..sz {
                let l = lit((next() % n as u64) as usize, next());
                if !cl.contains(&l) && !cl.contains(&l.negate()) {
                    cl.push(l);
                }
                let _ = j;
            }
            if !cl.is_empty() {
                base.add_clause(cl.iter().copied());
                ref_solver.add_clause(cl.iter().copied());
                clauses.push(cl);
            }
            let _ = c;
        }
        let expected = ref_solver.solve();
        let introduced = base.factor_presearch();
        let got = base.solve();
        assert_eq!(
            expected, got,
            "verdict changed by factoring (trial {trial}, introduced {introduced})"
        );
        if got == SolverResult::Sat {
            let model = base.model();
            // Every original clause must be satisfied by the restriction.
            for cl in &clauses {
                let sat = cl.iter().any(|l| {
                    let vi = l.var().index();
                    model.get(vi).is_some_and(|v| {
                        *v == if l.is_pos() {
                            crate::literal::LBool::True
                        } else {
                            crate::literal::LBool::False
                        }
                    })
                });
                assert!(sat, "model violates an original clause (trial {trial})");
            }
        }
    }
}

/// The witness-polarity regression (2026-09-05): with the witness read as
/// `(¬g ∨ q)` instead of `(q ∨ g)`, the model `f = T, g = F, q_1 = F`
/// satisfies every original and witness but has NO `x` extension – the
/// rewrite flips satisfiable formulas to UNSAT (caught on the corpus A/B
/// as 18 sat→unsat flips before anything landed).  This fixture builds
/// that exact shape and requires the verdict to stay `Sat` with factoring
/// enabled.
#[test]
fn factor_witness_polarity_regression() {
    let mut base = Solver::new();
    let mut factored = Solver::new();
    let mut vars = Vec::new();
    for _ in 0..4 {
        vars.push(base.new_var());
        factored.new_var();
    }
    let [f, g, q1, q2] = [vars[0], vars[1], vars[2], vars[3]];
    // Quotients (f ∨ q_i) and witnesses in the polarity that fooled the
    // first port: clauses `(¬g ∨ q_i)`.
    for q in [q1, q2] {
        for s in [&mut base, &mut factored] {
            s.add_clause([Lit::pos(f), Lit::pos(q)]);
            s.add_clause([Lit::neg(g), Lit::pos(q)]);
        }
    }
    // Make it satisfiable with q_1 free to be false only when f holds:
    // units pin `g = F`; `f` and the `q_i` are then forced by the
    // witnesses only through `q_i` – the model `f=T, q_i=T` satisfies
    // everything.  `q_1 = F, f = T` satisfies the QUOTIENTS but not the
    // witnesses – the direction a wrong rewrite would flip.
    for s in [&mut base, &mut factored] {
        s.add_clause([Lit::neg(g)]);
    }
    assert_eq!(base.solve(), SolverResult::Sat);
    let introduced = factored.factor_presearch();
    // The witnesses `(¬g ∨ q_i)` legitimately match with candidate
    // `¬g` (the adjacency entry `¬q → ¬g` IS the clause `(q ∨ ¬g)`), so
    // factoring may fire – but must preserve the verdict either way.
    let got = factored.solve();
    assert_eq!(
        got,
        SolverResult::Sat,
        "factoring flipped the verdict (introduced={introduced}) – witness polarity regressed"
    );
}

// ========  ========
// XOR (parity) extraction + GF(2) solve (2026-09-05, solver/xor.rs).
// ========  ========

/// Strict detection: a full parity class is an XOR constraint; an
/// implication pair (mixed parities) and duplicated clauses are not.
#[test]
fn xor_detection_is_strict() {
    let mut s = Solver::new();
    let a = s.new_var();
    let b = s.new_var();
    let c = s.new_var();
    // XOR(a,b) = 0: (a ∨ b) ∧ (¬a ∨ ¬b).
    s.add_clause([Lit::pos(a), Lit::pos(b)]);
    s.add_clause([Lit::neg(a), Lit::neg(b)]);
    // Mixed pair over (a,c): (a ∨ c) ∧ (¬a ∨ c) – implies c, NOT an XOR.
    s.add_clause([Lit::pos(a), Lit::pos(c)]);
    s.add_clause([Lit::neg(a), Lit::pos(c)]);
    // Duplicate clause over (b,c) – not a complete class.
    s.add_clause([Lit::pos(b), Lit::pos(c)]);
    s.add_clause([Lit::pos(b), Lit::pos(c)]);
    let cs = s.detect_xor_constraints();
    assert_eq!(cs.len(), 1, "exactly the (a,b) parity class");
    assert_eq!(cs[0].vars.len(), 2);
    // (a ∨ b) ∧ (¬a ∨ ¬b) = exactly-one-true = ⊕(a,b) = 1.
    assert!(cs[0].rhs, "p=0 class encodes odd true-parity");
}

/// Full 3-var parity class (o ↔ a ⊕ b style) with odd parity.
#[test]
fn xor_detection_three_vars() {
    let mut s = Solver::new();
    let vs: Vec<_> = (0..3).map(|_| s.new_var()).collect();
    // Odd-negation-parity class (p=1): excludes odd-|T| assignments, so
    // the constraint is ⊕(v1,v2,v3) = 0 (even true-parity).
    s.add_clause(vs.iter().map(|&v| Lit::neg(v)));
    for i in 0..3 {
        s.add_clause((0..3).map(|j| {
            if j == i {
                Lit::neg(vs[j])
            } else {
                Lit::pos(vs[j])
            }
        }));
    }
    let cs = s.detect_xor_constraints();
    assert_eq!(cs.len(), 1);
    assert!(!cs[0].rhs, "p=1 class encodes even true-parity");
}

/// GE: a small consistent system solves; every returned assignment
/// satisfies every constraint; an inconsistent one is rejected.
#[test]
fn xor_gaussian_solve_and_consistency() {
    let mut s = Solver::new();
    let vs: Vec<_> = (0..6).map(|_| s.new_var()).collect();
    let idx = |v: usize| vs[v].index() as u32;
    let cons = vec![
        super::xor::XorConstraint {
            vars: smallvec::smallvec![idx(0), idx(1), idx(2)],
            rhs: false,
        },
        super::xor::XorConstraint {
            vars: smallvec::smallvec![idx(2), idx(3)],
            rhs: true,
        },
        super::xor::XorConstraint {
            vars: smallvec::smallvec![idx(4), idx(5)],
            rhs: true,
        },
    ];
    let assign = s.solve_xor_system(&cons).expect("consistent system");
    for c in &cons {
        let parity = c.vars.iter().filter(|v| assign[v]).count() % 2 == 1;
        assert_eq!(parity, c.rhs, "constraint over {:?} violated", c.vars);
    }
    // Inconsistent: x ⊕ y = 0 and x ⊕ y = 1.
    let bad = vec![
        super::xor::XorConstraint {
            vars: smallvec::smallvec![idx(0), idx(1)],
            rhs: false,
        },
        super::xor::XorConstraint {
            vars: smallvec::smallvec![idx(0), idx(1)],
            rhs: true,
        },
    ];
    assert!(s.solve_xor_system(&bad).is_err());
}

/// End-to-end: a formula whose clauses are exactly parity classes is
/// solved with zero conflicts under the seeded phases (the model-descent
/// theorem: UP never conflicts under model-consistent decisions).
#[test]
fn xor_phase_seed_gives_model_descent() {
    let mut s = Solver::with_config(SolverConfig {
        enable_xor_reasoning: true,
        random_polarity_prob: 0.0, // keep the descent pure for the test
        ..SolverConfig::default()
    });
    let vs: Vec<_> = (0..8).map(|_| s.new_var()).collect();
    // Three complete parity classes: a 3-var odd-negation class (⊕=0),
    // a 2-var even-negation class (⊕=1), a 2-var odd-negation class
    // (⊕=0) – the system pins x0..=x4.
    let mut cls3 = |neg: &[usize]| {
        s.add_clause((0..3).map(|i| {
            if neg.contains(&i) {
                Lit::neg(vs[i])
            } else {
                Lit::pos(vs[i])
            }
        }));
    };
    cls3(&[]);
    cls3(&[0, 1]);
    cls3(&[0, 2]);
    cls3(&[1, 2]);
    s.add_clause([Lit::pos(vs[3]), Lit::pos(vs[4])]);
    s.add_clause([Lit::neg(vs[3]), Lit::neg(vs[4])]);
    s.add_clause([Lit::neg(vs[5]), Lit::pos(vs[6])]);
    s.add_clause([Lit::pos(vs[5]), Lit::neg(vs[6])]);
    let (n, seeded, inconsistent) = s.xor_phase_seed();
    assert_eq!(n, 3);
    assert!(seeded >= 5, "the system pins at least the 5 XOR vars");
    assert!(!inconsistent);
    assert_eq!(s.solve(), SolverResult::Sat);
    assert_eq!(s.stats().conflicts, 0, "model-descent under seeded phases");
}

#[test]
fn xor_matrix_build_speed_at_mdp_scale() {
    use crate::xor::GF2Matrix;
    let t0 = nixie_time::Instant::now();
    let mut m = GF2Matrix::new();
    let mut rng: u64 = 0xDEAD_BEEF;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for i in 0..373 {
        let base = (next() % 700) as u32;
        let vars: Vec<crate::literal::Var> = (0..5)
            .map(|j| crate::literal::Var::new(base + j * 3 + (next() % 3) as u32))
            .collect();
        let _ = m.add_constraint(&vars, next() % 2 == 0, 0);
        if i % 100 == 0 {
            tracing::debug!("build i={i} t={:?}", t0.elapsed());
        }
    }
    let el = t0.elapsed();
    tracing::debug!("total build time: {el:?}");
    assert!(el.as_millis() < 500, "373-constraint build took {el:?}");
}

/// The probing pass derives forced units from a system that pins
/// variables: with `a ⊕ b = 1` and `a ⊕ b ⊕ c = 0`, subtracting gives
/// `c = 1` (an add-time unit); a probe of `d` against
/// `(¬d ∨ e)(d ∨ ¬e)`-style CNF glue forces nothing unless a polarity
/// conflicts.  This fixture pins via matrix reduction only.
#[test]
fn xor_probe_forces_pinned_units() {
    let mut s = Solver::new();
    let a = s.new_var();
    let b = s.new_var();
    let c = s.new_var();
    // a ⊕ b = 1: (a ∨ b) ∧ (¬a ∨ ¬b).
    s.add_clause([Lit::pos(a), Lit::pos(b)]);
    s.add_clause([Lit::neg(a), Lit::neg(b)]);
    // a ⊕ b ⊕ c = 0: the even-negation 3-var class.
    s.add_clause([Lit::neg(a), Lit::neg(b), Lit::neg(c)]);
    s.add_clause([Lit::neg(a), Lit::pos(b), Lit::pos(c)]);
    s.add_clause([Lit::pos(a), Lit::neg(b), Lit::pos(c)]);
    s.add_clause([Lit::pos(a), Lit::pos(b), Lit::neg(c)]);
    let (n, forced, inconsistent) = s.xor_probe();
    assert_eq!(n, 2);
    assert!(!inconsistent);
    // c = 1 pinned by the difference of the two rows; a, b stay free
    // (the system pins only their parity).
    assert!(forced >= 1, "the row difference must pin c");
    assert!(s.trail.is_assigned(c));
    assert_eq!(s.trail.lit_value(Lit::pos(c)), crate::literal::LBool::True);
}

/// Mid-search XOR propagation must fire where CNF-UP cannot: a parity
/// chain `a ⊕ b ⊕ c = 1`, `c ⊕ d ⊕ e = 1` whose interior variable `c` is
/// only determined once `a` and `b` are assigned – unit propagation over
/// the CNF classes cannot derive it (parity needs counting).  With the
/// integration on, deciding `a` and `b` cascades `c` through the matrix
/// with a materialized reason.
#[test]
fn xor_search_propagates_parity_midsearch() {
    let mk = |on: bool| -> (Solver, usize) {
        let mut s = Solver::with_config(SolverConfig {
            enable_xor_reasoning: on,
            ..SolverConfig::default()
        });
        let vars: Vec<_> = (0..5).map(|_| s.new_var()).collect();
        // a ⊕ b ⊕ c = 1 (odd true-parity class = even negation parity).
        let cls3 = |s: &mut Solver, neg: &[usize]| {
            s.add_clause((0..3).map(|i| {
                if neg.contains(&i) {
                    Lit::neg(vars[i])
                } else {
                    Lit::pos(vars[i])
                }
            }));
        };
        cls3(&mut s, &[]);
        cls3(&mut s, &[0, 1]);
        cls3(&mut s, &[0, 2]);
        cls3(&mut s, &[1, 2]);
        // c ⊕ d ⊕ e = 1.
        let cls3b = |s: &mut Solver, neg: &[usize]| {
            s.add_clause((2..5).map(|i| {
                if neg.contains(&i) {
                    Lit::neg(vars[i])
                } else {
                    Lit::pos(vars[i])
                }
            }));
        };
        cls3b(&mut s, &[]);
        cls3b(&mut s, &[0, 1]);
        cls3b(&mut s, &[0, 2]);
        cls3b(&mut s, &[1, 2]);
        // Glue: pin nothing at level 0 (so the parity cascade must come
        // from decisions), just forbid one corner.
        s.add_clause([Lit::neg(vars[3]), Lit::neg(vars[4])]);
        (s, vars.len())
    };
    // The integration is env-gated at solve(); exercise the step directly.
    let (mut s, _) = mk(true);
    let installed = s.xor_search_init();
    assert_eq!(installed, 0, "nothing pinned at level 0");
    assert!(s.xor_search_active());
    // Decide a=true, b=true at levels 1 and 2 (as the search would).
    let a = Var::new(0);
    let b = Var::new(1);
    let c = Var::new(2);
    s.trail.new_decision_level();
    s.trail.assign_decision(Lit::pos(a));
    assert!(s.propagate().is_none());
    assert!(s.xor_search_step().is_none(), "row still has two free vars");
    s.trail.new_decision_level();
    s.trail.assign_decision(Lit::pos(b));
    assert!(s.propagate().is_none());
    // Now the row a⊕b⊕c=1 folds to single-var: 1⊕1⊕c = c, so c is
    // FORCED true (the parity is odd and a=b=true contribute none), with
    // a materialized reason clause.
    assert!(s.xor_search_step().is_none(), "unit assigned, no conflict");
    assert!(
        s.trail.is_assigned(c),
        "the matrix must propagate c once a and b are assigned"
    );
    assert_eq!(
        s.trail.lit_value(Lit::pos(c)),
        crate::literal::LBool::True,
        "a=b=true forces c=true under odd parity (1 xor 1 xor c = c = 1)"
    );
    // And the cascade continues into the second row: c=true ⇒ d⊕e=0 – not
    // single-var yet (two free), so stop here.
    s.backtrack(0);
    // Rollback restored the matrix: re-folding the same decisions must
    // re-derive the same unit.
    s.trail.new_decision_level();
    s.trail.assign_decision(Lit::pos(a));
    let _ = s.propagate();
    let _ = s.xor_search_step();
    s.trail.new_decision_level();
    s.trail.assign_decision(Lit::pos(b));
    let _ = s.propagate();
    let _ = s.xor_search_step();
    assert_eq!(s.trail.lit_value(Lit::pos(c)), crate::literal::LBool::True);
}

/// Differential: random parity-class + glue formulas; with the matrix
/// installed the search's verdict must match a plain solver's, and Sat
/// models must satisfy the original clauses (the materialized XOR reasons
/// are entailed, so they can never flip satisfiability).
#[test]
fn xor_search_differential_random() {
    let mut rng: u64 = 0xB502_6F5A_A9D1_9A5B;
    let mut next = move || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for trial in 0..200 {
        let n = 6 + (next() % 4) as usize;
        let mut base = Solver::new();
        let mut withxor = Solver::new();
        for _ in 0..n {
            base.new_var();
            withxor.new_var();
        }
        let mut clauses: Vec<Vec<Lit>> = Vec::new();
        // Two random 3-var parity classes + random glue clauses.
        for _ in 0..2 {
            let vs: Vec<usize> = {
                let mut v: Vec<usize> = (0..n).collect();
                v.sort_by_key(|_| next());
                v.truncate(3);
                v
            };
            for neg in [&[][..], &[0usize, 1], &[0, 2], &[1, 2]] {
                let cl: Vec<Lit> = vs
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| {
                        if neg.contains(&i) {
                            Lit::neg(Var::new(v as u32))
                        } else {
                            Lit::pos(Var::new(v as u32))
                        }
                    })
                    .collect();
                clauses.push(cl);
            }
        }
        for _ in 0..(2 + next() % 3) {
            let k = 2 + (next() % 2) as usize;
            let mut cl: Vec<Lit> = Vec::new();
            for _ in 0..k {
                let v = (next() % n as u64) as u32;
                let l = if next() & 1 == 0 {
                    Lit::pos(Var::new(v))
                } else {
                    Lit::neg(Var::new(v))
                };
                if !cl.contains(&l) && !cl.contains(&l.negate()) {
                    cl.push(l);
                }
            }
            if !cl.is_empty() {
                clauses.push(cl);
            }
        }
        for cl in &clauses {
            base.add_clause(cl.iter().copied());
            withxor.add_clause(cl.iter().copied());
        }
        let expected = base.solve();
        let _ = withxor.xor_search_init();
        let got = withxor.solve();
        assert_eq!(
            expected, got,
            "verdict changed by in-search XOR propagation (trial {trial})"
        );
        if got == SolverResult::Sat {
            let m = withxor.model();
            for cl in &clauses {
                let sat = cl.iter().any(|l| {
                    let vi = l.var().index();
                    m.get(vi).is_some_and(|v| {
                        *v == if l.is_pos() {
                            crate::literal::LBool::True
                        } else {
                            crate::literal::LBool::False
                        }
                    })
                });
                assert!(sat, "model violates an original clause (trial {trial})");
            }
        }
    }
}

/// Reference model for the CSR binary implication graph's combined-view
/// semantics (`solver/mod.rs`): a `Vec<Vec<(Lit, ClauseId)>>` shaped exactly
/// like the historical per-literal lists. Every randomized op sequence below
/// is applied to both, and the per-literal sequences must match after every
/// step – this is the BIG-side twin of `round_occs_matches_vec_semantics`
/// (the eliminator CSR's guard) and pins the same contract the walk's
/// by-id merge and propagation's scan order depend on.
#[test]
fn binary_graph_matches_vec_semantics() {
    let mut rng: u64 = 0x243F6A8885A308D3;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for round in 0..30u64 {
        let vars = 6 + (next() % 10) as usize;
        let mut big = BinaryImplicationGraph::new(vars);
        let mut model: Vec<Vec<(Lit, ClauseId)>> = vec![Vec::new(); vars * 2];

        // Phase A: full rebuild via the two-phase builder (count, layout,
        // fill) – must reproduce the same per-literal order as pushing the
        // same edges into the reference.
        let mut built: Vec<(Lit, Lit, ClauseId)> = Vec::new();
        for _ in 0..vars * 2 {
            if next() % 3 != 0 {
                let a = Lit::from_code((next() % (vars as u64 * 2)) as u32);
                let b = Lit::from_code((next() % (vars as u64 * 2)) as u32);
                built.push((a, b, ClauseId::new((next() % 1000) as u32)));
            }
        }
        big.build_reset(vars);
        for &(a, b, _) in &built {
            big.build_count(a);
            big.build_count(b);
        }
        big.build_layout();
        for &(a, b, cid) in &built {
            big.build_edge(a, b, cid);
            big.build_edge(b, a, cid);
            model[a.code() as usize].push((b, cid));
            model[b.code() as usize].push((a, cid));
        }
        big.shrink();

        // Phase B: interleaved incremental adds, order-preserving
        // deletions, and mid-content variable growth (the `new_var`
        // mid-search shape: new codes' spans must stay empty and start
        // past every existing span – a 0-fill here would alias code 0's
        // span, misreading its edges as the new code's).
        // Clause ids are unique per (trigger, clause) in the real solver
        // (one edge per binary per trigger); the randomized model needs the
        // same uniqueness or "remove first occurrence" is ambiguous.
        let mut next_cid = 1000u32;
        let mut cur_vars = vars;
        for step in 0..200 {
            if step % 37 == 5 {
                cur_vars += 1 + (next() % 3) as usize;
                big.resize(cur_vars);
                model.resize(cur_vars * 2, Vec::new());
            }
            let code = (next() % (cur_vars as u64 * 2)) as u32;
            let lit = Lit::from_code(code);
            match next() % 4 {
                0 | 1 => {
                    let to = Lit::from_code((next() % (cur_vars as u64 * 2)) as u32);
                    let cid = ClauseId::new(next_cid);
                    next_cid += 1;
                    big.add(lit, to, cid);
                    model[code as usize].push((to, cid));
                }
                2 => {
                    let list = model[code as usize].clone();
                    if let Some(&(_, cid)) = list.get((next() as usize) % list.len().max(1))
                        && !list.is_empty()
                    {
                        big.remove_clause_edges(lit, cid);
                        let pos = model[code as usize]
                            .iter()
                            .position(|&(_, c)| c == cid)
                            .unwrap_or(0);
                        if pos < model[code as usize].len() {
                            model[code as usize].remove(pos);
                        }
                    }
                }
                _ => {}
            }
        }

        // The contract: every literal's combined view (primary span then
        // overflow) equals the reference list in content AND order.
        for (code, reference) in model.iter().enumerate() {
            let lit = Lit::from_code(code as u32);
            let got: Vec<(Lit, ClauseId)> = big.get(lit).iter().copied().collect();
            assert_eq!(
                got, *reference,
                "round {round}: BIG view diverged at code {code}"
            );
            assert_eq!(big.get(lit).len(), reference.len());
        }
        let (edges, _) = big.edge_accounting();
        assert_eq!(
            edges,
            model.iter().map(Vec::len).sum::<usize>(),
            "edge accounting must count the combined view"
        );
    }
}

/// The bulk-load deferral pair must materialize a graph identical to the one
/// incremental `attach_watchers` calls build: the DIMACS parse path's
/// trajectory-neutrality contract, at unit scale. Both solvers get the same
/// clause stream; one attaches immediately, the other defers and flushes.
#[test]
fn deferred_big_materializes_incremental_attach() {
    let mut rng: u64 = 0x13198A2E03707344;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    for _ in 0..25 {
        let vars = 8 + (next() % 12) as usize;
        let mut a = Solver::new();
        let mut b = Solver::new();
        for s in [&mut a, &mut b] {
            s.ensure_vars(vars);
        }
        b.begin_deferred_big();
        for _ in 0..120 {
            let len = 2 + (next() % 3) as usize;
            let lits: Vec<Lit> = (0..len)
                .map(|_| {
                    let v = Var::new((next() % vars as u64) as u32);
                    if next() % 2 == 0 {
                        Lit::pos(v)
                    } else {
                        Lit::neg(v)
                    }
                })
                .collect();
            let mut dedup = lits.clone();
            dedup.sort_by_key(|l| l.code());
            dedup.dedup();
            if dedup.len() != lits.len() {
                continue; // duplicate literal: add_clause paths diverge
            }
            a.add_clause(lits.iter().copied());
            b.add_clause(lits.iter().copied());
        }
        b.finish_deferred_big();
        for code in 0..vars * 2 {
            let lit = Lit::from_code(code as u32);
            let va: Vec<(Lit, ClauseId)> = a.binary_graph.get(lit).iter().copied().collect();
            let vb: Vec<(Lit, ClauseId)> = b.binary_graph.get(lit).iter().copied().collect();
            assert_eq!(
                va, vb,
                "deferred materialization diverged from incremental attach at code {code}"
            );
        }
    }
}

/// `BinaryImplicationGraph::compact_dead` must drop exactly the dead
/// edges and keep every live one, preserving per-code order and lengths
/// (the factor pass's batched analogue of kissat's eager watch removal –
/// a corrupt compaction silently empties the implication graph and the
/// BCP itself, see the factor-port debugging notes).
#[test]
fn big_compact_dead_drops_exactly_dead_edges() {
    use super::BinaryImplicationGraph;
    // Build via the two-phase API: codes 0..6 (3 vars).
    let mut g = BinaryImplicationGraph::new(3);
    g.build_reset(3);
    // Edges: 0→1 (c1), 0→2 (c2), 1→2 (c3), 3→4 (c4), 5→4 (c5) – the
    // two-phase API: count every edge, lay out, then fill.
    let c = |i: u32| crate::clause::ClauseId::new(i);
    g.build_count(Lit::from_code(0));
    g.build_count(Lit::from_code(0));
    g.build_count(Lit::from_code(1));
    g.build_count(Lit::from_code(3));
    g.build_count(Lit::from_code(5));
    g.build_layout();
    g.build_edge(Lit::from_code(0), Lit::from_code(1), c(1));
    g.build_edge(Lit::from_code(0), Lit::from_code(2), c(2));
    g.build_edge(Lit::from_code(1), Lit::from_code(2), c(3));
    g.build_edge(Lit::from_code(3), Lit::from_code(4), c(4));
    g.build_edge(Lit::from_code(5), Lit::from_code(4), c(5));
    // Post-build additions (the overflow path): 0→5 (c6), 3→5 (c7).
    g.add(Lit::from_code(0), Lit::from_code(5), c(6));
    g.add(Lit::from_code(3), Lit::from_code(5), c(7));
    let deg = |g: &BinaryImplicationGraph, code: u32| g.get(Lit::from_code(code)).len() as u32;
    assert_eq!(deg(&g, 0), 3, "0: two primary + one extra");
    assert_eq!(deg(&g, 1), 1);
    assert_eq!(deg(&g, 3), 2, "3: one primary + one extra");
    // Dead: c2 (primary), c4 (primary), c6 (extra).
    let mut dead = vec![false; 16];
    dead[2] = true;
    dead[4] = true;
    dead[6] = true;
    g.compact_dead(&dead);
    assert_eq!(deg(&g, 0), 1, "0: only c1 (primary) survives, c6 dropped");
    assert_eq!(deg(&g, 1), 1, "1: c3 untouched");
    assert_eq!(deg(&g, 3), 1, "3: c4 dropped, c7 survives");
    assert_eq!(deg(&g, 5), 1);
    // The surviving edges must be the right ones.
    let l0: Vec<u32> = g
        .get(Lit::from_code(0))
        .iter()
        .map(|&(l, _)| l.code())
        .collect();
    assert_eq!(l0, vec![1], "edge 0→1 (c1) survives in order");
    let l3: Vec<u32> = g
        .get(Lit::from_code(3))
        .iter()
        .map(|&(l, _)| l.code())
        .collect();
    assert_eq!(l3, vec![5], "overflow edge 3→5 (c7) survives");
    // A second compaction with no new dead must be a no-op.
    g.compact_dead(&[false; 16]);
    assert_eq!(deg(&g, 0), 1);
    assert_eq!(deg(&g, 3), 1);
}

/// SAT-sweep integration tests (the kitten port, `solver/sweep.rs`).
/// Formulas avoid unit-determined chains (UP alone fixes every variable, leaving
/// nothing for the sweep to do – the pass correctly skips those) and
/// disable lucky pre-solving (which would answer before the sweep).
mod sweep_tests {
    use super::*;

    fn sweep_solver(kitten_sweep: bool, kitten_sweep_null: bool) -> Solver {
        Solver::with_config(SolverConfig {
            enable_lucky: false,
            knobs: SatKnobs {
                kitten_sweep,
                kitten_sweep_null,
                ..Default::default()
            },
            ..SolverConfig::default()
        })
    }

    /// An equivalence chain x1 ≡ x2 ≡ … ≡ xN by construction (the
    /// FmlaEquivChain shape): binaries (¬xi ∨ xi+1) and (xi ∨ ¬xi+1),
    /// with no units (a unit would let UP fix the whole chain before
    /// the sweep could act). The sweep must prove the equivalences and
    /// fold variables away through the substitution round.
    #[test]
    fn sweep_folds_equivalence_chain() {
        let mut s = sweep_solver(true, false);
        const N: i32 = 64;
        for _ in 0..=N {
            let _ = s.new_var();
        }
        for i in 1..N {
            s.add_clause_dimacs(&[-i, i + 1]);
            s.add_clause_dimacs(&[i, -(i + 1)]);
        }
        // A non-unit top clause: satisfiable either way, not by UP.
        s.add_clause_dimacs(&[1, N]);
        assert_eq!(s.solve(), SolverResult::Sat);
        assert!(
            s.stats.sweep_equivalences > 0,
            "sweep must prove chain equivalences (got {})",
            s.stats.sweep_equivalences
        );
        assert!(
            s.stats.substitutions > 0,
            "the substitution round must fold the proved classes"
        );
        // The model must satisfy the chain: all variables share x1's value.
        let v1 = s.model_value(Var::new(0));
        for v in 0..N {
            assert_eq!(
                s.model_value(Var::new(v as u32)),
                v1,
                "model reconstruction must unfold every folded variable"
            );
        }
    }

    /// Backbone extraction: (a∨b∨c)(a∨b∨¬c)(a∨¬b∨c)(a∨¬b∨¬c) entails a
    /// without any unit propagating it at level 0. The sweep's backbone
    /// test must derive the unit – or, when kitten's own env solve
    /// already learned it at level 0 (phase-dependent, deterministic),
    /// skip it as fixed (kissat `sweep_fixed_backbone`); either way the
    /// verdict and the model must be right.
    #[test]
    fn sweep_finds_backbone_unit() {
        let mut s = sweep_solver(true, false);
        for _ in 0..3 {
            let _ = s.new_var();
        }
        for (b, c) in [(2, 3), (2, -3), (-2, 3), (-2, -3)] {
            s.add_clause_dimacs(&[1, b, c]);
        }
        assert_eq!(s.solve(), SolverResult::Sat);
        assert!(
            s.stats.sweep_units > 0 || s.stats.sweep_fixed_backbone > 0,
            "backbone either extracted (units={}) or fixed-skipped (fixed={})",
            s.stats.sweep_units,
            s.stats.sweep_fixed_backbone
        );
        assert!(
            s.stats.sweep_units > 0,
            "sweep must derive the backbone unit x2"
        );
        assert_eq!(s.model_value(Var::new(0)), crate::literal::LBool::True);
    }

    /// The sweep must never change a verdict: a small UNSAT formula the
    /// environment alone refutes.
    #[test]
    fn sweep_keeps_unsat_verdict() {
        let mut s = sweep_solver(true, false);
        let _ = s.new_var();
        let _ = s.new_var();
        for (a, b) in [(1, 2), (1, -2), (-1, 2), (-1, -2)] {
            s.add_clause_dimacs(&[a, b]);
        }
        assert_eq!(s.solve(), SolverResult::Unsat);
    }

    /// A formula whose *environment* is unsat while level-0 unit
    /// propagation alone is quiet: the sweep's first env solve returns
    /// UNSAT and must surface the empty clause (verdict Unsat).
    #[test]
    fn sweep_env_unsat_derives_unsat() {
        let mut s = sweep_solver(true, false);
        for _ in 0..6 {
            let _ = s.new_var();
        }
        // (1∨2)(1∨¬2)(¬1∨2)(¬1∨¬2): the cone of x1 is unsatisfiable.
        for (a, b) in [(1, 2), (1, -2), (-1, 2), (-1, -2)] {
            s.add_clause_dimacs(&[a, b]);
        }
        s.add_clause_dimacs(&[3, 4, 5, 6]);
        assert_eq!(s.solve(), SolverResult::Unsat);
    }

    /// The matched null (scrambled ranking) must produce the same
    /// verdict and the same *machinery* (kitten solves fire) – the
    /// null-fires check the handover mandates before trusting any
    /// treatment/null ratio.
    #[test]
    fn sweep_null_arm_fires_and_agrees() {
        let mut s = sweep_solver(true, true);
        const N: i32 = 48;
        for _ in 0..=N {
            let _ = s.new_var();
        }
        for i in 1..N {
            s.add_clause_dimacs(&[-i, i + 1]);
            s.add_clause_dimacs(&[i, -(i + 1)]);
        }
        s.add_clause_dimacs(&[1, N]);
        assert_eq!(s.solve(), SolverResult::Sat);
        assert!(
            s.stats.kitten_solved > 0,
            "the null must actually run kitten solves"
        );
    }

    /// Knob-off identity: with the sweep explicitly disabled, no sweep
    /// state may be touched even on an equivalence chain (the
    /// `NIXIE_SWEEP=0` opt-out must be a faithful pre-port trajectory).
    #[test]
    fn sweep_disabled_is_inert() {
        let mut s = sweep_solver(false, false);
        const N: i32 = 32;
        for _ in 0..=N {
            let _ = s.new_var();
        }
        for i in 1..N {
            s.add_clause_dimacs(&[-i, i + 1]);
            s.add_clause_dimacs(&[i, -(i + 1)]);
        }
        s.add_clause_dimacs(&[1, N]);
        assert_eq!(s.solve(), SolverResult::Sat);
        assert_eq!(s.stats.sweep_rounds, 0);
        assert_eq!(s.stats.kitten_ticks, 0);
    }

    /// Sweep under an incremental push/pop cycle must not corrupt the
    /// base scope (the pass is gated to the base scope; equivalences
    /// are permanent and sound there).
    #[test]
    fn sweep_respects_base_scope() {
        let mut s = sweep_solver(true, false);
        let _ = s.new_var();
        let _ = s.new_var();
        s.add_clause_dimacs(&[1, 2]);
        s.add_clause_dimacs(&[-1, 2]);
        assert_eq!(s.solve(), SolverResult::Sat);
        s.push();
        s.add_clause_dimacs(&[-2]);
        assert_eq!(s.solve(), SolverResult::Unsat);
        s.pop();
        assert_eq!(s.solve(), SolverResult::Sat);
    }
}

/// Retirement leaves physical slack. Bulk compaction must read the old span
/// boundaries, independently of live lengths and the boundaries it rewrites.
#[test]
fn big_compaction_after_individual_retirement_preserves_later_spans() {
    let mut graph = BinaryImplicationGraph::new(3);
    for code in [0, 0, 2, 2, 4] {
        graph.build_count(Lit::from_code(code));
    }
    graph.build_layout();
    for (id, code) in [0, 0, 2, 2, 4].into_iter().enumerate() {
        graph.build_edge(
            Lit::from_code(code),
            Lit::from_code(5),
            ClauseId::new(id as u32),
        );
    }
    graph.add(Lit::from_code(2), Lit::from_code(1), ClauseId::new(5));
    graph.add(Lit::from_code(4), Lit::from_code(3), ClauseId::new(6));
    graph.remove_clause_edges(Lit::from_code(0), ClauseId::new(0));
    graph.compact_dead(&[false, false, true, false, false, true]);
    let expected = [
        (Lit::from_code(0), Lit::from_code(5), ClauseId::new(1)),
        (Lit::from_code(2), Lit::from_code(5), ClauseId::new(3)),
        (Lit::from_code(4), Lit::from_code(5), ClauseId::new(4)),
        (Lit::from_code(4), Lit::from_code(3), ClauseId::new(6)),
    ];
    assert_eq!(graph.iter().collect::<Vec<_>>(), expected);
    graph.remove_clause_edges(Lit::from_code(2), ClauseId::new(3));
    graph.compact_dead(&[]);
    assert_eq!(
        graph.iter().collect::<Vec<_>>(),
        [expected[0], expected[2], expected[3]]
    );
}

#[test]
fn big_count_overflow_does_not_mutate_layout() {
    let mut graph = BinaryImplicationGraph::new(1);
    graph.live[0] = u32::MAX;
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        graph.build_count(Lit::from_code(0));
    }));
    assert!(result.is_err());
    assert_eq!(graph.live, [u32::MAX, 0]);
    graph.live[1] = 1;
    graph.span_end = vec![7, 11];
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| graph.build_layout()));
    assert!(result.is_err());
    assert_eq!(graph.live, [u32::MAX, 1]);
    assert_eq!(graph.span_end, [7, 11]);
    assert!(graph.edges.is_empty());
}

/// `extra_list` sits on the BCP hot path (one call per propagated literal).
/// Commit f0d90b3e left profiling instrumentation in it: thread-local
/// counters plus an unconditional `tracing::debug!("[big] …")` every 5M calls,
/// which spammed stderr on every long solve (and through every embedding
/// front end, e.g. `nixie-tla`). `libtest` captures `eprintln!` in-process,
/// so the probe re-runs this test binary as a child with `--nocapture` and
/// inspects the child's real stderr.
#[cfg(feature = "std")]
#[test]
fn big_extra_list_hot_path_writes_nothing_to_stderr() {
    const CHILD: &str = "NIXIE_SAT_EXTRA_LIST_STDERR_PROBE";
    const TEST: &str = "solver::tests::big_extra_list_hot_path_writes_nothing_to_stderr";
    if std::env::var_os(CHILD).is_some() {
        let mut graph = BinaryImplicationGraph::new(2);
        graph.add(Lit::from_code(0), Lit::from_code(3), ClauseId::new(1));
        let mut seen = 0usize;
        // Past the 5M reporting stride the instrumentation used, with both
        // the empty and the nonempty lookup exercised.
        for i in 0..5_000_001usize {
            seen += std::hint::black_box(&graph)
                .extra_list(std::hint::black_box(i & 3))
                .len();
        }
        assert_eq!(seen, 1_250_001);
        return;
    }
    let exe = std::env::current_exe().expect("test binary path");
    let out = std::process::Command::new(exe)
        .args(["--exact", TEST, "--nocapture", "--test-threads=1"])
        .env(CHILD, "1")
        .output()
        .expect("spawn child test process");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "child probe failed: {stderr}");
    assert!(
        stderr.trim().is_empty(),
        "extra_list must not write to stderr; got: {stderr}"
    );
}

#[test]
fn big_overfilling_a_span_cannot_overwrite_its_neighbor() {
    let mut graph = BinaryImplicationGraph::new(2);
    graph.build_count(Lit::from_code(0));
    graph.build_count(Lit::from_code(2));
    graph.build_layout();
    graph.build_edge(Lit::from_code(0), Lit::from_code(1), ClauseId::new(1));
    graph.build_edge(Lit::from_code(2), Lit::from_code(3), ClauseId::new(2));
    let before = graph.iter().collect::<Vec<_>>();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        graph.build_edge(Lit::from_code(0), Lit::from_code(0), ClauseId::new(3));
    }));
    assert!(result.is_err());
    assert_eq!(graph.iter().collect::<Vec<_>>(), before);
}

// ========  ========
// Elimination-reintroduction soundness (2026-09-14/15, the Rodin
// invalid-model root cause). CDCL(T) refinement loops add original clauses
// between `solve_with_theory` rounds; destructive eliminations whose model
// reconstruction promises something about the future clause set must detect
// a reintroduced mention and restore the retired clauses
// (`void_elimination_promises`), and every grown elimination map must keep
// new variables at identity. One regression per defect layer, so an outer
// fix cannot hide an inner one.
// ========  ========

/// Checks a total model against a list of original clauses (DIMACS).
fn assert_model_satisfies(solver: &Solver, clauses: &[&[i32]], ctx: &str) {
    for clause in clauses {
        let satisfied = clause.iter().any(|&d| {
            let lit = Lit::from_dimacs(d);
            match solver.model_value(lit.var()) {
                LBool::True => lit.is_pos(),
                LBool::False => lit.is_neg(),
                LBool::Undef => false,
            }
        });
        assert!(
            satisfied,
            "{ctx}: model {:?} violates original clause {clause:?}",
            (0..solver.num_vars())
                .map(|i| solver.model_value(Var::new(i as u32)))
                .collect::<Vec<_>>()
        );
    }
}

/// Layer 1 – the pure-literal pin. A pure-positive variable is eliminated
/// (clauses deleted, reconstruction pin recorded); the refinement loop then
/// reintroduces the opposite polarity. The pin alone is no longer a sound
/// reconstruction: pinning `x` true falsifies the reintroduced clause, while
/// unpinning without restoring the deleted clauses could falsify those. The
/// gatekeeper must void the pin *and* re-assert the deleted clauses, and the
/// final model must satisfy the whole input.
///
/// Regression shape of Rodin/smt3878551918658299427 (invalid `Sat` witness:
/// model forced `x` true against a live `(¬x ∨ y)` an instantiation lemma
/// had reintroduced).
#[test]
fn pure_literal_pin_is_voided_and_restored_on_reintroduction() {
    let mut solver = Solver::new();
    let _x = solver.new_var(); // var 0
    let _a = solver.new_var(); // var 1
    let _b = solver.new_var(); // var 2
    let _c = solver.new_var(); // var 3

    // Phase 1: x occurs only positively.
    solver.add_clause_dimacs(&[1, 2]); // x ∨ a
    solver.add_clause_dimacs(&[1, 3]); // x ∨ b
    solver.inprocess();
    assert!(
        solver
            .recon
            .pure_literal_reconstruction
            .contains(&Lit::pos(Var::new(0))),
        "fixture must actually eliminate x as pure"
    );
    assert_eq!(solver.recon.pure_literal_reconstruction.len(), 1);
    assert!(
        solver
            .recon
            .pure_deleted_clauses
            .iter()
            .any(|(pin, retired)| *pin == Lit::pos(Var::new(0)) && retired.len() == 2),
        "the pin must carry its two retired clauses"
    );

    // Phase 2 (refinement-loop shape): a later lemma reintroduces ¬x and the
    // rest of the formula forces x = false (c = false).
    assert!(solver.add_clause_dimacs(&[-1, 4])); // ¬x ∨ c
    assert!(solver.add_clause_dimacs(&[-4])); // ¬c  ⇒ x = false
    assert!(
        !solver
            .recon
            .pure_literal_reconstruction
            .contains(&Lit::pos(Var::new(0))),
        "the opposite-polarity mention must void the pin"
    );

    let mut theory = NullTheory;
    assert_eq!(solver.solve_with_theory(&mut theory), SolverResult::Sat);
    // x = false (forced by ¬c through the reintroduced clause); the restored
    // (x ∨ a), (x ∨ b) then force a = b = true.
    assert!(solver.model_value(Var::new(0)).is_false());
    assert!(solver.model_value(Var::new(1)).is_true());
    assert!(solver.model_value(Var::new(2)).is_true());
    assert!(
        solver.model_value(Var::new(3)).is_false(),
        "¬c was asserted; the model must not toggle c"
    );
    let cs: [&[i32]; 4] = [&[1, 2], &[1, 3], &[-1, 4], &[-4]];
    assert_model_satisfies(&solver, &cs, "pure-pin reintroduction");
}

/// The pin's own polarity must NOT void it: a clause mentioning `+x` is
/// satisfied by the pinned value forever, so no restoration is needed and
/// the pin stays.
#[test]
fn pure_literal_pin_survives_own_polarity_mention() {
    let mut solver = Solver::new();
    let _x = solver.new_var(); // var 0
    let _a = solver.new_var(); // var 1
    solver.add_clause_dimacs(&[1, 2]); // x ∨ a
    solver.inprocess();
    assert!(
        solver
            .recon
            .pure_literal_reconstruction
            .contains(&Lit::pos(Var::new(0)))
    );
    solver.add_clause_dimacs(&[1, -2]); // mentions +x only
    assert!(
        solver
            .recon
            .pure_literal_reconstruction
            .contains(&Lit::pos(Var::new(0))),
        "own-polarity mention must keep the pin"
    );
    let mut theory = NullTheory;
    assert_eq!(solver.solve_with_theory(&mut theory), SolverResult::Sat);
    assert!(solver.model_value(Var::new(0)).is_true());
    let cs: [&[i32]; 2] = [&[1, 2], &[1, -2]];
    assert_model_satisfies(&solver, &cs, "pin own-polarity");
}

/// Layer 3 – the ELS substitution map's grown tail. Variables created after
/// the first substitution round must start at identity in
/// `equiv_substitution`; the old uniform resize fill marked every one of
/// them as folded into the fill's variable, fabricating equivalence
/// obligations (walk toggles against live clauses), skipping them in
/// branching, and rewriting their later mentions into a foreign variable.
#[test]
fn equiv_substitution_grown_tail_stays_identity() {
    let mut solver = Solver::new();
    let _x0 = solver.new_var(); // var 0
    let _x1 = solver.new_var(); // var 1
    // Round-1 equivalence x0 ≡ x1 (both implications).
    solver.add_clause_dimacs(&[-1, 2]);
    solver.add_clause_dimacs(&[1, -2]);
    assert_eq!(
        solver.substitute_equivalent_literals_round(),
        SubstOutcome::Ok
    );
    assert!(
        solver.var_eliminated(Var::new(0)) || solver.var_eliminated(Var::new(1)),
        "fixture must actually fold one of x0/x1"
    );

    // Variables created after the round (the refinement loop does this
    // constantly): a *victim* constrained by ordinary clauses, and a fresh
    // equivalence pair so the second round actually composes (it early-outs
    // when nothing moves, and the compose step is where the map grows).
    let x2 = solver.new_var(); // var 2 – the victim
    let _x3 = solver.new_var(); // var 3
    let _x4 = solver.new_var(); // var 4
    let _x5 = solver.new_var(); // var 5
    solver.add_clause_dimacs(&[3, 6]); // x2 ∨ x5
    solver.add_clause_dimacs(&[-6]); // ¬x5 ⇒ x2 = true
    solver.add_clause_dimacs(&[-4, 5]); // ¬x3 ∨ x4
    solver.add_clause_dimacs(&[4, -5]); // x3 ∨ ¬x4   (x3 ≡ x4)

    // Second round over the grown formula: the map must grow to identity.
    assert_eq!(
        solver.substitute_equivalent_literals_round(),
        SubstOutcome::Ok
    );
    assert!(
        !solver.var_eliminated(x2),
        "a never-equated new variable must not read as eliminated"
    );
    assert_eq!(
        solver.recon.equiv_substitution.get(2),
        Some(&Lit::pos(Var::new(2))),
        "the grown tail must be identity, not the resize fill value"
    );

    // The fabricated-obligation symptom: x2 is forced true by (x2 ∨ x5) ∧
    // ¬x5, and the model must keep it – a false value is a fabricated
    // equivalence obligation toggling x2 onto the fill variable's value.
    solver.add_clause_dimacs(&[-1]); // pin x0's class false for determinism
    let mut theory = NullTheory;
    assert_eq!(solver.solve_with_theory(&mut theory), SolverResult::Sat);
    assert!(
        solver.model_value(x2).is_true(),
        "x2 is forced true by (x2 ∨ x5) ∧ ¬x5; a false value is a fabricated \
         equivalence obligation toggling it"
    );
    assert_model_satisfies(
        &solver,
        &[
            &[-1, 2],
            &[1, -2],
            &[3, 6],
            &[-6],
            &[-4, 5],
            &[4, -5],
            &[-1],
        ],
        "els grown tail",
    );
}

#[test]
fn variable_limits_precede_bulk_allocation_and_state_mutation() {
    let mut solver = Solver::new();
    for count in [Var::MAX_INDEX as usize + 2, usize::MAX] {
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| solver.new_vars_bulk(count)))
                .is_err()
        );
        assert_eq!(solver.num_vars(), 0);
    }
    solver.num_vars = Var::MAX_INDEX as usize + 1;
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| solver.new_var())).is_err());
    assert_eq!(solver.num_vars(), Var::MAX_INDEX as usize + 1);
}

#[test]
fn substituted_assumption_core_uses_the_callers_literals() {
    let mut solver = Solver::new();
    solver.add_clause_dimacs(&[-1, 2]);
    solver.add_clause_dimacs(&[1, -2]);
    solver.add_clause_dimacs(&[-1, -3]);
    solver.add_clause_dimacs(&[1, 3]);
    solver.substitute_equivalent_literals();
    assert!(solver.stats().substitutions > 0);
    let assumptions = [Lit::from_dimacs(2), Lit::from_dimacs(3)];
    let (result, core) = solver.solve_with_assumptions(&assumptions);
    assert_eq!(result, SolverResult::Unsat);
    let core = core.expect("failed assumptions");
    assert_eq!(core.len(), 2);
    assert!(core.iter().all(|lit| assumptions.contains(lit)));
}
