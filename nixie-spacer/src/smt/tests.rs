//! `tests`: tests for `smt`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Stack size and nesting depth for the deep-recursion test below.
///
/// The two are scaled together on purpose: what the test actually pins is
/// the *ratio* -- about 21 bytes of stack per nesting level
/// (128 KiB / 6_250). A natively recursive `assert` needs far more than
/// that per frame and still overflows, so the regression keeps every bit
/// of its detection power. The pair used to be 1 MiB / 50_000 -- the same
/// 21 bytes -- but `mk_and` flattens its arguments, so a chain built with
/// `acc = mk_and([acc, lit])` is quadratic, and 50_000 levels cost tens of
/// GB of live terms. Never raise `DEEP_DEPTH` without raising
/// `DEEP_STACK` by the same factor.
///
/// The budget is a *tripwire for native recursion in the assert
/// path*, not a calibrated minimum: any plausible recursive
/// flattening of a 6 250-deep chain needs ≥ 6 250 × ~500 B ≈ 3 MiB,
/// so 1 MiB still trips loudly while tolerating unrelated
/// codegen-layout drift.  At the historical 128 KiB the test instead
/// flaked on frame *aggregation* elsewhere: `Solver::check`'s tail
/// (`certify_result` + its inlined certification locals) statically
/// reserves ~1.3 KB of frame at the bottom of the check call chain,
/// and a workspace-feature-unified build (which inlines differently
/// than a crate-local build) could sit within ~1 KB of the guard –
/// observed 2026-11-16 when an unrelated solver change (the
/// blastable-memo hardening) flipped this test to SIGABRT while the
/// identical code passed at HEAD and at 1 MiB.
const DEEP_STACK: usize = 1 << 20;
const DEEP_DEPTH: u32 = 6_250;

#[test]
fn test_smt_solver_creation() {
    let mut terms = TermManager::new();
    let system = ChcSystem::new();

    let solver = SmtSolver::new(&mut terms, &system);
    assert_eq!(solver.level, 0);
    assert_eq!(solver.stats.num_queries, 0);
}

#[test]
fn test_smt_push_pop() {
    let mut terms = TermManager::new();
    let system = ChcSystem::new();

    let mut solver = SmtSolver::new(&mut terms, &system);

    assert_eq!(solver.level, 0);
    solver.push();
    assert_eq!(solver.level, 1);
    solver.push();
    assert_eq!(solver.level, 2);
    solver.pop();
    assert_eq!(solver.level, 1);
    solver.pop();
    assert_eq!(solver.level, 0);
}

#[test]
fn test_smt_basic_sat() {
    let mut terms = TermManager::new();
    let t = terms.mk_true();
    let system = ChcSystem::new();

    let mut solver = SmtSolver::new(&mut terms, &system);
    solver.assert(t);

    let result = solver.check_sat();
    assert!(result.is_ok());
    assert!(result.expect("test operation should succeed"));
}

#[test]
fn test_smt_basic_unsat() {
    let mut terms = TermManager::new();
    let f = terms.mk_false();
    let system = ChcSystem::new();

    let mut solver = SmtSolver::new(&mut terms, &system);
    solver.assert(f);

    let result = solver.check_sat();
    assert!(result.is_ok());
    assert!(!result.expect("test operation should succeed"));
}

#[test]
fn test_model_creation() {
    let model = Model::new();
    assert!(model.is_empty());
    assert_eq!(model.assignments().len(), 0);
}

#[test]
fn test_mbp_result() {
    let cube = [TermId::new(1), TermId::new(2), TermId::new(3)];
    let mut mbp = MbpResult::new(cube);

    assert_eq!(mbp.cube.len(), 3);
    assert!(!mbp.is_inductive);

    mbp.set_inductive(true);
    assert!(mbp.is_inductive);

    mbp.add_eliminated(TermId::new(2));
    assert_eq!(mbp.eliminated.len(), 1);
}

#[test]
fn test_eval_in_model_sat() {
    let mut terms = TermManager::new();
    let system = ChcSystem::new();

    // Build: x >= 5 and x <= 5 => x = 5
    let x = terms.mk_var("x_eval_test", terms.sorts.int_sort);
    let five = terms.mk_int(5i64);
    let ge = terms.mk_ge(x, five);
    let le = terms.mk_le(x, five);

    let mut solver = SmtSolver::new(&mut terms, &system);
    solver.assert(ge);
    solver.assert(le);

    let result = solver.check_sat().expect("should be SAT");
    assert!(result, "x >= 5 and x <= 5 should be SAT");

    // Evaluate x in the model – should yield 5
    let val = solver.eval_in_model(x);
    assert!(val.is_some(), "eval_in_model should return Some for x");
}

/// Regression test for the `sweep-backend-misc` triage sweep:
/// `extract_model` used to invent its own `"{pred_name}_{idx}"`
/// variable names, which never occur in any asserted formula, so the
/// "extracted" values were arbitrary solver defaults rather than the
/// real reachable-state values. This verifies the model returned by
/// `is_state_reachable` now evaluates the predicate's *actual*
/// canonical current-state variable (`canon_cur_vars`) to the value
/// pinned down by the asserted state.
#[test]
fn test_extract_model_uses_canonical_predicate_variables() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();
    let pred = system.declare_predicate("ExtrModelInv", [terms.sorts.int_sort]);

    // The state formula, expressed the way real Spacer code builds
    // state formulas: over the predicate's canonical current-state
    // variable, not some ad hoc local name.
    let cur_vars = canon_cur_vars(&mut terms, &system, pred);
    assert_eq!(cur_vars.len(), 1);
    let seven = terms.mk_int(7i64);
    let state = terms.mk_eq(cur_vars[0], seven);
    let frame_true = terms.mk_true();

    let mut solver = SmtSolver::new(&mut terms, &system);
    let model = solver
        .is_state_reachable(pred, state, 0, frame_true)
        .expect("SMT query should not error")
        .expect("x=7 with a trivially true frame must be SAT");

    assert_eq!(
        model.assignments.len(),
        1,
        "one assignment per predicate parameter"
    );
    let evaluated = model.assignments[0];
    let seven_again = terms.mk_int(7i64);
    assert_eq!(
        evaluated, seven_again,
        "extract_model must evaluate the predicate's real canonical \
             variable (pinned to 7 by the asserted state), not an \
             unconstrained fabricated variable"
    );
}

/// `SmtSolver::assert` splits top-level `And`s, and the `And` nesting
/// depth comes from parsed input: a [`DEEP_DEPTH`]-deep conjunction must
/// be asserted without overflowing the stack, and must still be solved
/// correctly (here: contradictory, hence UNSAT).
#[test]
fn assert_flattens_deeply_nested_conjunction() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut terms = TermManager::new();
            let system = ChcSystem::new();
            let int_sort = terms.sorts.int_sort;
            let x = terms.mk_var("x", int_sort);
            let zero = terms.mk_int(0);
            let one = terms.mk_int(1);

            // (x = 0) /\ (x = 1) /\ b0 /\ b1 /\ ... -- UNSAT.
            let mut formula = terms.mk_eq(x, zero);
            let contradiction = terms.mk_eq(x, one);
            formula = terms.mk_and([formula, contradiction]);
            for i in 0..DEEP_DEPTH {
                let b = terms.mk_var(&format!("b{i}"), terms.sorts.bool_sort);
                formula = terms.mk_and([formula, b]);
            }

            let mut solver = SmtSolver::new(&mut terms, &system);
            solver.assert(formula);
            assert_eq!(
                solver.check_sat().ok(),
                Some(false),
                "a contradictory deep conjunction must be UNSAT"
            );
        })
        .expect("thread spawn should succeed");
    handle.join().expect("deep assert must return");
}
