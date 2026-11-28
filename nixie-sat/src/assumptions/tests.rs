//! `tests`: tests for `assumptions`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_assumption_stack_basic() {
    let mut stack = AssumptionStack::new();

    let lit = Lit::pos(Var(0));
    assert!(stack.push(lit).is_ok());
    assert_eq!(stack.len(), 1);
    assert!(stack.is_assumed(lit));
}

#[test]
fn test_assumption_stack_conflict() {
    let mut stack = AssumptionStack::new();

    let lit = Lit::pos(Var(0));
    stack.push(lit).expect("First assumption push must succeed");

    let neg_lit = Lit::neg(Var(0));
    assert!(stack.push(neg_lit).is_err());
}

#[test]
fn test_assumption_levels() {
    let mut stack = AssumptionStack::new();

    let lit1 = Lit::pos(Var(0));
    stack
        .push(lit1)
        .expect("First assumption push must succeed");

    stack.new_level();
    let lit2 = Lit::pos(Var(1));
    stack
        .push(lit2)
        .expect("Second assumption push must succeed");

    assert_eq!(stack.len(), 2);

    stack.pop_level();
    assert_eq!(stack.len(), 1);
    assert!(stack.is_assumed(lit1));
    assert!(!stack.is_assumed(lit2));
}

#[test]
fn test_assumption_with_data() {
    let mut stack = AssumptionStack::new();

    let lit = Lit::pos(Var(0));
    stack
        .push_with_data(lit, 42)
        .expect("Assumption push with data must succeed");

    assert_eq!(stack.assumptions[0].user_data, Some(42));
}

#[test]
fn test_assumption_context() {
    let mut ctx = AssumptionContext::new();

    ctx.record_solve(5, false);
    ctx.record_core(3, 5);

    assert_eq!(ctx.stats().total_calls, 1);
    assert_eq!(ctx.stats().unsat_calls, 1);
    assert_eq!(ctx.stats().avg_core_size(), 3.0);
}

// Regression test for the discard-everything item: previously
// `minimize_deletion` retained only literals already marked
// `add_fixed` and dropped everything else unconditionally, so with no
// fixed assumptions (the common case) it always returned an empty
// "core" -- regardless of whether the input core was genuinely UNSAT.
// A single-assumption core that's actually needed must survive.
#[test]
fn test_minimize_deletion_keeps_necessary_single_assumption() {
    let mut solver = Solver::new();
    // Base formula forces x0 = false.
    solver.add_clause([Lit::neg(Var(0))]);

    let minimizer = AssumptionCoreMinimizer::new();
    // x1 = true is irrelevant to the conflict and should be dropped;
    // x0 = true genuinely conflicts with the base formula and must stay.
    let core = vec![Lit::pos(Var(0)), Lit::pos(Var(1))];

    let minimized = minimizer.minimize_deletion(&mut solver, &core);

    assert_eq!(minimized, vec![Lit::pos(Var(0))]);
}

// Both assumptions are jointly (but not individually) necessary: the
// minimizer must keep both while still dropping a genuinely irrelevant
// third assumption, and the result must remain UNSAT.
#[test]
fn test_minimize_deletion_keeps_jointly_necessary_pair_drops_irrelevant() {
    let mut solver = Solver::new();
    // x0 ∨ x1
    solver.add_clause([Lit::pos(Var(0)), Lit::pos(Var(1))]);

    let minimizer = AssumptionCoreMinimizer::new();
    let core = vec![
        Lit::neg(Var(0)),
        Lit::neg(Var(1)),
        Lit::pos(Var(2)), // irrelevant to the x0 ∨ x1 conflict
    ];

    let minimized = minimizer.minimize_deletion(&mut solver, &core);

    assert_eq!(minimized, vec![Lit::neg(Var(0)), Lit::neg(Var(1))]);

    // The minimized core must still actually be UNSAT (never return an
    // over-pruned, unverified result).
    let (result, _) = solver.solve_with_assumptions(&minimized);
    assert!(matches!(result, SolverResult::Unsat));
}

// A literal marked `add_fixed` must always survive minimization even if
// the solver could prove it removable.
#[test]
fn test_minimize_deletion_always_keeps_fixed_assumptions() {
    let mut solver = Solver::new();
    solver.add_clause([Lit::neg(Var(0))]);

    let mut minimizer = AssumptionCoreMinimizer::new();
    // x1 = true is logically irrelevant, but pinned as fixed.
    minimizer.add_fixed(Lit::pos(Var(1)));

    let core = vec![Lit::pos(Var(0)), Lit::pos(Var(1))];
    let minimized = minimizer.minimize_deletion(&mut solver, &core);

    assert!(minimized.contains(&Lit::pos(Var(0))));
    assert!(minimized.contains(&Lit::pos(Var(1))));
}

// Empty input must minimize to empty (not panic or invent literals).
#[test]
fn test_minimize_deletion_empty_core() {
    let mut solver = Solver::new();
    solver.add_clause([Lit::pos(Var(0))]);

    let minimizer = AssumptionCoreMinimizer::new();
    let minimized = minimizer.minimize_deletion(&mut solver, &[]);
    assert!(minimized.is_empty());
}
