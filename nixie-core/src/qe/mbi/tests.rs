//! `tests`: tests for `mbi`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_mbi_config() {
    let config = MbiConfig::default();
    assert_eq!(config.max_iterations, 100);
    assert!(config.minimize_models);
    assert!(config.simplify_interpolants);
}

#[test]
fn test_mbi_interpolant() {
    let t = TermId::from(1u32);
    let mut vars = HashSet::new();
    vars.insert(t);

    let interp = MbiInterpolant::new(t, vars);
    assert_eq!(interp.formula(), t);
    assert_eq!(interp.iterations, 0);
}

#[test]
fn test_mbi_solver_creation() {
    let solver = MbiSolver::new();
    assert_eq!(solver.stats().attempts, 0);
    assert!(solver.common_variables().is_empty());
}

#[test]
fn test_mbi_stats() {
    let stats = MbiStats::default();
    assert_eq!(stats.attempts, 0);
    assert_eq!(stats.successes, 0);
}

#[test]
fn test_mbi_with_config() {
    let config = MbiConfig {
        max_iterations: 50,
        minimize_models: false,
        simplify_interpolants: true,
    };
    let solver = MbiSolver::with_config(config.clone());
    assert_eq!(solver.config.max_iterations, 50);
    assert!(!solver.config.minimize_models);
}

#[test]
fn test_mbi_reset() {
    let mut solver = MbiSolver::new();
    solver.common_vars.insert(TermId::from(1u32));
    solver.reset();
    assert!(solver.common_variables().is_empty());
}

#[test]
fn test_mbi_set_model() {
    let mut solver = MbiSolver::new();
    let mut model = HashMap::new();
    model.insert(TermId::from(1u32), true);
    solver.set_model(model);
    assert!(!solver.current_model.is_empty());
}

/// Brute-force check that `formula` is unsatisfiable under all Boolean
/// assignments to `vars`.
fn is_unsat(solver: &MbiSolver, formula: TermId, vars: &[TermId], manager: &TermManager) -> bool {
    for mask in 0u64..(1u64 << vars.len()) {
        let mut assign = HashMap::new();
        for (bit, &v) in vars.iter().enumerate() {
            assign.insert(v, (mask >> bit) & 1 == 1);
        }
        if solver.eval_bool(formula, &assign, manager) == Some(true) {
            return false;
        }
    }
    true
}

#[test]
fn test_interpolate_basic_shared() {
    // A: x ∧ y   B: ¬x   (shared: x). A ∧ B unsat.
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let y = m.mk_var("y", bool_sort);
    let a = m.mk_and([x, y]);
    let not_x = m.mk_not(x);
    let b = not_x;

    let mut solver = MbiSolver::new();
    let interp = solver
        .interpolate(a, b, &mut m)
        .expect("interpolant should exist");

    // I must only mention shared variable x.
    assert!(interp.variables().iter().all(|&v| v == x));

    // Verify A ⇒ I and I ∧ B unsat by brute force.
    let all = [x, y];
    let not_i = m.mk_not(interp.formula());
    let a_and_not_i = m.mk_and([a, not_i]);
    assert!(is_unsat(&solver, a_and_not_i, &all, &m), "A ⇒ I must hold");
    let i_and_b = m.mk_and([interp.formula(), b]);
    assert!(is_unsat(&solver, i_and_b, &all, &m), "I ∧ B must be unsat");
}

#[test]
fn test_interpolate_satisfiable_returns_none() {
    // A: x   B: y   (A ∧ B satisfiable) -> no interpolant.
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let y = m.mk_var("y", bool_sort);

    let mut solver = MbiSolver::new();
    assert!(solver.interpolate(x, y, &mut m).is_none());
}

#[test]
fn test_interpolate_non_boolean_returns_none() {
    // Arithmetic atom is outside the supported fragment.
    let mut m = TermManager::new();
    let int_sort = m.sorts.int_sort;
    let x = m.mk_var("x", int_sort);
    let zero = m.mk_int(0);
    let a = m.mk_gt(x, zero);
    let b = m.mk_le(x, zero);

    let mut solver = MbiSolver::new();
    assert!(solver.interpolate(a, b, &mut m).is_none());
}

#[test]
fn test_interpolate_a_local_eliminated() {
    // A: (x ∧ z)   B: (¬x)   z is A-local, must be eliminated: I ≡ x.
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let z = m.mk_var("z", bool_sort);
    let a = m.mk_and([x, z]);
    let b = m.mk_not(x);

    let mut solver = MbiSolver::new();
    let interp = solver
        .interpolate(a, b, &mut m)
        .expect("interpolant should exist");
    // No A-local variable z may appear.
    assert!(!interp.variables().contains(&z));
    assert!(interp.variables().iter().all(|&v| v == x));
}

#[test]
fn test_sequence_interpolate() {
    // A1: x, A2: (¬x ∨ y), A3: ¬y. Conjunction unsat.
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let y = m.mk_var("y", bool_sort);
    let a1 = x;
    let nx = m.mk_not(x);
    let a2 = m.mk_or([nx, y]);
    let a3 = m.mk_not(y);

    let mut solver = MbiSolver::new();
    let seq = solver
        .sequence_interpolate(&[a1, a2, a3], &mut m)
        .expect("sequence interpolants should exist");
    assert_eq!(seq.len(), 2);
}

#[test]
fn test_tree_interpolate_is_none() {
    let mut m = TermManager::new();
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", bool_sort);
    let mut solver = MbiSolver::new();
    assert!(solver.tree_interpolate(x, &[x], &mut m).is_none());
}
