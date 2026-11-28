//! `tests`: tests for `nia`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

#[test]
fn test_nia_solver_new() {
    let solver = NiaSolver::new();
    assert_eq!(solver.stats().nodes_explored, 0);
}

#[test]
fn test_nia_var_types() {
    let mut solver = NiaSolver::new();

    solver.set_var_type(0, VarType::Integer);
    solver.set_var_type(1, VarType::Real);

    assert_eq!(solver.var_type(0), VarType::Integer);
    assert_eq!(solver.var_type(1), VarType::Real);
    assert!(solver.is_integer_var(0));
    assert!(!solver.is_integer_var(1));
}

#[test]
fn test_nia_fractional_part() {
    let solver = NiaSolver::new();

    let val1 = BigRational::new(5.into(), 2.into()); // 2.5
    let frac1 = solver.fractional_part(&val1);
    assert!((frac1 - 0.5).abs() < 0.01);

    let val2 = BigRational::from_integer(3.into()); // 3.0
    let frac2 = solver.fractional_part(&val2);
    assert!(frac2 < 0.01);
}

#[test]
fn test_nia_floor_ceil() {
    let solver = NiaSolver::new();

    let val = BigRational::new(7.into(), 2.into()); // 3.5
    let (floor, ceil) = solver.floor_ceil(&val);

    assert_eq!(floor, rat(3));
    assert_eq!(ceil, rat(4));
}

#[test]
fn test_nia_simple_integer() {
    let mut solver = NiaSolver::new();

    // x is integer, x - 1 = 0  => x = 1
    let var_x = solver.nlsat_mut().new_arith_var();
    solver.set_var_type(var_x, VarType::Integer);

    let x = Polynomial::from_var(var_x);
    let poly = Polynomial::sub(&x, &Polynomial::constant(rat(1)));
    let atom = solver.nlsat_mut().new_ineq_atom(poly, AtomKind::Eq);
    let lit = solver.nlsat().atom_literal(atom, true);
    solver.nlsat_mut().add_clause(vec![lit]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);

    if let Some(model) = solver.nlsat().get_model() {
        let x_val = model
            .arith_value(var_x)
            .expect("test operation should succeed");
        assert_eq!(x_val, &rat(1));
    }
}

#[test]
fn test_nia_fractional_infeasible() {
    let mut solver = NiaSolver::new();

    // x is integer
    // x - 0.5 = 0  => x = 0.5 (not integer, should be UNSAT)
    let var_x = solver.nlsat_mut().new_arith_var();
    solver.set_var_type(var_x, VarType::Integer);

    let x = Polynomial::from_var(var_x);
    let half = BigRational::new(1.into(), 2.into());
    let poly = Polynomial::sub(&x, &Polynomial::constant(half));
    let atom = solver.nlsat_mut().new_ineq_atom(poly, AtomKind::Eq);
    let lit = solver.nlsat().atom_literal(atom, true);
    solver.nlsat_mut().add_clause(vec![lit]);

    let result = solver.solve();
    // Real relaxation gives x = 0.5, but no integer solution exists
    assert_eq!(result, SolverResult::Unsat);
}

#[test]
fn test_branching_strategy() {
    let config = NiaConfig {
        branching_strategy: BranchingStrategy::MostFractional,
        ..Default::default()
    };

    let solver = NiaSolver::with_config(config);
    assert_eq!(
        solver.config.branching_strategy,
        BranchingStrategy::MostFractional
    );
}

#[test]
fn test_nia_stats() {
    let solver = NiaSolver::new();
    let stats = solver.stats();

    assert_eq!(stats.nodes_explored, 0);
    assert_eq!(stats.cutting_planes, 0);
    assert_eq!(stats.integer_solutions, 0);
}

/// Regression test for the NIA-5 audit finding: `add_cutting_plane` is
/// an honest no-op (see its doc comment), so even a problem that
/// genuinely exercises branch-and-bound with
/// `enable_cutting_planes: true` (the default) must never report any
/// cutting planes added. This pins the no-op so a future change can't
/// silently reintroduce the old fabricated-identity-row cut path
/// without a deliberate, reviewed test update.
#[test]
fn test_add_cutting_plane_is_pinned_as_a_no_op() {
    let mut solver = NiaSolver::new();
    assert!(solver.config.enable_cutting_planes);

    let var_x = solver.nlsat_mut().new_arith_var();
    solver.set_var_type(var_x, VarType::Integer);

    // x - 0.5 = 0  =>  real relaxation x = 0.5 (fractional), forcing a
    // branch-and-bound round in which `enable_cutting_planes` gates a
    // call to `add_cutting_plane`.
    let x = Polynomial::from_var(var_x);
    let half = BigRational::new(1.into(), 2.into());
    let poly = Polynomial::sub(&x, &Polynomial::constant(half));
    let atom = solver.nlsat_mut().new_ineq_atom(poly, AtomKind::Eq);
    let lit = solver.nlsat().atom_literal(atom, true);
    solver.nlsat_mut().add_clause(vec![lit]);

    let _ = solver.solve();
    assert_eq!(
        solver.stats().cutting_planes,
        0,
        "add_cutting_plane is a documented no-op; it must never report \
             a cut being added"
    );

    // Also exercise the method directly with a hand-built model.
    let mut arith_values = std::collections::HashMap::new();
    arith_values.insert(var_x, BigRational::new(3.into(), 2.into())); // 1.5
    let model = Model {
        bool_values: std::collections::HashMap::new(),
        arith_values,
        ..Default::default()
    };
    assert!(!solver.add_cutting_plane(&model));
    assert_eq!(solver.stats().cutting_planes, 0);
}

// Regression test: a value within f64-tolerance distance of an integer
// (as `int_tolerance` used to gate on) must NOT be conflated with
// genuine, exact integrality -- this is the exact rational distinction
// that `is_integer_solution` and `select_branching_variable` now both
// rely on.
#[test]
fn test_near_integer_by_f64_tolerance_is_not_exactly_integer() {
    let near_one = BigRational::from_integer(1.into())
        + BigRational::new(1.into(), 1_000_000_000_000i64.into());

    // Within `NiaConfig::default().int_tolerance` (1e-6) of an integer
    // when viewed through f64...
    let frac = (near_one.numer().to_f64().unwrap_or(0.0)
        / near_one.denom().to_f64().unwrap_or(1.0))
    .fract()
    .abs();
    assert!(frac < NiaConfig::default().int_tolerance);
    // ...but it genuinely is not an integer.
    assert!(!near_one.is_integer());
}

// Regression test for the item: previously `is_integer_solution` used
// `is_near_integer`'s f64-tolerance heuristic as the authoritative
// soundness check, so a value within `int_tolerance` (default `1e-6`) of
// a whole number but not actually integral would be wrongly accepted as
// an "integer solution", making the solver return `Sat` for a genuinely
// `Unsat` integer problem. `x = 1 + 1/10^12` is the *unique* real
// solution here (an equality constraint) and is not an integer, so the
// correct answer is `Unsat`.
#[test]
fn test_nia_near_integer_but_not_exact_is_rejected() {
    let mut solver = NiaSolver::new();
    let var_x = solver.nlsat_mut().new_arith_var();
    solver.set_var_type(var_x, VarType::Integer);

    let x = Polynomial::from_var(var_x);
    let near_one = BigRational::from_integer(1.into())
        + BigRational::new(1.into(), 1_000_000_000_000i64.into());
    let poly = Polynomial::sub(&x, &Polynomial::constant(near_one));
    let atom = solver.nlsat_mut().new_ineq_atom(poly, AtomKind::Eq);
    let lit = solver.nlsat().atom_literal(atom, true);
    solver.nlsat_mut().add_clause(vec![lit]);

    let result = solver.solve();
    assert_eq!(
        result,
        SolverResult::Unsat,
        "x = 1 + 1e-12 is not an integer; the solver must not accept it \
             as an integer solution just because it is within int_tolerance \
             of one"
    );
}

/// Regression test for the audit finding: `create_branch` used to add
/// BOTH the floor (`x <= bound`) and ceil (`x >= bound + 1`) constraints
/// as permanent unit clauses to the SAME shared [`NlsatSolver`]. Once
/// both siblings were pushed, the shared solver held the contradictory
/// pair `x <= 0` and `x >= 1` simultaneously, so every subsequent node
/// (in either branch) solved an unsatisfiable, over-constrained problem
/// and `branch_and_bound` always returned `Unsat`.
///
/// This test directly exercises the fixed scoping mechanism
/// (`snapshot_problem` + `rebuild_solver`) and checks that two sibling
/// branch solvers built from the same snapshot never see each other's
/// bound, and that the shared base solver is left completely
/// unaffected by either branch.
#[test]
fn test_branch_bounds_do_not_leak_between_siblings() {
    let mut solver = NiaSolver::new();
    let var_x = solver.nlsat_mut().new_arith_var();
    solver.set_var_type(var_x, VarType::Integer);

    // Only constraint on the base problem: x >= 0 (i.e. NOT(x < 0)).
    let x = Polynomial::from_var(var_x);
    let atom = solver.nlsat_mut().new_ineq_atom(x, AtomKind::Lt);
    let lit = solver.nlsat().atom_literal(atom, false);
    solver.nlsat_mut().add_clause(vec![lit]);

    let snapshot = solver
        .snapshot_problem()
        .expect("simple linear problem must be snapshot-able");

    // Sibling branch paths that used to be asserted permanently onto
    // ONE shared solver: floor branch "x <= 0" and ceil branch "x >= 1".
    let floor_path = vec![(var_x, BigRational::from_integer(0.into()), false)];
    let ceil_path = vec![(var_x, BigRational::from_integer(1.into()), true)];

    let mut floor_solver = NiaSolver::rebuild_solver(&snapshot, &floor_path);
    let mut ceil_solver = NiaSolver::rebuild_solver(&snapshot, &ceil_path);

    // Each branch is independently satisfiable (x=0 and x=1
    // respectively). If bounds leaked between siblings, at least one
    // of these would incorrectly be Unsat.
    assert_eq!(floor_solver.solve(), SolverResult::Sat);
    assert_eq!(ceil_solver.solve(), SolverResult::Sat);

    // The shared base solver must remain untouched by either branch.
    assert_eq!(solver.nlsat_mut().solve(), SolverResult::Sat);
    if let Some(model) = solver.nlsat().get_model() {
        // Base problem only asserts x >= 0; a negative value would mean
        // a branch bound leaked into the shared solver.
        assert!(model.arith_value(var_x).is_none_or(|v| *v >= rat(0)));
    }
}

/// End-to-end sanity check covering `NiaSolver::solve()`'s public API
/// for a disjunctive constraint with one fractional and one integer
/// alternative: `(x = 3/2) OR (x = 2)`. Whether or not the solver's
/// initial witness happens to be the fractional disjunct (routing
/// through `branch_and_bound`) or the integer one directly, the only
/// answer consistent with the problem is `Sat` with `x = 2` – the
/// pre-fix bound-leaking bug could turn this into a wrong `Unsat`
/// whenever branching was exercised (see
/// `test_branch_bounds_do_not_leak_between_siblings` for a
/// branching-path-targeted reproduction of that exact defect).
#[test]
fn test_nia_strict_lower_bound_finds_integer_solution() {
    let mut solver = NiaSolver::new();
    let var_x = solver.nlsat_mut().new_arith_var();
    solver.set_var_type(var_x, VarType::Integer);

    let x = Polynomial::from_var(var_x);
    let half_poly = Polynomial::sub(
        &x,
        &Polynomial::constant(BigRational::new(3.into(), 2.into())),
    );
    let two_poly = Polynomial::sub(&x, &Polynomial::constant(rat(2)));
    let half_atom = solver.nlsat_mut().new_ineq_atom(half_poly, AtomKind::Eq);
    let two_atom = solver.nlsat_mut().new_ineq_atom(two_poly, AtomKind::Eq);
    let half_lit = solver.nlsat().atom_literal(half_atom, true);
    let two_lit = solver.nlsat().atom_literal(two_atom, true);
    solver.nlsat_mut().add_clause(vec![half_lit, two_lit]);

    let result = solver.solve();
    assert_eq!(
        result,
        SolverResult::Sat,
        "(x = 3/2) OR (x = 2) has the integer solution x = 2"
    );

    if let Some(model) = solver.nlsat().get_model() {
        let x_val = model
            .arith_value(var_x)
            .expect("model must assign integer var x");
        assert_eq!(*x_val, rat(2), "the only integer-satisfying model is x = 2");
        assert_eq!(
            x_val.denom(),
            &num_bigint::BigInt::from(1),
            "returned solution must be integer, got {x_val}"
        );
    }
}

#[test]
fn test_nia_floor_ceil_negative() {
    let solver = NiaSolver::new();

    // floor(-3/2) == -2, ceil(-3/2) == -1 (NOT -1 and 0, which is what
    // truncating BigInt division toward zero would incorrectly give).
    let val = BigRational::new((-3).into(), 2.into());
    let (floor, ceil) = solver.floor_ceil(&val);

    assert_eq!(floor, rat(-2));
    assert_eq!(ceil, rat(-1));
}

#[test]
fn test_nia_floor_ceil_negative_integer() {
    let solver = NiaSolver::new();

    // An already-integral negative value: floor == ceil == the value.
    let val = rat(-4);
    let (floor, ceil) = solver.floor_ceil(&val);

    assert_eq!(floor, rat(-4));
    assert_eq!(ceil, rat(-4));
}

/// Regression test for the NIA-4 audit finding: two *successive*
/// rounds of branching on the same variable, driven directly through
/// `push_branch` (mirroring how `branch_and_bound` would grow the
/// path), must each still find that variable a valid branch candidate
/// as long as its relaxed value remains fractional, converging on the
/// correct final integer bound.
#[test]
fn test_push_branch_twice_on_same_var_preserves_candidacy() {
    let mut solver = NiaSolver::new();
    let var_x = solver.nlsat_mut().new_arith_var();
    solver.set_var_type(var_x, VarType::Integer);

    let root = BranchNode {
        level: 0,
        depth: 0,
        path: Vec::new(),
    };

    // Round 1: relaxation returns x = 1.5 -> branch to x >= 2.
    let mut stack = Vec::new();
    NiaSolver::push_branch(&mut stack, &root, var_x, &rat(2), true);
    let round1_node = stack.pop().expect("push_branch must push a node");
    assert_eq!(round1_node.path, vec![(var_x, rat(2), true)]);

    let mut model1_values = std::collections::HashMap::new();
    model1_values.insert(var_x, BigRational::new(5.into(), 2.into())); // 2.5
    let model1 = Model {
        bool_values: std::collections::HashMap::new(),
        arith_values: model1_values,
        ..Default::default()
    };
    // Still fractional under the round-1 bound -> must be selectable
    // again (this is exactly what the old `branched_vars` filter
    // would have forbidden).
    assert_eq!(solver.select_branching_variable(&model1), Some(var_x));

    // Round 2: relaxation returns x = 2.5 -> branch to x >= 3.
    NiaSolver::push_branch(&mut stack, &round1_node, var_x, &rat(3), true);
    let round2_node = stack.pop().expect("push_branch must push a node");
    assert_eq!(
        round2_node.path,
        vec![(var_x, rat(2), true), (var_x, rat(3), true)],
        "the path must accumulate both rounds' bounds on the same var"
    );

    // Round 2's relaxation finally lands on an integer -> no longer a
    // candidate.
    let mut model2_values = std::collections::HashMap::new();
    model2_values.insert(var_x, rat(3));
    let model2 = Model {
        bool_values: std::collections::HashMap::new(),
        arith_values: model2_values,
        ..Default::default()
    };
    assert_eq!(
        solver.select_branching_variable(&model2),
        None,
        "an exactly-integer value must not be selected for further branching"
    );
}
