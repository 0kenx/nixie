//! `tests`: tests for `distributed`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_literal_creation() {
    let pos = Literal::pos(5);
    assert_eq!(pos.var, 5);
    assert!(!pos.negated);

    let neg = Literal::neg(3);
    assert_eq!(neg.var, 3);
    assert!(neg.negated);

    let negated = pos.negate();
    assert_eq!(negated.var, 5);
    assert!(negated.negated);
}

#[test]
fn test_cube_generation() {
    let cubes = generate_cubes(4, 10);
    assert_eq!(cubes.len(), 4);

    // Each cube should have 2 literals (log2(4) = 2)
    for cube in &cubes {
        assert_eq!(cube.len(), 2);
    }

    let cubes = generate_cubes(8, 10);
    assert_eq!(cubes.len(), 8);

    for cube in &cubes {
        assert_eq!(cube.len(), 3);
    }
}

#[test]
fn test_message_serialization() {
    let msg = Message::WorkUnit {
        cube_id: 42,
        assumptions: vec![Literal::pos(1), Literal::neg(2)],
    };

    let json = serde_json::to_string(&msg).expect("serialization failed");
    let parsed: Message = serde_json::from_str(&json).expect("serialization failed");

    if let Message::WorkUnit {
        cube_id,
        assumptions,
    } = parsed
    {
        assert_eq!(cube_id, 42);
        assert_eq!(assumptions.len(), 2);
    } else {
        panic!("Wrong message type");
    }
}

#[test]
fn test_extract_bool_vars_finds_real_variable_names() {
    let script = r#"
            (set-logic QF_UF)
            (declare-const p Bool)
            (declare-const q Bool)
            (declare-const r Bool)
            (assert (or p q r))
        "#;

    let vars = extract_bool_vars(script);
    assert_eq!(
        vars,
        vec!["p".to_string(), "q".to_string(), "r".to_string()]
    );
}

#[test]
fn test_extract_bool_vars_ignores_non_bool_and_declare_fun_with_args() {
    let script = r#"
            (declare-const x Int)
            (declare-const p Bool)
            (declare-fun f (Int) Bool)
            (declare-fun q () Bool)
        "#;
    let vars = extract_bool_vars(script);
    assert_eq!(vars, vec!["p".to_string(), "q".to_string()]);
}

#[test]
fn test_extract_bool_vars_handles_multiline_declarations() {
    let script = "(declare-const\n  p\n  Bool)\n";
    let vars = extract_bool_vars(script);
    assert_eq!(vars, vec!["p".to_string()]);
}

#[test]
fn test_generate_cubes_no_splittable_variables_falls_back_to_single_cube() {
    // Honest fallback: with zero real Boolean variables to split on,
    // cube-and-conquer cannot fabricate a split, so it must degrade to
    // one trivial (unconstrained) cube rather than pretending to
    // parallelize.
    let cubes = generate_cubes(64, 0);
    assert_eq!(cubes.len(), 1);
    assert!(cubes[0].is_empty());
}

#[test]
fn test_generate_cubes_does_not_duplicate_when_vars_are_scarce() {
    // Requesting far more cubes than there are variables to split on
    // must not produce duplicate cubes (previously `actual_num_cubes`
    // used the unclamped `depth` instead of `vars_to_use`, so many `i`
    // values collapsed onto the same literal set).
    let cubes = generate_cubes(64, 2);
    assert_eq!(cubes.len(), 4); // 2^2, not 2^6
    let unique: std::collections::HashSet<Vec<Literal>> = cubes.iter().cloned().collect();
    assert_eq!(unique.len(), cubes.len(), "generated duplicate cubes");
}

#[test]
fn test_solve_cube_actually_constrains_the_real_variable() {
    // A single Boolean variable `p`; the "positive" cube (p) must force
    // `p = true` in the real problem, and the "negative" cube (¬p) must
    // force `p = false` -- proving the cube is not vacuous.
    let script = "(declare-const p Bool)\n";
    let bool_vars = vec!["p".to_string()];

    let mut ctx = Context::new();
    let sat_true = solve_cube(&mut ctx, script, &bool_vars, &[Literal::pos(0)], 0);
    assert_eq!(sat_true, CubeSolverResult::Sat);

    let mut ctx2 = Context::new();
    let sat_false = solve_cube(&mut ctx2, script, &bool_vars, &[Literal::neg(0)], 0);
    assert_eq!(sat_false, CubeSolverResult::Sat);

    // Now make the underlying problem force p = true; the negative cube
    // must now be UNSAT, proving the assumption genuinely constrains
    // the real script variable rather than an unrelated fresh one.
    let forced_script = "(declare-const p Bool)\n(assert p)\n";
    let mut ctx3 = Context::new();
    let must_be_unsat = solve_cube(&mut ctx3, forced_script, &bool_vars, &[Literal::neg(0)], 0);
    assert_eq!(must_be_unsat, CubeSolverResult::Unsat);
}

#[test]
fn test_solve_cube_out_of_range_var_is_honest_unknown() {
    let script = "(declare-const p Bool)\n";
    let bool_vars = vec!["p".to_string()];
    let mut ctx = Context::new();
    // Var index 5 does not exist in `bool_vars` -- must not silently
    // fabricate a disconnected variable.
    let result = solve_cube(&mut ctx, script, &bool_vars, &[Literal::pos(5)], 0);
    assert_eq!(result, CubeSolverResult::Unknown);
}

#[test]
fn test_config_default() {
    let config = DistributedConfig::default();
    assert_eq!(config.address, "127.0.0.1:9876");
    assert_eq!(config.num_cubes, 64);
    assert_eq!(config.heartbeat_interval, 10);
}
