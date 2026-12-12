use crate::WasmSolver;

#[test]
fn assertions_resolve_live_declarations_across_calls() {
    let mut solver = WasmSolver::new();
    solver.set_logic("QF_LIA");
    solver.declare_const("x", "Int").unwrap();
    solver.assert_named("positive", "(> x 0)").unwrap();
    assert!(solver.validate_formula("(< x 0)").unwrap());
    assert_eq!(solver.check_sat(), "sat");
    solver.assert_formula_safe("(< x 0)").unwrap();
    assert_eq!(solver.check_sat(), "unsat");
}
