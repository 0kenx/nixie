//! `tests`: tests for `config`, kept in a file of their own (engineering
//! page §2.3).

use super::*;

/// Two solvers in one process run with different in-processing settings and
/// no environment change: a typed configuration is the solver's own, and a
/// construction from one reads nothing from the process (ADR 0028).
#[test]
fn test_two_solvers_take_different_typed_configurations_without_an_environment_change() {
    let on = crate::solver::Solver::with_config(SolverConfig::default());
    let typed = SolverConfig {
        enable_inprocessing: false,
        inprocessing_interval: 7,
        focused_vmtf: true,
        ..SolverConfig::default()
    };
    let off = crate::solver::Solver::with_config(typed);
    assert!(on.config().enable_inprocessing);
    assert!(!off.config().enable_inprocessing);
    assert_eq!(off.config().inprocessing_interval, 7);
    assert!(off.config().focused_vmtf);
    assert!(!on.config().focused_vmtf);
}
