//! Run both configurations on the same DIMACS input and check both models.

use std::io::Cursor;

use nixie_sat::{DimacsParser, LBool, Solver, SolverConfig, SolverResult};

fn to_cnf(nvars: usize, clauses: &[Vec<i32>]) -> String {
    let mut s = format!("p cnf {nvars} {}\n", clauses.len());
    for c in clauses {
        let line: Vec<String> = c.iter().map(|v| v.to_string()).collect();
        s.push_str(&line.join(" "));
        s.push_str(" 0\n");
    }
    s
}

pub(super) fn solve(cnf: &str, config: SolverConfig) -> (SolverResult, Vec<u8>) {
    let mut s = Solver::with_config(config);
    let mut p = DimacsParser::new();
    p.parse_reader(Cursor::new(cnf.as_bytes()), &mut s)
        .expect("parse");
    let r = s.solve();
    let model: Vec<u8> = (0..s.num_vars())
        .map(|i| match s.model().get(i) {
            Some(LBool::True) => 1u8,
            Some(LBool::False) => 0u8,
            _ => 2u8,
        })
        .collect();
    (r, model)
}

fn model_ok(model: &[u8], clauses: &[Vec<i32>]) -> bool {
    clauses.iter().all(|c| {
        c.iter().any(|&v| {
            let vi = v.unsigned_abs() as usize - 1;
            model.get(vi).copied() == Some(if v > 0 { 1 } else { 0 })
        })
    })
}

/// A comparison must exercise different switches, even when a default flips.
#[track_caller]
pub(super) fn compare(
    nvars: usize,
    clauses: &[Vec<i32>],
    base: SolverConfig,
    variant: SolverConfig,
) -> SolverResult {
    assert_ne!(base.knobs, variant.knobs, "identical experiment switches");
    let cnf = to_cnf(nvars, clauses);
    let (off, off_model) = solve(&cnf, base);
    let (on, on_model) = solve(&cnf, variant);
    assert_ne!(off, SolverResult::Unknown, "unknown on base\n{cnf}");
    assert_eq!(off, on, "verdict mismatch\n{cnf}");
    if on == SolverResult::Sat {
        assert!(model_ok(&off_model, clauses), "invalid base model\n{cnf}");
        assert!(model_ok(&on_model, clauses), "invalid variant model\n{cnf}");
    }
    on
}
