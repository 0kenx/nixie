//! `nixie --maxsat FILE.wcnf`: weighted MaxSAT through `nixie-opt`.
//!
//! This is the shipped MaxSAT path (issue #66): the CLI reads a WCNF
//! instance, hands it to `nixie_opt::maxsat::MaxSatSolver` – the
//! core-guided, hitting-set and branch-and-bound algorithms the `nixie-opt`
//! crate exists for – and prints the SMT-LIB-shaped verdict plus the
//! optimum. Hard clauses that are unsatisfiable give `unsat`; otherwise
//! `optimal <cost>` when optimality is proven and `sat <cost>` when a
//! model of that cost was found without the proof; `unknown` when the
//! solver gave up. With a model requested, a `v …` line follows as DIMACS
//! writes it.

use nixie_opt::{MaxSatResult, MaxSatSolver, Weight};
use std::fmt::Write as _;
use std::fs::File;
use std::io::Read;
use std::path::Path;

/// The outcome of one WCNF file, rendered as the lines the CLI prints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MaxSatOutcome {
    /// `unsat`, `optimal <cost>`, `sat <cost>` or `unknown`.
    pub verdict: String,
    /// The `v …` line, when a model was requested and one exists.
    pub model: Option<String>,
}

/// The cost as SMT-LIB spells a numeral: an integer when it is one.
fn cost_text(cost: &Weight) -> String {
    match cost.to_int() {
        Some(i) => i.to_string(),
        None => cost
            .to_rational()
            .map(|r| r.to_string())
            .unwrap_or_else(|| "?".to_string()),
    }
}

/// Solve the WCNF instance read from `reader`.
///
/// # Errors
///
/// When the instance is not a WCNF file (`nixie_opt::wcnf::WcnfError`) or
/// the solver refuses it (`nixie_opt::MaxSatError`).
pub fn solve_wcnf(reader: impl Read, with_model: bool) -> Result<MaxSatOutcome, String> {
    let instance =
        nixie_opt::WcnfInstance::parse(reader).map_err(|e| format!("WCNF parse error: {e}"))?;
    let num_vars = instance.num_vars as usize;
    let mut solver = MaxSatSolver::new();
    instance.load_into_solver(&mut solver);
    // The solver reports hard-unsatisfiability as its `Unsatisfiable` error,
    // not as a result; for the CLI it is the `unsat` verdict. A resource
    // limit is `unknown`; anything else is an error.
    let result = match solver.solve() {
        Ok(result) => result,
        Err(nixie_opt::MaxSatError::Unsatisfiable) => MaxSatResult::Unsatisfiable,
        Err(nixie_opt::MaxSatError::ResourceLimit) => MaxSatResult::Unknown,
        Err(e) => return Err(format!("MaxSAT solver error: {e}")),
    };
    let verdict = match result {
        MaxSatResult::Unsatisfiable => "unsat".to_string(),
        MaxSatResult::Optimal => format!("optimal {}", cost_text(&solver.cost())),
        MaxSatResult::Satisfiable => format!("sat {}", cost_text(&solver.cost())),
        MaxSatResult::Unknown => "unknown".to_string(),
    };
    let model = if with_model && matches!(result, MaxSatResult::Optimal | MaxSatResult::Satisfiable)
    {
        // The first `num_vars` entries are the instance's variables; the
        // solver's own auxiliaries (relaxation and cardinality literals)
        // follow and are not part of the answer.
        solver.best_model().map(|vals| {
            let mut line = String::from("v");
            for (i, v) in vals.iter().take(num_vars).enumerate() {
                let lit = if v.is_true() {
                    i as i64 + 1
                } else {
                    -(i as i64 + 1)
                };
                let _ = write!(line, " {lit}");
            }
            line
        })
    } else {
        None
    };
    Ok(MaxSatOutcome { verdict, model })
}

/// Solve the WCNF file at `path`.
///
/// # Errors
///
/// When the file cannot be opened or `solve_wcnf` fails.
pub fn solve_wcnf_file(path: &Path, with_model: bool) -> Result<MaxSatOutcome, String> {
    let file = File::open(path).map_err(|e| format!("Failed to open file: {e}"))?;
    solve_wcnf(file, with_model)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two unit soft clauses that contradict each other and no hard clause:
    /// every model falsifies exactly one, so the optimum is the cheaper
    /// weight (1, by making `x1` true).
    #[test]
    fn optimum_is_the_cheaper_contradiction() {
        let wcnf = "p wcnf 1 2 16\n1 -1 0\n2 1 0\n";
        let out = solve_wcnf(wcnf.as_bytes(), true).expect("solves");
        assert_eq!(out.verdict, "optimal 1");
        assert_eq!(out.model.as_deref(), Some("v 1"));
    }

    /// A hard clause makes the expensive soft clause unsatisfiable: the
    /// cost is that soft clause's weight, and it is still optimal.
    #[test]
    fn hard_clauses_win_over_soft_costs() {
        let wcnf = "p wcnf 1 3 16\n16 -1 0\n1 1 0\n2 -1 0\n";
        let out = solve_wcnf(wcnf.as_bytes(), true).expect("solves");
        assert_eq!(out.verdict, "optimal 1");
        assert_eq!(out.model.as_deref(), Some("v -1"));
    }

    #[test]
    fn unsatisfiable_hard_clauses_are_unsat() {
        let wcnf = "p wcnf 1 3 16\n16 1 0\n16 -1 0\n1 1 0\n";
        let out = solve_wcnf(wcnf.as_bytes(), false).expect("solves");
        assert_eq!(out.verdict, "unsat");
        assert!(out.model.is_none());
    }
}
