//! `nixie --maxsat FILE.wcnf`: weighted MaxSAT through `nixie-opt`.
//!
//! This is the shipped MaxSAT path (issue #66): the CLI reads a WCNF
//! instance, hands it to `nixie_opt::maxsat::MaxSatSolver` – the RC2
//! core-guided engine by default (issue #175) – and prints the SMT-LIB-shaped verdict plus the
//! optimum. Hard clauses that are unsatisfiable give `unsat`; otherwise
//! `optimal <cost>` when optimality is proven and `sat <cost>` when a
//! model of that cost was found without the proof; `unknown` when the
//! solver gave up. With a model requested, a `v …` line follows as DIMACS
//! writes it.

use nixie_opt::{MaxSatAlgorithm, MaxSatConfig, MaxSatResult, MaxSatSolver, Weight};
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
#[cfg(test)]
pub fn solve_wcnf(reader: impl Read, with_model: bool) -> Result<MaxSatOutcome, String> {
    solve_wcnf_with(reader, with_model, config_from_env(None))
}

/// The solver configuration: the defaults, a deadline, and the measurement
/// switches read from the environment –
///
/// * `NIXIE_SAT_SEED=<u64>` – the SAT core's seed (seed replication; the
///   core's own knob row, read by its rule);
/// * `NIXIE_MAXSAT_ALGO=legacy` – the exact cardinality search the RC2
///   engine replaced (paired comparisons inside one binary);
/// * `NIXIE_MAXSAT_NO_STRATIFY`, `NIXIE_MAXSAT_NO_HARDEN`,
///   `NIXIE_MAXSAT_NO_MINIMIZE`, `NIXIE_MAXSAT_NO_EXHAUST`, `NIXIE_MAXSAT_NO_AM1`,
///   `NIXIE_MAXSAT_NO_WCE`, `NIXIE_MAXSAT_NO_GROUPS` (one selector per soft
///   clause, not per distinct one),
///   `NIXIE_MAXSAT_TRIM=<n>`, `NIXIE_MAXSAT_INITIAL_BUDGET=<conflicts>`
///   (0: no initial model) – each RC2 refinement on its own;
/// * `NIXIE_MAXSAT_LSU_AFTER=<conflicts>` – core-boosted linear search
///   after that many conflicts (off by default);
/// * `NIXIE_MAXSAT_MINIMIZE_BUDGET=<conflicts>` – one minimization probe's
///   conflict budget;
/// * `NIXIE_MAXSAT_VERIFY_CORES=1` – re-check every core with a fresh solver;
/// * `NIXIE_MAXSAT_STATS=1` – the solver's counters on stderr (`c maxsat …`).
#[must_use]
pub fn config_from_env(deadline: Option<std::time::Instant>) -> MaxSatConfig {
    let on = |name: &str| std::env::var_os(name).is_some_and(|v| v != "0");
    let mut config = MaxSatConfig {
        deadline,
        ..MaxSatConfig::default()
    };
    // The seed is the SAT core's row (`NIXIE_SAT_SEED`), read by its one
    // rule; the engines take it as the typed `sat_seed`.
    if let Some(seed) = nixie_sat::SatKnobs::from_env().rng_seed {
        config.sat_seed = Some(seed);
    }
    if std::env::var("NIXIE_MAXSAT_ALGO").is_ok_and(|v| v == "legacy") {
        config.algorithm = MaxSatAlgorithm::FuMalik;
    }
    config.stratified &= !on("NIXIE_MAXSAT_NO_STRATIFY");
    config.core_minimization &= !on("NIXIE_MAXSAT_NO_MINIMIZE");
    config.rc2.harden &= !on("NIXIE_MAXSAT_NO_HARDEN");
    config.rc2.exhaust &= !on("NIXIE_MAXSAT_NO_EXHAUST");
    config.rc2.am1 &= !on("NIXIE_MAXSAT_NO_AM1");
    config.rc2.wce &= !on("NIXIE_MAXSAT_NO_WCE");
    config.rc2.group_softs &= !on("NIXIE_MAXSAT_NO_GROUPS");
    if let Ok(after) = std::env::var("NIXIE_MAXSAT_LSU_AFTER")
        && let Ok(after) = after.trim().parse::<u64>()
    {
        config.rc2.lsu_after = Some(after);
    }
    if let Ok(budget) = std::env::var("NIXIE_MAXSAT_MINIMIZE_BUDGET")
        && let Ok(budget) = budget.trim().parse::<u64>()
    {
        config.rc2.minimize_budget = budget;
    }
    config.rc2.verify_cores |= on("NIXIE_MAXSAT_VERIFY_CORES");
    if let Ok(budget) = std::env::var("NIXIE_MAXSAT_INITIAL_BUDGET")
        && let Ok(budget) = budget.trim().parse::<u64>()
    {
        config.rc2.initial_model_budget = budget;
    }
    if let Ok(trim) = std::env::var("NIXIE_MAXSAT_TRIM")
        && let Ok(trim) = trim.trim().parse::<u32>()
    {
        config.rc2.trim = trim;
    }
    config
}

/// Solve the WCNF instance read from `reader` under `config`.
///
/// # Errors
///
/// As [`solve_wcnf`].
pub fn solve_wcnf_with(
    reader: impl Read,
    with_model: bool,
    config: MaxSatConfig,
) -> Result<MaxSatOutcome, String> {
    let instance =
        nixie_opt::WcnfInstance::parse(reader).map_err(|e| format!("WCNF parse error: {e}"))?;
    let num_vars = instance.num_vars as usize;
    let mut solver = MaxSatSolver::with_config(config);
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
    if std::env::var_os("NIXIE_MAXSAT_STATS").is_some() {
        let st = solver.stats();
        eprintln!(
            "c maxsat sat_calls={} conflicts={} cores={} core_lits={} min_removed={} \
             hardened={} exhausted={} am1s={} am1_selectors={} selectors={} \
             lsu_started={} lsu_clauses={} lsu_models={}",
            st.sat_calls,
            st.sat_conflicts,
            st.cores_extracted,
            st.total_core_size,
            st.core_min_lits_removed,
            st.hardened,
            st.exhausted,
            st.am1s,
            st.am1_selectors,
            st.relax_vars_added,
            st.lsu_started,
            st.lsu_clauses,
            st.lsu_models
        );
    }
    let verdict = match result {
        MaxSatResult::Unsatisfiable => "unsat".to_string(),
        MaxSatResult::Optimal => format!("optimal {}", cost_text(&solver.cost())),
        // The model's own cost; `cost()` is the proven lower bound.
        MaxSatResult::Satisfiable => format!("sat {}", cost_text(solver.upper_bound())),
        MaxSatResult::Unknown => "unknown".to_string(),
    };
    let model = if with_model && matches!(result, MaxSatResult::Optimal | MaxSatResult::Satisfiable)
    {
        // The first `num_vars` entries are the instance's variables; the
        // solver's own auxiliaries (relaxation and cardinality literals)
        // follow and are not part of the answer.
        solver.best_model().map(|vals| {
            let mut line = String::from("v");
            // A declared variable no clause names may be missing from the
            // model; it is free, and printed false.
            for i in 0..num_vars {
                let v = vals.get(i).copied().unwrap_or(nixie_sat::LBool::False);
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
pub fn solve_wcnf_file(
    path: &Path,
    with_model: bool,
    timeout_secs: u64,
) -> Result<MaxSatOutcome, String> {
    let file = File::open(path).map_err(|e| format!("Failed to open file: {e}"))?;
    // The timeout supervisor (`main.rs`) kills the run at `--timeout`; the
    // solver stops a little earlier so the best model found is still
    // printed as `sat <cost>` (10 % of the limit, between 0.5 s and 3 s:
    // the engine stops within one SAT call of its deadline).
    let deadline = (timeout_secs > 0)
        .then(|| {
            let limit = std::time::Duration::from_secs(timeout_secs);
            let margin = limit.mul_f64(0.1).clamp(
                std::time::Duration::from_millis(500),
                std::time::Duration::from_secs(3),
            );
            std::time::Instant::now().checked_add(limit.saturating_sub(margin))
        })
        .flatten();
    let mut config = config_from_env(deadline);
    if let Some(d) = deadline {
        // The SAT core reads the clock once per 256 search steps; a timer
        // raising its interrupt flag stops it at the next step (the DIMACS
        // path's arrangement, `processor.rs`).
        let flag = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let timer = std::sync::Arc::clone(&flag);
        std::thread::spawn(move || {
            std::thread::sleep(d.saturating_duration_since(std::time::Instant::now()));
            timer.store(true, std::sync::atomic::Ordering::Relaxed);
        });
        config.interrupt = Some(flag);
    }
    solve_wcnf_with(file, with_model, config)
}

#[cfg(test)]
mod tests;
