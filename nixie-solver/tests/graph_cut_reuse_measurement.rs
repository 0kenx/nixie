//! Diagnostic (issue #107): the cut verifications' reuse rate on an
//! instance given by `NIXIE_GRAPH_INSTANCE` – how many `Cut` checks ran,
//! how many statement edges they scanned, how many crossing edges they
//! found, and how many distinct cut geometries (statement, closed set) the
//! checks met against how many reuses – the numbers a cache of a cut's
//! crossing edges would be decided on.  A measurement, not a pin: it is
//! ignored unless the variable names a file.

use nixie_solver::Context;
use nixie_theories::graph::{cut_reuse_counts, reset_cut_reuse_counts};

#[test]
#[ignore = "a measurement: NIXIE_GRAPH_INSTANCE=<file> runs it"]
fn cut_verification_reuse_on_an_instance() {
    let Some(path) = std::env::var_os("NIXIE_GRAPH_INSTANCE") else {
        eprintln!("NIXIE_GRAPH_INSTANCE not set; nothing to measure");
        return;
    };
    let script = std::fs::read_to_string(&path).expect("the instance reads");
    let mut ctx = Context::new();
    reset_cut_reuse_counts();
    let start = nixie_time::Instant::now();
    let out = ctx
        .execute_script(&script)
        .unwrap_or_else(|e| panic!("script {path:?}: {e}"));
    let elapsed = start.elapsed();
    let (checks, edge_tests, crossings, geometries, reuses) = cut_reuse_counts();
    let verdict = out
        .iter()
        .rev()
        .find(|l| matches!(l.trim(), "sat" | "unsat" | "unknown"))
        .map(String::as_str)
        .unwrap_or("<no verdict>");
    println!(
        "{}: {verdict} in {:.2?}; cut checks {checks}, edges scanned {edge_tests} \
         ({:.1} per check), crossing edges found {crossings} ({:.1} per check), \
         distinct geometries {geometries}, reuses {reuses} ({:.1}% of the checks)",
        std::path::Path::new(&path)
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default(),
        elapsed,
        edge_tests as f64 / checks.max(1) as f64,
        crossings as f64 / checks.max(1) as f64,
        100.0 * reuses as f64 / checks.max(1) as f64
    );
}
