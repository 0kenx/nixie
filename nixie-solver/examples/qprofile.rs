//! Time one SMT-LIB script's checks and print the solver's statistics.
//!
//! `cargo build --release -p nixie-solver --example qprofile && \
//!  target/release/examples/qprofile query.smt2`
//!
//! Reads a script (a dumped `NIXIE_TLA_DUMP_QUERY` file, a reproducer),
//! answers each `check-sat` on stdout, and on stderr gives the wall-clock
//! time and the solver's statistics (`decisions`, `conflicts`,
//! `theory_propagations`, …) – which layer a slow query spends its time
//! in. The solver's diagnostic environment variables
//! (`NIXIE_SET_REDUCTION_SUMMARY`, `NIXIE_DUMP_CNF`, …) apply as usual.
fn main() {
    let path = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: qprofile <script.smt2>");
        std::process::exit(2);
    });
    let script = std::fs::read_to_string(&path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        std::process::exit(2);
    });
    let t = std::time::Instant::now();
    let mut ctx = nixie_solver::Context::new();
    for line in ctx
        .execute_script(&script)
        .unwrap_or_else(|e| panic!("executes {path}: {e:?}"))
    {
        println!("{line}");
    }
    eprintln!("{:?}: {:?}", t.elapsed(), ctx.solver_statistics());
}
