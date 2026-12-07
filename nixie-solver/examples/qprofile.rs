//! Time one SMT-LIB script's checks and print the solver's statistics.
//!
//! `cargo build --release -p nixie-solver --example qprofile && \
//!  target/release/examples/qprofile query.smt2`
//!
//! Reads a script (a dumped `NIXIE_TLA_DUMP_QUERY` file, a reproducer),
//! answers each `check-sat` on stdout, and on stderr gives the wall-clock
//! time and the solver's statistics (`decisions`, `conflicts`,
//! `theory_propagations`, …) – which layer a slow query spends its time
//! in. The solver's diagnostics apply as usual: the `tracing` targets through
//! `RUST_LOG` (`nixie_solver::sets=debug,nixie_solver::model=debug` for a
//! set reduction's survey and the model builder's readings), the dump
//! paths through their `NIXIE_*` variables (`NIXIE_DUMP_CNF`, …).
fn main() {
    if let Ok(directives) = std::env::var("RUST_LOG")
        && !directives.trim().is_empty()
    {
        let subscriber = tracing_subscriber::FmtSubscriber::builder()
            .with_writer(std::io::stderr)
            .with_ansi(false)
            .with_env_filter(tracing_subscriber::EnvFilter::new(directives))
            .finish();
        let _ = tracing::subscriber::set_global_default(subscriber);
    }
    let path = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: qprofile <script.smt2>");
        std::process::exit(2);
    });
    let script = std::fs::read_to_string(&path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        std::process::exit(2);
    });
    let t = nixie_time::Instant::now();
    let mut ctx = nixie_solver::Context::new();
    for line in ctx
        .execute_script(&script)
        .unwrap_or_else(|e| panic!("executes {path}: {e:?}"))
    {
        println!("{line}");
    }
    eprintln!("{:?}: {:?}", t.elapsed(), ctx.solver_statistics());
}
