//! Answer one SMT-LIB script under a search limit and print the solver's statistics.
//!
//! `cargo build --release -p nixie-solver --example qprobe && \
//!  target/release/examples/qprobe query.smt2 [timeout-ms=N] [decisions=N] [conflicts=N]`
//!
//! Unlike the CLI, the limit here is cooperative, so a run cut short still
//! reports where the search stopped (`decisions`, `conflicts`, `propagations`,
//! `restarts`, …) on stderr.
use nixie_solver::Context;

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
    let mut args = std::env::args().skip(1);
    let path = args.next().unwrap_or_else(|| {
        eprintln!("usage: qprobe <script.smt2> [timeout-ms=N] [decisions=N] [conflicts=N]");
        std::process::exit(2);
    });
    let mut ctx = Context::new();
    for arg in args {
        let (key, value) = arg.split_once('=').unwrap_or_else(|| {
            eprintln!("bad option {arg}: expected key=value");
            std::process::exit(2);
        });
        match key {
            "timeout-ms" => ctx.set_timeout_ms(value.parse().expect("timeout-ms")),
            "decisions" => ctx.set_max_decisions(value.parse().expect("decisions")),
            "conflicts" => ctx.set_max_conflicts(value.parse().expect("conflicts")),
            _ => {
                eprintln!("unknown option {key}");
                std::process::exit(2);
            }
        }
    }
    let script = std::fs::read_to_string(&path).unwrap_or_else(|e| {
        eprintln!("cannot read {path}: {e}");
        std::process::exit(2);
    });
    let t = nixie_time::Instant::now();
    for line in ctx
        .execute_script(&script)
        .unwrap_or_else(|e| panic!("executes {path}: {e:?}"))
    {
        println!("{line}");
    }
    eprintln!("{:?}: {:?}", t.elapsed(), ctx.solver_statistics());
    eprintln!("sat: {:?}", ctx.stats());
}
