# nixie-smtcomp

The SMT-COMP entry tooling: the benchmark loader (`Loader`, `LoaderConfig`,
the SV-COMP reader), logic detection (`detect_logic`, `detect_theory_bits`),
the runner with memory and time limits and parallel execution
(`ParallelRunner`, `MemoryLimiter`), resumption of an interrupted run, the
virtual-best solver, filtering and sampling, the model verifier
(`ModelVerifier`), the result reporter and the statistics, the submission
packager, and the reports (HTML, PDF, plots, the regression tracker, the CI
integration, the live dashboard and its WebSocket).

- Specification: [`spec/system/tooling.md`](../spec/system/tooling.md) §2.

```rust
use nixie_smtcomp::{Loader, LoaderConfig, Reporter, Runner};
use std::time::Duration;

let config = LoaderConfig::new("/path/to/benchmarks").with_logics(vec!["QF_LIA".to_string()]).with_max_files(100);
let loader = Loader::new(config);
let benchmarks = loader.discover().expect("Failed to discover benchmarks");

let runner = Runner::with_timeout(Duration::from_secs(60));
let results = runner.run_from_meta(&benchmarks, &loader);

let reporter = Reporter::text();
let report = reporter.to_string(&results).expect("Failed to generate report");
```

A comparison this crate makes uses the honest comparator: an `unknown` from
either solver never counts as an agreement, and every `sat` is re-checked
against the benchmark. The crate is a feature (`bench`) of the CLI and is
built by `cargo build -p nixie-smtcomp`.

## License

Apache-2.0.
