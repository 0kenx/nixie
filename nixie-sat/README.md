# nixie-sat

The CDCL SAT solver the orchestrator drives: two-watched-literal
propagation, First-UIP conflict analysis with clause minimization, VSIDS-
style branching with phase saving, restarts, a quality-managed learned
clause database, preprocessing and in-processing, incremental solving under
assumptions, DRAT/LRAT proof logging, AllSAT, backbone, and the parallel
drivers that run independent cores. It also holds the workspace's one
DIMACS reader and writer.

- Specification: [`spec/system/sat-core.md`](../spec/system/sat-core.md).

## Use

```rust
use nixie_sat::{ConfigPreset, Lit, Solver, SolverResult};

let mut solver = Solver::new();                       // or Solver::with_config(ConfigPreset::CaDiCaL.config())
let x = solver.new_var();
let y = solver.new_var();
solver.add_clause([Lit::pos(x), Lit::pos(y)]);
solver.add_clause([Lit::neg(x), Lit::neg(y)]);
assert_eq!(solver.solve(), SolverResult::Sat);
let (result, _) = solver.solve_with_assumptions(&[Lit::neg(x)]);
assert_eq!(result, SolverResult::Sat);
```

The search core is single-threaded and deterministic for a configuration
and a seed; `parallel` and `portfolio` run independent solvers share-
nothing on top of that contract. In-processing is off in every preset
except `CaDiCaL` (ADR [0003](../spec/ADRs/0003-inprocessing-off.md)).

## DIMACS

`nixie_sat::dimacs::{DimacsCnf, QDimacsCnf, DimacsParser, DimacsWriter}`
are the one DIMACS readers and writer of the workspace; the CLI's DIMACS
commands go through them.

## Build

`cargo build -p nixie-sat`; without the `std` feature the crate builds as
`no_std` + `alloc`. The crate `#![deny(unsafe_code)]`; six audited files
opt out with a reason each (`scripts/unsafe_optouts.py`, `just unsafe-gate`),
the clause arena and the kernels that index it.

## License

Apache-2.0.
