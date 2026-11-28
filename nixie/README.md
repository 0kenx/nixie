# nixie

The meta-crate: one dependency that brings in Nixie's library stack – the
term language, the SAT core, the theory solvers, the CDCL(T) orchestrator,
and, by feature, nonlinear arithmetic, MaxSAT, the CHC engine and proof
logging. It contains no solver code of its own beyond the `easy` module.

- Specification: [`spec/system/architecture.md`](../spec/system/architecture.md)
  (the stack and its layers), [`spec/system/solver.md`](../spec/system/solver.md)
  (the API's contract).
- Guide: [`agent/memory/guides/getting-started.md`](../agent/memory/guides/getting-started.md).

## Use

```toml
[dependencies]
nixie = "0.3"                                          # std + nlsat
nixie = { version = "0.3", default-features = false }  # no_std + alloc
nixie = { version = "0.3", features = ["optimization", "spacer"] }
```

| Feature | Default | Adds |
|---|---|---|
| `std` | yes | the operating system: environment, clock, files, threads, proof logging |
| `nlsat` | yes | nonlinear real arithmetic by cell decomposition (implies `std`) |
| `optimization` | | `nixie-opt`, the MaxSAT stack (implies `std`); optimization over SMT formulas is always there, in `nixie_solver::optimization` |
| `spacer` | | `nixie-spacer`, the CHC/PDR engine (implies `std`) |
| `standard`, `full` | | `nlsat` + `optimization`, and `spacer` for `full` |

The core solver (`Solver`, `TermManager`) is not behind a feature.

```rust
use nixie::{Solver, SolverResult, TermManager};
use num_bigint::BigInt;

let mut solver = Solver::new();
solver.set_logic("QF_LIA");
let mut tm = TermManager::new();

let x = tm.mk_var("x", tm.sorts.int_sort);
let y = tm.mk_var("y", tm.sorts.int_sort);
let sum = tm.mk_add([x, y]);
let eq = tm.mk_eq(sum, tm.mk_int(BigInt::from(10)));
let gt = tm.mk_gt(x, tm.mk_int(5));

solver.assert(eq, &mut tm);
solver.assert(gt, &mut tm);

assert_eq!(solver.check(&mut tm), SolverResult::Sat);
```

`nixie::core`, `nixie::math`, `nixie::sat`, `nixie::solver`,
`nixie::theories` (and `nixie::nlsat`, `nixie::opt`, `nixie::spacer`,
`nixie::proof` under their features) are the member crates, re-exported;
`nixie::easy::EasySolver` is the one-liner builder for small goals.

## Build

Part of the workspace; `cargo build -p nixie` or a bare `cargo build` (the
meta-crate is a default member).

## License

Apache-2.0.
