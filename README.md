# Nixie

A satisfiability-modulo-theories (SMT) solver written in pure Rust: every
library crate has no C, C++ or Fortran dependency, no FFI and no linked
solver, and [`nixie/tests/front_page.rs`](nixie/tests/front_page.rs) holds
this page to that. The C the workspace does compile is named: the
allocators of its two binaries and of the examples that measure against
them (mimalloc), and the `nixie` binary's profiling feature (pprof).
Around the CDCL(T) core sit a MaxSAT stack, a CHC/PDR model checker, a
separation-logic API, a WebAssembly binding and a TLA+ front end.

## Build

```sh
cargo build --release                          # the solver: target/release/nixie
cargo build --release -p nixie-tla-check       # the TLA+ model checker: target/release/nixie-tla
cargo build --release -p nixie-tla-check --features server   # ... with `nixie-tla server` (Apalache's gRPC command executor)
just wasm                                     # the WebAssembly package (wasm-pack)
just test                                     # the test suite, from a nextest archive
just verify                                   # build, clippy, fmt, docs, the gates, no_std and wasm checks
```

A bare `cargo build` builds the library
stack, the meta-crate and the `nixie` binary; the solver's client crates,
the front end, the wasm `cdylib` and the tooling are built on request.
`Cargo.lock` is committed. There is no CI configuration:
the merge gate is `just verify` and `just test`, run locally. Some
soundness pins read two gitignored corpora; [`agent/memory/guides/corpora.md`](agent/memory/guides/corpora.md)
says how to fetch them and what a fresh clone runs without them.

The development shell is the Nix flake (`direnv allow` once, or
`nix develop`). In it `cargo` is a shim that leases one of two shared
build slots for a build, so every checkout of this repository – the main
one and its worktrees – compiles into the same build directories and links
the final artifacts into its own `./target`; `just cargo-slots` shows who
holds a slot and who waits. A waiting build prints
`cargo-slot: waiting for a build slot`; exit status 75 means the queue
refused the build, not that it failed. Tests run from a nextest archive
(`just test`, `just t <package> [filter]`), which gives the slot back
before the tests run, and the shim refuses a bare `cargo test`. The rules
are [`spec/system/engineering.md`](spec/system/engineering.md) §1.8
([ADR 0033](spec/ADRs/0033-shared-build-slots.md)); the runbook is
[`agent/memory/guides/build-slots.md`](agent/memory/guides/build-slots.md).

An integer that overflows is a panic in every build: `release` carries
`overflow-checks`, with it every profile that inherits `release`, and only
the competition binaries are built without them (the `competition` profile,
[ADR 0032](spec/ADRs/0032-overflow-is-a-panic-in-every-build.md)). The check
is a property of the build, not of the source: a workspace that depends on
these crates resolves its own profiles, and keeps the guarantee only by
stating `overflow-checks = true` in its optimized profile.

## Use it

```sh
nixie problem.smt2            # SMT-LIB responses on stdout
nixie --dimacs problem.cnf    # DIMACS
nixie --maxsat problem.wcnf   # MaxSAT
nixie --certified-mode …      # sat/unsat only after an independent check
```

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

The guide to start with is
[`agent/memory/guides/getting-started.md`](agent/memory/guides/getting-started.md).

## The documentation

The documentation has two halves, split by kind
([ADR 0014](spec/ADRs/0014-documentation-split.md)).

**[`spec/`](spec/README.md) is normative.** It states what the system
shall do and how a contribution shall be made, and never what the tree
currently is. [`spec/system/`](spec/system/README.md) specifies the
architecture, each layer of the library, the products, and the rules for
configuration, verification, measurement and engineering;
[`spec/ADRs/`](spec/ADRs/README.md) records why the requirements are what
they are.

**[`agent/memory/`](agent/README.md) is transient state.** It describes the
tree as it is: [`guides/`](agent/memory/guides/) to using and working on
it, [`handoffs/`](agent/memory/handoffs/) between sessions,
[`studies/`](agent/memory/studies/) with their measurements, including the
negative results, and the [`soundness record`](agent/memory/soundness-record.md)
with a row per wrong answer ever found. A page there is expected to go
stale; a page under `spec/` is not.

## The crates

| Crate | Role |
|---|---|
| `nixie` | the meta-crate: one dependency, every library |
| `nixie-time`, `nixie-math`, `nixie-base` | the clock behind one crate; exact arithmetic, polynomials, algebraic numbers, intervals, rigorous transcendental enclosures, finite fields; the environment snapshot, the `no_std` shims, the profiling counters and the error type every library crate needs |
| `nixie-core` | the term language: sorts, hash-consed terms, the SMT-LIB parser and printer, rewriting, tactics, e-matching, quantifier elimination, model values |
| `nixie-sat` | the CDCL SAT core, its preprocessing and in-processing, DIMACS, proof tracers |
| `nixie-nlsat` | nonlinear real arithmetic by cell decomposition |
| `nixie-theories` | the theory solvers and the `Theory` trait: EUF, arithmetic, bit-vectors, arrays, strings, floating point, datatypes, sets, bags, sequences, finite fields, transcendentals |
| `nixie-solver` | the CDCL(T) orchestrator, theory combination, quantifiers, models, cores, the SMT-LIB `Context`, certified mode, optimization over SMT formulas |
| `nixie-proof` | proof formats, checking, interpolation |
| `nixie-opt` | MaxSAT over CNF and WCNF |
| `nixie-heap` | separation-logic heaplets as a Rust API over the solver |
| `nixie-spacer` | CHC solving and PDR model checking |
| `nixie-ml` | learned heuristics and the tactic selector |
| `nixie-cli` | the `nixie` binary; its other front doors (LSP, REST server, dashboard, SMT-COMP report, tactic selection) are features |
| `nixie-wasm` | the WebAssembly binding |
| `nixie-tla-syntax`, `nixie-tla`, `nixie-tla-explicit`, `nixie-tla-check` | the TLA+ front end and the `nixie-tla` model checker |
| `nixie-smtcomp`, `nixie-testcorpus`, `bench/*` | competition entry tooling, the one test-input loader, the benchmark harnesses |

The generated table with every member, its dependencies and what a bare
build builds is [`spec/system/architecture.md`](spec/system/architecture.md).

## References

- [OxiZ](https://github.com/cool-japan/oxiz) – upstream this fork detached from
- [Z3](https://github.com/Z3Prover/z3) – CDCL(T) architecture, theory solvers, quantifiers, NLSAT, Spacer, proofs
- [CaDiCaL](https://github.com/arminbiere/cadical), [Kissat](https://github.com/arminbiere/kissat) – the SAT core
- [Apalache](https://github.com/informalsystems/apalache) – the TLA+ front end's semantics

These are read as specifications and as sources of ported algorithms; no
third-party binary or library is linked.

## License

[Apache-2.0](LICENSE). The copyright notices of references are retained in
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md).
