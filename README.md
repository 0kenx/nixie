# Nixie

A pure-Rust SMT solver. No C/C++, no FFI.

Nixie is a detached fork of [OxiZ](https://github.com/cool-japan/oxiz),
rebranded and developed independently.

## Relation to upstream

The fork does not merge from OxiZ. It tracks upstream *release by release*
as a capability migration: each OxiZ release is audited, the fixes and
features this solver lacks are ported one at a time behind this fork's own
tests, and each port is recorded in
[`docs/UPSTREAM_PORTS.md`](docs/UPSTREAM_PORTS.md) rather than in the
code. Architectural decisions are made here; where a port changes one, the
decision log under `docs/architecture/decisions/` says so. The package
metadata (`repository`, `authors`, the `@0kenx/nixie` npm scope) names this
repository; upstream's copyright stays in the source headers, `LICENSE` and
`THIRD_PARTY_NOTICES.md`.

## Build

```sh
cargo build --release                          # solver binary: target/release/nixie
cargo nextest run --workspace --all-features   # test suite
just verify                                   # build, clippy, fmt, docs, and the two
                                              # shipped configurations: no_std and
                                              # wasm32-unknown-unknown (both profiles)
```

A bare `cargo build` builds the library crates and the `nixie` binary; the
rest is built on request:

```sh
cargo build --release -p nixie-tla-check       # the TLA+ front end: target/release/nixie-tla
just wasm                                     # the wasm32 cdylib (nixie-wasm, via wasm-pack)
cargo build -p bench-regression -p bench-profile   # the bench harnesses
```

`Cargo.lock` is committed: the workspace ships binaries and measures
benchmark deltas, so a fresh clone resolves the dependency versions the
tree was verified against (issue #67).

Rust 1.88+, edition 2024.

`just test` reads two gitignored corpora (SMT-LIB, SAT Competition) for
some soundness pins; [`docs/CORPORA.md`](docs/CORPORA.md) is the one page
that says how to fetch them, and what a fresh clone can run without them.
There is no CI configuration: the merge gate is `just verify` and `just
test`, run locally before a landing.
The `NIXIE_*` environment knobs the library reads (experiment switches and
diagnostics) are listed in [`docs/ENVIRONMENT.md`](docs/ENVIRONMENT.md),
generated from the one place the environment is read.

## Crates

| Crate | Role |
|---|---|
| `nixie-core` | term language (AST, sorts, interner), SMT-LIB parser and printer, rewrite engine, tactics, e-matching, model construction, arithmetic quantifier elimination |
| `nixie-math` | exact arithmetic, polynomials, algebraic numbers |
| `nixie-sat` | CDCL SAT core |
| `nixie-nlsat` | NLSAT / CAD solver |
| `nixie-proof` | proof logging and checking (DRAT, LRAT, …) |
| `nixie-heap` | separation-logic heaplets (`emp`, points-to, `*`) as a Rust API over the solver |
| `nixie-theories` | EUF, arithmetic, BV, arrays, strings, floats, datatypes, transcendentals (δ-sat) |
| `nixie-solver` | CDCL(T) combination |
| `nixie-spacer` | CHC solving / PDR model checking |
| `nixie-opt` | MaxSAT over CNF/WCNF (`nixie --maxsat`); optimization over SMT formulas is `nixie-solver`'s `Optimizer` |
| `nixie-cli` | command-line interface; the LSP server, REST server, dashboard, SMT-COMP report and ML tactic selection are features (`--features all-fronts`) |
| `nixie-wasm` | WebAssembly build |
| `nixie-smtcomp` | SMT-COMP entry tooling |
| `nixie-ml` | learned heuristics |
| `nixie-time` | timing abstractions |
| `nixie` | meta-crate |

Deeper docs: [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md),
[`docs/BENCHMARKING.md`](docs/BENCHMARKING.md),
[`docs/TRANS.md`](docs/TRANS.md) (the transcendental theory: `exp`, `log`,
`sin`, `cos`, `atan`, `sqrt` as dReal-style δ-satisfiability – `unsat` is
exact, `delta-sat` never claims an exact model). Differential parity against
a real Z3 binary: [`bench/z3_parity`](bench/z3_parity).

## References

- [OxiZ](https://github.com/cool-japan/oxiz) – upstream this fork detached
  from
- [Z3](https://github.com/Z3Prover/z3) – CDCL(T) architecture, theory
  solvers, quantifiers, NLSAT, Spacer, proofs
- [CaDiCaL](https://github.com/arminbiere/cadical),
  [Kissat](https://github.com/arminbiere/kissat) – SAT core

These projects are used as specifications and as sources of ported code; no
third-party binaries or libraries are linked.

## License

[Apache-2.0](LICENSE). Portions derive from OxiZ (Apache-2.0) and from
CaDiCaL and Kissat (MIT); their copyright notices are retained in
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md). Those licenses are
compatible with this project's Apache-2.0 terms.
