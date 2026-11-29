# 0020 – Every member builds alone, and the solver as a dependency is `std` + `nlsat`

**Date:** 2026-11-29 · **Status:** accepted · **Amends:** [0009](0009-workspace-shape.md)

## Context

Decision 0009 made the TLA+ front end, the wasm `cdylib` and the bench
harnesses "built on request", which is to say with `-p`. Cargo's resolver
builds a package selected with `-p` on its own: the package gets the
features its own dependency declarations ask for, and nothing else. The
workspace recipes build `--workspace --all-features`, where every member's
request is unified onto the same library crates, so no gate saw what a
member resolved by itself. Three declarations asked for too little:

- the heaplet crate inherited the solver, the term language and the clock
  with no features at all, and its own `rustc-hash` without `std`: built
  alone it did not compile, and would have resolved the `std` crate against
  the `no_std` solver on the frozen clock;
- a fuzz scaffold under the wasm crate was in neither the members nor the
  exclude list nor its own workspace, so cargo refused to read its manifest;
- the TLA+ binary the README documents to build with `-p` asked the solver
  for `std` alone: without `nlsat` the honesty gate answers `unknown` for
  nonlinear atoms, so the documented command produced a different solver
  from the one the workspace build makes.

The `[workspace.dependencies]` entry for the solver cannot carry the two
features for everyone: a workspace dependency's features are additive with
a member's, so a member cannot opt out, and the `no_std` roots must.

## Decision

1. **Every member builds alone.** `cargo check -p <member>` exits 0 for
   every member. `just member-check` is the gate and `just verify` runs
   it; it is the one recipe that resolves each package on its own.
2. **The solver as shipped is `std` + `nlsat`.** A member that depends on
   `nixie-solver` and runs on a host states both features in its own
   manifest. The roots of the `no_std` configuration – the meta-crate
   without its default features, and the smoke binary `just verify` runs –
   state neither, and are the named exceptions. A consumer that wants less
   than the shipped set says so where it declares the dependency, with its
   reason.
3. **The features are read back, not assumed.** The gate asserts, for each
   direct consumer, the features `cargo tree -e features -i nixie-solver`
   reports for the consumer's own resolution. A member that resolves the
   solver without the shipped set fails the gate.
4. **A fuzz harness stands in its own workspace.** cargo-fuzz needs a
   nightly toolchain, so a fuzz crate is never a member: it declares an
   empty `[workspace]` table, as the root `fuzz/` crate does. A fuzz
   target's input reaches a Rust API; a binding that needs a JavaScript
   host is fuzzed through the solver behind it.

## Consequences

- `member-check` compiles the library crates once more per distinct feature
  set the members resolve – the cost the same-package-set rule of the
  engineering page was written to avoid. It runs last in `verify`, and its
  artifacts are reused by the next run.
- A member that cannot build alone is found by the gate, not by a user.
- A new consumer of the solver states its request in its manifest; a
  reviewer sees it there, and the gate holds it.
- ADR 0009's consequence stands: a bare build produces the `nixie` binary
  and the libraries it is made of. What a bare build no longer promises is
  that a member's own `-p` build matches it: the gate does.
