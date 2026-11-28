# 0001 – `nixie-time`: the clock behind one crate

**Date:** 2026-10 (recorded 2026-11-28) · **Status:** accepted

## Context

`std::time::Instant::now()` aborts the process on `wasm32-unknown-unknown`:
the target has no clock and the standard library's implementation is a hard
`unreachable`. Under the release profile's `panic = "abort"` the abort is a
trap that leaves a `Solver` mid-call borrowed, so every later call on it
fails. The solver reads the clock on its main `check-sat` path, not only
when a timeout is set. The same code has to run natively, where the clock
is real and `std::time::Instant` is the right type, and in the `no_std`
configuration, where there is no clock at all.

## Decision

One crate, below every other one, exports the clock.

1. On every target with a clock, its `Instant` and `SystemTime` are
   re-exports of the `std` types; a compile-time assertion in each native
   crate proves it.
2. On `wasm32-unknown-unknown`, and in every build without `std`, they are
   frozen stand-ins: `now()` reads `0`, `elapsed()` is `Duration::ZERO`.
3. Every library crate reads the clock through the crate; the
   `clock-gate` recipe fails on a `std::time` read in any of them.

## Consequences

- A wall-clock limit cannot fire on the frozen clock. A caller there bounds
  the search with a conflict or decision budget or terminates the worker.
- A new library crate gains the dependency by convention; the gate is the
  enforcement, not the type system.
- The layering beneath `nixie-core` is changed only with the whole stack
  rebuilt, so `nixie-time`'s scope stays the clock and nothing else.
