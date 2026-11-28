# 0001 – `nixie-time`: the clock behind one crate

**Date:** 2026-10 (recorded 2026-11-28) · **Status:** accepted

## Context

`std::time::Instant::now()` aborts the process on `wasm32-unknown-unknown`:
the target has no clock, and the standard library's implementation is a hard
`unreachable`. With the wasm release profile's `panic = "abort"` the abort
is a trap that leaves the `Solver` borrowed, so every later call fails with
"recursive use of an object detected". Nixie reads the clock on its main
`check-sat` path, so before this crate existed every `check-sat` with an
assertion aborted the wasm instance.

Meanwhile the same code has to run natively, where the clock is real and
`std::time::Instant` is the right type, and in the `no_std` configuration,
where there is no clock at all.

## Decision

One crate, below every other one, exports the clock: on every target with a
clock its `Instant`/`SystemTime` are *re-exports of the `std` types* (a
compile-time assertion proves it); on `wasm32-unknown-unknown` and in
`no_std` builds they are frozen stand-ins (`now()` reads 0, `elapsed()` is
`Duration::ZERO`). Every library crate reads the clock through it, and
`just clock-gate` fails on a `std::time` read in any of them (issue #54).

## Consequences

- `(set-option :timeout N)` cannot fire on wasm; a wasm caller bounds the
  search with `:max-conflicts` or terminates the worker. The `nixie-time`
  docs say so.
- The `const _: () = assert!(!nixie_time::IS_FROZEN)` guards in the
  native crates prove at compile time that no crate silently ended up on the
  frozen clock through a missing `std` feature forward.
- A new library crate gains a dependency on `nixie-time` by convention,
  not by type system; the gate is the enforcement.
