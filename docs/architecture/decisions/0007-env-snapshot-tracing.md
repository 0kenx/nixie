# 0007 – The environment is read once; libraries write to no stream

**Date:** 2026-11-28 · **Status:** accepted

## Context

Library behaviour was configured through the process environment at 329
sites (225 `NIXIE_*` names), and the library crates wrote to stdout at 157
sites and stderr at 275. The uncached form had a measured cost – ~108 M
`getenv` calls on one instance, two thirds of the run's cycles
(`nixie-sat/src/env_flags.rs`) – and the writes had a measured risk: a
library `println!` interleaves with the SMT-LIB response on stdout, and
there is no sink for either stream in a browser.

## Decision

- `nixie_core::env` is the one environment-parsing entry point: a snapshot
  of the whole environment captured on the first lookup and served from a
  map (`env::get`/`get_os`/`is_set`). No call site performs a `getenv`
  (issue #55); `just env-gate` fails on one, and `docs/ENVIRONMENT.md` lists
  every variable with its kind and the file that reads it, generated from
  the call sites. The QF_BV dispatch gate is a per-solver config field
  (`SolverConfig::bv_dispatch_unified`) whose default follows the knob.
- Diagnostics are `tracing` events; the binary picks the subscriber and the
  level, so a probe costs an `enabled` check and evaluates nothing when off
  (issue #56). `#![deny(clippy::print_stdout, clippy::print_stderr)]` in each
  library crate's root; the `NIXIE_*_TRACE` flags no longer exist. Stats
  dumps are `Display` impls.

## Consequences

- A variable set after the first read is not seen: set knobs before the
  first solve. Every test that sets one does so first.
- Without an operating system every knob reads unset and every gated path
  takes its off branch – the same on `wasm32-unknown-unknown`, where there
  is no environment either.
- The typed `Config`/`SolverConfig` structs are the library's interface;
  the variables are the user's. The remaining 210 variables are experiment
  switches and diagnostics, listed, not designed away.
