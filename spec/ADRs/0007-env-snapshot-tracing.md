# 0007 – The environment is read once; libraries write to no stream

**Date:** 2026-11-28 · **Status:** accepted

## Context

Library behaviour was configured through the process environment at many
sites, and the library crates wrote to stdout and stderr at many more. The
uncached reads had a measured cost – the large majority of a run's cycles
on one instance – and the writes had a measured risk: a library write
interleaves with the SMT-LIB response on stdout, and there is no sink for
either stream in a browser.

## Decision

1. `nixie_core::env` is the one environment-parsing entry point: a snapshot
   of the whole environment captured on the first lookup and served from a
   map. No call site performs a `getenv`; the `env-gate` recipe fails on
   one, and the registry of variables is generated from the call sites.
2. Diagnostics are `tracing` events; the binary picks the subscriber and
   the level, so a probe costs an `enabled` check and evaluates nothing
   when off. Every library crate's root denies `print_stdout` and
   `print_stderr`; statistics dumps are `Display` impls.
3. A behaviour a caller sets in code is a typed field of the configuration;
   an environment variable that selects it remains an experiment switch,
   and the field's default follows the knob.

## Consequences

- A variable set after the first read is not seen: knobs are set before the
  first solve.
- Without an operating system every knob reads unset and every gated path
  takes its off branch, the same branch on `wasm32-unknown-unknown`.
- The typed configuration structs are the library's interface; the
  variables are the user's, listed, and not designed away while they are
  under measurement.
