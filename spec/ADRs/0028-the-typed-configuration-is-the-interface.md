# 0028 – A construction from a typed configuration reads no environment; the reads below it only shrink

**Date:** 2026-11-29 · **Status:** accepted · **Amends:** [0007](0007-env-snapshot-tracing.md) · **Amended by:** [0030](0030-theory-passes-live-with-their-theory.md), [0031](0031-knobs-are-table-rows-traces-are-targets.md)

## Context

Decision 0007 made the typed `Config` structs the library's interface and
the variables the user's, and listed the remaining variables as experiment
switches and diagnostics rather than designing them away. The snapshot made
the reads cheap and the process consistent; it did not make them
configuration. The snapshot is process-wide, so two `Solver`s in one process
shared every knob; the knobs reached into the constructor – `Solver::new()`
read three of them while building the SAT configuration – so
`SolverConfig::default()` was a function of the environment, and a `Config`
value could not say "no in-processing" for one instance and "yes" for
another except by overwriting fields after construction. The performance
half of the finding was already closed: of the uncached reads it counted,
none remains in the library crates.

## Decision

1. **A construction from a typed configuration reads no environment.**
   `Solver::new()` is `with_config(SolverConfig::default())`, the typed
   default; the three knobs the constructor read are typed fields
   (`enable_inprocessing`, `inprocessing_interval`, `focused_vmtf`).
2. **`SolverConfig::from_env()` is the one environment read at a solver's
   construction**: the typed default with the overrides of the typed knobs.
   `Context::new()`, the user's SMT-LIB solver, builds with it; a library's
   own constructions take the typed default.
3. **The registry classifies every variable into three lists**: typed (a
   field's override, read in `from_env`), diagnostic (a trace, a statistics
   dump, a debug or verbose switch, a probe) and experiment switch (the
   remainder). An experiment switch is deleted with its arm or moved behind
   a Cargo feature when its study ends, and becomes a typed field when its
   measured effect is kept.
4. **The reads below the configuration only shrink.** `scripts/env_sites.py`
   (`just config-gate`) counts the `env::get` call sites below the typed
   configuration per crate and fails when a crate's count rises above its
   recorded ceiling. A new knob is a field read in `from_env`. (Decision
   0031 makes the field a row of a declared table, read by the table's one
   `from_env`, and the ratchet counts what is outside a table.)

## Consequences

- Two solvers in one process run with different in-processing settings and
  no environment change; a portfolio, a pool or a server configures a
  member without configuring the process.
- A benchmark A/B through `Context` and one through `SolverConfig` have the
  same contract for the typed knobs: both end in the same fields.
- The backlog is a number per crate that can only fall; the registry names
  which list each variable is in, so a reader knows what a knob is for.
