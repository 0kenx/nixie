# Configuration

**Scope.** How a user configures the solver and how an experiment switches
a path: the typed configuration, the presets, the options, the environment
snapshot and the registry of its variables. The split is the rule
(ADR [0007](../ADRs/0007-env-snapshot-tracing.md)): **the typed
configuration is the library's interface; the environment variables are the
user's** – experiment switches and diagnostics.

## 1. Typed configuration

1. `nixie_sat::SolverConfig` configures the SAT core; `nixie-sat`'s
   `ConfigPreset` names its shipped configurations
   ([`sat-core.md`](sat-core.md) §2).
2. `nixie_solver::SolverConfig` configures the orchestrator: the limits
   (`timeout_ms`, `max_conflicts`, `max_decisions`,
   `max_bv_embedded_checks`, MBQI rounds, encode depth), the modes
   (`theory_mode`, `certification_mode`, `proof`, `model`, `simplify`), the
   bit-vector dispatch (`bv_dispatch_unified`), the search knobs forwarded
   to the SAT core (`restart_strategy`, clause minimization, subsumption,
   variable elimination and its limit, blocked-clause elimination, symmetry
   breaking, in-processing and its interval), the model-blocking rounds, the
   parallel setting (`parallel`, `num_threads`) and the transcendental
   budgets (`trans_delta_nanos`, `trans_max_branches`,
   `trans_max_propagations`). A field exists for every setting a caller can
   make persist; a setting that exists only as an environment variable is
   an experiment switch (§4).
3. A `Solver` is configured at construction (`with_config`, the `with_*`
   builders) and reconfigured afterwards (`set_config`); every settings
   mutator drops the verdict cache and the previous check's results
   ([`solver.md`](solver.md) §4.3).
4. The SMT-LIB options of [`smtlib.md`](smtlib.md) §3 map onto these
   fields; an option with no field is recorded and not enforced.
5. **A construction from a typed configuration reads no environment.**
   `Solver::new()` is `with_config(SolverConfig::default())`, the typed
   default; `SolverConfig::from_env()` is the one environment read at a
   solver's construction – the typed default with the overrides of §4's
   typed knobs – and `Context::new()`, the user's SMT-LIB solver, builds
   with it. Two `Solver`s in one process therefore run with different
   settings and no environment change, and a library's own constructions
   (a portfolio member, a proof's probe) take the typed default (ADR
   [0028](../ADRs/0028-the-typed-configuration-is-the-interface.md)).
6. **The SAT core's configuration reads no environment either.** Its
   experiment overrides (`NIXIE_CHRONO_REUSE`, `NIXIE_CHRONO_REUSE_AFTER`,
   `NIXIE_CHRONO_ALWAYS`, `NIXIE_SAT_CACHING`, `NIXIE_WARMUP`) are
   `nixie_sat::SatEnvOverrides`, read by its `from_env` and applied by the
   front end that builds the user's run: the CLI's DIMACS paths through
   `nixie_sat::SolverConfig::with_env_overrides`, the SMT path through the
   orchestrator's `SolverConfig::from_env()` and its `sat_overrides` field
   (ADR [0030](../ADRs/0030-theory-passes-live-with-their-theory.md)).

## 2. Presets

1. **SMT presets** – `fast`, `balanced`, `thorough`, `minimal` – are named
   `SolverConfig`s a product applies before a script (`nixie --preset`).
2. **SAT presets** – the `ConfigPreset` names – configure the SAT core for
   DIMACS input.
3. A preset is complete and named; its content is code
   (`config_presets.rs`), so a preset name means the same configuration on
   every host. A new preset documents the class of instances it is for and
   the measurement that justified it.

## 3. Determinism knobs

1. `Solver::set_random_seed(u64)` (`(set-option :random-seed N)`) seeds
   the SAT core's random decisions. Two runs with the same input and seed
   produce the same trajectory; different seeds draw from the trajectory
   distribution that [`measurement.md`](measurement.md) §4 requires be
   reported.
2. The seed never enters a verdict: a verdict is a property of the goal.

## 4. The environment snapshot

1. **One door.** `nixie_core::env::{get, get_os, is_set}` serve a snapshot
   of the whole environment, captured on the first lookup and read from
   memory afterwards. No other site in a library crate reads the
   environment; `just env-gate` fails on a `std::env::var`, a `var_os` or a
   `getenv` in one.
2. **Set before the first solve.** A variable set after the first read is
   not seen. Every test that sets one sets it before anything reads the
   environment.
3. **Unset without an operating system.** In `no_std` and on
   `wasm32-unknown-unknown` every lookup answers *unset*, so every gated
   path takes its off branch – the same branch the configuration's default
   selects.
4. **Kinds.** A **switch** is read only for presence (unset is off). A
   **value** knob reads a value whose default is the fallback at its read
   site. A switch or knob is off by default unless its registry entry says
   otherwise and why.
5. **The registry.** Every variable the library reads, its kind and the
   file that reads it are generated from the call sites into the guide
   `agent/memory/guides/environment.md` (`scripts/gen_environment_doc.py`;
   `just env-gate` fails when it is stale). The registry is the complete
   list: a variable read anywhere else is a gate failure.
6. **A per-solver setting behind a knob.** Where a knob selects a
   behaviour a caller may want to set in code, the typed field exists and
   its default follows the knob (the bit-vector dispatch gate:
   `SolverConfig::bv_dispatch_unified`); the knob remains the experiment
   switch.
7. **Three lists, one direction.** The registry classifies every variable
   as typed (a typed field's override, read in `from_env`), diagnostic (a
   trace, a statistics dump, a debug or verbose switch, a probe) or an
   experiment switch (the remainder). An experiment switch is deleted with
   its arm or moved behind a Cargo feature when its study ends, and becomes
   a typed field when its measured effect is kept; the count of
   environment reads below the typed configuration, per crate, is a
   ratchet (`scripts/env_sites.py`, `just config-gate`) that may only
   fall. A new read below the configuration is not added: a new knob is a
   field read in `from_env` (ADR 0028).

## 5. What goes where

| A setting is … | Then it is … |
|---|---|
| something a caller wants to set in code and keep set | a typed field of `SolverConfig` or `nixie_sat::SolverConfig`, with a default and an SMT-LIB option where the standard has one |
| an experiment under measurement, or a diagnostic | an environment variable of the `NIXIE_*` family, documented at its read site, registered by the generator, off by default |
| a hidden field that changes behaviour without being in the configuration | not allowed |
| a wall-clock input to a heuristic | not allowed ([`measurement.md`](measurement.md) §1) |

## 6. Diagnostics

1. Diagnostics are `tracing` events at a level; the binary picks the
   subscriber and the level, so a probe that is off evaluates nothing.
2. A library crate writes to no stream: `#![deny(clippy::print_stdout,
   clippy::print_stderr)]` at every library crate's root, with statistics
   dumps as `Display` impls.
3. `NIXIE_*_TRACE` flags that wrote to a stream do not exist; a trace is a
   `tracing` target the subscriber can enable.
