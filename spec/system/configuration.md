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
   solver's construction – the typed default with the overrides of the
   typed knobs and every knob table filled – and `Context::new()`, the
   user's SMT-LIB solver, builds with it. `Context::with_config` applies a
   supplied configuration to both the term manager and the solver at
   construction. Two `Solver`s in one process
   therefore run with different settings and no environment change, and a
   library's own constructions (a portfolio member, a proof's probe) take
   the typed default (ADR [0028](../ADRs/0028-the-typed-configuration-is-the-interface.md)).
6. **Every experiment switch is a row of a declared table** (ADR
   [0031](../ADRs/0031-knobs-are-table-rows-traces-are-targets.md)). A
   crate declares each `NIXIE_*` variable it reads to change what it does
   as one row of its knob table – the variable, the field, the type, the
   typed default, the rule – and `nixie_base::knob_table!` writes the
   struct and one `from_env`. The tables are `nixie_sat::SatKnobs`
   (carried by `nixie_sat::SolverConfig::knobs`, and by
   `nixie_solver::SolverConfig::sat_knobs` for the core the orchestrator
   builds), `nixie_solver::SolverKnobs`, `nixie_theories::Knobs` (each
   theory solver's own field, handed by the orchestrator) and
   `nixie_core::knobs::CoreKnobs` (`TermManager::with_knobs`);
   `nixie_solver::SolverConfig::{knobs, sat_knobs, theory_knobs,
   core_knobs}` carry them, and `nixie_sat::SolverConfig::with_env_overrides`
   is the SAT core's own form. A solver reads its switches where they are
   used; a component takes the ones it needs at construction; a free
   function takes the caller's table as a parameter. The typed overrides
   of typed fields are a table too (`nixie_sat::SatEnvOverrides`, applied
   by `apply`), and the SAT core's experiment overrides of 0030's rule
   (`NIXIE_CHRONO_REUSE`, `NIXIE_CHRONO_REUSE_AFTER`, `NIXIE_CHRONO_ALWAYS`,
   `NIXIE_SAT_CACHING`, `NIXIE_WARMUP`) are its rows.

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

1. **One door.** `nixie_core::env::{get, get_os, is_set, get_str}` serve a
   snapshot of the whole environment, captured on the first lookup and read
   from memory afterwards. No other site in a library crate reads the
   environment; `just env-gate` fails on a `std::env::var`, a `var_os` or a
   `getenv` in one.
2. **Set before the first solve.** A variable set after the first read is
   not seen. Every test that sets one sets it before anything reads the
   environment; a test that wants an arm builds the configuration.
3. **Unset without an operating system.** In `no_std` and on
   `wasm32-unknown-unknown` every lookup answers *unset*, so a knob table is
   its typed default: the same `from_env` runs in every configuration, and
   no knob has a second default to disagree with it.
4. **Kinds.** A **switch** is read only for presence (unset is off). A
   **value** knob reads a value whose default is its row's. A switch or
   knob is off by default unless its row says otherwise and why.
5. **The registry.** Every variable the library reads, its field, type,
   default and rule, and the table or file that reads it, are generated
   from the knob tables and the remaining hand-written reads into the guide
   `agent/memory/guides/environment.md` (`scripts/gen_environment_doc.py`;
   `just env-gate` fails when it is stale). The registry is the complete
   list: a variable read anywhere else is a gate failure. The `tracing`
   targets that replaced the former trace variables are listed with it.
6. **A per-solver setting behind a knob.** Where a knob selects a
   behaviour a caller may want to set in code, the typed field exists and
   its default follows the knob (the bit-vector dispatch gate:
   `SolverConfig::bv_dispatch_unified` over `SolverKnobs::bv_dispatch_unified`);
   the knob remains the experiment switch.
7. **Three lists, one direction.** The registry classifies every variable
   as typed (a typed field's override, a row of an `*EnvOverrides` table or
   a hand-written read in a `from_env`), diagnostic (a row of a crate's
   diagnostics table: a dump, a counter a study arms, a content trace) or
   experiment switch (a row of a crate's knob table). An experiment switch
   is deleted with its arm or moved behind a Cargo feature when its study
   ends, and becomes a typed field when its measured effect is kept; the
   environment reads outside a knob table, per crate, are a ratchet
   (`scripts/env_sites.py`, `just config-gate`) that may only fall, and
   stand at zero in every crate today. A new knob is a row of its crate's
   table; a new read outside a table is not added (ADR
   [0028](../ADRs/0028-the-typed-configuration-is-the-interface.md),
   [0031](../ADRs/0031-knobs-are-table-rows-traces-are-targets.md)).
8. **One rule per row.** A row's rule is the read site's own convention,
   named (`nixie_base::knobs::on_unless_zero`, `on_if_one`, `on_if_set`,
   `parse`, …) or written as a closure; a composite rule reads its other
   variables through the snapshot and the registry lists them. A rewrite
   does not change a convention, and a value that parses to nothing leaves
   the row's default.

## 5. What goes where

| A setting is … | Then it is … |
|---|---|
| something a caller wants to set in code and keep set | a typed field of `SolverConfig` or `nixie_sat::SolverConfig`, with a default and an SMT-LIB option where the standard has one |
| an experiment under measurement | a row of its crate's knob table: an environment variable of the `NIXIE_*` family with its field, typed default and rule, carried by the configuration, registered by the generator |
| a diagnostic (a dump, a counter a study arms) | a row of its crate's diagnostics table, registered by the generator; a trace is a `tracing` target and reads no variable (§6) |
| a hidden field that changes behaviour without being in the configuration | not allowed |
| a wall-clock input to a heuristic | not allowed ([`measurement.md`](measurement.md) §1) |

## 6. Diagnostics

1. Diagnostics are `tracing` events at a level and at a target
   (`nixie_<crate>::<module>`); the binary picks the subscriber, the level
   (`--verbosity`) and the targets (`RUST_LOG=<target>=debug`), so a probe
   that is off evaluates nothing: a block that computes before it emits
   asks `tracing::enabled!` for its target. A trace reads no environment
   variable (ADR 0031); the former `NIXIE_*_TRACE` variables are targets.
2. A library crate writes to no stream: `#![deny(clippy::print_stdout,
   clippy::print_stderr)]` at every library crate's root, with statistics
   dumps as `Display` impls.
3. A diagnostic that needs a value (a dump's path, a counter's arm, a
   content trace's key) is a row of a crate's diagnostics table, read once
   into a process-wide memo: it is the user's and the subscriber's, never
   a solver's.
