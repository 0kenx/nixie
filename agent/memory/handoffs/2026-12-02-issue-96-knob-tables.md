# Handoff – issue #96: the knob tables

**Handoff** – 2026-12-02, on `main` after the pass (the session started at
`54d5a354`). Issue #96 asked for the 312 environment reads below the typed
configuration to become "one declared, typed knob table per crate instead
of converting them one study at a time", with three acceptance bullets;
this page says where each stands, what the gates measured, and what the
next session should read first. The decision is ADR 0031
([`spec/ADRs/0031-knobs-are-table-rows-traces-are-targets.md`](../../spec/ADRs/0031-knobs-are-table-rows-traces-are-targets.md)).

## What landed, in order

| commit | what |
|---|---|
| `f0045ac7` | the seven switches whose `no_std` branch answered differently from an unset variable under `std` (gate subsumption, the SSR cascade, the pre-search ELS round, the effort-relative in-processing schedule, the vivify threshold skip, the dirty-set subsumption schedule, the assertion fold) take the measured default in every configuration; `nixie-nostd-smoke` asserts `SatKnobs::from_env() == SatKnobs::default()` under `no_std` |
| `203596d0` | `nixie_base::knob_table!` and its named rules (`nixie-base/src/knobs.rs`); `SatKnobs` (86 rows), `SatDiagnostics` (26) and `SatEnvOverrides` (5) in nixie-sat; `nixie_theories::Knobs` (19) carried by each theory solver; `SolverKnobs` (26) and `SolverDiagnostics` (9) in nixie-solver, with `SolverConfig::{knobs, sat_knobs, theory_knobs, core_knobs}`; `CoreKnobs` (1) on the term manager; 43 former trace variables are `tracing` targets; ADR 0031 and the configuration page |
| `e1a7a463` | the binary takes `RUST_LOG=<target>=debug` for one diagnostic target; `bench/cap_survey.py` tallies through the `nixie_solver::caps` target |

## Where each acceptance bullet stands

| bullet | state |
|---|---|
| `rg 'env::get' nixie-sat/src \| wc -l` below 20, each hit in a `from_env` or a diagnostics module | **met, past the bar**: the count is 0. Every read in every library crate is a row of a table (`knobs.rs`, `diagnostics.rs`) or the three typed overrides of `nixie_solver::SolverConfig::from_env`; `just config-gate` counts reads outside a table per crate and every ceiling is 0 |
| two solvers in one process differ in any experiment switch without an environment change | **met**: every switch is a field of a configuration (`SatKnobs`, `SolverKnobs`, `nixie_theories::Knobs`, `CoreKnobs`); `knobs::tests::two_solvers_differ_in_a_switch_with_no_environment_change` pins fourteen of them across the types and the construction-time choices (`WatchLists::with_csr_mode`); the orchestrator's pin is the test of `16726f5c` |
| no knob has different unset defaults across `std` and `no_std` | **met structurally**: one `from_env` per table runs in every configuration, an unset lookup answers unset, and the `no_std` branch that returned a second default is gone; the smoke binary asserts the identity under `no_std`, the unit tests under `std` with a clean environment |

## What changed for a user

* A `NIXIE_*` experiment switch still works through `Context::new()` and
  `nixie_sat::SolverConfig::with_env_overrides()` (`from_env` fills every
  table once); a library that constructs `Solver::new()` gets the typed
  default and reads nothing, as before. A study's A/B through the
  environment (`bench/perf_gate/env_ab.sh`) is unchanged.
* A former `NIXIE_*_TRACE` variable no longer exists: the trace is a
  `tracing` event at a target (`nixie_sat::decide`, `nixie_solver::mbqi`,
  `nixie_theories::ff`, …), `--verbosity debug` enables every target, and
  `RUST_LOG=nixie_sat::sweep=debug` enables one. The registry lists the 43
  targets where the variables were.
* The dumps, the counters a study arms and the content traces are rows of
  the diagnostics tables (`NIXIE_DUMP_CNF`, `NIXIE_BCP_STATS`,
  `NIXIE_CSR_MUT_TRACE`, `NIXIE_CERT_DUMP`, …), read once per process.
* Tests select arms through a configuration: `nixie-sat`'s own tests keep
  the `test_knobs` thread-locals as a convenience that seeds a solver's
  knobs at construction (`#[cfg(test)]` only); the integration tests build
  `with_env_overrides()`; `external_branching` sets three switches in the
  `SolverConfig` it hands the solver.

## The conventions the rewrite kept, and the two it did not

Each row names the rule its read site used (`on_unless_zero`,
`on_if_nonzero`, `on_if_one_or_true`, `on_if_set`, …); a composite rule
(`inproc_sched`'s null arm, `caps`' `name=value` list) reads its other
variables through the snapshot and the registry lists them. Two values
moved: a non-Unicode value reads as unset (the tables read text; three
`get_os` presence checks saw any value before), and `NIXIE_CWRITE` is one
`usize` row where one site parsed `u32`.

## Gates at the last commit

* `just verify` is green: build, clippy with warnings denied, rustfmt,
  rustdoc, the gates (clock, environment, documentation, manifests,
  `unsafe`, thread state, citations, configuration, fields), the `no_std`
  configuration, both wasm profiles and `member-check`.
* `just test`: nixie-sat 1 159 pass; nixie-base, nixie-core, nixie-theories
  and nixie-solver 6 401 pass with the four load timeouts the previous
  handoff recorded (`order_network_random_differential`,
  `odd_width_identity_pairs_hold`, `memory_alias_shape_converges`,
  `memory_alias_shape_with_guard_clauses_both_polarities`), none in a
  path this pass touched.
* `just test-doc`: 116 pass, 30 ignored (the table macro's doc example is
  the new one).
* `bench/perf_gate/run_gate.sh`, candidate `203596d0` against a release
  binary of `f0045ac7` built in a worktree (the pinned `28e82c65` is 635
  commits behind `main` and its deltas are not this pass's): conflicts
  1.000, decisions 1.000 on all 9 cells, wall 0.85, PASS. The first draft
  was not identical (`NIXIE_PROBE_BOTH`'s `0` arms the second polarity;
  the draft had it unset): a knob differential caught it – every nixie-sat
  variable at `0` and `1` on a 300-variable 3-SAT goal (231 cells) and
  every nixie-solver, nixie-theories and nixie-core variable on a QF_BV, a
  QF_LIA and a QF_UF cell (315 cells), both binaries, 0 cells differ.
* The perf gate's `BASELINE` pin wants re-pinning at a deliberate act
  (`spec/system/measurement.md` §2.1): it names a September commit.

## The next seams

1. `SolverKnobs`' 26 rows and `nixie_theories::Knobs`' 19 are the study
   arms the issue called the backlog: each ends by deleting its row or
   promoting its effect to a typed field. The table makes either a
   one-line change.
2. The `pub(crate) fn cap` plumbing is gone; the four set caps and two bag
   caps are rows read where they are used. The remaining parameter
   threading (`bag::reduce`, `set_theory::reduce`, `dispatch_nia_constraints`,
   `cdcl_nia_search`, `bv_reconstruct_eliminations`) is the form a free
   function takes under ADR 0031 rule 2.
3. `--verbosity debug` is noisier than before (every former trace is a
   `debug` event); if that is a cost, a `nixie_*` default filter for the
   binary's verbosity form is the change, not a return to variables.

## Artifacts

* None kept: the baseline worktree `/tmp/nixie-base-f0045ac7` is removed;
  `precompile/` is as the session found it (the gate's candidate was
  `target/release/nixie`).
