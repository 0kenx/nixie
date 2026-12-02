# 0031 – A knob is a row of a declared table; a trace is a target

**Date:** 2026-12-02 · **Status:** accepted · **Amends:** [0028](0028-the-typed-configuration-is-the-interface.md), [0007](0007-env-snapshot-tracing.md)

## Context

Decision 0028 made `SolverConfig::from_env()` the one read at a solver's
construction and the reads below the configuration a per-crate ratchet:
each knob was to become a typed field, a Cargo feature or a deletion "one
study at a time". At the audit of #96 the ratchet held 312 reads in four
crates, 139 of them experiment switches, and a study concluding moved one.
Meanwhile a portfolio, a pool or a server still could not configure one
member without configuring the process: a knob's value was a process-wide
`OnceLock` over the snapshot, and a test that wanted an arm on set a
thread-local override beside the memo. The read sites had also grown eight
truthiness conventions (`== "1"`, `!= "0"`, non-empty and not `0`, `"true"`
in either case, a presence check, …), two variables with two rules at two
sites, and seven switches whose `no_std` branch answered differently from
an unset variable under `std` – a `no_std` build ran a different solver
from the one every measurement was made on. Of the diagnostics, about 120
sites were a presence check around a `tracing::debug!` event: a second
switch in front of the one the subscriber already is.

The established alternative is the declared option table (LLVM's
`cl::opt`, Z3's `param_descrs`): each knob is declared once, with its name,
type, default and parse rule; one generated reader fills the table; the
table is carried in the configuration. Every knob is then typed and
per-solver at once, and a study still ends by deleting its row.

## Decision

1. **A crate declares every variable it reads to change what it does as a
   row of a knob table** (`nixie_base::knob_table!`): the row names the
   variable, the field it fills, its type, its typed default and its rule.
   The rule is the site's own truthiness convention, named
   (`nixie_base::knobs::{on_unless_zero, on_if_one, on_if_set, parse, …}`
   or a closure); a rewrite does not change a convention. One `from_env`
   is generated per table and is the same code in every configuration:
   without an operating system every lookup answers unset and the table is
   its default, so no knob has two defaults.
2. **The table is carried by the crate's configuration and read where it
   is used.** `nixie_sat::SolverConfig::knobs` (`SatKnobs`),
   `nixie_solver::SolverConfig::{knobs, sat_knobs, theory_knobs,
   core_knobs}` (`SolverKnobs`, `nixie_sat::SatKnobs`,
   `nixie_theories::Knobs`, `nixie_core::knobs::CoreKnobs`), each theory
   solver's own field, the term manager's (`TermManager::with_knobs`). A
   component that needs a knob at construction takes it there
   (`WatchLists::with_csr_mode`, the scan probes); a free function takes
   the caller's table as a parameter. `nixie_solver::SolverConfig::from_env`
   fills every table once at a solver's construction; a typed constructor
   fills none, so two solvers in one process differ in any switch with no
   environment change.
3. **A diagnostic is a row of a crate's diagnostics table, read once into
   a process-wide memo** (a dump's path, a counter a study arms, a content
   trace's key): a diagnostic is the user's and the subscriber's, never a
   solver's. **A trace is a `tracing` target and reads nothing**: a
   presence check that only gated a `tracing` event is removed, the event
   carries `target: "nixie_<crate>::<module>"`, and a block that computes
   before emitting asks `tracing::enabled!` for its target. The binary's
   `--verbosity` picks the level and `RUST_LOG` names targets.
4. **The typed overrides are a table too** (`nixie_sat::SatEnvOverrides`):
   a typed field's variable form, applied by `apply`; a typed field whose
   default a knob selects carries the knob as that default
   (`Solver::bv_dispatch_unified`).
5. **The ratchet counts what is not in a table.** `scripts/env_sites.py`
   (`just config-gate`) counts the `env::` reads outside a table's
   `from_env` per crate, and fails when a crate's count rises: the plumbing
   that remains is a number that may only fall, and a new knob is a row.

## Consequences

- Every experiment switch is a field of a configuration: a portfolio
  member, a pool worker and a server session each carry their own, a test
  builds the configuration it wants instead of setting an environment
  variable or a thread-local, and the `NIXIE_*` a study set is the
  override of a typed default read once.
- The registry (`agent/memory/guides/environment.md`) is generated from
  the rows – the variable, the field, the type, the default and the rule
  are in the page – and the former trace variables are listed as the
  targets that replaced them. `rg 'env::get' nixie-sat/src` is empty.
- A knob's truthiness is one named rule per row; a composite rule reads
  its other variables through the snapshot and names them in its text,
  and the registry lists every variable a row reads.
- `--verbosity debug` is noisier than it was: every former trace is a
  `debug` event now, and the subscriber, not a variable, is the switch.
  A run that wants one trace names its target in `RUST_LOG`.
- A `no_std` build runs the measured solver: the seven switches whose
  unset default differed between the two configurations (gate subsumption,
  the SSR cascade, the pre-search ELS round, the effort-relative
  in-processing schedule, the vivify threshold skip, the dirty-set
  subsumption schedule, the assertion fold) are the same rows in both.
- The table macro is one definition in `nixie-base`; a crate that reaches
  the term language names it through `nixie_core`, which re-exports it.
  A runtime listing of the rows is not shipped: the registry is read from
  the source, and a row with no caller is dead code the compiler finds.
