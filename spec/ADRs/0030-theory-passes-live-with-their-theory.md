# 0030 – A theory's ground passes live with the theory; a `Solver`'s state is components by concern

**Date:** 2026-11-29 · **Status:** accepted · **Extends:** [0006](0006-theory-seam.md), [0029](0029-solver-fields-are-components.md) · **Amends:** [0028](0028-the-typed-configuration-is-the-interface.md)

## Context

Three findings of the 2026-11-27/28 audits (#61, #90, #92) are one defect
seen from three sides: the orchestrator had no boundary a theory could be
written against, so theory code and theory state accreted inside
`nixie_solver::Solver`.

- **Theory code.** About 43K production lines under `nixie-solver/src/solver`
  were named after a theory. Measured by what they touch, the largest
  family needed almost nothing of the orchestrator: the definite-conflict
  scans of arrays, bit-vectors, datatypes, floats and strings and the
  concrete floating-point model finder (≈11K lines) were `impl Solver`
  methods that read `self.assertions` and the term manager and called no
  orchestrator method outside their own file. They lived in the
  orchestrator because `impl Solver` was the only place a pass could be
  written, not because they needed it.
- **Theory state.** `nixie_solver::Solver` had 127 fields and
  `nixie_sat::Solver` 197, almost all visible to every continuation file.
  ADR 0029 started extracting single-owner fields one component at a time;
  that cannot reach its own 40-field ceiling (only 91 of the 324 fields have
  a single owner), and the fields' names already said where they belong:
  `array_*`, `bv_*`, `parity_*`, `dt_*`, `table_index_*`, `sat_caching_*`,
  `tiered_*`, `lrat_*`, `shrink_*`.
- **Configuration.** ADR 0028's rule held for the orchestrator and not for
  the SAT core: its default configuration, its nine presets and its
  constructor read seven environment variables, so every SAT instance in a
  process shared five knobs.

The established answer to the first is the split cvc5 makes between a
theory, the `Valuation` it reads, and the `OutputChannel` it writes: a
theory's code is written against a narrow view of the engine's state, and
the engine hands that view out. Nixie's first step is the read-only half.

## Decision

1. **A theory pass that reads the goal and nothing else is the theory's.**
   It lives in `nixie-theories` under its theory, written against
   `nixie_theories::goal::Goal` (the assertion roots, read-only) or a view
   that names what else it needs (`FpGoal`: the per-assertion cache the
   orchestrator owns). The orchestrator builds the views in one file
   (`solver::goal_view`), so what a theory pass may read of the
   orchestrator is what that file names. The first passes moved are
   `array::ground_check`, `bv::ground_check`, `datatype::ground_check`,
   `fp::{ground_check, model_finder}` and `string::ground_check`. A move
   swaps the receiver and changes no body (ADR 0006 rule 3).
2. **What stays is orchestration or publication.** A pass that writes the
   model, the SAT core or the undo trail stays in `nixie-solver` until the
   write half of the view exists (`solver::string_model` publishes the
   string values the theory's ground solver verified); a script-level
   regression of a moved pass stays with the orchestrator that runs it.
3. **A `Solver`'s state is components by concern.** Each `Solver` keeps at
   its top level the state every part of it shares – for the SAT core the
   search's hot state (clause database, trail, watches, branching
   heuristics, statistics, configuration, proof) – and stores everything
   else as one component per concern in its `solver::state` module. A
   component owns its fields; `Solver::reset` calls each component's
   `reset`. This supersedes the single-owner extraction of ADR 0029 rule 1
   as the means; 0029's ceiling (40 fields per component), its ratchet and
   its rule that a new field joins a component stand.
4. **A SAT configuration reads no environment.** The SAT core's
   experiment overrides are `nixie_sat::SatEnvOverrides`, read once by its
   `from_env` and applied by whoever builds the configuration for the
   user's run: the CLI's DIMACS paths (`SolverConfig::with_env_overrides`)
   and the orchestrator's `SolverConfig::from_env()`, which carries them as
   the typed field `sat_overrides`.

## Consequences

- `nixie_solver::Solver` is 35 fields and seventeen components (the largest
  19 fields); `nixie_sat::Solver` is 29 fields and eleven components (the
  largest 34). No struct of either crate's `solver::state` exceeds 40.
- A theory's ground scan, its model finder and its solver are in one crate
  and one directory; the view is the place a pass's dependence on the
  orchestrator is visible and reviewable.
- The open step is the write half: a view through which a pass adds a
  ground lemma, mints an atom and records an undo entry, so the axiom
  passes (`array_axioms`, `dt_axioms`, `fp_fold`) and the model passes
  (`set_model`, `bag_model`, `array_completion_certify`) follow – the
  model half of ADR 0027 rule 3 is taken with them.
- `Solver::new()` and the library's own SAT instances (bit-blasting,
  MaxSAT) take the typed defaults; an A/B of the five SAT knobs runs
  through `Context::new()`, the CLI or the benchmark harnesses, as the
  orchestrator's knobs already did.
