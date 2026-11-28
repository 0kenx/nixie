# 0011 – One optimization stack per input: MaxSAT in `nixie-opt`, OMT in `nixie-solver`

**Date:** 2026-11-28 · **Status:** accepted

## Context

Two optimization stacks existed. `nixie-opt` (21.7K lines) held fifteen
algorithm modules – MaxSAT over CNF and a second set of SMT-side drivers
(`omt`, `context`, `maxsmt`, `objective`, `pareto`, `smtlib`) – and reached
no shipped binary: the CLI accepted `--optimize` and warned that it was not
implemented. `nixie_solver::optimization::Optimizer` (1.3K lines) was the
driver the SMT-LIB `minimize`/`maximize` commands, the HTTP server's
`/optimize` and the wasm `optimize` API actually ran. `ARCHITECTURE.md`
advertised MaxSAT/OMT support no binary delivered.

The two cannot be merged either way: `nixie-opt` depends on
`nixie-solver`, and the SMT-LIB optimize commands are executed by the
solver's own `Context`, so the OMT driver has to live in `nixie-solver`.

## Decision

One stack per kind of input. MaxSAT (CNF, WCNF) is `nixie-opt`, and it is
shipped: `nixie --maxsat FILE.wcnf` (and `--optimize` with DIMACS input)
runs `nixie_opt::maxsat::MaxSatSolver` and prints `unsat` / `optimal <cost>`
/ `sat <cost>` / `unknown` with the model. OMT over SMT formulas stays
`nixie_solver::optimization::Optimizer`. `nixie-opt`'s SMT-side duplicates
of that driver are deleted (~7K lines with their tests), so the crate is
the MaxSAT stack and only that, and it no longer depends on
`nixie-solver`. The parity suite gains a MaxSAT family that runs through
the shipped path (`bench/z3_parity --maxsat N`): generated WCNF instances
solved by `nixie_opt::maxsat`, against Z3 on the SMT-LIB OMT encoding of
the same instance.

## Consequences

- A user who wants MaxSAT runs `nixie --maxsat`; one who wants OMT writes
  `minimize`/`maximize` in the SMT-LIB script (or calls the wasm API).
- The brute-force oracle in the parity family's test and 120 generated
  instances against Z3 4.16 agree on every optimum; the family is small
  (4–9 variables) by design, so a mismatch is a soundness signal, not a
  capacity measurement.
- `nixie-opt`'s tests for the deleted drivers are gone with them; the
  MaxSAT algorithms' tests remain.
