# 0011 – One optimization stack per input: MaxSAT in `nixie-opt`, OMT in `nixie-solver`

**Date:** 2026-11-28 · **Status:** accepted

## Context

Two optimization stacks existed. `nixie-opt` held the MaxSAT algorithms
over CNF and a second set of SMT-side drivers, and reached no shipped
binary. `nixie_solver::optimization::Optimizer` was the driver the library,
the HTTP server and the wasm binding actually ran. The two cannot be merged
in either direction: the MaxSAT algorithms take clauses, and an SMT
objective is evaluated by the orchestrator's own solver, so the OMT driver
has to live in `nixie-solver`.

## Decision

One stack per kind of input.

1. MaxSAT (CNF, WCNF) is `nixie-opt`, and it is shipped: `nixie --maxsat`
   runs it and prints the answers of the optimization page.
2. Optimization over SMT formulas stays
   `nixie_solver::optimization::Optimizer`, reached from Rust, from the
   REST server and from the wasm binding.
3. `nixie-opt` is the MaxSAT stack and only that; it does not depend on
   `nixie-solver`.
4. The parity suite has a MaxSAT family that runs through the shipped path
   and compares the optimum with the reference solver on the SMT-LIB
   encoding of the same instance.

## Consequences

- A user who wants MaxSAT runs `nixie --maxsat`; one who wants OMT calls the
  library, the server or the wasm API. There are no SMT-LIB optimization
  commands.
- The parity family is small by design, so a mismatch is a soundness
  signal, not a capacity measurement.
