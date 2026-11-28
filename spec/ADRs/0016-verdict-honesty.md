# 0016 – An answer is proved or it is `unknown`; certified mode is fail-closed

**Date:** 2026-11-28 · **Status:** accepted

## Context

An SMT solver's worst failure is a wrong `sat` or a wrong `unsat`; the
second worst is a hang. The solver integrates many incomplete procedures –
relaxations, enumerations, budgeted instantiations, abstractions with
refinement – each of which can produce something that looks like an answer.
The CLI, the library, the wasm binding and the model checker all needed the
same rule, and a caller who needs to rely on an answer needed a way to
require more than the search's word.

## Decision

1. `sat` is given only with a model that has been checked against the
   original active assertions; `unsat` only with a refutation – a conflict
   under valid theory lemmas or a proof. Everything else is `unknown`, and
   no heuristic promotes `unknown` to either.
2. An incomplete procedure's negative result is not a verdict: an exhausted
   enumeration, an infeasible relaxation, a refuted abstraction are
   `unknown`. A procedure that cannot decide a goal declines it; it never
   solves a weaker reading of it.
3. Every budget has a structural bound besides the clock, so a limit ends
   in `unknown` and never in a hang.
4. Certified mode is a fail-closed gate at the public exit: a candidate
   verdict is observable only after an independent checker accepts its
   certificate (the model itself for `sat`; an LRAT refutation of a
   contradictory Boolean skeleton or a first-class theory certificate for
   `unsat`); anything else becomes `unknown`, with the reason available.
   An embedding can require the mode so that the input cannot weaken it.
5. The transcendental engine's `sat` is a δ-satisfiability witness and is
   printed `delta-sat`; its `unsat` is exact.

## Consequences

- A user who needs to rely on a verdict enables certified mode and accepts
  that fewer goals are decided.
- A procedure added to the solver states which of its results are verdicts
  and which are declines; the soundness suite pins the declines.
- A goal another solver decides that Nixie answers `unknown` is not a
  defect; a wrong verdict is, at any sample size.
