# 0006 – One theory trait; combination lives in `TheoryManager`

**Date:** 2026-11-28 · **Status:** accepted; the view-trait step is open

## Context

Nine traits with overlapping names described a theory solver or a role a
theory plays, and none was the dispatch point. The combination the solver
performs is the equality sharing written directly in `TheoryManager`
(`pending_equalities`, `processed_equalities`, `asserted_arith_eqs` and
their trails), validated by the soundness suite. Beside it stood
`nixie-solver/src/combination/` – a full alternative design (coordinator,
advanced Nelson-Oppen, convexity, partition refinement, 10.8K lines) whose
two `TheorySolver` traits were implemented by mocks and which the solver
never called – and `propagation/`, a second dead framework around a
`TheoryPropagator` trait with one implementor.

## Decision

`nixie_theories::Theory` is the one trait that describes a theory solver
(the ten solvers of `nixie-theories` implement it). `TheoryManager` holds a
`TheoryRegistry`: the four built-ins it is written against (EUF,
arithmetic, bit-vectors, difference logic) and any theory registered through
the trait alone, every one reachable as `&mut dyn Theory`; the scope push,
pop and reset dispatch on the registry, and a registered theory is heard on
every asserted term, scoped with the search and checked at every final
check (`Solver::register_theory`, issue #59). `combination/` and
`propagation/` are removed rather than wired (issue #60): wiring an untested
design in place of tested code is not a refactor, it is a new solver.

## Consequences

- A theory that integrates through the trait is registered in one line; a
  theory that needs new sorts, axioms and model construction still follows
  the pattern of the existing ones in `nixie-solver/src/solver/` (the
  `check_*.rs` passes). Moving those passes behind a view of the
  orchestrator's state – so that `array_axioms`, `check_array`, `check_ff`,
  `set_model` and `check_fp_model` live with their theories (issue #61's
  remainder) – is the next step and the open part of this decision.
- `ARCHITECTURE.md`'s "Theory Combination" names `TheoryManager`; the
  "advanced Nelson-Oppen, convexity, polite" vocabulary is gone from the
  docs because it is gone from the tree.
