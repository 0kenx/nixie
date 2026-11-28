# 0006 – One theory trait; combination lives in `TheoryManager`

**Date:** 2026-11-28 · **Status:** accepted

## Context

Several traits with overlapping names described a theory solver or a role a
theory plays, and none was the dispatch point. The combination the solver
performs is the equality sharing written directly in `TheoryManager`,
validated by the soundness suite. Beside it stood a full alternative
combination design – coordinator, advanced Nelson-Oppen, convexity,
partition refinement – whose traits were implemented by mocks and which the
solver never called, and a second framework around a propagator trait with
one implementor.

## Decision

1. `nixie_theories::Theory` is the one trait that describes a theory
   solver; the built-in theories implement it.
2. `TheoryManager` holds a `TheoryRegistry`: the built-ins it is written
   against and every theory registered through the trait alone, each
   reachable as `&mut dyn Theory`. Scope push, pop and reset dispatch on
   the registry; a registered theory is heard on every asserted term,
   scoped with the search and checked at every final check.
3. An unwired alternative framework is not wired in beside tested code:
   replacing tested code with an untested design is a new solver, not a
   refactor.

## Consequences

- A theory that integrates through the trait is registered in one line.
- A theory that needs new sorts, axioms and model construction follows the
  pattern of the built-in ones in the orchestrator; moving those passes
  behind a view of the orchestrator's state, so that they live with their
  theories, extends this decision and does not amend it.
- The combination vocabulary of the tree is the combination the tree runs.
