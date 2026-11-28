# 0005 – `nixie-core` holds only what has a caller

**Date:** 2026-11-28 · **Status:** accepted

## Context

`nixie-core` accumulated, beside the term language the architecture
describes, a set of frameworks that no solver path called: a Datalog
engine, a "deliberately incomplete" theory layer, a second trait set for
tactics and theories, a second SAT configuration, an arena allocator, a
resource manager, an unsat-core builder, an error-recovery framework and a
diagnostics builder – each tried by deletion and found to have no caller
outside its own tests. Its `nixie-math` dependency, meanwhile, was used
for nothing while the architecture page drew the edge.

## Decision

A public module of `nixie-core` has a caller in another crate, or a stated
reason to exist, and the crate's scope paragraph is kept true by deletion.
The `nixie-math` dependency is made real rather than removed: SMT-LIB
`div`/`mod` semantics live in `nixie-math` once, and every evaluation path
calls them.

## Consequences

- The layering beneath `nixie-core` can be changed without touching a dead
  sibling of a live engine.
- `nixie-core → nixie-math` is a real edge: a change to `nixie-math`
  rebuilds the foundation and everything above it; the foundation reaches
  upward only for arithmetic semantics and the clock, by convention.
- A consumer that needs a Datalog engine, a resource manager or an
  unsat-core builder from this workspace finds the ones the solver runs in
  `nixie-theories` and `nixie-solver`, not in the core.
