# 0005 – `nixie-core` holds only what has a caller

**Date:** 2026-11-28 · **Status:** accepted

## Context

At `17af69af` `nixie-core` was 161K lines: the term language, parser,
rewrite engine and tactics the README describes, and beside them a Datalog
engine (8.0K), a "deliberately incomplete" theory layer (7.3K), a second
`Tactic`/`Theory`/`Propagator` trait set (1.6K), a SAT `Config`, an arena
allocator, a resource manager, an unsat-core builder, an error-recovery
framework and a diagnostics builder – each tried by deletion and found to
have no caller outside its own tests. Its `nixie-math` dependency was used
for nothing, while `docs/ARCHITECTURE.md` drew the edge the other way.

## Decision

A `pub mod` in `nixie-core` has a caller in another crate, or a stated
reason to exist, and the crate docs' scope paragraph is kept true by
deletion. The dead modules are deleted with their tests (issue #57). The
`nixie-math` dependency is made real rather than removed: SMT-LIB `div`/`mod`
semantics (`rational::{div_euclid, mod_euclid, checked_*}`) live in
`nixie-math` once, and the term builder, the ground folder and the model
validator all evaluate through them. Kept with their callers: `ematching`
(the solver's quantifier instantiation), `qe` (the wasm
`quantifier_elimination` API), `rewrite`, `model`, `statistics`,
`simplification`.

## Consequences

- `nixie-core` is 130K lines; the layering beneath it can be changed
  without touching an e-matching engine's dead sibling.
- `nixie-core → nixie-math` is a real edge: any change to `nixie-math`
  rebuilds the foundation and everything above. The foundation reaches
  upward only for arithmetic semantics and the clock, by convention.
- A consumer that needs a Datalog engine, a resource manager or an unsat-core
  builder from this workspace no longer finds one here; the ones the solver
  runs are `nixie-theories` and `nixie-solver`'s own.
