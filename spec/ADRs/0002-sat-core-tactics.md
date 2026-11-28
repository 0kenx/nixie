# 0002 – The SAT core depends on `nixie-core`'s tactics

**Date:** 2026-10 (recorded 2026-11-28) · **Status:** accepted

## Context

A CDCL core is usually the bottom of an SMT solver's dependency graph.
Nixie's is not: its in-processing tactics (symmetry breaking, cube
improvement, the cube-and-conquer drivers) are written against the same
tactic framework the SMT solver's preprocessing uses, and it needs the
environment snapshot and the `no_std` shims. The alternative – a tactic
framework inside `nixie-sat` and another one above it – duplicates the
framework and the goals.

## Decision

Keep the edge `nixie-sat → nixie-core`. A tactic is written once and runs
in both the SMT solver's preprocessing and the SAT core's in-processing.
`nixie-sat`'s own API (`Solver`, `DimacsParser`, the proof tracers) exposes
none of the term language.

## Consequences

- `nixie-sat` cannot be used without `nixie-core`: a consumer that wants a
  SAT solver alone compiles the term language too.
- `nixie-core` is rebuilt whenever `nixie-math` is, and every crate above
  rebuilds with it; the layering beneath `nixie-core` is changed rarely,
  and `nixie-math`'s scope is kept to mathematics for that reason.
