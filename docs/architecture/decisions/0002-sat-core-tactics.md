# 0002 – The SAT core depends on `nixie-core`'s tactics

**Date:** 2026-10 (recorded 2026-11-28) · **Status:** accepted

## Context

A CDCL core is usually the bottom of an SMT solver's dependency graph.
`nixie-sat` is not: it depends on `nixie-core`, for the tactic framework
(`Goal`, `TacticResult`, `Precision`) that its in-process tactics
(`tactics/symmetry.rs`, `tactics/cube_improve.rs` and the cube-and-conquer
drivers) are written against, for `nixie_core::env`/`no_std` (the `no_std`
configuration's once-cells and the environment snapshot), and for the AST
that `cube_improve`'s tactic-level goals are built on.

## Decision

Keep the edge. The SAT core's in-processing tactics are the same tactic
framework the SMT solver's pre-processing uses, by design: a tactic written
once runs in both, and `nixie-sat`'s cube-and-conquer work was measured
against the tactic-level goals. The cost is that `nixie-core` rebuilds
whenever `nixie-math` does (its `div`/`mod` semantics, issue #57) and that
`nixie-core` is the largest dependency of every crate; the alternative – a
tactic framework inside `nixie-sat` and another one above – is the
duplication issue #62 is about.

## Consequences

- `nixie-sat` cannot be used without `nixie-core`; a consumer that wants a
  SAT solver alone still compiles the term language. `nixie-sat`'s own API
  (`Solver`, `DimacsParser`, the proof tracers) does not expose it.
- The layering beneath `nixie-core` (`nixie-time`, `nixie-math`) can only
  be changed with the whole stack rebuilt; `nixie-math`'s scope is kept
  to exact arithmetic so the rebuild is rare.
