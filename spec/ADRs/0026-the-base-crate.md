# 0026 – `nixie-base`: the base of the foundation is below the term language

**Date:** 2026-11-29 · **Status:** accepted · **Narrows:** [0002](0002-sat-core-tactics.md) · **Amends:** [0001](0001-nixie-time.md)

## Context

Decision 0001 put the clock at the bottom of the workspace graph because
every crate needs it. The environment snapshot, the `no_std` shims, the
profiling counters and the error type are the same kind of thing – every
library crate needs them and none of them knows a term – and they lived in
the term language's crate, with its parser, printer, rewrite engine,
e-matching and quantifier elimination. So the SAT core and the proof crate
compiled the SMT-LIB front end for the sake of a `Result`, a change to the
term language rebuilt them, and the `no_std` and wasm builds carried the
front end for a clock shim. Decision 0002's stated cost – "a change to
`nixie-core` rebuilds whenever `nixie-math` does" – was paid for a location,
not a design.

## Decision

1. **`nixie-base` holds the base**: `env` (the snapshot), `no_std` (the
   `OnceLock`, `Mutex` and `Local*` shims), `profiling` (the counters, behind
   the `profiling` feature) and `error` (the crate's error type). It depends
   on `nixie-time` only, builds as `no_std` + `alloc` without `std`, and
   carries the library crates' root attributes.
2. **`nixie-core` re-exports it at the same paths**, so nothing that depends
   on the term language changes what it names; `nixie_core::no_std` keeps
   `F64Ext`, which is `nixie-math`'s.
3. **A crate that needs only the base depends on it alone.** `nixie-sat`
   keeps its edge on `nixie-core` for the tactic framework (ADR 0002,
   narrowed to that) and takes the snapshot, the shims and the counters from
   `nixie-base`; `nixie-proof` depends on `nixie-base` and no longer on
   `nixie-core`, its one `TermId` having been in a combination-certificate
   module no product reached.
4. **The literal vocabulary stays in the engine.** The proposal to move
   `Lit`, `Var` and `LBool` below the SAT core so that a client could avoid
   the engine was measured against the tree and declined: the MaxSAT crate
   drives `nixie_sat::Solver` in ten of its files, so the edge would remain
   and the move would add a crate with no direct consumer.

## Consequences

- A change to the term language no longer rebuilds the SAT core or the
  proof crate; a change to the base does, as a change to the clock does.
- The `no_std` and wasm builds compile the front end only for the crates
  that reach it.
- A new library crate takes the snapshot, the shims and the counters from
  `nixie-base`, and the term language only if it names a term.
