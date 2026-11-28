# 0010 – `nixie-wasm` has one feature

**Date:** 2026-11-28 · **Status:** accepted

## Context

`nixie-wasm` declared several features that were empty lists gating no
code, a `minimal` feature that was empty too (so the documented usage only
worked through `default-features = false`), and public modules that
described the fiction. The meta-crate's `proof` feature suggested proof
support was optional while the orchestrator compiled the proof crate
unconditionally.

## Decision

The crate has one feature, `nlsat`, on by default: the one real dependency
edge and the one measured saving. The Cargo idiom for the small build is
`--no-default-features`, which the build script's two profile names map
to. The meta-crate's `proof` feature does not exist: the proof crate is a
plain dependency and is re-exported under `std`.

## Consequences

- A consumer reading the feature list sees one lever; a feature is added
  when something is measured behind it, not before.
- Every remaining feature of `nixie-wasm` and `nixie` changes the set of
  compiled dependencies.
