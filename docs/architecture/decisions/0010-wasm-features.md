# 0010 – `nixie-wasm` has one feature

**Date:** 2026-11-28 · **Status:** accepted

## Context

`nixie-wasm/Cargo.toml` declared `proof`, `interpolation`, `spacer`,
`ml_branching`, `wasm_bench`, `minimal` and `full`. The first five were
empty lists that gated no code; `minimal` was empty too, so
`features = ["minimal"]` on top of the defaults changed nothing, and the
documented usage only worked through `default-features = false`. Two public
modules described the fiction (`FeatureRegistry::has_proof()` and siblings,
`FeatureGates`) to no reader. The `nixie` meta-crate's `proof` feature
suggested proof support was optional while `nixie-solver/std` compiled
`nixie-proof` unconditionally.

## Decision

The crate has one feature, `nlsat` (default) – the one real dependency edge
and the one measured saving (194,260 raw / 68,268 gzip bytes on a comparably
shaped shim). The Cargo idiom for the small build is `--no-default-features`,
which `scripts/wasm_build.sh`'s two profile names map to. The fictional
features and modules are gone (issue #65). The meta-crate's `proof` feature
is gone: `nixie-proof` is a plain dependency and `nixie::proof` is
re-exported under `std`.

## Consequences

- A consumer reading the feature list sees one lever; a size gate is added
  when something is measured behind it, not before.
- Every remaining feature of `nixie-wasm` and `nixie` changes the set of
  compiled dependencies.
