# 0015 – Dependency policy: pure Rust, enforced by `deny.toml`

**Date:** 2026-11-28 · **Status:** accepted

## Context

The workspace inherited, per crate, a copy of the upstream ecosystem's
dependency policy – a prohibition of `rand` and `ndarray` in favour of that
ecosystem's own crates, with a compliance statement per crate. The
statements were false for the crates that depend on `rand`, the rule they
stated was not this fork's, and the file that held the real rules was
untracked. The rule the fork actually keeps – no C, C++ or Fortran, no
linked solver, a licence allow-list, crates.io as the only source – was
enforced by `deny.toml` and documented nowhere.

## Decision

1. The dependency policy is `deny.toml`, and its statement is the
   engineering page: no dependency with a native build; no linked solver or
   prover; no FFI outside `wasm-bindgen`'s; licences from the allow-list
   only; no wildcard path dependency; no yanked version; crates.io as the
   only source.
2. The SciRS2-specific prohibitions are not rules of this fork. A crate
   that needs a random source depends on `rand`, and every random source
   that feeds a verdict is seeded deterministically.
3. One statement of the policy exists, in the specification; a crate's
   README points to it. Compliance is what `cargo deny check` reports, not
   what a page asserts.

## Consequences

- A new dependency is reviewed against one page and one tool.
- The attribution of ported code stays in `THIRD_PARTY_NOTICES.md`, which
  is a legal notice and not a policy statement.
