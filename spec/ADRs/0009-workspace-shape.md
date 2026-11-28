# 0009 – Workspace shape: what a bare build pays for

**Date:** 2026-11-28 · **Status:** accepted

## Context

A bare `cargo build` linked the wasm `cdylib` and compiled the whole TLA+
front end because every member was a default member. The bench crates were
organised two ways – some as members, some standalone with their own
lockfiles – so the parity and regression suites could measure binaries
built from different dependency resolutions. The lockfile of a workspace
that ships binaries and decides from benchmark deltas was untracked.

## Decision

1. `default-members` is the solver group of the architecture page; the TLA+
   front end, the wasm `cdylib` and the bench harnesses are built on
   request, and the README names the commands.
2. Every bench crate is a workspace member (`publish = false`), so all of
   them resolve against the one `Cargo.lock`; only `fuzz/` stands alone,
   because cargo-fuzz needs a nightly toolchain.
3. `Cargo.lock` is committed.

## Consequences

- The recipes select `--workspace` and are unaffected; a bare build
  produces the `nixie` binary and nothing else.
- A new member belongs to a group of the architecture page's generator, or
  the documentation gate fails: the page cannot omit a crate.
