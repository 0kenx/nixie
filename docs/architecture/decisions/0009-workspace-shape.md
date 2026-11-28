# 0009 – Workspace shape: what a bare build pays for

**Date:** 2026-11-28 · **Status:** accepted

## Context

`default-members` was every member but one, so a bare `cargo build` linked
the wasm `cdylib` and compiled the 57K-line TLA+ front end. The bench crates
were organised two ways – two as members, two standalone with their own
lockfiles – so the parity and regression suites could measure binaries built
from different dependency resolutions. `Cargo.lock` was untracked for a
workspace that ships binaries and decides from benchmark deltas.

## Decision

- `default-members` is the solver group of `ARCHITECTURE.md` §2; the TLA+
  front end, the wasm cdylib and the bench harnesses are built on request,
  and the README names the commands.
- Every bench crate is a workspace member (`publish = false`), so all of
  them resolve against the one `Cargo.lock`; only `fuzz/` stays standalone,
  because cargo-fuzz needs a nightly toolchain.
- `Cargo.lock` is committed (issue #67).

## Consequences

- `just build`/`just test`/`just verify` select `--workspace` and are
  unaffected; a bare `cargo build` produces `target/debug/nixie` and nothing
  else.
- A new member must be added to a §2 group of
  `scripts/gen_architecture_deps.py`, or the generator fails `just verify`:
  the architecture page cannot omit a crate.
