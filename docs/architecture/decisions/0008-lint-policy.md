# 0008 – Lints: warnings on, opt-outs reasoned

**Date:** 2026-11-28 · **Status:** accepted

## Context

The tree was warning-clean by construction: the lint table reached 4 of 21
crates, `dead_code` and `unused_variables` were allowed at the workspace
level, and the nine library crates opted out 1,180 times – 542 of them
blanket `unused_imports` on prelude globs. `pub` hid the rest from rustc.

## Decision

- Every member inherits `[workspace.lints]` (`[lints] workspace = true`);
  `dead_code` and `unused_variables` are warnings, and `just verify` runs
  `RUSTFLAGS="-W dead_code …" cargo check --workspace --all-features
  --all-targets` (issue #58).
- What the warnings then named was deleted, not allowed: 26K lines of code
  nothing called and the 932 tests that tested it. An opt-out that remains
  carries a `reason`; the preludes' one file-level `unused_imports` each is
  the only blanket left.
- The panic policy: `unwrap_used` denied; `expect_used` and `panic` warnings,
  printed on every `just lint` (the gate forces them to warn past its
  `-D warnings`), each carrying a message naming the invariant; an
  intentional one is `#[expect(clippy::expect_used, reason = "…")]`.
- `scripts/unreachable_pub.py` + `just audit-pub` ratchet the public items
  no other crate names (5,440 at the ratchet's start).

## Consequences

- A dead item added anywhere fails `just verify`; a test that exercises a
  test-suite accessor keeps it behind `#[cfg(test)]` rather than a blanket.
- `missing_docs` is still a stated backlog for the set/string/array modules
  of `nixie-theories` (202 items at the count), allowed with that reason.
- The unreachable-public-API number is a ratchet, not a target: most of it is
  the published library surface, and the report, not the count, is what a
  reader uses.
