# 0008 – Lints: warnings on, opt-outs reasoned

**Date:** 2026-11-28 · **Status:** accepted

## Context

The tree was warning-clean by construction rather than by inspection: the
lint table reached some of the crates, dead code and unused variables were
allowed at the workspace level, and the library crates opted out of
`unused_imports` on their preludes wholesale. What `pub` hid from rustc
was visible to no gate.

## Decision

1. Every member inherits the workspace lint table; `dead_code` and
   `unused_variables` are warnings, and the verification bar runs a
   `cargo check` that denies them at the rustc level.
2. What the warnings then name is deleted, not allowed. An opt-out that
   remains carries a `reason`.
3. `unwrap()` is denied; `expect` and `panic!` are warnings that the lint
   gate forces to print on every run, each carrying a message naming the
   invariant; an intentional one is `#[expect(clippy::expect_used, reason)]`.
4. The public items no other crate names are counted by a script and
   ratcheted: the count may fall freely and may not rise.

## Consequences

- A dead item added anywhere fails verification; a test that exercises a
   test-suite accessor keeps it behind `#[cfg(test)]` rather than a blanket
   opt-out.
- The unreachable-public-API number is a ratchet, not a target: most of it
   is the published library surface, and the report, not the count, is what
  a reader uses.
