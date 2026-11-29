# 0021 – A default member is the library stack and its two front doors; every member inherits the workspace's `rust-version`

**Date:** 2026-11-29 · **Status:** accepted · **Amends:** [0009](0009-workspace-shape.md)

## Context

Decision 0009 made `default-members` "the solver group" and left which
crates that is to the group's name. A client of the solver that is a
library crate was read as part of the group: a bare `cargo build` compiled
the learned-heuristics crate, which no product reaches unless the CLI's
off-by-default `ml` feature is on, and the heaplet crate, which is reached
by its own examples and tests alone. The same build left out the model
checker that the TLA+ front end needs. Three crates sat on different
sides of the line by accident of when they were added.

Separately, the workspace's minimum supported Rust version was inherited
by the members that were written after the inheritance was introduced and
written by hand, or not at all, in the others: `cargo publish` checks and
publishes `rust-version` per package, so a floor stated on a quarter of
the crates constrains a quarter of the crates.

## Decision

1. **A default member is a crate a user of the library gets by building
   the workspace**: the library stack, the meta-crate and the command-line
   solver. A client of the solver (`nixie-heap`, `nixie-spacer`,
   `nixie-ml`), the TLA+ front end, the wasm `cdylib` and the tooling are
   built on request, and the README names the commands. ADR 0009's rule
   stands with this as its definition of the group.
2. **Every member inherits `rust-version`, `version` and `edition` from
   `[workspace.package]`.** The floor is stated once, with the evidence
   for it, and every crate carries it; `just manifest-gate` fails on a
   member that writes its own. The one fuzz crate that stands alone (ADR
   0020) is not a member and states its edition literally.
3. **`.cargo/config.toml` configures rustdoc's warnings-as-errors and
   nothing else.** A linker flag one crate needs is that crate's own, and
   a `target-cpu` that bakes the building machine into every from-source
   build is a local opt-in, never a committed default.
4. **A per-machine cache is described by a tracked page.** The gitignored
   `precompile/` tree, its layout and what it is for are a guide under
   `agent/memory/guides/`; a comment in `.gitignore` points at the page
   and does not describe the tree itself.

## Consequences

- A bare build compiles what a user of the library came for and nothing
  else; a client crate is one `-p` away, as ADR 0009 intended.
- A toolchain below the floor is refused for every crate, at resolution;
  a version bump or an edition change is one line in the root manifest.
- A new member copies three inheritance lines from its siblings, and the
  gate names the page if it does not.
