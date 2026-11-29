# 0023 – A module no product reaches is deleted, with its tests; the specification lists no surface the binding does not export

**Date:** 2026-11-29 · **Status:** accepted · **Amends:** [0006](0006-theory-seam.md), [0014](0014-documentation-split.md)

## Context

Decision 0006's consequence – "the combination vocabulary of the tree is
the combination the tree runs" – was true of `nixie-solver` and false one
crate down: `nixie-theories` kept a second, standalone combination
procedure (a purifier, an equality arrangement, a Nelson-Oppen, a
model-based and a polite combiner, an arrangement search) re-exported at
its root as the crate's combination API, exercised by its own tests and by
nothing the solver runs. The wasm crate kept three modules of the same
kind – build-time "size tools" written as runtime types inside the module
they claimed to size, a lazy loader and a module registry with no
`#[wasm_bindgen]` and no caller – a quarter of the crate's lines. The
specification's surface table listed the loader and the registry as part
of the binding, taken from their module docs.

The public-API ratchet could not see any of it: a `pub mod` with no caller
outside it is not an item it counts, and a re-export at a crate root reads
as reach.

## Decision

1. **A module no production file outside it names is deleted**, with its
   tests, its example families and its harness cells; it is not kept as
   capability, and "reserved" is not a reason. A procedure the tree does
   not run is not documentation.
2. **The specification lists a surface the product exports.** The wasm
   page's surface table names what `#[wasm_bindgen]` exports; a Rust-only
   module of the crate is not on it.
3. **The ratchet counts modules.** `scripts/unreachable_pub.py` reports a
   `pub mod` whose name no other crate's sources name, beside the items;
   the ceiling is re-recorded when the census changes, and the report is
   what a reader uses.

## Consequences

- Decision 0006's sentence is true of the whole tree: the one combination
  procedure is `nixie_solver::TheoryManager`.
- The wasm crate's size tools are the build script's, where they act on a
  module that exists; nothing inside the module claims to size it.
- A test that exercised only a deleted module is gone with it; the
  regressions of the theories it combined through remain, addressed to the
  theories directly.
