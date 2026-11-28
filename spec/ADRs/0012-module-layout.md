# 0012 – Module layout: one kind of code per file; parents hold types and construction

**Date:** 2026-11-28 · **Status:** accepted

## Context

The largest production files each held, next to their struct, one `impl`
block per concern and an inline test module: a config struct and its
defaults, the search loop and the test declaration in one file, while the
concern files were `impl` continuations that compiled only beside it.
Inline test modules made the production surface grow helpers to accommodate
them, and a file's size had no ceiling.

## Decision

1. A parent module file holds types, configuration, construction and module
   declarations. The methods of a large `impl` live in child files that
   open with `use super::*;` and continue the `impl` under a concern name;
   the split is by method at item boundaries and changes no body.
2. A method's visibility is the narrowest its callers need after the move;
   the types it takes or returns widen with it; private helpers only tests
   use move into the test file.
3. Test modules live in their own files, beside the module they test. The
   module path does not change, so no test body moves. Two exceptions stay
   inline: a module loaded through `#[path]` and `src/bin/*.rs`.
4. Ceilings: no production file exceeds 5,000 lines.

## Consequences

- More files. `git log` on a method lands in the continuation file;
  `git blame` across a split needs `--follow`, and the commit that moved
  it names the move.
- `pub(crate)` is wider than `pub(super)`; a moved method that takes a
  private type is caught by `private_interfaces` at the lint gate, so a
  visibility drift fails the build rather than hiding.
- A method moved to a child keeps its relative paths only after they are
  rewritten; the rewrite is textual and reviewed by the compiler.
