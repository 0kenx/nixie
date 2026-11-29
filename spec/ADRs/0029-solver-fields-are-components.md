# 0029 – A `Solver`'s fields are its components'; the count is a ratchet

**Date:** 2026-11-29 · **Status:** accepted · **Supersedes in part:** [0012](0012-module-layout.md) (the module-layout rule's consequence for the two `Solver` structs)

## Context

Decision 0012 brought no file over 5,000 lines by continuing each large
`impl` in child files that open with `use super::*`. "The split is by
method name at item boundaries; no body changed." The split was of files,
not of responsibility: each `Solver` stayed one flat struct of fields that
every continuation sees whole – a few hundred fields, all but a handful
`pub(super)`, so nothing was encapsulated from anything – while dozens of
the fields were referenced from exactly one file each: components with one
owner, stored in the wrong struct. The toolchain could not help a reviewer:
a change to one field's invariant had every continuation to check, and each
new field found the path of least resistance, the flat struct.

## Decision

1. **A field belongs to the component that owns it.** Fields referenced
   from one continuation file, and the methods that use them, live in a
   struct that file owns, stored once in `Solver`; the component's
   constructor and the narrowest interface its remaining callers need
   replace `pub(super)` on the fields. The first such component is the SAT
   core's `EliminationState` (`solver::eliminate`): thirteen fields, ten of
   them now private to the file, three `pub(super)` for the elimination's
   own tests.
2. **The counts are a ratchet.** `scripts/solver_fields.py` (`just
   `fields-gate`) counts each `Solver`'s fields and its `pub(super)` ones,
   and the number may only fall: a new field joins a component, never the
   flat struct.
3. **A component stays small.** A struct extracted under this decision, or
   a new state struct, has at most 40 fields; the two `Solver` structs are
   above that ceiling today and reach it as components leave them. A struct
   in the workspace that is not a `Solver` and exceeds the ceiling is a
   finding at the next audit.
4. **No behaviour change.** An extraction moves fields and renames their
   uses; the test suite passes unchanged and the parity suite is
   bit-identical on its anchors.

## Consequences

- A reviewer of the elimination reads its state where it lives, and the
  compiler stops a continuation file from touching it.
- The next component is chosen by the census: the files with the most
  single-owner fields are the next seams.
- The flat structs shrink one component at a time, under a gate that
  records the direction; the "40" ceiling is the destination, not a claim
  about today.
