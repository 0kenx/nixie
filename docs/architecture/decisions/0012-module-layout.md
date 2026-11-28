# 0012 – Module layout: one kind of code per file, parents hold types and construction

**Date:** 2026-11-28 · **Status:** accepted

## Context

Seven production files exceeded 5,000 lines at `17af69af`
(`arithmetic/simplex/mod.rs` 8,006; `arithmetic/solver.rs` 6,789;
`nixie-sat/src/solver/mod.rs` 6,089; `nixie-solver/src/solver/mod.rs`
5,764; `nixie-tla/src/lower.rs` 5,762; `theory_manager.rs` 5,699;
`solver/encode.rs` 5,513), and 222 exceeded 1,000. Each was one `impl`
block per concern next to the struct it belongs to: `nixie-sat`'s
`mod.rs` held the config struct and its defaults, the search loop and the
test declaration, while the concern files (`learn.rs`, `conflict.rs`, …)
were `impl` continuations that only compile next to it. 769 inline
`#[cfg(test)] mod … { … }` blocks (125K lines) lived inside production
files, and the production surface grew `pub(super)`/`pub(crate)` helpers
to accommodate them.

The audit (#64) asked for the existing continuation pattern to be applied
until each parent module holds the struct, the configuration and
construction only, and for test code to live in files of its own.

## Decision

1. **A parent module file holds types, configuration, construction and
   module declarations.** The methods of a large `impl` move into child
   files that open with `use super::*;` and continue the `impl` block
   under a concern name (`simplex/{rows,pivot,bounds,explain,check,scope}.rs`,
   `arithmetic/solver/{intern,assert,propagate,lia,value,diag}.rs`,
   `nixie-sat/src/solver/{add,config,proof,solve,stats,debug}.rs`,
   `lower/{modules,temporal,operators,frames,scope}.rs`,
   `nixie-solver/src/solver/{check,model,scope}.rs`,
   `theory_manager/{combine,congruence,constraints,conflict,scope}.rs`,
   `encode/{arith,assert,term,distinct}.rs`). The split is by method
   name at item boundaries; no body changed.
2. **A method's visibility is the narrowest its callers need after the
   move.** Private and `pub(super)` methods that the parent's callers
   (or sibling test modules) use become `pub(crate)`; the types they
   take or return (`SoiError`, `IntRow`, `Antecedent`, `FracVar`,
   `PreAttachOutcome`, `Frame`, `Binding`, …) widen with them. Private
   helpers that only tests use move into the test file
   (`compute_lbd_from_literals`, `big_rat`, `certify`,
   `bit_blast_cond_operands`).
3. **Test modules live in their own files**: `foo.rs` keeps its tests in
   `foo/tests.rs` (or `foo/<name>_tests.rs`), `mod.rs`/`lib.rs` beside
   themselves. The module path does not change, so nothing in a test
   body moves. Two exceptions stay inline: a module loaded through
   `#[path]` (its child modules resolve relative to the `#[path]`
   file's directory, so a sibling file would be looked up in the wrong
   place) and `src/bin/*.rs` (a `src/bin/tests.rs` would become a
   binary target).
4. **Ceilings**: no production file over 5,000 lines; the seven
   parents are below 3,000; the largest continuation is
   `nixie-solver/src/solver/check.rs` (3,560 lines, one 2,300-line
   `check_core_solving` method).

## Consequences

- More files (+37 continuations, +769 test files). `git log` on a
  method now lands in the continuation file; `git blame` across the
  split needs `--follow` and the commit that moved it names the issue.
- `pub(crate)` is wider than the original `pub(super)`; `just audit-pub`
  (the `unreachable_pub` ratchet) does not count it, and a moved method
  that takes a private type is caught by `private_interfaces` at the
  lint gate, so a visibility drift fails the build rather than hiding.
- A method moved to a child keeps its relative paths only after they
  are rewritten (`super::` becomes `super::super::` or `crate::`);
  the rewrite is textual and reviewed by the compiler.
- Inline test modules remain in the six `#[path]`-loaded files and in
  `src/bin/`; the census script that found the 769 finds them again if
  a `#[path]` file is ever loaded normally.
