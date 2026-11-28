# Handoff: the documentation split into `spec/` and `agent/memory/` (2026-11-28, HEAD `a0997bc6`)

> **Handoff** – the state of a piece of work between sessions. See
> [`spec/ADRs/0014-documentation-split.md`](../../../spec/ADRs/0014-documentation-split.md)
> for the decision this work applies.

## What was done

The documentation tree `docs/` is gone. Its content was split by kind:

- **Normative** pages were written under `spec/system/` (19 pages) and
  `spec/ADRs/` (19 records, 13 of them rewritten from the old decision log
  without their line counts, commit hashes and issue numbers, 6 new). The
  old `docs/ARCHITECTURE.md` became `spec/system/architecture.md`; its crate
  section is still generated (`scripts/gen_architecture_deps.py`, now
  without the line count) and `just doc-gate` checks it at the new path.
- **Transient** pages moved under `agent/memory/`: `docs/studies` →
  `studies/`, `docs/handovers` and the `HANDOFF*` files → `handoffs/`,
  the per-feature and user documents → `guides/`, the wasm user
  documentation from `nixie-wasm/docs` → `guides/wasm/`. Links were
  rewritten by a one-off script (`/tmp`, not kept): every relative link in
  every tracked markdown file resolves except the ones that never did
  (references to `../temp/*` reference trees, `AGENTS.md`, a few wasm
  pages' `FAQ.md`/`TUTORIAL_ADVANCED.md`).
- The environment registry is generated into
  `agent/memory/guides/environment.md` (`just env-gate` checks it there).
- The ten per-crate `SCIRS2_POLICY.md` copies were deleted; the policy they
  misstated is now `spec/system/engineering.md` §4 (ADR 0015).
- The crate READMEs were rewritten to state the crate's role and point at
  its specification; the status tables (versions, test counts, line
  counts, parity numbers) are gone. The root README is a map of the two
  halves.
- Guides rewritten from scratch against the binary: `getting-started.md`,
  `pitfalls.md`, `performance.md` (the two old performance guides were
  replaced by one), `theory-guide.md`, `quantifiers.md`,
  `migration-from-z3.md` (no Python binding exists), `custom-theory.md`
  (the old 1,374-line tutorial was written against a trait that does not
  exist). The feature guides (`transcendental.md`, `heap.md`, …) kept
  their content with a header.

## What the rewrite found (observed against `a0997bc6`, default features)

These are defects or gaps a future session should turn into issues and
tests; none was fixed here because the rewrite touched documentation only.

1. **`:pattern` and `:no-pattern` annotations do not parse** –
   `(! (forall ((x Int)) …) :pattern ((f x)))` fails with `unknown
   constant or symbol: x` for the bound variable. Trigger-based
   instantiation is unreachable from SMT-LIB.
2. **`(get-consequences … (…))` returns `()`** even when a queried literal
   is entailed (`x > 5` with the query `(> x 3)`).
3. **`(get-value ((str.len s)))` prints the term back**
   (`(((str.len s) (str.len s)))`) instead of a numeral.
4. **`(set.card (bag.setof b))` is rejected**: `operand of set.card must
   have a (Set X) sort` – `bag.setof`'s result sort is not `Set`.
5. **Datatype declarations deviate from the standard**: every constructor,
   nullary ones included, must be wrapped in its own parentheses
   (`(((nil) (cons …)))`); the standard's bare `nil` is a parse error.
   Parametric datatypes are not accepted. The spec records the departure
   (`spec/system/smtlib.md` §8.1); the fix is a parser change.
6. **The CLI's `--interpolate` reports no interpolant** even for `x > 5 ∧
   x < 3`: the proof log tags axioms per clause rather than per
   assertion, so no premise matches (the mode's own error text says so).
7. **`QF_S`, `QF_FP` and many `QF_NRA` goals answer `unknown`** that a
   reference solver decides (`s ++ t = "abc" ∧ len s = len t`;
   `x² + y² = 1 ∧ x = y`). Recorded as "today" in `theory-guide.md`.
8. **`nixie-heap` does not build alone**: `cargo build -p nixie-heap`
   fails on `rustc_hash::FxHashMap` (the workspace `rustc-hash` is
   `default-features = false`; the crate relies on another member turning
   the `std` feature on through unification). `cargo build --workspace`
   is fine.
9. **Rustdoc that the rewrite did not reach**: `nixie/src/lib.rs` still
   documents a `proof` feature of the meta-crate that ADR 0010 removed;
   `nixie-sat/src/lib.rs` cites a vendored `tools/` LRAT checker that is
   not in the tree; `nixie-theories/src/lib.rs` describes the `Theory`
   trait with `assert_literal`/`propagate`/`explain`/`backtrack` methods
   it does not have. These are source comments and were left alone.
10. **SMT-LIB `minimize`/`maximize`/`assert-soft`/`get-objectives` are
    unsupported commands**, although ADR 0011 and the old READMEs said the
    solver executes them. The CLI's `--optimize` help text claimed it too
    and was corrected; ADR 0011 was rewritten to say what is true: OMT is
    the library/server/wasm API.
11. The wasm guides under `guides/wasm/` were moved, not re-verified; their
    headers say so.

## Not done

- The bench harness READMEs (`bench/*/README.md`, `METHODOLOGY.md`) stayed
  beside their harnesses, with their links fixed; only their result
  records that lived in `docs/` moved. `bench/migration034/*.patch` still
  name `docs/ARRAY_THEORY_PLAN.md` inside the patch text (historical).
- `scripts/round4/README.md` and the wasm wrapper/example READMEs were left
  as they are apart from link fixes.
- No source change except the `--optimize` help string in
  `nixie-cli/src/main.rs` and path references in comments.

## How to continue

- A finding above becomes an issue with a reproducer from the probes in
  the guides; a fix lands with its regression test and updates the
  guide's "today" column.
- When a guide's statement is re-verified, change the commit in its header.
- A new specification page is listed in `spec/system/README.md`; a new
  decision gets the next ADR number and a row in `spec/ADRs/README.md`.
