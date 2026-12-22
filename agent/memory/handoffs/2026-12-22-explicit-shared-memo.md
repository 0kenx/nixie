# Handoff: the memo tables shared by the threads

**Date:** 2026-12-22
**Branch:** `perf/tla-explicit-shared-memo`, on `main` after #283
**Worktree:** `/media/data/proj/nixie-threads`
**Study:** `agent/memory/studies/2026-12-22-explicit-shared-memo.md`

## State

Committed on the branch: `nixie_tla::memo::SharedMemo` and
`MemoTable::with_shared` (`memo.rs`), `FlatTerm::memo_nodes` and
`build_shared` (`flat.rs`), `Packed::memos` (`explicit/packed.rs`), the
calling thread on a copy when there is a pool (`explicit/search.rs`), two
tests, the study and this handoff. The PR is to be opened against `main`
(`env -u GITHUB_TOKEN gh …`: the environment's token is invalid, the
keyring's is good).

Open beside it: **#284**, a one-line fix of the debug-only ledger's row
for `try_explain_equality` (`nixie-theories`), which #146 left at five
where the tree holds four: `just debug-only-gate` is red on `main` until
it lands, in every branch.

## How to build and test

Through the shared build slots (#281), as the study before's handoff
says: `scripts/cargo-slot` first on `PATH`, `just t <pkg> [filter]`,
never `CARGO_TARGET_DIR`. A failed test run keeps its scratch under
`/tmp/nixie-run.*` (the root filesystem): remove it. `just
recursion-gate` leaves 11 GB in `target/debug`: remove it after.

## Verified

- The corpus at `9ed354a9b` (624 cells, 2,000 states, no LTO) against
  `main`'s tables of the same binary line: 0 differ on one thread and on
  eight, and one against eight; 3030 → 3031 G on one thread, 3340 → 3308 G
  on eight.
- The family: the cell of 58,056 states 696 → 639 G at eight threads, one
  thread unchanged; the cell of 1,259 states 50 → 40.4 G.
- `just t` on `nixie-tla` (214) and `nixie-tla-check` (681); the
  mutation (a copy never asking the threads' table) fails both new tests.
- The gates through the slots: fmt, clippy (recipe flags), rustdoc, doc
  tests, the `just` gates – see the PR for the audit's and the
  debug-only gate's state; the latter is `main`'s (#284).

## Not done

- **The layer's table of values** (branch `perf/tla-explicit-layer-table`,
  rebased on `main` after #283, unpushed): with a per-thread read cache
  in front of the shared table, −2.7 % and −1.8 % at eight threads on the
  family's cells; on top of the shared memo tables another −4 %. Not
  landed. If it is taken up: `run` there packs inside the scope with
  `.ok()`; take the shared-memo branch's `run` (propagating, the calling
  thread on a copy).
- The recursive calls' memo (`call_memo`): each thread's; counters first.
- The cache side of eight threads: a quiet machine. The mutants. The TLC
  table on a quiet machine.

## Gotchas

- The planner memoises inside the temporal properties' step conjuncts
  before `Next`: a test looking for a memo node must look at every term
  (the `roots` helper in `packed.rs`'s tests), and bind the node's own
  `vars`, a quantifier's binder included.
- `just t pkg 'name'` is not a filter: `just t pkg 'test(name)'`.
- The one-against-eight profile's shape – everything grown in proportion,
  hashing most – is memo tables missing across threads; the counters to
  prove it are three `fetch_add`s in `MemoTable::get` and `put`.
