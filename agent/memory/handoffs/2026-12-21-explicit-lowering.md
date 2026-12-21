# Handoff: the lowering's tables

**Date:** 2026-12-21
**Branch:** `perf/tla-explicit-lowering`, on `main` after #273
**Worktree:** `/media/data/proj/nixie-threads`
**Study:** `agent/memory/studies/2026-12-21-explicit-lowering.md`

## State

Committed on the branch: the lowering's tables (code), a unit test of
`Children`, the study and this handoff. The PR is to be opened against
`main` (`env -u GITHUB_TOKEN gh …`: the environment's token is invalid,
the keyring's is good). `main` moved under it (a solver change,
`96818940`): rebase before pushing.

## What landed

`nixie-tla/src/lower.rs`, `lower/{actions,frames,modules,operators,scope}.rs`,
`kera.rs`, `eval.rs`, `memo.rs`, `slice.rs`; `nixie-tla-check/src/explicit/
{names,successors}.rs`, `bmc.rs`, `encode.rs`, `encode/arith.rs` and two
test files (`.children()` is an iterator now). In order of the study:
the lowerer's maps on `BuildHasher`; `Rc<[(String, usize)]>` parameter
lists; `is_ground` over `Rc<[Name]>` with `merged`/`no_names`
(`eval.rs`); `Kera::Children`; the folder's and the planner's fast paths;
`Lowerer::body_reads`/`mentions_prime` memos.

## Verified

- The corpus at `9ed354a9b` (624 cells, 2,000 states, no LTO): before and
  after 0 differ on one thread and on eight, and one against eight;
  instructions 2951 → 2916 G on one thread, 4109 → 3790 G on eight.
- One lowering of the family's specification 9.56 → 6.61 G; the cell of
  58,056 states 548 → 541 G on one thread with its output identical; the
  cell of 1,259 states 110 → 87 G at eight threads.
- nextest on the TLA crates 1,042 passed; doc tests; clippy with the
  recipe's flags; fmt. The `Children` test fails with a node's two
  children reversed.
- The `just` gates in a scratch worktree: see the study's Correctness.

## Not done

- Lower once, copy per thread: done in the study after
  (`2026-12-21-explicit-copy.md`). The scratch it names moved off the
  root filesystem: see that handoff.
- The three per-node passes as one; `lookup`'s hash per scope frame;
  `fresh_name`'s interning.
- The mutants (1,799 cells) on a final tree, as the two studies before
  owe; the quiet-machine table against TLC.

## Where things are

- `/tmp/nx/runs/`: `corpus_run.py` (with `--workers`), `cmp.py`, `ab.py`,
  `cpu.py`, the tables `c8-*.tsv` (base and the offers change) and
  `c9-*.tsv` (this batch), `lowering.patch`, `counters.patch`,
  `offers.patch`.
- `/tmp/nx/t-N` (no LTO, this branch), `t-B` (no LTO, `main`), `t-M`
  (optimised, the offers branch: rebuild for this one), `t-Pf` (the
  `perf` profile, no LTO, symbols kept: flat profiles);
  `/tmp/nx/corpus` the snapshot, `/tmp/nx/sys` the family's cells;
  `/tmp/nx/base` a worktree at `main` (remove it when done).

## Gotchas

- Measure every step: a set where a scan was cost 9 % of the lowering
  (`bound_surface_names`).
- `perf stat` on the E-cores (8–19) reads the same instructions as on
  0–7 within 2 %; `task-clock` there is not comparable.
- `--max-states=1` ends the search before its lap prints: time the
  lowering with `perf stat -e instructions:u`, not `NIXIE_TLA_TIMES`.
