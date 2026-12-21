# Handoff: the stack budget's check

**Date:** 2026-12-21
**Branch:** `perf/stack-guard`, on `main` after #281
**Worktree:** `/media/data/proj/nixie-threads`
**Study:** `agent/memory/studies/2026-12-21-stack-guard.md`

## State

Committed on the branch: `nixie-tla/src/eval.rs` (seven helpers'
checks removed; `go_inner` checks every eighth level; `value_in_set`
where it recurses), the ledger's lines, the study and this handoff. The
PR is to be opened against `main` (`env -u GITHUB_TOKEN gh …`: the
environment's token is invalid, the keyring's is good).

## How to build and test now

Through the shared build slots (#281), never a private target dir:
`CARGO_TARGET_DIR` and `CARGO_BUILD_BUILD_DIR` opt out, and a private
dir is what filled the data disk. In every shell:

    export PATH=/media/data/proj/nixie-threads/scripts/cargo-slot:$PATH

- `cargo build …` leases a slot and compiles into
  `nixie/.git/cargo-slots/<n>`; final artifacts land in `./target`.
- `just t <pkg> [filter]` runs a crate's tests from an archive (the
  archive is built once for `--workspace --all-features`, shared by every
  checkout); `just test` the whole of it. `cargo nextest run` without an
  archive is refused by the shim.
- `just test-doc` holds a slot while it runs.
- `scripts/cargo-slot/cargo-slot-status` shows the slots.
- The scratch lives in the worktree's ignored `target/nx/` (`runs/`
  with the tables and scripts, `corpus/`, `sys/`, `bin/`): `cargo clean`
  would take it; nothing large goes there.
- `just recursion-gate` builds MIR into the worktree's own `target/debug`
  (it sets its own target dir, outside the pool): 11 GB a run. Remove
  `target/debug` after it; the gates' other artifacts in `target/` are
  a few hundred megabytes.
- The PR is #283.

## Verified

- nextest on `nixie-base`, `nixie-tla`, `nixie-tla-syntax`,
  `nixie-tla-check` through `just t`: all pass (1,064 in the TLA crates).
- `just recursion-gate` on the final tree: see the PR.
- The corpus at `9ed354a9b` before and after on one and eight threads:
  624 cells, 0 differ; 3393 → 3030 G on one thread, 3739 → 3340 G on
  eight.

## Not done

- A cheaper `can_recurse` (one cell, two compares; both backends).
- The guards #275 added in the other engines: unmeasured.
- **The layer's table of values** (branch `perf/tla-explicit-layer-table`,
  one WIP commit, not pushed): one table per variable per layer, written
  under a lock by every thread, makes rows comparable across threads, and
  the step conjuncts' verdicts shared – their readings at eight threads
  on the small cell went 48,627 → 21,703 – but the locks on the hot paths
  cost what the sharing saved: ±1 % on the corpus's cells, +3 % on one
  thread. Not landed. The design that would pay: a per-thread read cache
  in front of the shared table (the thread's own `Value → index` map,
  filled from the shared table's answers), so the lock is taken once per
  thread per new value rather than per successor; and the merge's append
  instead of re-interning stays.
- Everything the studies before left: the quiet machine, the mutants,
  the cache side of eight threads.

## Gotchas

- A shell that runs `cargo` with `CARGO_TARGET_DIR` set bypasses the
  slots and the disk: the earlier handoffs' `t-N`, `t-Pf` dirs are gone
  and must not come back.
- The stack guard's cost is invisible in a profile's shape (a few
  instructions in each of nine functions) and visible only in the
  count: measure `instructions:u` before and after any change to the
  evaluator.
- #275's regression was found by comparing against a number recorded
  before a merge that was not mine: keep the last measured count of a
  reference cell in the handoff, and re-measure `main` when it moves.
