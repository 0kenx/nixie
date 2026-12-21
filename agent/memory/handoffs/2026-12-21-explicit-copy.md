# Handoff: lowered once, copied to each thread

**Date:** 2026-12-21
**Branch:** `perf/tla-explicit-copy`, on `main` after #274
**Worktree:** `/media/data/proj/nixie-threads`
**Study:** `agent/memory/studies/2026-12-21-explicit-copy.md`

## State

Committed on the branch: `nixie_tla::flat` (`flat.rs`), `explicit::packed`
(`Packed`, `Spec::packed`/`unpacked`), the pool threads copying, the
tests, the spec §3.11 item 18, the study and this handoff. The PR is to
be opened against `main` (`env -u GITHUB_TOKEN gh …`: the environment's
token is invalid, the keyring's is good).

**Where things live now:** nothing on the root filesystem. Builds go to
the worktree's own `target/` (the data disk), and the scratch is under
it, git-ignored: `target/nx/` – `runs/` (the corpus tables and the
scripts: `corpus_run.py` with `--workers`, `cmp.py`, `ab.py`, `cpu.py`,
the patches `copy.patch`, `counters.patch`, `offers.patch`,
`lowering.patch`), `corpus/` (the snapshot at `9ed354a9b`), `sys/` (the
family's cells), `bin/` (`copy-nolto`). A `cargo clean` takes the scratch
with it: copy what must survive out first. A worktree for a verification
goes on the data disk too (`git worktree add /media/data/proj/<name>`),
and is removed after.

## What landed

- `nixie-tla/src/flat.rs`: `Flat` (one variant per `Kera`), `FlatTerm`,
  `Encoder::push` (post-order, an explicit stack, sharing kept by
  address), `FlatTerm::build` (index order, a fresh `MemoTable` a memo
  node), `FlatTemporal`/`FlatTemporals`. Both matches exhaustive.
- `nixie-tla-check/src/explicit/packed.rs`: `Packed`, `PackedSplit`,
  `PackedInstance`, `PackedRecDef`, `PackedRole`; `Spec::packed`,
  `Spec::unpacked`. `names::Actions::unpacked` and `len`.
- `explicit/search.rs`: `run` packs once when there is a pool, the pool
  threads unpack; `search::Setup` is gone, `Spec` has no lifetime.
- Tests: `flat.rs` (four), `packed.rs` (two), the spec sentence.

## Verified

- The corpus at `9ed354a9b` (624 cells, 2,000 states, no LTO), final
  code: one thread 2916 → 2915 G, 0 differ; eight threads 3790 → 3208 G,
  0 differ before and after, and against one thread.
- nextest on the TLA crates 1,049 passed; clippy with the recipe's
  flags; fmt. The gates in a scratch worktree: see the study.

## Not done

- The step memo shared across a layer's threads without a deep hash
  (the study's first leftover).
- The prime tables (+3 % on the small cell) if ever wanted: the code is
  in the branch's reflog (`wip: shared step table`'s parent had them).
- A quiet machine: wall-clock against TLC, cache events for the shared
  `Kera::Value` counts and the cycles per instruction.
- The mutants (1,799 cells); everything the studies before left.

## Gotchas

- `git checkout -- <file>` on a file with uncommitted work loses it:
  twice in one day it cost the wiring of `search.rs`. Commit WIP first;
  `git diff > patch` before any checkout; `git apply --include=<file>`
  to restore one file from a patch.
- A unit test with the same leaf under every child is blind to a swap:
  give the kinds distinct children.
- The stack encodes children right to left: the array's order is
  deterministic but not the source's.
- `perf record` on the E-cores is fine for a profile's shape; its
  `task-clock` is not comparable with the P-cores'.
