# Handoff: what the explicit search holds in memory

**Date:** 2026-12-22
**Branch:** `perf/tla-explicit-memory`, on `main` after #289
**Worktree:** `/media/data/proj/nixie-mem`
**Study:** `agent/memory/studies/2026-12-22-explicit-memory.md`

## State

The change is one branch: `explicit/compact.rs` (new), `memo.rs` (one
allocation per entry, two generations), `eval.rs` (`Folder`: one table,
none for a leaf), `flat.rs` (nodes alike are one entry), `lower/actions.rs`
(marks for one term, each holding its node), `Spec::prepare` freeing as it
goes, `bmc/prove.rs` on flat arrays.

The follow-up is `perf/tla-explicit-speed`: the study's second and third
rounds, which replace `flat.rs` and the memo tables above.

## Verified

See the study's numbers and the PR.

## Not done

- Before a release: the corpus on eight threads against `main`, the LTO
  profile's memory and instructions, and the large graphs to their end.
- The second round (`perf/tla-explicit-speed`; the study's section of that
  name) has had none of the above either, nor the corpus on one thread.
