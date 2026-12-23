# Handoff: the explicit search past RAM – the memory limit and the disk

**Date:** 2026-12-22
**Branch:** `feat/tla-explicit-disk`, on `main` at `6de163a2`
**Worktree:** `/media/data/proj/nixie-disk`
**Study:** `agent/memory/studies/2026-12-22-explicit-disk.md`

## State

The two steps of the issue are one branch, with their tests and the spec
(§3.11 item 20), committed at `4c434664`: PR #299, against `main`, open
and awaiting review.

- **Step 1, `--max-memory=SIZE`**: `explicit/memory.rs` (`Memory`: the
  resident size, the search's share of it, `over`/`within`/`reason`),
  `Spec::prepare_limited` (the limit while lowering; `SetupError::Memory`),
  the check between layers (`explicit::between_layers`), within a layer
  (`Layer::held`, `Thread::account`, `Layer::halted`), and in the graph's
  search (`prove::search`, after its product and its reachability). The
  branch is merged with `main` at `75781e0d` (#296's one shared term for
  the threads took the per-thread copies away, and with them a check
  after a thread had built its copy).
- **Step 2, `--disk=DIR` and `--disk-after-states=N`**: `explicit/disk.rs`
  (`Disk`: `states.bin` by number, sorted runs by row, `probe` as one
  merge-join per run, compaction past 16 runs, the filter of the rows
  `Bloom`, the directory removed on `Drop`), `compact.rs`
  (`Rows::base`/`droppable`/`drop_first`/`on_disk` with 64-row chunks,
  `StateIndex::rebuild`, `Projections::forget_below`, `Echo`, a `memory()`
  on every table), `Explored::spill`/`probe`/`state`/`path` (a trace reads
  the disk), the merge's ask of the disk and its check of a deferred state
  (`Thread::fresh` offers a row the filter may hold unchecked).
- The CLI: `--max-memory`, `--disk`, `--disk-after-states`, each refusal
  by name; the usage text; the report lines (`N state(s) moved to …`,
  `memory: X at the most, of Y allowed`).

## Verified

- `just t nixie-tla-check`: 718 passed, 1 skipped.
- `tests/disk.rs`: the disk at every layer (`--disk-after-states=0`), on
  1, 2, 3 and 8 threads, against the in-memory report: the same verdict,
  states, generated, depth and trace on eight cells (a deadlock, a
  violation at depth 10 and at depth 300 on a line whose every step back
  is to the disk, an action invariant, a `[][A]_v` conjunct, a fan-in, a
  constraint, a proof); the files removed however the run ends; a limit of
  one byte `Unknown` before the first state on every thread count; the
  disk refused by name with the graph, the reduction and the dump; the
  command line. `search::deferred`: every candidate offered unchecked
  (`Options::pretend_spilled`), checked by the merge, the report the
  in-memory search's, counts included.
- The corpus's invariant-only cells, each four ways (`main`, the branch,
  the disk at every layer, the disk past a thousand): the same exit,
  states, generated and depth on every cell run – the study has the
  table.
- The options off: 46.65 G instructions on `main` against 45.75 G on the
  branch over eight cells.
- The gates that read sources: clock, env, debug-only, state, cite,
  config, dead-state, unsafe, manifest, doc, audit-pub, overflow,
  ledger, fields, emrep; clippy on the crate with the recipe's flags; fmt.

## Not done

- A layer's own work – its candidates, their offers – stays in memory: a
  layer that does not fit the limit is `Unknown` with its count. The next
  step is a thread spilling its candidates as it goes.
- The invariants' memo forgets what moved; keeping the projections as
  keys instead would keep the hits and cost the room.
- The memory-driven spill is measured by hand (the study) and unit-tested
  (`chunks_to_fit`); a run under a real limit is not a test, the resident
  size being the machine's.
- `just verify` whole: the workspace clippy and `member-check` were not
  run to the end on this loaded box; the crate's were.
- The corpus on eight threads against `main`; the LTO profile; a quiet
  machine's wall times.

## Where things are

- `/tmp/nxd/`: `bin/base-checker` (the release binary of `main` at
  `6de163a2`), `bin/after-checker`, `corpus2.py` (the invariant-only
  cells, four ways, a line per cell: 8 fields each), `cmp2.py` (the
  table), `ab.sh` (instructions, before/after), `Line.tla`.
- The build pool: the release build of the branch is in the pool; the
  worktree's `./target` holds its link.
