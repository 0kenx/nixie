# Handoff: a state is offered once (the explicit search's threads)

**Date:** 2026-12-21
**Branch:** `perf/tla-explicit-scaling`, on `main` at `96c78034`
**Worktree:** `/media/data/proj/nixie-threads`
**Study:** `agent/memory/studies/2026-12-21-explicit-scaling.md`

## State

The change is committed on the branch with its test, the spec §3.11 item
18, the study and this handoff. The PR is to be opened against `main`
(`gh` needs `env -u GITHUB_TOKEN gh …`: the environment's token is
invalid, the keyring's is good).

## What landed

- `nixie-tla-check/src/explicit/search.rs`: `Offers` (the layer's offered
  states by their values, and by `(thread, candidate)` for the fairness
  reading), `Target::Pending { w, c }`, `Handback::again` (the generations
  at which a thread found a state another had offered), the merge's
  adoption of each offered state's earliest generation in the layer, the
  step memo and the fairness reading of an edge to a state another thread
  offered (no row here: read by evaluation, whatever `complete` says),
  `Layer::shared` (no key is built on one thread).
- `nixie-tla-check/tests/threads.rs`:
  `a_state_reached_from_many_parents_of_a_layer_is_reported_from_the_first`
  (`Fanin`: TLC 2.19 pins `Invariant Low is violated.`, `x = 0` →
  `x = 10000`, 202 generated, 202 distinct, depth 1). The mutation (the
  adoption removed) fails it at two threads: `x = 10`, 206 states, 212
  generated.
- `spec/system/tla.md` §3.11 item 18: the sentence on a state offered
  once and the earliest generation.

## Verified

- The corpus at `9ed354a9b` (624 model cells, 2,000 states, no LTO):
  before/after on one thread 0 differ, instructions 2951 → 2950 G;
  before/after on eight threads 0 differ, 4109 → 3954 G; after, one
  against eight threads 0 differ. (The runner's digest now strips the
  `on N thread(s):` line.)
- `just test` on the whole workspace at load 14 to 25: 10,808 passed
  (11 slow), 21 skipped, 281 s. Under load 50 to 110 the same run lost
  seven tests of `nixie-solver`, `nixie-spacer`, `nixie-theories` and
  `nixie-math` to nextest's slow-timeout or a time budget (all seven pass
  run alone; none is in a crate this branch touches).
- The code commit alone in a scratch worktree: nextest on the TLA crates
  (1,042 passed), doc tests, clippy with the recipe's flags, rustdoc,
  and the fourteen `just` gates pass.
- `just lint` fails on `main` itself: `cargo machete` names an unused
  dependency in six crates (`foldhash` in `nixie-tla-check` among them).
  Not this branch's; the clippy and deny steps before it pass.

## The numbers

- The cell of 58,056 states, `perf stat` over the process: one thread
  541 → 548 G instructions, eight threads 825 → 705 G; the readings of the
  invariants at eight threads 1,527,721 → 1,056,876; CPU at eight threads
  228 s → 152 s under load.
- The family against TLC 2.19 at eight threads on this snapshot, both on
  cores 0–7, before and after under load (the study has the table): the
  sum went from 0.98× to 0.83× of TLC's wall and from 0.96× to 0.68× of
  its CPU. The two cells that still lose (58,056 and 50,021 states) are
  those where one thread costs half of TLC's CPU; the 1,259-state cell is
  the seven lowerings.

## Not done

- The lowering once per pool thread (9.5 G instructions each on this
  family; the corpus's eight-thread excess is all of it, 1.34× one
  thread): a study of the lowering's own cost (the inlining), or shared
  terms, which is the representation.
- The cache side (cycles per instruction 0.60 → 0.73 at eight threads):
  a quiet machine and cache-event profiles.
- The mutants (1,799 cells) on the final tree, as the study before owes.
- The 25-cell quiet-machine table against TLC.

## Where things are

- `/tmp/nx/runs/`: `ab.py` (the TLC/nixie runner: `ab.py <binary> <tsv>
  <workers> [cell substr…]`, `AB_TIMEOUT` seconds), `cpu.py` (CPU and
  search lap of one run), `corpus_run.py` (now with `--workers`, and the
  thread line stripped from the digest), `cmp.py` (two corpus tables),
  the tables `c8-*.tsv`, `ab8.tsv`/`ab1.tsv` (before), `offers.patch`,
  `counters.patch` (the temporary counters: `fresh`, invariant readings,
  successors – apply, build, read `COUNTS` on stderr, revert).
- `/tmp/nx/sys/<cell>/`: the family's cells, staged; `/tmp/nx/corpus/`:
  the snapshot; `/tmp/nx/t-{N,B,M,Pf}/`: the no-LTO build of this branch,
  of `main`, the optimised build of this branch, and the `perf` profile
  (symbols kept) for flat profiles; `/tmp/nx/base`: a worktree at `main`.

## Gotchas

- `/bin/bash` does not exist here: a script with that shebang dies
  silently under `nohup`; launch with `nohup bash script.sh`.
- `git checkout -- <file>` on a file with uncommitted work loses it: the
  offers change was replayed from its scripts once. `git diff > file`
  before any checkout; commit WIP locally early.
- Other sessions on this box `pkill -f` build commands by pattern; a
  `cargo nextest` of this one was killed that way once (exit 143). Run
  gates to a log file and check the `rc=` line.
- TLC evaluates `\A` by recursion over the set and overflows its stack
  past a few hundred thousand elements; a constant slow guard is folded
  by the lowering and costs nothing at runtime; a set over 4,096
  elements is refused by the evaluator. The test's guard is three nested
  `\A` over 200 × 200 × 20 elements that depends on the state.
