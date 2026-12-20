# Handoff – the explicit search against TLC on one core and on eight

> **Handoff** – 2026-12-20, the session after [the threads](2026-12-19-explicit-threads.md):
> `perf/tla-explicit-threads`, rebased onto `main` after #238, #245 and
> #265 (25 commits on `main`, not pushed), ten of them this session's.
> Read with [the study](../studies/2026-12-20-explicit-perf.md), which has
> the numbers and the method.

## Read first

- The study: what was measured, what landed, what was tried and left.
- The contracts: `spec/system/tla.md` §3.8–3.10 (a name is an index;
  the state-only memos; the record overlay), §3.5 (a quantifier under a
  conjunction is temporal), §4.14 (the facts by enumeration, the guards
  decided once, the step conjuncts kept by what they read, a conjunction
  searched conjunct by conjunct).

## What landed

In the order of the commits:

1. `NIXIE_TLA_TIMES` reports each phase's CPU time before its wall time,
   then the memory held at the lap (`bmc.rs::Times`).
2. A `Name` is an index with the hash of its text, the table in `OnceLock`
   chunks (`kera.rs`; no `unsafe` – the crate denies it). `Kera::Str`
   holds a `Name`. `memo::plan_state` for the fairness steps and the
   properties' step conjuncts; `Ident::Name`.
3. The facts by enumeration (`explicit/search.rs`, `Thread::fairness_on`):
   a step's successors enumerated once, edges compared by row; one past
   the edges' count reads by evaluation. The step with a tuple subscript
   is `~(v' = v)`. `NIXIE_TLA_DEBUG_FACTS` still audits.
4. The step conjuncts kept by the two states' projections
   (`Spec::step_reads`, `Handback::step_memo`).
5. A set map whose element holds a membership is a map
   (`nixie-tla-syntax/src/parser.rs`, `patterns_end_at`).
6. A bounded quantifier under a conjunction is temporal
   (`nixie-tla/src/lower/temporal.rs`, `is_temporal_kind`).
7. A property that is a conjunction is searched conjunct by conjunct
   (`explicit.rs`, `conjuncts`).
8. A fairness step the enumeration cannot read is refused with its reason.
9. A quantifier's own guards are decided once
   (`explicit/successors.rs`, `Gen::hoist`): not in `Init`, not over an
   empty domain, not past a prime, a `LET`, a recursive call, nor while
   steps are named (`--dump`, which runs on the one-threaded loop).
10. An `EXCEPT` on a shared record is an overlay (`nixie-tla/src/value.rs`,
    `Fields`: `Shape::Flat`/`Shape::Over`, `gather`, `over`,
    `PairsOfRecord`); `eval.rs::update`. Functions are still copied.

## The gate

- `cargo nextest run -p nixie-tla -p nixie-tla-check -p
  nixie-tla-syntax --all-features --lib --bins --tests` – 1,036 passed, 1
  skipped; their doc tests; `RUSTDOCFLAGS='-D warnings' cargo doc`;
  clippy with the workspace's flags; the ten `just` gates.
- Each commit builds alone: the six that conflicted with `main`'s `--dump`
  were checked out and built in a scratch worktree.
- The corpus on the final tree: 526 cells, every output identical to the
  build without the last change; 502 against the pass before the
  hoisting, 453 identical, none different.

## What is left

- **Counting references** on the record-heavy model (6.2 times TLC's wall
  at eight threads, 2.4 times one thread's CPU): the redesign of `Value`
  the study proposes. The control experiment to show first: eight
  one-thread processes at full speed side by side against one process at
  1.2 times.
- **Fairness guarded by a state predicate in `SPECIFICATION`** (7 cells):
  the per-state `assumed` fact is where it lives; the search of the
  product graph must learn a guard that turns on once a state is passed.
- The composition's cells and the temporal-node cap (the day before).
- The memo tables' memory; `--workers` defaulting to one.
- Measurement under load: instruction counts (`perf stat -x, -e
  instructions:u`) and the laps' CPU time; wall-clock only on a quiet box,
  tools alternating on the same cores (`/tmp/nx/ab.py`, gone with the
  scratch).

## How to measure

- `NIXIE_TLA_TIMES=1`: per phase, CPU s (all threads), wall s, MB held.
- `perf stat -x, -e instructions:u,task-clock:u -- nixie-tla check
  --engine=explicit --config=C Model.tla`: the search's instructions are
  deterministic across machines and load; build both sides without LTO
  (`CARGO_PROFILE_RELEASE_LTO=false`, a target directory of their own) to
  compare in a minute.
- A cell without its temporal properties (`PROPERTIES` cut from a copy of
  the configuration) isolates the search from the graph.

## What the session left

- The branch at 25 commits on `main`, clean, not pushed.
- No scratch: `/tmp/nx` (the snapshot at the corpus's commit, the
  instrumented builds, the timing runs) is removed; the worktree
  `/tmp/nx/head` removed through `git worktree`.
- A discarded idea, not in a stash: scoped memos in `Next` with
  alpha-consolidation of equal subterms (a loss on every cell tried; the
  study says how much).
