# The explicit search against TLC: a state is offered once

**Date:** 2026-12-21
**Branch:** `perf/tla-explicit-scaling`, on `main` after #272
**Engine:** `--engine=explicit` (`nixie-tla-check`)

## The question

After an operator's argument was read once (the study before), the family
of record-heavy cells was at parity with TLC at eight threads and under it
at one: on the two cells it lost at eight, one thread cost half of TLC's
CPU. So the work was gone and the threads were not sharing it: eight of
them cost 2.4 to 2.6 times one thread's CPU where TLC's eight workers cost
1.0 to 1.1 times one worker's.

The question was where the excess is – instructions (work done twice) or
cycles per instruction (the cache) – since the two call for different
fixes.

## What was found

On the cell of 58,056 states that loses the most at eight threads, with
`perf stat` over the whole process, one thread against eight:

| | one thread | eight threads |
|---|---:|---:|
| instructions | 541 G | 825 G (1.53×) |
| cycles per instruction | 0.60 | 0.73 |
| L3 load misses | 275 M | 660 M |
| L3 store misses | 114 M | 355 M |

Two fifths of the CPU excess is instructions, so work was being done
twice.
Temporary counters over every kind of reading the search makes, one
thread against eight on the same cell:

| | one thread | four threads | eight threads |
|---|---:|---:|---:|
| states expanded | 58,056 | 58,056 | 58,056 |
| successors generated | 1,581,240 | 1,581,240 | 1,581,240 |
| `fresh` (constraints, invariants, offer) | 58,056 | 75,601 | **82,238** |
| invariant readings | 1,026,240 | 1,386,507 | **1,527,721** |

The counter that is reported – the invariants' evaluations – was the same
on every thread count, because the merge reconstructs it from the order of
the one-threaded search; the readings were not. A successor that is new
to the search's index but already **pending in another thread's
handback** was made `fresh` again: its state constraints read, every
invariant read, a candidate offered – and the merge dropped the
duplicate. In a layer whose new states are reached from several parents,
that was two candidates in five.

The rest of the instruction excess is the seven pool threads lowering the
specification for themselves (9.5 G instructions each here, 62 G in all:
`--max-states=1` costs 9.6 G on one thread and 71.7 G on eight), and the
remainder is the in-layer invariant memo, which is each thread's own
(a projection another thread evaluated this layer is evaluated again: 3 %
of the readings). The cycles per instruction are the cache: eight lowered
specifications and eight memo tables where one thread has one.

## What landed

**A state is offered once.** The layer keeps what its threads have offered
(`Offers`), and a thread that finds a successor among them takes its edge
to the offer – `Target::Pending { w, c }`, the offering thread and its
candidate – instead of offering it again.

- Keyed by the state's **values**, not its row: a row is over the search's
  tables and the offering thread's own, so another thread's row of the
  state spells other values at the local indices. The key is one deep hash
  of the state's variables per new state, and it is not built at all on
  one thread (`Layer::shared`): the ungated version cost 1.9 % of the
  corpus's instructions at one thread for nothing.
- The generation the thread found the state at is recorded (`Handback::
  again`), and **the merge gives the state the earliest of its
  generations in the layer** – its place in the order, its parent, and an
  event in it. Without that, a state offered by the thread that reached it
  tenth would take its index tenth, and the trace of a violation in it
  would name the tenth parent: the one-threaded search reaches it first.
- A step conjunct on an edge to a state another thread offered is read
  without the step memo (there is no row here to key it by); a fairness
  clause's step on such an edge is read by evaluating the step on the
  values the layer holds the state by (`Offers::by_ref`, kept in the
  layers that read the facts), as the pass over the graph would – whether
  or not the enumerated rows are complete, as they decide an edge by a row
  this one has none of here.

Two threads that reach a new state in the same instant still both offer
it (7 in 58,056 here); the merge drops the second as it always did.

**The test** (`nixie-tla-check/tests/threads.rs`): a layer of 201 states,
every fifth of which steps to one state, with the invariant failing in
that state alone and the first of those parents slow to expand where the
others are quick – so the threads offer the state from a parent the
one-threaded search reaches later. TLC 2.19: `Invariant Low is violated.`,
`x = 0` then `x = 10000`, 202 generated, 202 distinct, depth 1. Every
thread count reports the one thread's trace and counters. With the merge's
adoption of the first generation removed, two threads report `x = 10` as
the parent, 206 states and 212 generated; the test fails.

## The numbers

Instructions, `perf stat` over the process, no LTO, one cell of 58,056
states (the one above):

| | one thread | eight threads |
|---|---:|---:|
| before | 541 G | 825 G |
| after | 548 G | **705 G** |

The excess at eight threads went from 284 G to 157 G; of what is left,
62 G is the seven lowerings. CPU on that cell at eight threads: 228 s to
152 s (the box at load 44 to 91 throughout; the instruction counts are
the numbers, the CPU seconds are indicative).

The family against TLC 2.19, both on cores 0–7 with eight (`-workers 8`,
`--workers=8`), alternating per cell on one snapshot, before and after
(seconds; the box at load 44 to 91 for the first run and 49 to 96 for the
second, so the wall-clock columns are rough and the sums are the reading):

| cell, by states | TLC wall | TLC CPU | before wall | before CPU | after wall | after CPU |
|---|---:|---:|---:|---:|---:|---:|
| 180,310 | 304 | 976 | 342 | 776 | 294 | 673 |
| 120,309 | 309 | 1,002 | 354 | 719 | 271 | 627 |
| 58,056 | 53 | 161 | 93 | 193 | 170 | 203 |
| 57,244 | 510 | 1,638 | 276 | 874 | 256 | 813 |
| 50,021 | 51 | 227 | 98 | 316 | 133 | 285 |
| 37,838 | 96 | 328 | 84 | 239 | 139 | 251 |
| 36,641 | 102 | 270 | 120 | 277 | 115 | 248 |
| 1,259 | 12 | 15 | 43 | 66 | 30 | 52 |
| **sum** | 1,437 | 3,616 | 1,410 (0.98×) | 3,464 (0.96×) | 1,407 (0.83×) | 3,150 (0.68×) |

The three cells that still lose are the two where the states of a layer
are reached from many parents and one thread costs half of TLC's CPU
(58,056 and 50,021 states: 1.9 and 1.3 times TLC's wall under this load,
on the day's second run 1.2 times its CPU), and the small one, where the
seven lowerings are most of the run (1,259 states: TLC's whole check is
15 s CPU). The cache and the lowerings are what is left; one thread against
TLC is unchanged by this study (the gate keeps its path as it was).

## What was tried and left

- **The in-layer invariant memo shared across threads** (the 3 %): its
  keys are projections of rows, and a row's local indices are a thread's
  own; sharing the table would need the keys spelled in values, which is
  a deep hash per new state per invariant. Not worth 3 %.
- **Lazy lowering in the pool threads**: a thread would lower when the
  first shared layer begins rather than on waking. `SMALL_LAYER` is 32, so
  every model that is not a chain shares its first layer; nothing is
  saved where the lowering matters.
- **Sharing the lowered specification** (`Arc` terms): every read of a
  term would be an atomic on the lines every thread reads – the hot nodes
  of `Next` above all – where `Rc` is one increment. TLC's workers read
  one specification because a GC has no counts to keep; that is the
  representation question the study before names, not a fix to try here.
- **The cycles per instruction** (0.60 to 0.73): eight threads' private
  terms, memos and evaluators in one L3. Attributing it needs cache-event
  profiles on a quiet machine.

## Correctness

The corpus (624 cells at `9ed354a9b`, 2,000 states each): outputs
byte-identical (digest, distinct, generated, depth, outcome) before and
after on one thread, and after on one and eight threads. The test above
with its mutation. The gates: `just test` on the whole workspace (10,808
passed), doc tests, rustdoc, clippy, fmt, the fourteen `just` gates; the
code commit alone as well as the branch.

## What is left

- The lowering, once per pool thread: 9.5 G instructions each on this
  family, the whole of a small cell's cost (the cell of 1,259 states:
  TLC's whole check is 14.5 s CPU). The study after
  (`2026-12-21-explicit-lowering.md`) made one lowering 31 % cheaper and
  names what is left: a copy of the lowered terms per thread rather than
  seven lowerings.
- The cache side at eight threads: a quiet machine and `perf` with
  cache events.
- The mutants (1,799 cells) on the final tree, as the study before owes.
- Everything the study before left.

## What this study does not show

Wall-clock on a quiet machine; the corpus's mutants; the cells the
2,000-state cap does not reach in full, beyond the family's eight.
