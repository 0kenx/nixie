# The explicit search against TLC: the memo tables shared by the threads

**Date:** 2026-12-22
**Branch:** `perf/tla-explicit-shared-memo`, on `main` after #283
**Engine:** `--engine=explicit` (`nixie-tla`'s memo tables, for the search's threads)

## The question

After the copy per thread (#277) and the stack budget's check (#283),
eight threads still cost the family's cell of 58,056 states 1.21 times
one thread's instructions (575 G against 696 G), where TLC's eight
workers cost 1.0 to 1.1 times one. The one-against-eight profile showed
every function of the interpreter grown in the same proportion – `go_inner`
by 14 %, `Value`'s clone by 21 %, its hashing by 46 % – which is the
shape of the interpreter doing more work, and of memo tables missing.

## What was found

Counters on the memo tables, one thread against eight:

| | one thread | eight threads |
|---|---:|---:|
| the cell of 58,056 states: evaluations of memoised bodies | 9,065,086 | **14,063,684** (+55 %) |
| the cell of 1,259 states | 253,238 | **643,286** (2.5×) |

Each thread's copy of a lowered term carries a memo table of its own
for every memo node. A key is the identities of the state variables the
node reads, and those values live in the search's tables, which hand
them to every thread alike: a key means the same in every copy, and one
thread's miss is usually another's hit – a projection that recurs across
a layer's states is evaluated once per thread that meets it.

## What landed

**A shared table per memo node, asked when a copy's own misses.**
`nixie_tla::memo::SharedMemo`: one for each memo node of the packed term
(`Packed::memos`, by the node's index in the flat array), built when the
specification is packed. A copy's `MemoTable` holds an `Arc` to it
(`MemoTable::with_shared`; `FlatTerm::build_shared` wires it): its own
table is asked first, the threads' on a miss, and an evaluation feeds
both. The inputs are kept alive in the shared entry as in a copy's own,
so an address stays theirs while the entry does. A table of a term no
thread copies is asked alone, and nothing changes on one thread: there
is no pack and no shared table.

The calling thread works on a copy too when there is a pool, so every
thread asks the same tables; the specification it was handed is read for
the rest as it is.

## The numbers

Instructions, `perf stat` over the process, no LTO.

| | `main` | after |
|---|---:|---:|
| the cell of 58,056 states, eight threads | 696 G | **639 G** |
| the cell of 1,259 states, eight threads | 50 G | **40.4 G** |
| the cell of 58,056 states, one thread | 575.7 G | 574.9 G |

The corpus (624 cells at 2,000 states): outputs identical before and
after on one thread and on eight, and on one against eight. Instructions:
one thread 3030 → 3031 G (nothing changes there), eight threads
**3340 → 3308 G**, the excess over one thread 1.102 → 1.091 times. Small
over the corpus, whose cells are small; the family's are where the
memoised bodies recur.

## What was tried and left

- **The layer's table of values.** One table per variable per layer,
  written under a lock by every thread, makes rows comparable across
  threads, and the invariants' and the step conjuncts' verdicts sharable
  by rows: the step conjuncts' readings on the small cell went 48,627 →
  21,703 at eight threads. But its locks sat on the hot paths – a
  successor's every new value, every edge to a new state – and cost what
  the sharing saved: within a percent of `main` on both cells. With a
  per-thread read cache in front of the table (a lock once a thread meets
  a value, not once per successor) and own candidates' rows read without
  the offers lock, −2.7 % and −1.8 % at eight threads; on top of the
  shared memo tables, another −4 %. Not landed: three hundred lines of
  shared state for two percent. The branch
  `perf/tla-explicit-layer-table` holds it, rebased, unpushed.
- **The prime tables of the enumerator** (the study before): left.

## Correctness

The corpus above. A copy's memo node asks the threads' table: two copies
evaluate the node and the second finds the first's entry without keeping
one of its own (in the crate, over a prepared specification whose plan
has memo nodes); a table's own miss is the threads' hit and a table
without one is asked alone (`nixie-tla`). With the copy never asking,
both fail. The TLA crates' tests, every thread count against the
one-threaded search's report; the gates through the shared build slots.

## What is left

- The cache side of eight threads (cycles per instruction 0.60 → 0.73 on
  the family): a quiet machine.
- The recursive calls' memo (`call_memo`, keyed by arguments) is each
  thread's too: the same medicine if counters show it misses across
  threads.
- The lowering's fixed part on a small specification is parsing's now.
- Everything the studies before left.

## What this study does not show

Wall-clock against TLC on a quiet machine; the mutants; the cache events.
