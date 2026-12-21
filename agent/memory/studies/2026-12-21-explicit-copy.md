# The explicit search against TLC: lowered once, copied to each thread

**Date:** 2026-12-21
**Branch:** `perf/tla-explicit-copy`, on `main` after #274
**Engine:** `--engine=explicit` (`nixie-tla-check`)

## The question

Each thread of the search lowered the specification for itself, because
the lowered terms are `Rc` and carry memo tables of their own and do not
cross a thread. Two studies made one lowering a third cheaper (9.56 G
instructions to 6.61 G on the record-heavy family); at eight threads
there were still seven of them, 46 G: the whole of the corpus's excess
over one thread, and four fifths of a 1,259-state cell's run. The
question was how a thread gets the lowered terms without lowering them.

An `Arc` tree shared by the threads is not the answer. It would put an
atomic on every clone of a term in the evaluator's frame stack, on the
nodes every thread walks – the `Value` counts that were 64 % of the
eight-thread profile before #268 – and the memo tables inside the terms
are each thread's to write, so they would be copied anyway.

## What landed

**A flat form of a term, and a copy per thread.** `nixie_tla::flat`:
a [`FlatTerm`] is a lowered term as an array, each node after its
children and pointing to them by index, a node the terms share being one
entry. `Encoder::push` appends a term's nodes not yet in the array
(post-order, an explicit stack); `FlatTerm::build` rebuilds them in index
order as a thread's own `Rc`s, a `Kera::Memo` with a table of its own.
The two matches over the kernel are exhaustive: a variant added to `Kera`
stops the build until it crosses. `FlatTemporals` does the same for a
temporal property.

`nixie-tla-check`'s `Packed` is a prepared `Spec` in that form: every
term it holds in one array (`Init`, `Next`, the invariants and action
invariants, the properties' terms, the safety conjuncts, the fairness
instances' guards and steps, the constraints, the `RecDef` bodies), the
roles of `Next`'s nodes by index, and the rest as it is. The calling
thread lowers once and packs once (`Spec::packed`); each pool thread
builds its copy (`Spec::unpacked`) instead of lowering, the roles keyed
by its own nodes' addresses. `Setup`, which served the per-thread
lowering, is gone, and `Spec` with it has no lifetime. The corpus runner
and the action table of the reduction are unchanged: the calling thread
lowers for both as before.

A copy of the family's terms is 890,597 nodes: 0.3 G instructions, some
340 a node; the packing 0.7 G once. The fixed part of a run at eight
threads on that family is 9.4 G where seven lowerings were 52.8 G.

## The numbers

Instructions, `perf stat` over the process, no LTO.

- The corpus (624 cells at 2,000 states): outputs identical before and
  after on one thread and on eight, and one against eight. One thread
  2916 → 2915 G (nothing changes there); **eight threads 3790 → 3208 G**,
  the excess over one thread 1.30 → **1.10 times** (1.39 before the three
  studies).
- The cell of 1,259 states: at eight threads 87 → **46 G**, its CPU
  46 → 31 → 25 s over the lowering study and this one (the same cores,
  under load). The cell of 58,056 states: 690 → 656 G at eight threads.

## What was tried and left

- **The enumerator's "mentions `'`" table, packed too.** Each thread's
  `Gen` walks the whole term once to fill it, ~0.3 G a thread here.
  Computed once over the array (a pass in the array's own order) and
  handed over as a sorted table by address: 1.6 G more in the fixed part
  (a sort a thread) for 3 G less in the search – 3 % on the small cell,
  nothing on a big one. Left out.
- **A step conjunct's verdicts shared across the layer's threads.** The
  step memo is each thread's and each layer's own, and the threads read
  the same steps again: on the small cell 21,652 readings on one thread
  and 48,627 on eight, most of the 12 G that cell still costs over one
  thread at eight. A table keyed by rows cannot be shared (a row's index
  of a value new in the layer is the thread's own, so equal keys would
  spell different values); keyed by the values of what the conjunct
  reads, it deep-hashes the record the family's conjuncts read on nearly
  every successor: 656 → 966 G on the cell of 58,056 states, 46 → 55 G
  on the small one. Dropped.

## Correctness

The corpus above. The TLA crates' tests (1,049: every cell of
`threads.rs` on every thread count against the one-threaded search), doc
tests, clippy, fmt, the `just` gates. Unit tests: every kind of node
crosses and comes back as its own, with its children in order; a shared
node stays one; a temporal property crosses; the arrays are `Send +
Sync`. In the crate: a thread's copy of a prepared specification is the
lowering's own – term for term by `Debug`, role for role with the two
`Next`s walked together – in nodes of its own. A `LET` decoded with its
value and body swapped fails both.

## What is left

- The small cell's remaining excess is the per-thread, per-layer step
  memo (above). A key it could afford would be the rows of a layer's
  values interned as they are generated – the interning that the merge
  does today, done as the threads go.
- `Kera::Value` nodes share their `Arc`s with the calling thread now,
  where each thread folded its own constants before: a count on a line
  every thread touches, once a read. Not visible in the instruction
  counts; the cache events of a quiet machine would say.
- The cache side of eight threads (cycles per instruction 0.60 → 0.73 on
  the family), unchanged by this study.
- The mutants (1,799 cells) on a final tree, as the studies before owe.

## What this study does not show

Wall-clock against TLC on a quiet machine; the mutants; the lowering of a
small specification, where the fixed part is parsing's share.
