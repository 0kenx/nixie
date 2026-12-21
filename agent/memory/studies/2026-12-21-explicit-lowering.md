# The lowering's tables: a fixed hasher, shared parameter lists, names without strings, children without a buffer

**Date:** 2026-12-21
**Branch:** `perf/tla-explicit-lowering`, on `main` after #273
**Engine:** `nixie-tla`'s lowering, for every engine; measured on the explicit one

## The question

Each thread of the explicit search lowers the specification for itself:
the lowered terms are `Rc` and carry memo tables of their own, so they
do not cross a thread. On the record-heavy family one lowering is 9.56 G
instructions; at eight threads that is seven of them, 62 G – the whole of
the corpus's eight-thread excess (1.34 times one thread) and four fifths
of a 1,259-state cell's CPU, where TLC's whole check is 15 s. So the
lowering was profiled on its own (`--max-states=1`, the `perf` profile
with symbols, one thread) and its tables were what it was made of.

## The profile, before

`Lowerer::lookup` 9 %; `Folder::fold` 9 %; SipHash over `&str` with
`RandomState` plus `Name::new` 10 %; the memo planner's inserts and
rehashes 13 %; allocation 8 %; `memmove`/`memcmp` 6 %. The lowering is
many passes over a tree it builds, each pass a hash table per node and a
buffer per node.

## What landed

Each step measured on the same spec, instructions of one lowering.

- **The lowerer's tables on the evaluator's fixed, fast hasher.** The
  `Lowerer` keyed its scopes, definitions, substitutions and caches by
  `String` in `std::collections::HashMap`: a lookup hashed the text with
  SipHash once per scope frame it walked. On `BuildHasher` the maps also
  iterate in one order on every run. The pointer-keyed standard sets and
  maps of the lowering and of `kera`'s `dag_size` went the same way, and
  `pin_unprimed` is generic over the hasher its callers choose.
- **Parameter lists shared, not copied.** `Def::params` and
  `Binding::Op::params` were `Vec<(String, usize)>`: every lookup of an
  operator's name copied the list and a `String` per parameter. An
  `Rc<[..]>` is one count. With the hasher: 9.56 → 7.94 G.
- **`is_ground` without strings.** The folder's groundness memo kept each
  node's free names as `Vec<String>` in a second map, re-built on every
  call: a `String` per variable occurrence, string compares against the
  binders, a text sort. The names are interned `Name`s; the cache keeps
  them as `Rc<[Name]>`, a child's are merged into its parent's without a
  re-sort (`merged`), one source alone is shared, and none takes a count
  of a shared empty list (`no_names`). 7.94 → 7.41 G.
- **`Kera::children()` without a buffer.** It returned a `Vec<&KeraRef>`:
  an allocation per node per walk, and the lowering and the search walk
  terms several times each. `Children` is an iterator over the node's own
  storage – a slice for the lists, inline arrays for two and three – that
  counts, reverses and extends a stack. 7.41 → 7.22 G; and the search
  reads 548 → 541 G on the cell of 58,056 states, since `has_prime` and
  the evaluator's walks use it too.
- **The folder builds a child list only where something was folded**, and
  walks no child already folded. 7.22 → 7.08 G.
- **The memo planner's `facts` and `wrap`**: the same merge of free names
  without a re-sort, and a child list only where a child changed.
  7.08 → 6.57 G.
- `reads_of` and `mentions_prime` are memoized per body and per node in
  the `Lowerer` (a definition's body was walked at every application, per
  parameter). No change on this spec, whose applications are small; the
  memos stay for one whose are not.

**Tried and left:** `bound_surface_names` over a set rather than a scan
of its own output. 6.57 → 7.20 G: a scan over the handful of names a
scope holds is cheaper than hashing each. Reverted.

## The numbers

- One lowering of the family's specification: **9.56 → 6.61 G** (−31 %).
- The corpus (624 cells at 2,000 states, no LTO), outputs identical
  before and after on one thread and on eight, and on one against eight:
  one thread 2951 → 2916 G, eight threads **4109 → 3790 G** (the excess
  over one thread 1.39 → 1.30 times).
- The cell of 58,056 states: one thread 548 → 541 G, eight threads
  705 → 690 G. The cell of 1,259 states: one thread 34 → 31 G, eight
  threads **110 → 87 G**, its CPU 46 → 31 s on the same cores back to back.
- Against TLC nothing here is measured anew: the family's table of the
  study before stands, with the small cell a quarter cheaper.

## Correctness

The corpus above; the TLA crates' 1,042 tests and doc tests; clippy, fmt,
the `just` gates. A unit test of `Children` over a leaf, one, two, three,
a list and a record's values – forward, backward, front and back at once,
counted – fails with a node's two children reversed.

## What is left

- **Lower once, copy to each thread.** An `Arc` tree shared by the pool
  would cost an atomic per clone on the hot path – the `Value` counts
  that were 64 % of the eight-thread profile before #268 – and its memo
  tables are each thread's to write. A deep copy in new `Rc`s is ~0.1 G
  per thread (`lower::rebuild` rebuilds every variant from its children);
  what it owes is re-keying what `Spec::prepare` keys by node's identity:
  the planner's facts, `has_prime`, the read sets, the action marks.
- The frame machine (`run_frames` 4 %, `lookup` 6 %): a lookup hashes the
  name once per scope frame.
- Three per-node passes – the folder's ground, the planner's facts, the
  search's `has_prime` – each with a table per node, could be one walk.
- `fresh_name` interns a name no surface will spell again.

## What this study does not show

The lowering of a small specification (the corpus's average is 0.2 G, and
a quarter of it may be parsing); wall-clock against TLC on a quiet
machine; the mutants.
