# The explicit search against TLC: what it holds in memory

**Date:** 2026-12-22
**Branch:** `perf/tla-explicit-memory`, on `main` after #289
**Engine:** `--engine=explicit` (`nixie-tla`, `nixie-tla-check`)

## The question

What does the explicit search hold, against TLC, on the mitos corpus, and
how much of it is needed – with the constraint that no cell may cost more
instructions for the saving?

TLC's resident set is its heap's, and a JVM on default flags takes what the
machine has: 1.1 to 8.1 GB on cells of the corpus. Capped at
`-Xmx128m` it is 300 to 350 MB. That is the figure to compare with, not
the default's.

## Where it was

Heap profiles (`heaptrack` over a build on the system allocator), not
guesses; three places, each the largest on some family.

1. **Preparation.** The largest model held 640 MB before its first state:
   the lowerer's tables, the folder's, and the memo planner's, each with an
   entry per node and all alive to the end of `Spec::prepare`.
2. **The memo tables**, in a long run: some 20 KB per state on the largest
   model, where the state itself is a row of `u32`.
3. **The search's own tables**: keys kept beside the values they are read
   off, a `Vec` per state, a `HashMap` entry per edge.

And per thread, a copy of every term.

## What landed

**Index-not-key tables** (`explicit/compact.rs`). A state is a row of `u32`
in a flat chunked array, and the tables over rows and values hold `u32`s,
hashing and comparing through the array. Successor lists, the property
graph and its product are flat arrays with offsets; marks are bitsets.

**One allocation per memo entry**: the inputs and the value; the key is
the inputs' identities, read back off them. The threads' table and a
copy's own hold the same one.

**Memo tables in two generations** (`memo::Entries`): a full table forgets
what was not asked for while a generation went by, where it forgot
everything at 65,536 entries. A generation is 2^14. Smaller ones save more
and cost instructions (2^13: +0.5 to 1 %; 2^11: +3.7 %, all against 2^15 on
the largest model).

**Preparation frees as it goes.** Lowering's tables go before the folding,
the folder before the plan, the plan's facts before the rebuild. The
folder has one table, not two; a leaf has no entry in any of them; a list
of free names is shared with the child it equals.

**Marks for `Next` only.** What names a step was recorded on every node of
every property.

**Nodes alike are packed once** (`flat::Encoder`): 3.3 million nodes were
1.3 million entries on the model with the most. A node with a role in
naming steps is kept apart, its identity being what is read. The
properties' formulas are not copied to the threads, which never read them.

## A defect found on the way

A step's name could be wrong in a dump (`--dump`). The marks were keyed by
a node's address and did not hold the node; lowering drops nodes, and a
later node at the same address was read under the dropped one's mark. In
11 of 127 dumps compared some label depended on it: a step that changes
nothing was named `vars`, after the tuple, and in one run `Next` in
another, by nothing but the directory it ran in. TLC's own dump of one of
them agrees with the new labels, count for count. A mark now holds its node
until the term's marks are taken.

## The numbers

No LTO, the same flags on both sides; resident set, and user instructions
by `perf stat`. The states are a cap, not the whole graph.

| one thread | `main` | after |
|---|---:|---:|
| the largest model, 1,200 states | 693 MB, 38.7 G | **366 MB, 38.2 G** |
| the model with the most properties, 1,200 states | 1,455 MB, 87.3 G | **758 MB, 81.4 G** |

| eight threads, 5,000 states | `main` | after |
|---|---:|---:|
| the largest model | 2,498 MB, 129.7 G | **1,038 MB, 126.0 G** |
| the model with the most properties | 3,264 MB, 215.0 G | **1,588 MB, 166.3 G** |
| two smaller families, summed | 382 MB, 37.0 G | **223 MB, 36.3 G** |

The corpus, 553 configurations at 1,200 states on one thread: every
verdict, count and message the same. `--dump` and `--reduce` on one
configuration per model, one thread and six: the same but for the labels
above.

Not measured when this was written: the corpus on eight threads against
`main`, the shipped (LTO) profile, and the large graphs to their end.

## What was left

- **A thread's copy**, now the largest part with eight threads on the model
  with the most properties: 112 MB each. What is in it is the step
  conjuncts, which every thread reads. `Kera` is 64 bytes and 16-aligned
  for the `i128` in a value; 48 would need the value and the two widest
  variants boxed, across the encoder too. Not done.
- **Binders renamed apart** keep copies of one definition from being one
  entry. Numbering binders by depth would merge them, and would have to be
  right about capture.
