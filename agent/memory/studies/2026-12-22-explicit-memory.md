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

## The second round

**Branch:** `perf/tla-explicit-speed`, on `main` after #291. It replaces
some of the above: the packed copies (`flat.rs`, `explicit/packed.rs`) are
gone, and a memo generation is 2^10.

**One set of terms for all the threads.** `KeraRef` is an `Arc`. What a
search writes in a term is only what its memo nodes keep, so a node holds a
table per thread, on lines of its own, and the shared one. The counts that
every evaluation takes – the set of variables, the recursive definitions –
are of each thread's own allocation, or the threads would pass a line about.

**A distinct node is made once** (`lower/shared.rs`): hash-consing where
the lowering leaves a finished node. While `Next` is marked for the names of
its steps, only nodes that are values by their kind are shared.

**A node is six words**, from ten: a name is 8 bytes, and the widest
variants are boxed. An assertion holds the size.

**The folder's table is of indices**, its entries two words in chunks. A
table of the entries was 40 % of the preparation's peak.

**What mentions `'` is read once.** `ENABLED` made an enumerator each time it
was evaluated, which walked the whole action to learn it: over half the run
on the model with the most properties.

**The evaluator reads in place**: a comparison, a membership or an index of
a variable's entry does not clone it; values compare by allocation first;
`NIXIE_TLA_DEBUG_ROWS` was looked up in the environment per successor.

| | `main` before both | first round | second |
|---|---:|---:|---:|
| largest model, 1 thread, 1,200 states | 693 MB, 38.7 G | 366 MB, 38.2 G | **181 MB, 34.3 G** |
| most properties, 1 thread, 1,200 | 1,455 MB, 87.3 G | 758 MB, 81.4 G | **260 MB, 31.8 G** |
| largest model, 8 threads, 5,000 | 2,498 MB, 129.7 G | 1,038 MB, 126.0 G | **347 MB, 104.2 G** |
| most properties, 8 threads, 5,000 | 3,264 MB, 215.0 G | 1,588 MB, 166.3 G | **267 MB, 58.8 G** |

The generation of 2^10 costs 2.7 % of the instructions 2^14 does and saves
13 % of the memory (largest model, 8 threads, 8,000 states, before the rest).
Output was the same on the twelve cells measured. The corpus was not run.

## The third round

On the same branch, after #292. It replaces the memo tables of both rounds
above.

**One memo table for every node** (`memo::SharedMemo`). A table in each node
for each thread was bounded by nodes × threads × 2,048 entries, which on a
model of eighteen thousand memo nodes is no bound: at the end of its full run
the tables and what they kept were at least 420 MB of a 639 MB heap. A
decision-diagram package has one *computed table*, of a fixed size, for every
operation; so has the search now, in sets of four with the last asked for
first, a lock per set, and a small one of the same kind per thread before it.
A node holds a number that is only its own.

| shared sets (own 2^9) | full run, 8 threads | six small cells, 1 thread |
|---|---:|---:|
| 2^12 | 209 MB, 861.9 G | 136 MB, 73.6 G |
| 2^13 | 197 MB, 853.7 G | 188 MB, 73.6 G |
| 2^14 | 198 MB, 846.1 G | 255 MB, 73.5 G |
| 2^15 | 218 MB, 840.1 G | 315 MB, 73.3 G |
| 2^17 | 353 MB, 812.3 G | |
| **2^13, own 2^7** | **181 MB, 855.0 G** | **166 MB, 73.6 G** |

Before: 941 MB, 814.9 G; the small cells 212 MB, 73.0 G.

**The planner's facts are four bytes a node** (`memo::FactTable`): the lists
of free names are interned, as the folder's are. The table was the peak of
the largest model's preparation: 177 MB before, 148 MB after.

| after both | before | after |
|---|---:|---:|
| largest model, 8 threads, full run | 941 MB, 814.9 G | **188 MB, 855.4 G** |
| largest model, 8 threads, 5,000 states | 345 MB, 105.1 G | **171 MB, 109.7 G** |
| most properties, 8 threads, 5,000 | 268 MB, 62.4 G | 269 MB, 61.9 G |

Output was the same as before on ten cells at one thread, four at eight, and
the largest model's full run at eight. The corpus was not run, and these are
builds without LTO.

## The fourth round: binders by height

**Copies of a definition are one term** (`lower/canonical.rs`). Inlining
names every binder apart, so hash-consing saw nothing equal in two copies of
one body. After the lowering a binder is named by its height, one more than
the highest binder it is over: de Bruijn's idea, with names that an
environment by name can still look up. With every binder so named, the largest
model's `Next` is 109,381 nodes of 660,684, and the properties and the rest of
the model with the most of them 255,101 of 1,317,645.

| full run, 8 threads | third round | fourth |
|---|---:|---:|
| largest model | 188 MB, 855.4 G | **142 MB, 764.4 G** |
| most properties | 273 MB, 94.9 G | **202 MB, 99.1 G** |

Six small cells hold 1 to 3 MB more or the same.

**Not every binder can be.** Naming all of them gave the same output on ten
cells and next to no less memory, and was wrong: a `LET RECURSIVE` body reads
names bound around its call (`Sum(f, S)` reads `f`), which were gone. No cell
showed it; a specification of twenty lines did
(`a_recursive_operator_reads_the_binders_around_its_call`). The binders
`--reduce` crosses keep their names as well: it splits nothing where two
conjuncts share one. So do those over a `'`, and that is not a matter of
`--reduce`: the enumerator walks what follows a conjunct inside it, once per
member, so of two conjuncts that branch under a `LET` of one name the first's
second member read the second's value, and one state of three was lost without
a word (`two_conjuncts_that_branch_under_a_let_keep_their_values`). The ten
cells did not show that either.

`rebuild_renamed` had no case for a `LET`: its occurrences were renamed and
the binder was not.

## The fifth round: the lowering

With the copies merged, a run of one state held as much as a full one: the
peak was the lowering. A heap profile gave it to the hash-consing table, 82 MB
of the 159 live for the model with the most properties, more than its terms.

**A sweep freed one layer.** It forgot the nodes that only the table held, and
a forgotten node's children were still held by it when they were looked at.
It now follows each to its children, and the table never grows unswept.

**Binders are named by height as their node is made** (`lower/shared.rs`),
where the pass after the lowering could only merge copies already made. A name
carries its number, and nothing bound inside a binder is older than it, so the
occurrences are found by the newest free name of each node. The pass after
stays, for what keeps its name until the whole is known. Off for `Init` and
for recursive bodies.

| 1 worker, 1,200 states | fourth round | table alone | both |
|---|---:|---:|---:|
| largest model | 145 MB, 33.5 G | 116 MB, 34.9 G | 95 MB, 35.7 G |
| most properties | 203 MB, 40.2 G | 201 MB, 41.6 G | 156 MB, 38.8 G |

| full run, 8 threads | fourth round | fifth |
|---|---:|---:|
| largest model | 142 MB, 764.4 G | **132 MB, 766.8 G** |
| most properties | 202 MB, 99.1 G | **165 MB, 98.1 G** |

One binary's peak varies by up to 15 % from run to run: a run of one state
gave 80 to 109 MB for the largest model over five runs, and 157 to 186 MB
over three for the one with the most properties. The first table is one run
each, with a sweep that stopped early on a long chain; the second is the code
as it is.

## What names by height broke

Under a `'` the evaluator read a name in the `LET`s in force before the
environment, which is right while no two binders share one. With names by
height a `k` bound under the `'` was read as the `LET` of a guard before it, or
of an operator given an argument with the `'` in it: steps were lost, and a
violated invariant came back proved. Four of the corpus's cells showed it, as
an error; none of the ten measured did. A name by height is never bound outside
a `'` it is read under, so an entry of one is now passed over there
(`Evaluator::declared_outside`).

What finds this kind is random small specifications, `LET`s, quantifiers,
primes, arguments and recursion nested at random, on two builds: the broken one
differed on 13 of 1,500, the mended one on none of 6,000 that TLC would read.
The generator had to be told on a known-broken build: its first form, whose
guards stopped most steps and whose bound names were seldom read, found 1 in
3,000.

## A property's verdict kept by too little

Older than this work, and on `main` since 0.4.1: a step property's verdict is
kept by what the property reads, and an equation `x' = e` counted as a write
of `x`. `[][g => x' = c]_v` was then kept by `g`'s variables alone, and a step
that broke it was passed over: a false proof. The corpus's mutants found it,
five of 1,961, each with the name of the property that must fail. Comparing
two builds could not: both were wrong.

Every state variable a property names now counts, outside `ENABLED`. This
costs what had been skipped: at 5,000 states the largest model goes from 100.4
to 112.0 G, and its full run on 8 threads from 767 to 888 G, where `main`
takes 948. By property, the invariants
cost the same and nearly each step property a little more.

Tried and dropped: keeping apart what is read of the state a step is from and
of the one it is to. The key is narrower and the count was the same to 0.1 G
on four models.

## What was left

- **Folding holds the terms twice**, as named and as folded: for the model
  with the most properties it is the peak now, 106 MB live.
- **The table is still the largest item** of the largest model's lowering,
  19 MB of 56 live.
