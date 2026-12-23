# The explicit search: an action's steps kept by what it read

**Date:** 2026-12-23
**Branch:** `perf/tla-transition-cache`, on `main` after #304
**Engine:** `--engine=explicit`

## The question

With the checks kept by their reads (#302), making the successors was most of
what was left. Actions read little of a state, and most are found disabled for
a reason seen before. Can the steps be kept the same way?

## What landed

`explicit::steps`: a leaf of `Next` – an action under its binders' values –
has a decision tree over its reads, as a check has, whose paths end in the
successors. `UNCHANGED x` is no read of `x`; without that nearly every
successor would rest on every variable. Spec: `spec/system/tla.md` §4.23.

## Numbers

User instructions and peak RSS, eight workers; output identical.

| | before | this |
|---|---:|---:|
| the largest model, whole | 357 G, 157-191 MB | **304 G**, 177 MB |
| the same under a refinement, whole | 373 G, 128 MB | **303 G**, 132 MB |
| the model with the most properties, whole | 58.3 G, 129 MB | **45.6 G**, 129 MB |
| a larger instance of the first, 150,000 states | 3,509 G, 410 MB | **1,814 G**, 634 MB |

Six smaller models to 3,000 states on one worker: 34.1 G before, 32.3 G
after; one costs 5 % more and one 2 %, the others less. The first two rows'
RSS varies by some 30 MB between runs of one binary.

## What was learned

- **A fixed bound made it look as if it tapered off.** With 32 MB the
  largest model saved 17 % of its first 14,000 states and some 2 % of the
  rest; the bound was reached and nothing more was kept. Without it the
  saving grows with the search. The bound is now a share of the memory
  allowed: an eighth. A quarter ended a search at 25,000 states under
  `--max-memory=250M` that had fitted 40,000.
- **Count what is kept, not what was offered.** A counter in the destructor
  of an entry also counted those refused for want of room, and read as "81 %
  of what is kept is never used". A filter that kept a walk only the second
  time it was made (a cache's doorkeeper) was built on that, cost 4-9 % and
  saved nothing.
- **One of each value.** 1.6 million paths of the larger instance answer with
  55,000 distinct values. Paths that hold numbers of values, and links that
  are numbers of branches, took the search from 1,170 MB to 634 MB; a value
  whose number is known is compared by it, which paid for the interning.
- **A value hashed per state, not per read.** A fifth of the first version's
  instructions hashed the same tables for one action after another.

## Not done

Successors as differences (`EXCEPT`) from the state: the probe found it adds
no hits.
