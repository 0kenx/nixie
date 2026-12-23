# The explicit search: a check is judged by its parts

**Date:** 2026-12-23
**Branch:** `perf/tla-check-parts`, on `main` after #310
**Engine:** `--engine=explicit`

## The question

A check is kept by what it read (#302), and evaluated whole where no
evaluation read the same. An invariant is a conjunction over threads and
messages, of which a step changes what a few read. How much of the evaluation
is made again?

## Measured before it was built

Of the terms evaluated after a miss, those under a part – a conjunct, a
disjunct, a quantifier's body under a value – that was evaluated before with
the same reads:

| | split at `/\` and `\/` | and at quantifiers |
|---|---:|---:|
| invariants of the largest model, 2,500 states | 53 % | 89 % |
| step checks of the model with the most properties | 93 % | 94 % |
| its invariant of `ENABLED` | 23 % | 39 % |

## What landed

`nixie-tla-explicit/src/parts.rs`. A check that is not found whole is walked down as the
evaluator would, and each part is found or evaluated by itself, and kept true
or false. A quantifier is kept whole as well and gone into where it is not
found: better than splitting at every quantifier, or at none, on nearly every
model.

What had to be right for it to pay:

- **The price of a miss.** The first version counted for a miss the terms it
  evaluated. Its parts had made those few, so keeping the check whole was
  judged not to pay and was left off, and thousands of lookups did what one
  had done: the model with the most properties went from 49.4 G to 53.8 G. A
  miss is now priced with its parts' lookups.
- **Whether to go in at all** is judged as well, per check and quantifier, as
  the walk costs where nothing under it is found.

And to be sound: a `LET` is bound on the way down and its value is among what
tells a part, as a part that finds it bound does not read what it read.

**That was wrong for a `LET` read primed**, and found by fuzzing alone (one of
700 specifications): `LET u == x IN u' = u` was judged by `u`'s value and
proved, where `u'` is `x'`. The 553 models of the corpus have no such `LET`,
and the audit of what is kept looked at each part under the binding that was
the mistake. A `LET` is now gone into only where variables alone are primed
under it; the audit evaluates each check judged by its parts whole; and a
fuzzer aimed at primed `LET`s, which tells the mistaken build from the one
before in 21 of 250, finds nothing in 700.

## Numbers

User instructions; output identical.

| | before | this |
|---|---:|---:|
| the largest model, whole | 263.4 G | **251.1 G** |
| the same under a refinement, whole | 205.4 G | 206.5 G |
| the model with the most properties, whole | 49.4 G | 46.7 G |
| a larger instance of the first, 40,000 states | 234.7 G | **195.9 G** |
| the same, 150,000 states | 861.2 G | **761.7 G** |
| six smaller models, 3,000 states | 22.9 G | **19.6 G** |

The invariants' share of the larger instance alone, on four workers:

| states | before | this |
|---:|---:|---:|
| 40,000 | 63.5 G | 18.4 G |
| 80,000 | 103.6 G | 41.5 G |
| 150,000 | 167.5 G | 66.5 G |

So the saving on the invariants holds as the search grows (71 %, 60 %, 60 %);
that of the whole run falls (17 % to 12 %) as making the states grows to be
most of it. What is kept is within the bound there was: an eighth of
`--max-memory`.

## Left

On the larger instance 520 G of 760 G is now reading the states and making
their successors. Pricing a test of a lookup at half, now that it is cheaper,
made no difference.
