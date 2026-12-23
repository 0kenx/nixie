# The explicit search: a state answers a read once

**Date:** 2026-12-23
**Branch:** `perf/tla-read-answers`, on `main` at 0.4.7
**Engine:** `--engine=explicit`

## The question

With the checks and the steps kept by their reads (#302, #306), a third of
the largest model's run was still the properties' step checks. What are they
doing?

## Measured before it was built

- 99.99 % of those checks were found: 14 of them a step, 3.6 reads each. The
  cost was finding them, some 3,000 instructions a check.
- Over half of that was going to the value: through records and functions, for
  every check of every step, though the state is one for all its steps.
- Hashing the values of a step's second state once, the first guess, saved
  nothing (0.3 %).
- One lookup for all the checks of a step together would hit 99.6 % of the
  time here and 47 % on the model with the most properties, and save 30 % of
  the reads. Not built.

## What landed

A satisfiability solver tests a literal by the assignment, an array, whatever
number of clauses hold it. `nixie_tla::reads::Hashes` now keeps each read's
answer – its hash and its value's number – for the state or the step it is of,
and a test is a comparison of numbers. The trees of the invariants, of the
step checks and of the actions' steps are all asked through it.

## Numbers

User instructions, eight workers; output identical.

| | before | this |
|---|---:|---:|
| the largest model, whole | 306.7 G | **261.2 G** |
| the same under a refinement, whole | 307.2 G | **206.4 G** |
| the model with the most properties, whole | 51.5 G | 49.4 G |
| a larger instance of the first, 40,000 states | 266.8 G | 234.9 G |
| the same, 150,000 states | 998.8 G | **862.9 G** |

Six smaller models to 3,000 states on one worker: 23.5 G before, 22.9 G
after, none dearer. The tables are some 0.6 MB a thread.

## Left

On the model with the most properties the cost is checks made again, not
found. Kept by their conjuncts and disjuncts apart, 93 % of the work its step
checks repeat would be found (an estimated 64 % net of the lookups). On the
larger instance the invariants need their quantifiers split as well, so how
deep to split has to be judged per check. Invariants of `ENABLED` lose by it.
