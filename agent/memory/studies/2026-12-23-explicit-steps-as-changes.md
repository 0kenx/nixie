# The explicit search: a step is kept as what it changes

**Date:** 2026-12-23
**Branch:** `perf/tla-steps-as-changes`
**Engine:** `--engine=explicit`

## The question

An action's steps are kept by what its walk read. In a specification that
keeps its state in one record, every step is `r' = [r EXCEPT !.a = …]`, and
the update read all of `r`: another record in every state. The actions that
are enabled, the ones that cost, never found their steps kept.

Timed on one thread, the walks that found nothing and the keeping of what they
gave were 60 % of the expansion on a larger instance of the largest model, 26 %
on the largest model, and under 1 % on the model with the most properties.

## What landed

- **An update is no read of what it leaves.** A value handed on during a
  recorded walk goes with where in the state it came from (`reads::Of`). A read
  through it is a read of that place; any other use reads it whole.
- **What is assigned is kept as its changes**, paths and values, and a state
  that takes the step makes them in its own value.
- **A value is hashed by its parts**, whose hashes a thread remembers by
  address, so that a record with one entry replaced is not hashed whole.
- **A thread remembers the last 4,096 values it made by changes**, by the
  address of what was changed and of the changes.

Walks: 355,156 to 31,776 on the larger instance, 226,277 to 19,167 on the
largest model.

## What it gives

User instructions on eight workers, the states and the output the same:

| | before | after | |
|---|---:|---:|---:|
| a larger instance of the largest model, 150,000 states, all its properties | 476.9 G | 340.0 G | −29 % |
| the same, its invariants only | 332.1 G | 213.8 G | −36 % |
| the same, checking no properties | 264.1 G | 147.7 G | −44 % |
| the largest model | 167.8 G | 139.6 G | −17 % |
| another large model | 794.9 G | 807.4 G | +1.6 % |
| the model with the most properties | 1,036.7 G | 1,040.8 G | +0.4 % |
| a small one | 31.2 G | 31.2 G | 0 |

Release builds, one run each; a count on eight workers varies by about 2 %.
The gain is in making steps, so it is the smaller the more is checked of them.
Peak memory on the larger instance went from 447 to 363 MB with all its
properties, and from 419 to 349 MB with none.

Over the whole corpus, each model cut at 20,000 states, one thread, the 403 of
553 that take over 1 G instructions: −7.1 % in all, median −0.7 %, nine in ten
at +1.0 % or better, from −74 % to +7.0 %. 118 gain more than 2 %, 25 lose more
than 2 % and 16 more than 3 %. Those that lose are small ones whose steps are
seldom the same change twice. Cut at 2,000 states, peak memory summed over the
553 is 7.6 % more: each thread's tables are a fixed cost, which a small search
does not earn back.

## The first version cost 4 to 5 %

It was put down to a flat profile. That was wrong: the profile had too few
samples, and five models chosen by hand did not show the worst case. Running
the whole corpus did: one model was 81 % slower. What it was:

- **A wrong answer kept by address** (the 81 %, and on main as well). Whether
  a term mentions `'` was kept by the term's address without holding the term.
  One made on the way – the disjunction an `IF` stands for – was freed, another
  took its address and with it its answer, and an action taken for a guard is
  never looked up. The table now holds its terms, and so does the one of the
  names a term mentions. The same model is now 33 % faster than main.
- **Bookkeeping where nothing is recorded**: an address hash that was not
  inlined, and origins noted outside a recorded walk.
- **Parts that read all they are handed.** Kept per walk, they lost what other
  walks had found. After eight evaluations that all did so, a part goes by the
  memo every walk shares, and what it is handed is recorded as read whole.
- **State checks on a copy of the state**, whose addresses the memo had not
  seen. They now read the values the search holds.

## What was tried and is not there

- **Where a value came from, looked up by its address.** Unsound: `q.d.v` and
  `r.d.v` may be one allocation in this state and two in the next. A random
  specification gave a wrong count of states. It now goes with the value.
- **The same in the memo of a walk's parts**, keyed by addresses it did not
  hold: a freed address came round again, and 12 models took wrong steps.
- **Turning it on per action, once its lookups miss.** Of the larger
  instance's gain more than half went (56 G against 42 G, from 74 G), and the
  model with the most properties cost as much as before.

## Depth

The hash by parts recurses, and a stand-in where the stack runs low would give
one value two hashes, and the search one state twice. So it is capped by the
value's own height, 64: all that are taller have one hash and are told apart by
comparing. A remembered part keeps its height, for a value to hash alike with
and without it. Making a change goes by a loop.

## How it was checked

`NIXIE_TLA_DEBUG_READS=1` makes every walk as well and compares. Ten bugs were
planted, each in one rule, and the fix of the table by address was taken out:
each fails a test (`threads.rs`, `reads.rs`, `successors.rs`).
Such specifications need `--no-values`: an invariant proved from the values
alone is never searched, and a third of the first random ones tested nothing.
