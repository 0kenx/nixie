# The explicit search: a successor's values are hashed once

**Date:** 2026-12-23
**Branch:** `perf/tla-offers`, on `perf/tla-choice-sets`
**Engine:** `--engine=explicit`

## The question

With the actions' steps and the sets they are chosen from kept by their reads,
29 % of all instructions on a larger instance of the largest model (150,000
states, eight threads) hashed whole values. Who asks?

## Measured before it was built

Seconds summed over the threads, on a busy machine:

| | times | seconds |
|---|---:|---:|
| admitting the successors | 4,522,214 | 23.7 |
| of it, whether another thread has offered the state | 419,832 | **12.8** |
| offering a new one | 150,957 | 3.0 |
| hashing a value no table knows by its address | 1,687,214 | **3.8** |
| and finding it by the hash | 1,687,214 | 2.0 |

The offers of a layer were keyed by the state's values, so that a lookup
hashed every variable of the state, and did so with the lock held. Of the
values hashed for a row, 82 % were an allocation the thread had hashed not long
before: a successor is put together from what is kept of its action.

## What landed

- **An offer's hash is its row's.** Threads number a value the search's tables
  lack each for itself, but agree on which those are, since the tables stand
  still for the layer. The hash is of the tables' numbers, and of such a value
  it is of the value's own hash, which the row had to take anyway.
- **A thread knows the last values it numbered by their addresses** (`Met`,
  1,024 of them), with their hash and their number in the variable's table. A
  value is held for as long as its address stands for it.
  `NIXIE_TLA_DEBUG_ROWS=1` compares.

User instructions on eight workers, the output the same:

| | before | after |
|---|---:|---:|
| the largest model | 200.0 G | 172.3 G |
| the same under a refinement | 157.7 G | 132.1 G |
| a larger instance of the first, 40,000 states | 152.8 G | 132.2 G |
| the same, 150,000 states | 591.0 G | 496.1 G |
| the model with the most properties | 46.4 G | 46.3 G |

Alone, the offers' hash is 5 % of the larger instance at 150,000 states, and the
values met another 11 %. 4,096 values instead of 1,024 saved no more and held
more memory.
