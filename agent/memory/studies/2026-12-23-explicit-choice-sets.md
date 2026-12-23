# The explicit search: the sets of the choices above the actions are kept

**Date:** 2026-12-23
**Branch:** `perf/tla-choice-sets`, on `main` after 0.4.8
**Engine:** `--engine=explicit`

## The question

Once an action's steps are kept by what the action read, what does the walk of
`Next` still cost?

## Measured before it was built

Timers in the walk, on a larger instance of the largest model stopped at
150,000 states, 71,120 expanded, eight threads. Seconds are summed over the
threads, on a busy machine:

| | times | seconds |
|---|---:|---:|
| enumerating `Next` | 71,120 | 74.1 |
| of it, the sets the `\E`s above the actions choose from | 6,258,120 | **39.7** |
| walking the actions not found | 901,864 | 14.6 |
| keeping them | 901,864 | 7.0 |
| looking the actions up by their reads | 8,877,098 | 3.9 |
| the binders' hashes, and finding an action's place | 11,907,050 | 1.1 |

An `\E i \in {j \in S : …}` above the actions was evaluated for every state,
under every value of the binders around it: 88 sets a state. In 4,806,044 of
the 6,258,120 the set was the very one, by its address, that the same
quantifier had chosen from the time before.

## What landed

A set is a leaf of `nixie-tla-explicit/src/steps.rs` as an action is: a place –
the set and the values of the binders it mentions – and a tree of what its
evaluation read. The same `Gauge` judges, by the set's node, whether looking it
up pays. Nothing else is needed: above the actions there are choices alone, so
the state and the binders are all a set can read.

User instructions on eight workers, the output the same:

| | before | after |
|---|---:|---:|
| the largest model | 250.6 G | **199.2 G** |
| the same under a refinement | 208.5 G | **158.3 G** |
| a larger instance of the first, 40,000 states | 194.7 G | **151.5 G** |
| the same, 150,000 states | 757.6 G | **591.2 G** |
| the model with the most properties | 46.5 G | 46.6 G |

## Not tried

- The binders' values are copied and compared at each lookup of an action. They
  take one second of the 74.
- A quantifier with all its members, known by the reads of them all: it reads
  too much to be found again.
