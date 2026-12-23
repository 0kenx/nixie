# The explicit search: what a property says of the start, and an instance's definitions lowered once

**Date:** 2026-12-23
**Branch:** `perf/tla-front-end`, on `main` at 0.4.6
**Engine:** `--engine=explicit`

## The question

With the checks kept by what they read (the study of the same day), where is
the rest of the time, and does what a SAT or SMT solver does before and while
it searches have a counterpart here?

## What the profile said

Removing the properties, then the invariants, from a configuration splits a
run. On the largest model of the private corpus, generating the states is two
thirds of it: 2.04 M successors for 37 k states. On the model with the most
properties, three quarters went to the properties, and little of that to
checking them:

- **`Init` was searched for on the graph.** A refinement, `Init /\
  [][Next]_v`, was taken apart into its step conjunct, checked as the search
  goes, and `Init`, a formula with no `[]`, left to the liveness search: a
  product with every edge of the graph, and a walk of the whole term at each
  to ask whether it mentions `'`. It speaks of the first state alone.
- **A definition was lowered at every use under an instance.** The root's
  cache of definitions without parameters does not apply there, a
  substitution being in force. One property looks through eight instances of
  the model's main module.
- What a module extends and declares was listed afresh for each name.

## What landed

- A conjunct that is a state predicate is read of the initial states, before
  the search. Where it holds of each, nothing of it is left; when that is all
  a run had for the graph, no edges are recorded. Where it fails of one, or
  cannot be evaluated, the graph search reports it as it did.
- A definition without parameters is lowered once per instance context, and
  kept in it.
- What a module sees through `EXTENDS` is read once.
- Whether a liveness leaf is read of a step is asked once per leaf.

## Numbers

User instructions and peak RSS, whole runs, eight workers; output identical.

| | before | after |
|---|---:|---:|
| the model with the most properties | 99.6 G, 189 MB | **58.4 G**, 142 MB |
| the largest model | 379.2 G | 356.9 G |
| the same under a refinement with fairness | 372.8 G | 372.4 G |

Six smaller models, 3,000 states on one worker: 36.4 G before, 34.1 G after,
all of it on one of them.

## Checked

547 of 553 corpus models print the same at 2,000 states; five ran out of time
in one of the builds, four of them in the older alone; one differs by a line of
timing that the graph search no longer run does not print. 600 generated
specifications print the same. The two new tests are cells TLC was asked first.

## Measured, not built: transitions kept by what they read

A probe (never merged) asked, of each action under its binders' values, whether
an earlier evaluation of it had read the same, `UNCHANGED x` counted as no read
of `x`. The share of the asks that had, and of all the terms `Next` evaluates
that those asks evaluated again:

| | asks | terms |
|---|---:|---:|
| the largest model, 1,500 / 5,000 / 16,000 states | 79 / 86 / 89 % | 43 / 54 / 58 % |
| the model with the most properties | 98 % | 65 % |
| four small models | 71–91 % | 9–61 % |
| a model of few large actions | 83 % | 8 % |

Treating `[x EXCEPT ![i] = e]` as a read of `x[i]` alone adds nothing: the
rest of the action reads `x` anyway. Most repeats are actions found disabled.

Skipping a step check where the step changes nothing it mentions is not worth
building: on the largest model it would apply to 68 % of the checks, and
99.98 % of them are already answered without evaluating a term.
