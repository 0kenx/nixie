# The explicit search: checks kept by what their evaluation read

**Date:** 2026-12-23
**Branch:** `perf/tla-read-keyed-cache`, on `main` after #300
**Engine:** `--engine=explicit`

## The question

An invariant is evaluated once per distinct projection of a state onto the
variables it *names*, and a step conjunct
likewise. On the largest model of the private corpus, checks were still
three quarters of the run: the invariants name most variables, and
`[][A]_vars` names all of them – so since 0.4.5, whose read analysis counts
the subscript as it must, the memo of the step conjuncts kept nothing at all
for properties of that shape. (The study of 2026-12-22 put 0.4.5's extra
instructions down to steps that had been passed over wrongly. That is part
of it; the memo no longer applying is the other part.)

A satisfiability solver keys a cached consequence by its *explanation*: what
the propagation used. The analogue here is what the evaluation read.

## Measured before it was built

A probe (never merged) hashed each check's actual reads. Keyed by the cells
read rather than the variables named, 95 % of the invariant work and 99.9 %
of the step work of the largest model was a repeat; on eight others 1–90 %
and 69–99 %.

## What landed

`nixie_tla::reads`: the evaluator records its reads of the state – the
variable, the indices applied, and what was used: the value, one membership,
the domain, or for `x' = x` only whether it holds. The evaluations of a check
that held are the paths of one decision tree, shared by the threads, grown by
`OnceLock` links and read without a lock. `explicit::reads` judges per check
and thread, by trials, whether it pays. Spec: `spec/system/tla.md` §4.21.

`x' = x` as one question is what makes `[A]_vars` depend on `A`'s reads and
one bit per variable, without a case of its own for the subscript.

## Numbers

User instructions and peak RSS, whole runs, eight workers; output identical.

| | 0.4.5 | this |
|---|---:|---:|
| the largest model | 874.6 G, 122 MB | **379.1 G**, 151 MB |
| the same under a refinement | 2,575.6 G, 120 MB | **373.9 G**, 110 MB |
| the model with the most properties | 96.4 G, 155 MB | 99.6 G, 182 MB |

On the last, the same binary with the cache off takes 99.5 G and 157 MB: the
3 G is what `main` gained since 0.4.5, not this. On one worker it is 96.2 G
against 97.8 G off. The whole corpus, to 2,000 states a model on three
workers: 406 s of processor time off, 309 s on.

## What was learned

- **`ENABLED` was the regression.** The first version recorded a read of
  every variable at each `ENABLED`, sorting their names each time, and
  recording cost several evaluations. The names an action mentions are now
  taken once per term, and the evaluations the oracle makes count as work,
  or the judgement undervalues what a hit saves.
- **A memo must hand on its reads.** A memoised subterm that is found was
  read by the finder as well; its entry carries the log of the evaluation
  that made it.
- **A path in one array.** Evaluations part in one answer and are then by
  themselves; a node and a branch per read took half as much again.

## Checked

552 of 553 corpus models print the same with the cache off and on (the other
runs out of time under both); `NIXIE_TLA_DEBUG_READS=1` over the same models
found no kept check that did not hold; generated specifications print the
same (600 on what landed, 1,000 on the builds before it); every mutant of the corpus that was caught before is caught.

## Not done

Keeping each instance of a quantifier by itself: it would raise what is kept
of the invariants of some models from 18 % to 91 %, and cost others more than
it saves.
