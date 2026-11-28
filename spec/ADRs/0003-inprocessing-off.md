# 0003 – Inprocessing is off by default

**Date:** 2026-09-07 (recorded 2026-11-28) · **Status:** accepted

## Context

In-processing – vivification, bounded variable elimination, subsumption
rounds inside the search – is the SAT core's largest lever on the
clause-database-heavy tail and its largest hazard on model finding: the
mid-search rounds shorten the heavy tail and destroy phase-guided model
finding on a measurable class of satisfiable instances, with a strongly
bimodal outcome. The decision to keep it off is a performance decision,
not a soundness one.

## Decision

`enable_inprocessing` is `false` in every preset except the one modelled on
CaDiCaL, which runs the effort-scheduled bundle. The reason is recorded
with the preset so the off-default is never cited as a soundness matter.

## Consequences

- A landing that wants the mid-search rounds on by default needs a gating
  policy – which instances, by which measured feature – not a flip of the
  default, and passes the measurement protocol for the default change.
- The pre-search one-shot beyond the default elimination and bounded
  variable elimination is not the lever; comparisons of the SAT core state
  the preset they ran.
