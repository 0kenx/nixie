# 0018 – Search changes are measured against a matched null at deterministic counters

**Date:** 2026-11-28 · **Status:** accepted

## Context

A CDCL search is chaotic: perturbing it anywhere – the seed alone –
changes the trajectory, so a measured effect is the idea's merit plus a
reshuffling term of the same order. Changes had been landed on soundness
verification alone while aggregate solving cost regressed, and wall-clock
tuned heuristics had "won" against noise. Without a control, a win and a
coincidence are indistinguishable.

## Decision

1. The primary metric of a search change is a deterministic work counter
   whose coverage of the changed work is verified; wall-clock time is
   reported separately and is never a policy input.
2. Every heuristic comparison ships with a matched null – a placebo that
   perturbs the search as hard as the change and differs only in the
   claimed content – and the reported quantity is the treatment's effect
   over the null's.
3. Baselines are distributions over at least ten seeds, paired across arms
   by common random numbers; hindsight-selected configurations are
   replayed at a fresh seed.
4. A geomean effect within ±5% is neutral; claims of improvement are
   pre-registered with their falsification criteria; a heuristic climbs
   the ladder telemetry → shadow → flag-gated A/B → default flip.
5. Every commit that touches a solving path clears a landing gate against
   a pinned baseline binary at deterministic counters: a verdict mismatch,
   a solved-count drop or a cost regression beyond the band fails it.
6. Every run is recorded once in a per-machine, content-addressed result
   store and reused; an existing cell is never re-run for a nicer number.
7. A sound-by-construction mechanism may be enabled by default on a
   screening with zero verdict disagreements and no solved-count loss; a
   measured gain is not the bar for it, and a measured loss reverts it.

## Consequences

- A performance claim in this repository names its null, its seeds and its
  counter; a claim without them is not made and is not accepted.
- A landing that regresses the search is caught before it lands, at the
  cost of running the gate on every solving change.
- Negative results are first-class: a cancelled idea with a recorded
  verdict is a finished step.
