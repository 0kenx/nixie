# Handing the sign split to CDCL

> **Study** – dated 2026-12-14; the first precision lead of
> `2026-12-13-unsat-core-sign-split.md`, tried and reverted.  Nothing
> landed but this record.

## Question

The sound conflict core of a sign split is the union of its two branches,
a weaker clause than either branch on its own, and the search pays for it
in three tasks near the limit.  Can the split be handed to CDCL instead,
through the branch-request channel the branch-and-bound decline already
uses, so that later checks see a decided atom `u >= 0` and each side's
conflict is a clause of its own size?

## What was built

At the free-variable split in `lia_cuts_then_bnb`: record a request
`(>= u 0)` for every free variable and abstain (`Unknown`), letting the
solver's refinement round mint the atoms and re-solve.  The internal split
stayed as the fallback for a disarmed channel, a full queue, a variable
with no representable form, or a search past the round budget.

## Result: paired, interleaved, two rounds

The sixteen tasks of the previous study, base = `main` at `436ba8b0`
(the sound core), load 33–43:

| task | base | hand-off |
|---|---|---|
| `aeval-unsafe/s_split_21` | the limit | `unknown` in 0.4 s |
| `extra-small-lia/s_multipl_17` | `unknown` at 17–21 s | `unknown` in 0.1 s |
| `multi-phase/s_split_13` | the limit | `unknown` in 0–1 s |

The rest is within noise: the `DRAGON` family answers `sat` at 21–29 s on
both sides or is pushed over by the host, `svd4.c` once at 29 s.  Where
the hand-off fires, the solve gives up at once.

## Why: the atom bounds the definition, not the variable

Instrumented at the hand-off and at the minting, on four tasks:

| task | handed variables | basic | rounds minting something | rounds minting nothing |
|---|---|---|---|---|
| `s_split_21` | 175 | 175 | 29 | 16 |
| `s_multipl_17` | 40 | 40 | 11 | 7 |
| `metros_4_e2_968_e1_956` | 24 | 24 | 1 | 0 |
| `s_split_18` | 670 | 670 | 55 | 30 |

**Every free variable the split sees is basic** – a term with a defining
row, the "divergers" of `uncuttable_free_vars` – never a nonbasic.  For
such a variable `t` the minted atom is `(>= t 0)`, and what the theory
receives is a constraint on `t`'s definition: at its next hand-off `t`
still has no bound on either side (`lo=false hi=false`, 23 times for one
term), while the term's atom has been minted.  So the search abstains again
with the same request; the solver's memo has seen it, the round mints
nothing, `refine_lia_branch_requests` declines, and the solve ends
`Unknown`.  The toy instances tried (`v = 2u` with `v` pinned, the `k7`
shape and a variant) never reach the split – they are refuted earlier –
and answered correctly.

The request form itself is the mismatch: the channel was built to mint
atoms over user *variables* at a fractional branch point, where a decided
atom is a bound on that variable.

## What would make it work

1. A basic free variable needs a request that lands a bound on the
   variable: either the row's form in a spelling the theory interns onto
   the same variable, or a propagation from the new atom's row to the basic
   it equals.
2. Barring that, a one-shot hand-off per variable bounds the damage but
   cannot help: with basic variables the bound never lands, so each
   hand-off is one wasted round.
3. The other precision design: at the exit of a refuted split, replay each
   branch's core alone in a scratch solver and export it when it is a
   refutation by itself.  Measured the same day and closed – the last
   side's atoms are a refutation in 6 of 212 exported conflicts, the first
   side's in 163 but at nearly the union's size:
   `2026-12-14-split-core-measurement.md`.
