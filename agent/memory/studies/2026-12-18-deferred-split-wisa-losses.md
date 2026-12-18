# The Wisa losses: two holes under the deferred split

> **Study** – dated 2026-12-18; the follow-up to the first slice of #145
> (`2026-12-18-deferred-strict-split.md`), which left 58 satisfiable
> QF_UFLIA goals at `unknown` under the knob and parked the QF_UFLIA
> default.  `main` at `8a74a5ef` is the base.

## Question

With the knob on, 44 `Wisa` and 14 `wisas` goals went `sat` → `unknown`.
Arithmetic was consistent at the final check and the solver's own scans
saw nothing; only the certificates did.  Why?

## Two causes

**A committed disequality nobody witnessed (the 44 Wisa goals).**  A live
disequality on a deferred pair was proposed only when arithmetic valued
both sides and they coincided.  When a side had no value, the pair was
skipped: not co-located, so "apart".  It was neither.  With the strict atom
gone, an application that occurs only under a disequality never gets a
tableau column, and the model builder completes it with a default.  On
`xs-08-06-4-5-4-1` the candidate carried `(select_format …) = 0`, a default,
and the function certificate refuses a default as evidence
("unverified function interpretation"): 951 conflicts, then `unknown`,
where `main` needs 1,394 for `sat`.  The demand now reads "not valued
apart": a side without an arithmetic value gets the split too.

**A congruence gap the repair could not see (the rest, and `main`'s own).**
`congruence_gap_splits` decides whether two applications of one function
take equal-valued arguments and divergent results, and splits on the first
argument pair still open.  Four things kept it from doing so:

- arguments were compared by a term walk that values no application
  (`(f1 x)` read `None` while arithmetic held `2`), so `f (g x)` against
  `f (g y)` never co-located;
- two argument nodes the closure had merged were compared as strangers;
- both results had to have an arithmetic value, and an application under
  `distinct` never does (`g0 (1, f0 x)`: `None`);
- the split was taken on the first argument even when that was the merged
  pair.

Values now come from arithmetic first, merged nodes are co-located, and the
split is on the first open pair.  Where arithmetic values at most one
result, the pair diverges when an asserted disequality has a foot in each
class, or joins the free one's class to a term valued like the pinned one:
the tie between `g0 (x x)` and `f0 x` in the reproduction below is
arithmetic's (an `ite` definition), not a merge.

This hole is `main`'s.  `20261218-485` (fuzz, QF_UFLIA, default
configuration, no deferral) is `unknown` on `main` and `sat` with the
repair: three `g0` applications whose first arguments are applications.

## What was considered and not landed

- **A narrower demand** (unvalued *applications* only, a plain variable
  left to its default): loses `20261220-591`, whose deferred disequality has
  a compound side with no tableau variable (`x − x` against `f1 y` at `0`).
  The refutation gate reads a settled `Eq` atom by its committed polarity,
  so the violation is no refutation of its own.  The wide rule restores
  `main`'s invariant exactly: every committed disequality is witnessed by
  arithmetic values.
- **A two-pass builder** (value everything arithmetic solved, then default)
  with distinct defaults for untracked constants that are application
  arguments: two of the 73 saved gap instances answered, both `unknown` on
  `main` as well, and none of the losses moved.

## Measurements

The box was shared with other sessions throughout (load about 20 of 20
cores, CPU pressure 34% stalled), so a 10 s wall cap is not evidence here;
the verdict at a 60 s cap and the conflict counts are.

**QF_UFIDL, the default-on logic** (landed build → fixed, 628 files): four
verdict changes at 10 s; at 60 s the three `unsat` cells that had crossed
the cap prove `unsat` again and the fourth is one more cell proved, z3
agreeing on all four.  On the 200 same-verdict cells with counters, 536,212 → 539,741
conflicts (× 1.007); geomean 1.012 over the 80 cells above a thousand; the
worst of them `OOO4`, 1,255 → 2,069.

**QF_UFLIA against `main`, knob on** (659 files): 97 `unknown` → `sat`, 4
`unknown` → `unsat`, z3 agreeing on all 101.  Nine `sat` → `unknown` at
10 s: eight decide `sat` at 60 s, and **one is real, `wisas/xs_21_31`**
(78,293 conflicts against `main`'s 6,859)**.  The first slice lost 58; the
same `wisas/xs_NN_NN` cells still pay up to ten times `main`'s conflicts
(`xs_14_24`: 74,037 against 7,480), the lazy strategy trading bound
propagation for fewer atoms.  Over the 482
same-verdict cells with counters, conflicts × 0.578 in total, 327 cells
better and 59 worse.

**Fuzz** (`uf_split_fuzz.py`, 5 seeds, 7,500 goals, no verdict
disagreement, no refuted model in any run):

| build | `unknown` |
|---|---:|
| `main` | 34 |
| fixed, landed configuration | 20 |
| fixed, knob on | 32 |

In the landed configuration the repair answers 16 goals `main` leaves
`unknown` and loses two (`20261221-1340`, `-525`), both already `unknown`
on the first slice's build.

So the defaults stand: QF_UFIDL on, QF_UFLIA off.

## What remains

The two fuzz losses above have a third shape.  On `1340` the printed model
has `y = z = 0`, so `g0 (y z)` and `z` take one value without being merged.
The third conjunct reads `(= (- z 1) (- y 0))`, false: with `y = z = 0` the
candidate could satisfy `z − g0 (x z) = y − g0 (z y)` only with
`g0 (x z)` at `0`, while the implication's antecedent needed
`g0 (x, g0 (y z))` apart from `z`.  Both are the point `(2 0)` of `g0` –
fine term by term, impossible as a function – and the printed table keeps
one row for it.  The co-locating argument is an application
arithmetic does not value, so the gap check cannot see the collision, and
no default repairs it: a congruence-closed function table is the next
slice's work.

## Gates

On the fixed binary: `just verify`, `just test` (10,592), `just test-doc`;
differential 0 disagreements, 96 models valid (four cells crossed the cap
under load – `bench_4683`, `hash_sat_05_12`, `xs_30_50`, `xs_40_50` – and
run alone are counter-identical to the landed build: 45,213, 17,894,
15,500, 16,824 conflicts); parity 177 cells, 0 disagreements; perf gate
PASS; paired SMT probe, all 25 cells paired, 1.0005 instructions.

## Tests

Four in `tests/deferred_eq_splits.rs`, mutation-checked one fix at a time:

- `a_disequality_of_two_unvalued_applications_is_witnessed_by_arithmetic`
  (QF_UFIDL, default configuration; fuzz `20261218-449`): fails without
  the demand fix.
- `a_wisa_goal_keeps_its_answer_under_the_qf_uflia_knob`
  (`tests/fixtures/wisa_xs-08-06-4-5-4-1.smt2`): fails without the demand
  fix.
- `a_congruence_gap_behind_application_valued_arguments_is_repaired`
  (QF_UFLIA, default configuration; fuzz `20261218-485`): fails without the
  gap fix – on `main` it answers `unknown`.
- `a_free_application_beside_its_argument_equal_twin_keeps_the_goal_sat`
  (the first reproduction, under the knob): `unknown` on the first slice's
  build; either fix alone answers it.

`uf_split_fuzz.py` gained `UF_FUZZ_SAVE_UNKNOWN=<dir>`: instances are a
function of the seed, so two builds run on one seed can be subtracted.

## Reproduction

```sh
python3 bench/differential/uf_split_fuzz.py outputs/s215/bin/nixie-s172g 1500 20261218
NIXIE_EQ_DEFER_SPLIT_UFLIA=1 nixie --stats smt-lib/non-incremental/QF_UFLIA/mathsat/Wisa/xs-08-06-4-5-4-1.smt2
cargo nextest run -p nixie-solver -E 'test(deferred_eq_splits)'
```
