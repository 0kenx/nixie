# A difference-logic equality through its two bounds: measured, landed as a knob

> **Study** – dated 2026-12-15; issue #150, first half – "measure rewriting
> difference equalities first".  The mechanism is built as the `NIXIE_EQ2INEQ`
> arm, off by default: on the QF_IDL corpus it is a large net gain with no
> verdict flip, and a severe, family-local loss.  `main` at `b0791171` is the
> base.

## Question

On QF_IDL goals every `=` between integers becomes a trichotomy, `eq ∨ lt ∨
gt`, with two strict atoms minted for the search to decide.  Z3's
`setup_QF_IDL` sets `arith.eq2ineq` instead: the equality is its two bounds,
`a ≤ b ∧ a ≥ b`.  The issue measured, by rewriting the files textually, a
`qlock` cell from `unknown` to `sat` and conflict levels falling from the
full height of the assignment to near its root on three `asp` cells.  What
happens when the solver does it itself?

## What was built

Under a declared `QF_IDL`, at every site that emits an equality's split –
the assertion-time walk over disequalities and `distinct`, and the check-time
pass over every equality – the clause is `(a = b) ↔ (a ≤ b ∧ a ≥ b)` over the
two comparison atoms, and no strict atom is minted.  The clauses are
tautologies of a total order, so nothing can go wrong by construction; the
question is only where the search goes.  The gate is the declared logic, as
in z3: a goal that declares no logic is decided by routes known only at check
time, and there the bounds added to the assertion-time trichotomies made a
mixture that lost the queens family outright (`queen56-1`: `sat` →
`unknown`).  Undeclared goals, the TLA+ front end's among them, are untouched.

## The issue's cells

| cell, 10 s | base | knob on |
|---|---|---|
| `qlock-4-10-32.induction` | `unknown` (5,202 conflicts by the trace; `sat` in 9,677 at 50 s) | `sat`, 480 conflicts, 4,178 decisions |
| `asp/HamiltonianPath/gryzzles.37` | `unknown`, 389 conflicts at mean level 259 | `unknown`, 392 at 55 |
| `asp/HamiltonianPath/gryzzles.39` | `unknown`, 498 at 118 | `unknown`, 307 at 63 |
| `asp/SchurNumbers/20.6.schur` | `unknown`, 7,388 at 27 | `unknown`, 12,721 at 13 |
| `asp/Sokoban/duthen-990602.37.steps.10` | `unknown`, 20,143 at 29 | `unknown`, 27,490 at 38 |

The conflict counts in the last four rows are with the decision trace on, in
ten seconds.  They are the dense-closure cells of the issue's second half, and
the bounds do not decide them.

## The corpus

Every QF_IDL file declares the logic, so all 2,528 are on the arm.  Both arms
per cell, back to back, order alternating, 10 s, the host at load 60–140 for
most of the run:

| | base | knob on |
|---|---:|---:|
| solved | 1,252 | 1,326 |
| `unknown` → `sat` / `unsat` | | 97 / 12 |
| `sat` / `unsat` → `unknown` | | 32 / 3 |
| `timeout` ↔ `unknown` | | 10 |
| decisive flips (`sat` ↔ `unsat`) | | 0 |

Of the 1,218 cells both arms finish, 493 carry identical counters and 567
changed: 339 with fewer conflicts, 386 with more, geomean 0.74 over the
changed.  By family, solved:

| family | n | base | knob on |
|---|---:|---:|---:|
| jobshop-BohanLi | 120 | 22 | 41 |
| job_shop | 120 | 51 | 70 |
| qlock | 72 | 26 | 42 |
| schedulingIDL | 280 | 223 | 239 |
| asp | 495 | 31 | 37 |
| queens_bench | 296 | 173 | 167 |
| Averest | 252 | 240 | 240 |
| parity | 248 | 100 | 101 |

**The 154 changed cells again at 30 s**: 105 → 135 solved, 39 gains (jobshop-
BohanLi 15, job_shop 11, qlock 6, Averest's sorting programs 5, asp 2) and 9
losses (seven `Averest/buble_sort`, `queen82-1` and `queen83-1`).  The other 26
losses of the 10 s run were the cap: the arm solves them in 10–30 s.

**Alone, no cap pressure** (120 s):

| cell | base | knob on |
|---|---|---|
| `Averest/buble_sort/BubbleSort_live_blmc006` | `sat`, 3 conflicts, 385 decisions | `sat`, 8,360 conflicts, 756,474 decisions |
| `BubbleSort_safe_blmc011` | `sat`, 125 conflicts, 7,255 decisions | `sat`, 9,406 conflicts, 752,225 decisions |
| `queens_bench/n_queen/queen82-1` | `sat`, 1,730 conflicts | `sat`, 6,645 conflicts |
| `jobshop10-4-5-5-2-4-24` | `sat`, 29,558 conflicts | `sat`, 5,374 conflicts |
| `mathsat/fischer/FISCHER12-10-ninc` | `unsat`, 67,256 conflicts | `unsat`, 79,415 conflicts |

## Why it is not the default

`spec/system/measurement.md` §6.8 lets a sound-by-construction mechanism
flip the default on "no obvious regress".  Nine cells going from a
three-conflict model to three-quarters of a million decisions is an obvious
regress, whatever the net; and the flip list does not separate the shapes.
The gaining qlock cell holds 4,385 positive difference equalities under 1,888
`ite`s and no negated one; the losing queens cells are 9,963 negated
equalities and nothing else – as is the gaining jobshop family (720 negated,
0 positive); `buble_sort` loses with 203 positive and 112 negated beside 784
`<=`s, and fischer loses 18 % with 262 positive ones.

A false default phase on the two bound atoms was tried, on the reading that
the reverse clause lets a true-first phase volunteer "equal": no help
(`BubbleSort_live_blmc006` 8,360 → 5,627 conflicts over 684,409 decisions;
`queen82-1` `unknown`; qlock 480 → 1,175; jobshop 5,374 → 882).  Withdrawn.

So the mechanism lands as a knob's arm, `NIXIE_EQ2INEQ=1`, for whoever takes
up the losing shape: why a satisfiable sorting program is a three-conflict
model over strict atoms and a 750,000-decision search over bounds.

## The default arm

With the knob off every split is the trichotomy the base emitted; the three
cells above carry the base's counters exactly.  The paired SMT probe over
both standing sets: every verdict and counter identical.  The differential,
270 cells with `--validate-models`, on the gating build: 190 solved, 0
disagreements, 97 `sat` models valid and none invalid; the sample's own qlock
cell `timeout` → `sat`, and `queens_bench/super_queen/97-1` `sat` → `timeout`.

## Tests

`nixie-solver/tests/dl_equality_bounds.rs`: a ladder of two differences,
`unsat` at three and `sat` at four, under `QF_IDL`, `QF_LIA`, `ALL` and no
logic, on both arms; asserted disequalities of differences and a `distinct`,
both ways; and `qlock-4-10-32.induction` named by its bytes (FNV-64) and
decided inside a 6,000-conflict budget with the knob on – `unknown` without
it.  `encode/tests.rs`: the assertion-time split and the check-time pass under
the knob and a declared `QF_IDL` mint the two bounds and no strict atom, under
no logic or `QF_LIA` the strict pair and no bound, and with the knob off the
declared logic keeps the trichotomy.

## Reproduction

```sh
NIXIE_EQ2INEQ=1 nixie --stats smt-lib/non-incremental/QF_IDL/qlock/qlock-4-10-32.induction.cvc.smt2
# the corpus, both arms per cell:
outputs/s215/ab_stats.sh <base> <knob-on build> 10 12 outputs/s215/idl_cells.txt out.tsv
```
