# The deferred strict split: QF_UFIDL no longer splits every Int equality up front

> **Study** – dated 2026-12-18; issue #145, first slice: the strict split
> of an equality with a passive side is delayed, in QF_UFIDL by default and
> in QF_UFLIA under a knob.  `main` at `c74b9adc` is the base.

## Question

Every `=` between Int or Real terms got a trichotomy clause with two
minted strict atoms, whether or not either side ever occurred under an
arithmetic operator.  In `QF_UFLIA/mathsat/Hash/hash_sat_05_06` the hash
applications are compared and made distinct but never added: 5,126
conflicts and 682,539 decisions against z3's 3 and 75.  The issue proposed EUF as the equality hub with the
split on demand; its first slice is the demand alone, everything else as
it is.

## What landed

A numeric equality *defers* its strict split when a side is passive: a
variable or an application under no arithmetic operator or comparison, not
an argument of an uninterpreted function, and neither side a numeral, an
`ite` result or the variable minted for one (`NIXIE_EQ_DEFER_SPLIT`, on
for a declared QF_UFIDL; `NIXIE_EQ_DEFER_SPLIT_UFLIA`, off).

- **Asserted**, it mints nothing.  The pair is remembered
  (`DistinctState::deferred_numeric_eq_splits`, journaled so a `pop` re-arms
  it).  A pair deferred when its assertion stood alone takes its clause at
  the top of the check if a later assertion put both sides under arithmetic.
- **Wanted**, it gets its clause from one of two places.  The final check
  proposes a deferred pair whose disequality is asserted while arithmetic's
  model gives both sides one value (`propose_deferred_diseq_splits`: the
  solver emits the trichotomy through the split memo and demands it, and
  the search orders the pair); and the refutation gate does the same for a
  deferred pair a candidate model violates.  A pair the search itself
  split meanwhile is left alone.
- **Never wanted**, nothing is minted: on none of the 198 Hash cells is a
  deferred pair ever split (`RUST_LOG=nixie_solver::eq_defer=debug` stays
  silent on every one).

What a side is matters more than it looks.  Two narrowings came out of
the measurement, each restoring a loss: an `ite` result and its minted
variable are arithmetic in everything but kind (pete2/c7b_i: the interim
build that deferred them answered fifteen times slower than `main`); an
argument of an uninterpreted function takes part in congruence (uclid's
`ooo.tag14` and `ooo.tag15`, lost without it).  A numeral on either side is
the shape of a bound, and stays arithmetic by design.  The final check
also no longer probes a co-located deferred pair for an entailed equality:
the split at the end of the same check tells the search which way the pair
goes, and a probe is two simplex checks on the whole tableau.  On `c7b_i`
the skip removes 937 probes, none of which finds an entailment (13,941
conflicts either way), and the solve drops from 143.5 G to 54.1 G
instructions.

## The Hash family

All 198 files, both arms, 10 s, six jobs, the knob on.

| | `main` | deferred |
|---|---:|---:|
| decided | 110 of 198 | 183 of 198 |
| verdict changes | | 73, all `unknown` → `sat`, z3 agreeing on every one |
| conflicts, cells with counters on both arms | | geomean 0.274 over 111 |

`hash_sat_05_06`: 5,126 conflicts and 682,539 decisions → 201 and 11,291.
`hash_sat_06_17`: `unknown` → `sat`, 768 conflicts and 61,590 decisions
against 34,529 and 14.8 million.  The 55 `hash_sat_*` cells both decide
`sat` all decide in fewer conflicts (`hash_sat_04_20`, 12,886 → 221).  The
54 `hash_uns_*` controls stay `unsat`: 27 in fewer conflicts, 26 in more,
the largest increase 105 → 272 (`hash_uns_05_08`) and the largest ratio
22 → 72 (`hash_uns_03_14`).

## The rest of QF_UFIDL

The whole logic, 628 files, 10 s.

| | `main` | deferred |
|---|---:|---:|
| decided | 209 | 221 |
| verdict changes | | 12, all `unknown` → `unsat`; none lost |
| conflicts, cells with counters on both arms | | geomean 0.757 over 208 |

The 12: seven of pete2 (`c6b`, `c6bidw_s`, `c8n_i`, `c9b`, `c9n_i`,
`g6bidw`, `g8`), four of pete (`6stage-flush`, `cxs-safety`,
`fxs-bp-safety`, `fxs-bp-ex-inp-safety`), one of uclid (`ooo.rf10`).
The costliest same-verdict cells: `LamportBakery15` 991 → 1,712 conflicts,
`LamportBakery14` 975 → 1,860.

| pete2 | `main` | deferred | z3 |
|---|---:|---:|---:|
| `c10_s` conflicts / decisions | 133 / 5,456 | 126 / 4,055 | 5 / 20 |
| `c7b_i` conflicts / decisions | 18,593 / 1,153,910 | 13,941 / 446,875 | 1,147 / 7,184 |
| `c7b_i` instructions, one pinned run | 106.0 G | 54.1 G | |
| `c9idw_s` | `unknown` | `unknown` | `unsat`, 108 / 3,379 |

## QF_UFIDL on, QF_UFLIA off: why the defaults differ

The whole of QF_UFLIA with the knob on, 659 files, 10 s: 88 cells gained
(86 to `sat`, 74 of the 88 Hash; 2 to `unsat`) and **58 lost, every one a
satisfiable goal: 44 of mathsat's `Wisa` and 14 of `wisas`**.  A lost cell
goes to `unknown` in under a second with fewer conflicts than `main` needs
to answer: the search reaches a full assignment that arithmetic finds consistent, and the
published-model net refuses the model its builder makes from it
("assertion 1 is false" under the printed reading).  The solver's own scans
find no gap there; only the reading of the model as printed does, and I did
not pin down which terms diverge.  That is the next slice's material (the
issue's step 4: passive-only classes take fresh distinct model values), not
this one's.

So QF_UFIDL, where the whole logic was measured and nothing was lost, takes
the rule by default, and QF_UFLIA keeps it under a knob.  Both losses were root-caused the same day and repaired
(`2026-12-18-deferred-split-wisa-losses.md`): all 44 `Wisa` goals answer
again and one `wisas` cell is the remaining loss.

## New atoms

None.  With `RUST_LOG=nixie_solver::eq_defer=debug` on the landed binary,
no deferred split is emitted on any of the 628 QF_UFIDL files or, with the
QF_UFLIA knob on, on any of the 198 Hash files: the trichotomies the rule
withholds are never wanted there.  The same log on the split test's goal
shows the machinery alive (one split proposed, one emitted, three pairs
deferred), so the silence is the benchmarks', not the capture's.  The
demand paths are carried by the tests and the fuzz generator alone.

## The landed configuration, and its gates

On for a declared QF_UFIDL, off for QF_UFLIA and every other logic.  Two
controls, whole logics at 10 s, every search counter compared as a string:

- QF_UFIDL, 627 cells: the landed binary and the both-logics candidate are
  string-identical on every one, so the tables above are the landed
  behaviour.
- QF_UFLIA, 658 cells: the landed binary and `main` are string-identical
  on every one.

Gates on the landed binary: `just verify`, `just test` (10,588), `just
test-doc`; differential 194 solved, 0 disagreements, 99 models valid;
parity 177 cells, 0 disagreements; perf gate PASS; paired SMT probe, 25
cells, 24 pairing bit-identically and `vlsat3_f30` moved (161,328 → 91,864
conflicts inside the cap, both `unknown`; at 120 s both still `unknown`
where z3 says `unsat`; 0.9887 instructions).

## Soundness

No wrong answer in any measurement: every `unsat` above is one z3 gives
too, every gained `sat` a model z3 accepts, and the 54 `hash_uns` controls
and the 113 `unsat` cells of QF_UFIDL stand.  A random generator over the
surface (`bench/differential/uf_split_fuzz.py`: small QF_UFLIA and QF_UFIDL
goals over Int variables, applications, equalities, disequalities,
`distinct` and a few comparisons) gave 4,500 goals with both knobs on: 622
`unsat`, 3,844 `sat` with every model accepted by z3, 34 `unknown`, no
disagreement; `main` answers 7–8 of the same 1,500 `unknown` and the
landed build 8–9.

A satisfiable goal is never lost silently: it is the published-model net
or the refutation gate that answers, `unknown`, never `sat`.  The gate
itself needed the second demand path: it reads a settled equality atom by
its committed SAT polarity, which was safe only while every false numeric
equality carried a strict split, so a deferred pair a candidate model
collides is split by the collision half of the gate and not by the atom.

## Tests

`encode/tests.rs`: what defers (a passive side, a compound against a passive
variable), what does not (two arithmetic sides, a numeral, an `ite` result,
another logic, the knob off; QF_UFIDL by default and QF_UFLIA only under
its own knob), the check-time finalization of a pair a later assertion made
active, and the memo (once, and the deferral ends with it).
`tests/deferred_eq_splits.rs`: a pinned collision refuted; a satisfiable
disequality with a separating model; a disequality nobody forces left
alone; distinct arguments under a function; an arithmetic-entailed
equality against a deferred disequality; push/pop; another logic untouched.
The unsatisfiable cases pin the answer, not the path: mutating each demand
away in turn, all eight still pass, because the gate refutes those goals
through its older paths too.  The pin of the mechanism itself is the
satisfiable one: `a`, `b` passive, each tied to a bounded `u`, `v` whose
arithmetic model co-locates them while the bounds leave room apart – `sat`
with a demand, and `unknown` with both removed (QF_UFIDL on the default
configuration, QF_UFLIA with its knob on, since a lost goal here is
`unknown` and never a wrong answer).

## Reproduction

```sh
Q=smt-lib/non-incremental
NIXIE_EQ_DEFER_SPLIT_UFLIA=1 nixie --stats $Q/QF_UFLIA/mathsat/Hash/hash_sat_05_06.smt2
nixie --stats $Q/QF_UFIDL/pete/cxs-safety.smt2
NIXIE_EQ_DEFER_SPLIT=0 nixie --stats $Q/QF_UFIDL/pete/cxs-safety.smt2
python3 bench/differential/uf_split_fuzz.py target/release/nixie 1500 20261218
```
