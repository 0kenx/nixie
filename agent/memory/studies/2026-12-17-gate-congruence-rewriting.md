# Gate congruence with rewriting

> **Study** – dated 2026-12-17; issue #172, the SAT-core row of the
> performance backlog.  The gate-congruence pass of the equivalence round
> derives units as well as equivalences, and its lemmas are checked by the
> reference DRAT checker.  `main` at `089ae49f` is the base.

## Question

`QF_BV/Sage2/bench_4683` is unsatisfiable, and its CNF is nearly all
two-input gates: 103,036 binary and 110,016 ternary clauses over 72,148
variables once z3 has simplified the terms.  To the SAT core that CNF cost
21,075 conflicts; kissat needs 1,546 and 19,255 with its congruence
switched off.  The pass that was meant to close the gap recognized AND,
XOR and ITE gates and unioned the outputs of gates whose inputs already
agreed.  It never looked at a gate again: a gate whose inputs had merged,
or one of whose inputs had been fixed, stayed as it was, and no unit ever
came out of it.

## What landed

The clausal congruence closure with rewriting (Biere, Fazekas, Fleury and
Froleyks, SAT 2024), under `NIXIE_GATE_CLOSURE` (default on), in the
equivalence round where the old pass stood.

- **Finding the gates** (`congruence.rs`).  An AND of any width up to 64: a
  long clause with one binary per input, read off the implication graph the
  SSR pass has just completed, and only where the output has at least that
  many outgoing implications (one count against a quadratic scan, on every
  wide clause).  An XOR: a parity class of three to five variables, through
  the crate's `XorDetector`, each variable the output of one gate (the old
  scan found each two-input parity three times over).  An ITE: the
  four-clause scan, as before.
- **The closure** (`congruence/closure.rs`), a pure engine over a gate arena
  and a signed union-find.  Every gate is rewritten through the classes and
  the level-0 assignment as it is processed, and put back in a table keyed
  by its right-hand side.  A gate that became degenerate yields a fact: an
  AND with a false input makes its output false, one with one input left
  merges with it; an XOR's true input flips the output, equal inputs cancel,
  the output among its inputs is a parity over the rest; an ITE with a fixed
  condition selects a branch, one with equal branches merges with the
  output, and a condition equal to a branch is an AND in disguise.  Each
  merge and each unit is an event for the solver: the unit is assigned at
  level 0 and propagated, and the literals propagation then fixes schedule
  the gates around them.  Equivalences by binary clauses are fed in first.
- **Without a tracer**, the equivalences become edges of the binary
  implication graph for the SCC fold that follows, held back until the
  closure is over: the graph is authoritative for propagation, and an edge
  no clause backs must not propagate (the `si2_b03m` invariant caught the
  first draft assigning through one).  **Under a DRAT tracer**, every fact
  is logged as a lemma and the fold does not run.  Under an LRAT tracer the
  closure does not run.

What a degenerate gate still says it keeps to itself.  For `lhs = lhs ∧ rest`
the surviving implications are the gate's own binaries once the class is
folded; the same holds for every ITE whose output equals one of its three.
An earlier draft added them as clauses, 4,449 on `bench_4683`, and the
search took 66,049 conflicts where `main` takes 45,592.  A clause the
formula already contains in disguise is not free: it is one more clause in
every reduction, every LBD and every activity.  Without a tracer the closure
now adds no clause at all, and the property test holds it to that.

## The family

Through the CLI, `--dimacs`, with `main` in the second column; conflicts.

| CNF | `main` | with the closure |
|---|---:|---:|
| z3-simplified terms, 72,148 variables | 21,075 | 1,429 |
| z3 `simplify` + `bit-blast`, 147,543 variables | 3,926 | 1,379 |
| nixie's own blast, 208,123 variables | 19,435 | 20,670 |
| `bench_4683.smt2` itself | 45,592 | 45,213 |

The first row is the acceptance figure, ≤ 2 K.  On the 72,148-variable CNF
the first round merges 31,776 times (19,990 from binary clauses, 3,683
AND-congruent, 2,809 XOR-congruent, 5,294 through gates one input wide) and
derives 646 units, 622 of them a value crossing a merge.  CaDiCaL's
congruence alone, in preprocessing with elimination, vivification,
subsumption, probing, sweeping and the backbone off, fixes 26,440
variables and substitutes 29,351, where without it it fixes 23,566 and
substitutes 14,747.

The SMT file itself is not rescued: `main` solves it in 45,592 conflicts and
the closure in 45,213.  Without any congruence it takes 57,239 and more than
five minutes.  On the raw blast the closure is 6 % worse.  The gain is where
the issue put it, on the z3-simplified CNF, and it stops there.

## The sample

The 170-file stride sample of `QF_BV`, both arms, 10 s, six jobs.  Two
verdicts change, both cells the base does not finish in the cap:
`bench_1173` to `sat` (z3: `sat`) and `bench_15686` to `unsat` (the base
answers `unsat` at 120 s; z3 does not finish it in 900 s).  None to
`unknown`.  Of the cells both arms decide alike, 161 have identical
counters and 7 differ – fewer conflicts on three (`bench_646` 30,948 →
6,545, `bench_2864` 52,034 → 44,915, `lfsr_008_047_096` 77,360 → 72,516) and
more on four (`bench_4682` 35,931 → 43,927, `bench_2339` 36,014 → 43,931,
`bench_218` 14,307 → 14,928, `bench_4207` 5,349 → 5,432).  The preprocessed
dumps are identical on all 170: the closure sits below the theory layer.
Paired instructions on the nine cells that moved: geomean 0.786, the two
`sat` cells at a third of the cost, the three costliest `unsat` cells 5–18 %
more.

## Gates

On the landed binary.  Differential, 270 cells with `--validate-models`: 193
solved, 0 disagreements, 99 `sat` models valid and none invalid.  Perf gate
PASS.  Parity 177 cells, 0 wrong.  `verify`, `test` (10,574) and `test-doc`
green.  Paired probe: the 21 standing cells where the closure derives
nothing new pair identically, geomean instruction ratio 1.0016 (the pass's
own cost; worst `vlsat3_c60`, a difference-logic cell of wide clauses, at
+1.9 %); the 4 where it does move (`dlx-pc`, GrandProduct `8`, two `swap`
cells) run as trajectory shifts, geomean 0.9518.

## The proof order

Under a tracer every lemma must be RUP on what precedes it, and not every
fact is on its own.  Working each rule through:

- every AND and ITE fact is RUP on the gate's clauses, the level-0 units and
  the merge lemmas – except an ITE congruence, whose output propagates
  nothing: two ternaries on the condition, one per value, come first;
- `¬t = c ? t : e` forces `c`, but under `¬c` both `l` and `¬l` stay open:
  the unit rests on the binary `(c ∨ l)`;
- an AND that was an ITE has no clauses of its own: a conversion logs the
  long clause and the two binaries, each RUP on the ITE clauses;
- an XOR fact needs its gate's clauses *lifted* to the current
  representatives (each one propagation away from a clause of the parity
  class), and a congruence four link clauses besides.  Under a tracer only
  two-input parities yield facts.

`drat-trim` checks the closure's part of the proof on the z3-simplified CNF
(the file cut at the byte `NIXIE_GATE_CLOSURE_PROOF_MARK` reports, forward
mode, RUP only): 128,679 lemmas, every one RUP.  The check runs with
elimination switched off, for the two reasons in the last section.

## Tests, and what they failed to catch

`congruence/closure/tests.rs`: the brute-force property over 20,000 random
circuits, every unit, merge and clause checked against all assignments; the
same in tracer mode with the mini host as a forward DRAT checker, every
logged lemma required to be RUP on the clauses and the lemmas before it
(a satisfied clause skipped, as a checker skips it; the assumptions of a
check restored – the first draft of the checker leaked them into the
closure as facts); without a tracer not one clause added; and by hand: the
XOR sign, the three ITE overlaps, an output among its inputs, congruent
ANDs merging and the merge reaching the gates above.  `tests/gate_closure_soundness.rs`
puts the same circuits through the solver's own clause scan and checks the
verdict and the model against brute force.

Five rules of the first drafts were wrong – a true XOR input flips the
output where the draft flipped it for a false one; three of the four
"condition equal to a branch" cases were the other function; a `dedup`
that kept one of two cancelled inputs; the long clause of a converted AND
emitted with its output negated; and a parity wider than two inputs,
falling through to the "one input left" case and merging the output with
its first input.  The first four the property tests caught; the fifth
reached the measurements.

It did because two blind spots lined up.  The random circuits had no
parity wider than two inputs, and the CNFs of the family are unsatisfiable,
so a wrong reading still agreed with every one of them.  The 10-second
sample reported the bad build as seven more cells solved; three of the
seven (`bench_13449`, `bench_16223`, `bench_3447`) are satisfiable, and
z3 says so.  What exposed it was the 120-second paired probe on the changed
cells: there the base reaches `sat` on them and the candidate `unsat`, a
disagreement no cap-shortened verdict table shows.  A gained `unsat` is a
claim about every model, and is checked against z3 before it counts; the
sample above is the sound build's.

## Found on the way, not fixed here

Under the crate's DRAT tracer the traced solve of the 72,148-variable CNF
answers `sat` with a model that violates 449 original clauses, at `main`:
the reconstruction of eliminated variables does not converge, and in a
release build nothing verifies the model.  The traced proof is not
checkable by `drat-trim` either, even where the verdict is right.  Filed as
[#226](https://github.com/0kenx/nixie/issues/226).

## Reproduction

```sh
Q=smt-lib/non-incremental/QF_BV
nixie --stats $Q/Sage2/bench_4683.smt2            # 45,213 conflicts
NIXIE_GATE_CLOSURE=0 nixie --stats $Q/Sage2/bench_4683.smt2   # 57,239, and slower
```
