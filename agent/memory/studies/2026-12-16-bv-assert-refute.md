# A bit-vector assertion refuted before its blast

> **Study** – dated 2026-12-16; issue #171, one of the tracking issue's
> bit-vector targets.  An assertion that is false on its own is encoded as
> `false` at assert time, before the unified link builds its circuits.  Where
> the answer is "no" the encoding is the base's, term for term.  `main` at
> `25cdcb19` is the base.
>
> **Later** – the knob, `NIXIE_BV_ASSERT_REFUTE` below, is
> `NIXIE_BV_ASSERT_ASK` since the contextual pass landed on the same ask
> (`2026-12-16-bv-contextual-bounds.md`); the study keeps the name of its
> day.

## Question

The unified link builds an assertion's circuits as it is asserted, and the
check-time cascade finds a refutation only afterwards.  On `sage/app8/
bench_3220` that is 2,917 circuits and 149,955 variables for a comparison
between two constants, and `bench_3608` is the same shape.  The issue
proposed two steps: the cascade's sum nodes fold to the constant they come
to, and the cascade is asked "is some assertion false?" before the link
installs anything, with nothing downstream changing where the answer is
"no".

## What landed

The ask, as a pure evaluation (`nixie-solver/src/solver/bv_ask.rs`).
Constants propagate from the leaves; a sum is kept as the polynomial it is
over its unknown children while that has at most eight monomials, so
`(v + c) − v` is a constant though `v` is not; a Boolean constant at the
root is the answer.  The evaluator reads the DAG and builds nothing.  An
assertion it refutes becomes `false` at the assert site, where a false
assertion was already handled: no circuit, no search, a named core that
names it alone, and a `pop` that retracts it.  Under
`NIXIE_BV_ASSERT_REFUTE=0` (default on) the blast is restored.

Three constraints on it:

- not under a proof or a certificate, which must rest on the user's own
  assertions;
- only inside the blastable Bool+BV fragment: the evaluator knows nothing
  else;
- a memo of what each term comes to, kept across the assertions of a goal.
  It is a pure function of the term, so it needs no trailing.

## What was built, measured, and withdrawn

Two earlier shapes of the same landing, both set aside.

**The cascade's sum fold, in the check-time cascade.**  Exactly the issue's
first step: a `bvadd`/`bvsub` node replaced by the constant, or the lone
factor under a unit coefficient, that its polynomial comes to.  It changes
the rewrites the cascade emits alongside the assertions: on the 170-file
sample 42 dumps differ and two counters move.  `Sage2/bench_11153` goes from
19.6 G to 1.3 G instructions (2,658 conflicts to 334).  `sage/app1/bench_646`
goes from 53.0 G to 56.9 G (30,948 conflicts to 37,708): the base emitted an
unfolded comparison as an extra circuit, and on that one cell the accident
helped.  That is the "implied but verbose clauses reshape the trajectory"
effect the cascade's own comments record.  One large win against one
moderate loss on 170 cells is not a decision; it needs the corpus.  The
issue's acceptance – counters preserved wherever the pre-check does not
fire – is met only without it.

**The ask by running the cascade at assert time.**  Refutes the cells, and
refutes the same six cells of the sample the evaluator does.  But a rewrite
builds terms: interned before the blast, they shift every later `TermId`,
and the builder's canonical operand order then flips in the check-time
cascade's output – 31 of 170 dumps differ, `(= a b)` against `(= b a)`,
with identical counters.  And on the cells at the cap the second cascade
pass spent the budget before the check-time one ran.  "Nothing downstream
changes" was true of counters and false of terms.

## The issue's cells

Instructions, user mode, one P-core.

| cell | base | with the ask | verdict |
|---|---:|---:|---|
| `sage/app8/bench_3220` | 1,084 M | 47 M | `unsat`, 0 conflicts |
| `sage/app8/bench_3608` | 952 M | 43 M | `unsat`, 0 conflicts |
| `sage/app7/bench_6295` | 422 M | 14 M | `unsat`, 0 conflicts |

The base's `; stats` on `bench_3220` counted 93,227 unit propagations over
the blasted circuits; with the ask the goal never enters the check
(`checks=0`).  Zero circuits: no `[blast]` line under
`RUST_LOG=nixie_solver::bv::blast=debug`, against 2,917 on the base.

## Where the answer is "no"

| cell | base | with the ask | ratio | counters |
|---|---:|---:|---:|---|
| `Sage2/bench_7140` | 168.3 M | 168.7 M | 1.002 | 198 / 1,300, both |
| `sage/app12/bench_315` | 378.9 M | 381.6 M | 1.007 | 0 / 0, both |
| `sage/app1/bench_646` | 52,981 M | 52,999 M | 1.000 | 30,948 / 366,602, both |
| `Sage2/bench_11153` | 19,562 M | 19,549 M | 0.999 | 2,658 / 6,568, both |
| `dualexecution…46f14cde` | 2,484 M | 2,496 M | 1.005 | 252 / 4,697, both |

One pass over each assertion's DAG, memoized across assertions: under one
percent of the run on every cell measured.

## The sample

The 170-file stride sample of `QF_BV` from the ring study, both arms per
cell, 10 s, six jobs, `--stats` and `NIXIE_BV_DUMP_PRE` on every run.

| arm | verdicts | counters | dumps |
|---|---:|---:|---:|
| default | 3 differ, all the base arm at the cap | 0 differ | 6 differ |
| `NIXIE_BV_ASSERT_REFUTE=0` | 0 differ | 0 differ | 0 differ |

The six dumps that differ are the six cells the ask refutes: with the goal
answered at assert time the check-time cascade never runs and writes
nothing (`sage/app12/bench_1027`, `1272`, `1517`, `274`, `958`, and
`sage/app9/bench_382`).  Every other cell's preprocessed output is the
base's, byte for byte.  The three verdict differences
(`sage/app12/bench_1027`, `bench_1517`, `sage/app7/bench_6295`) are
`unknown` on the base arm under a load of 50 to 70; alone, the base solves
each with 0 conflicts.  Not flips.

The null is exact: 170 of 170 identical on all three measures.

## Gates

Differential, 270 cells with `--validate-models`: 194 solved, 0
disagreements, 98 `sat` models valid and none invalid; no QF_BV cell moved
(`Sage2/bench_4683` has the same 35,982 conflicts and 116.8 G instructions on
both arms).  Paired SMT probe: the 25 standing theory and array cells pair
identically, geomean instruction ratio 1.0003; on seven bit-vector cells
0.263, the two refuted ones at 0.046 and 0.048 with the intended counter change and
the rest within a percent.  Parity 177 cells, 0 wrong.  `verify`, `test`
(10,552) and `test-doc` green.

## Tests

`bv_ask/tests.rs`:

- the shapes: a sum that comes to a constant is that constant; a
  cancellation through a two-monomial child; a shared atom cancelling on the
  nodes as they stand; equalities of small polynomials both ways;
- every constant folder the evaluator uses on every pair of 4-bit constants,
  divisions by zero and shifts past the width included – which caught a
  wrong expectation of mine (SMT-LIB's signed quotient by zero of a negative
  dividend is `1`);
- a property: 600 random terms, each value the ask claims checked against an
  independent evaluator on all 256 inputs;
- the ask builds nothing (`TermManager::term_count` unchanged) and keeps one
  entry per node;
- end to end: no circuit for the refuted goal, circuits with the knob off,
  the satisfiable sibling solved;
- a named core naming the refuted assertion alone, and a `pop` retracting
  it;
- the two cells, pinned by FNV-64 of their content.

## Reproduction

```sh
B=smt-lib/non-incremental/QF_BV/sage/app8
taskset -c 5 perf stat -e cpu_core/instructions/u nixie $B/bench_3220.smt2
NIXIE_BV_ASSERT_REFUTE=0 taskset -c 5 perf stat -e cpu_core/instructions/u nixie $B/bench_3220.smt2
```
