# The equality fragment read as equality logic

> **Study** – dated 2026-12-16; issue #176, one of the tracking issue's
> bit-vector targets.  A goal over only `=`, `extract`, `concat` and
> numerals is refuted as pure equality logic over slices of its variables,
> with no circuit built for it.  `main` at `1a4022dc` is the base.

## Question

`QF_BV/bruttomesso/core` is 672 files, all `unsat`, whose assertions say
nothing about the bits: Boolean combinations of equalities between slices
of wide variables.  To a bit-blaster each equality is one XNOR per bit and
an AND, and CDCL then learns, bit by bit, what equality logic gives for
free.  z3's QF_BV strategy probes for the fragment (`is-qfbv-eq`) and sends
it through `bv1-blast` to its SMT core.  The issue proposed the same probe
here, then a route into the EUF core with base slicing, or, as the
alternative to measure, sparse transitivity clauses in SAT.

## What landed

The alternative, with the slicing (`nixie-solver/src/solver/bv_eqfrag.rs`),
under `NIXIE_BV_EQFRAG` (default on), at the check, before the eager
dispatch:

- **Membership first.**  One walk says whether every assertion lies in the
  fragment: numerals, bit-vector variables, extracts, concatenations, their
  equalities and the Boolean connectives.  It is a property of the term, so
  it is remembered across checks.
- **Cutting.**  Every variable is cut where its extracts name, and then
  again wherever an equality puts two of its pieces against pieces cut
  otherwise, until both sides of every equality are cut alike (a fixpoint;
  Cyrluk, Möller and Rueß).  Every term is then a sequence of pieces, from
  its top bit down; a numeral splits where the other side is cut.
- **The instance.**  In a SAT core of its own: the Boolean skeleton in
  Tseitin clauses, each piece equality a variable, distinct numeral values
  pairwise unequal, and the chordal-Sparse transitivity clauses of the
  pure-equality path (`equality_graph.rs`, now shared through one function).
- **Only a refutation is taken.**  Every model of the goal is a model of
  this reading, so `unsat` is the goal's.  A `sat` proves nothing (a model
  would have to give the classes values a piece wide) and the goal is
  decided as before, by the circuits the general path already has.

Not landed: the route into the EUF core, and the model for a satisfiable
goal by concatenating slice values.  On the family every file is `unsat`,
and in the 170-file sample the satisfiable goals that enter the route are
two to eight variables wide.

## The family

All 672 files, 10 s, six jobs, base and candidate back to back under one
load; z3 with `-st`.

| | base | with the route | z3 |
|---|---:|---:|---:|
| decided | 664 of 672, eight at the cap | 672 of 672 | 672 of 672 |
| sum of wall | 1,604 s | 61 s | 178 s |
| conflicts, median | 11,397 | 87 | 122 |

Conflicts, the route against z3's: the median ratio is 0.94, one cell is
above ten (168 against 12), the rest within seven.  Per cell the route's
wall is 0.054 of the base's, median.

The equality graphs of these files are forests at the level of their atoms
– no triangles, nothing to make chordal – so on the family the clauses are
the skeleton alone, and the search is a few hundred conflicts.

## Two eliminations, one heap

After the cuts settle, a goal's piece graph can have a core where its atoms
had none: `ext_con_036_256_1024` has a 2-core of 19,200 vertices, 9,472
chords, and the skeleton alone does not refute it (32,772 conflicts, then
`sat`).  The min-fill elimination the pure-equality path uses rescans every
remaining vertex at every step: 6.9 s on that core, for a search of 322
conflicts.  A vertex's fill changes only when a neighbour is eliminated, so
each is scored when the core is entered and again when a neighbour goes:
  47 ms, the same ordering, the same chords, the same clauses.  The
  equality-logic path keeps them bit-identical.

## What it costs where nothing is decided

The first measurement had the route cost 2.4 % of a Sydr predicate's
instructions (698 M on 28.6 G) and 7 % of an MCMPC cell's, on goals it ends
up declining.  With the route gated off the binary matched the base to
0.01 %, so the cost was its own: on a goal with one foreign operator deep in
it, the cut collection, the refinement rounds, the reading of every term's
pieces and the start of the encoding all ran before the first foreign term.
Neither path dependency nor a constant: a linear cost, and needless.
 Membership first removes it.  Same cells, after:

| cell | base | with the route |
|---|---:|---:|
| Sydr `linear/faad/predicate_1385` | 28,638 M | 28,638 M |
| MCMPC `millionaires.t1.i63` | 74.19 M | 74.16 M |
| MCMPC `dualexecution.t1.i10` | 446.96 M | 446.96 M |

Paired probe, sixteen cells across Sydr, p4dfa, MCMPC, oisc, `tacas07` and
`sage`, counters identical on all: geomean instruction ratio 1.0000; the
25 standing theory and array cells, 1.0008.

What remains is fixed.  On two of the family's own 16-bit cells the route
costs more than a blast that was already trivial (31 M → 50 M and 123 M →
168 M instructions): a run that small is process start-up and the SAT
core's usual inprocessing warm-up, on the route's instance.  And the
assert-time blast still happens for a goal the route then refutes without
it.

## The sample

The 170-file stride sample of `QF_BV`, both arms, 10 s, six jobs.

| arm | verdicts | counters | dumps |
|---|---:|---:|---:|
| default | 0 differ | 3 differ | 4 differ |
| `NIXIE_BV_EQFRAG=0` against the base | 0 differ | 0 differ | 0 differ |

Thirteen cells enter the route.  Four are `unsat` and decided by it – the
three `bruttomesso` cells, from 5,912, 13,041 and 16,594 conflicts to 16,
147 and 506, and `sage/app7/bench_8252` (a two-variable instance, as with
the base's zero conflicts) – and so never reach the check-time cascade:
the four dump differences.  Nine are `sat`, two to eight variables wide:
the route settles each at once and the general path decides it as before.
The other 157 cells never enter, and are identical.  The null is exact: 170
of 170.

## Gates

On the landed binary.  Differential, 270 cells with `--validate-models`:
192 solved, 0 disagreements, 98 `sat` models valid and none invalid.  Paired
probe on twelve family cells: geomean 0.434.  Perf gate PASS.  Parity 177
cells, 0 wrong.  `verify`, `test` (10,562) and `test-doc` green.

## Tests

`bv_eqfrag/tests.rs`:

- how a goal is cut: the extracts' cuts, the one the refinement adds, every
  equality as piece against piece, the numeral split high half first;
- a property over 3,200 random goals of the fragment (eight seeds), each
  refutation checked on all 4,096 assignments of three 4-bit variables, and
  each general-path verdict against the same brute force.  It caught two
  order defects on its first seed – a variable's pieces listed from its low
  end, a split numeral's the same – that the family's own files could not:
  all 672 are `unsat`, so a wrong reading still agreed with every one of
  them;
- a satisfiable goal and a goal outside the fragment left alone;
- `ext_con_064_002_0128` pinned by FNV-64: 188,913 conflicts through the
  blaster, under 2,000 as equality logic; searched by the blaster with the
  route off.

## Reproduction

```sh
B=smt-lib/non-incremental/QF_BV/bruttomesso/core
taskset -c 5 perf stat -e cpu_core/instructions/u nixie $B/ext_con_060_004_1024.smt2
NIXIE_BV_EQFRAG=0 taskset -c 5 perf stat -e cpu_core/instructions/u nixie $B/ext_con_060_004_1024.smt2
```
