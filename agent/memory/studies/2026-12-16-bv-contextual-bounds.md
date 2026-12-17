# Bounds read from one conjunct into its siblings

> **Study** – dated 2026-12-16; issue #178, one of the tracking issue's
> bit-vector targets.  A contextual bounds pass decides an assertion at
> assert time, as z3's `propagate-bv-bounds` does, and only a decided
> assertion is adopted.  `main` at `e90ab42d` is the base.

## Question

Two `tacas07` cells are `sat` in 40 ms under z3's `simplify` +
`propagate-bv-bounds`, which reduces each to `true`, and take Nixie a
search: after #171, `BBB-32` is 25 G instructions and `rfunit_flat-64`
85 G (2,103 and 3,633 conflicts).  The issue proposed porting z3's
`bv_bounds_base` – bounds per expression, intersection over wrapped
intervals, an atom decided under the context – after the cascade, as one
top-down walk with a fuel cap, replacing an atom only when decided.  The
tracker's row asked first whether the two cells still justified it after
#171: they did, unchanged.

## What landed

The contextual pass (`nixie-solver/src/solver/bv_ask.rs`), on the ask of
#171, under the same knob (renamed `NIXIE_BV_ASSERT_ASK`, default on).

The context-free evaluation of #171 decides an assertion from its own
constants.  When it does not, and the assertion's Boolean skeleton holds a
bound-shaped atom – a comparison or equality with a constant on one side and
an atom, plus a constant, on the other – the assertion is walked top-down
with a scoped context:

- through an `and` each undecided conjunct is assumed true for the later
  ones, through an `or` false, forward and then backward; a `not` flips a
  bound; nested conjunctions and disjunctions are spliced as the walk goes
  (`BBB-32`'s nests 3,450 deep);
- a bound atom is decided when the context implies it or contradicts it, a
  Boolean atom when its other polarity is in the context (`BBB-32` ends in
  `b` and `(not b)`); a term with a singleton bound is read as that constant;
- the walk answers `true`, `false` or nothing for the whole assertion.  A
  decided one is encoded as that constant, where a constant assertion was
  already handled; the rest are encoded as they are.

It builds nothing, so where nothing is decided the encoding is the base's,
term for term.  It is fueled (100,000 visits) and depth-capped (200
alternations); past either it answers nothing.

Three departures from z3's pass:

- **Its `intersect` is wrong for one case.** `[0,2] ∩ [2,0]` over eight
  values is `{0,2}`, not an interval at all; z3's case analysis returns the
  whole of the wrapped operand.  Here the intersection is computed from the
  sets, and when the pieces do not join, the answer is the smallest range
  holding them – a sound over-approximation.  Emptiness, which refutation
  rests on, is exact.  `implies` is its own rule, range by range: through an
  over-approximating intersection it would read `[0,2]` as inside `[2,0]`.
- **Strict and signed forms are the negations of the non-strict ones**, and
  every comparison reads as a range for one side shifted by its constant:
  `x + k ≤u c` bounds `x`, which the polynomial values of #171 give.
- **Boolean literals in the context**: z3's pass records bounds only and
  leaves `b ∧ ¬b` to the rewriter when the conjunction is rebuilt.

## The two cells

Instructions, user mode, one P-core, the paired probe.

| cell | base | with the pass | verdict |
|---|---:|---:|---|
| `tacas07/BBB-32` | 25,078 M | 146 M (0.006×) | `sat`, 0 conflicts, 0 circuits |
| `tacas07/rfunit_flat-64` | 84,838 M | 154 M (0.002×) | `sat`, 0 conflicts, 0 circuits |

The base's counters: 2,103 conflicts and 132,957 decisions, and 3,633 and
423,706.

## What they are

Delta-debugging the conjuncts against z3's pipeline (36 and 37 runs) leaves
three, the same three in both: with `x` a 32-bit variable and `b` a Boolean,
the assertion is `(not (and …))` over

1. `(or (not (bvult 0 x)) (not (bvult 0 x)))`, which is `x = 0`;
2. `(or (not b) (= x 2))`;
3. `(or b (bvult 2 x))`.

Under `x = 0` the two atoms are false, the disjunctions leave `b` and
`(not b)`, and the negated conjunction is `true`.  The first pass I wrote
read bounds only from top-level conjuncts and found 854 bounds over 556
expressions in `BBB-32` and no contradiction; the bounds that matter are
inside the `or`s, under a `not`.

## Where nothing is decided

Paired probe, sixteen cells, counters identical on all: geomean instruction
ratio 1.0029.

| family, cell | ratio |
|---|---:|
| Sydr `linear/faad/predicate_1385` | 1.0004 |
| p4dfa `compose.p2`, `mobiledevice_bit8_na6` | 1.0001, 1.0000 |
| MCMPC `dualexecution_affine.t1.i9`, `dualexecution.t1.i10` | 1.0013, 1.0015 |
| MCMPC `millionaires.t1.i26`, `.t1.i63` | 1.0038, 1.0042 |
| oisc `SRLI-SAFE-12-1024`, `SRAI-SAFE-20-1024` | 1.0006, 1.0001 |
| `tacas07/Y86_std`, `Y86_btnft`, `s-40-50-bv` | 1.0000 each |
| `Sage2/bench_7140`, `sage/app1/bench_646` | 1.0012, 1.0001 |
| `sage/app7/bench_6295`, `app8/bench_3220`, `app8/bench_3608` (tiny, decided by #171's evaluation) | 1.013, 1.010, 1.010 |

The worst undecided cell is +0.42 % of instructions, against the issue's
5 %.  The first version computed the "holds a bound" flag by running the
whole classifier at every comparison and cost 3–5 % on cells that are tiny
and already decided; a shape test without the arithmetic brought those to
1.0–1.3 %.

## Where something is decided

| cell | ratio | what changed |
|---|---:|---|
| `Sage2/bench_11153` | 0.174 | 59 assertions proved tautologies and dropped; 2,658 → 1,891 conflicts |
| `sage/app12/bench_315` | 0.079 | refuted at assert time; 0 conflicts before and after |
| Sydr `cjpeg/predicate_1055` | 0.989 | 56 tautologies dropped; 125 → 129 decisions |
| Sydr `cjpeg/predicate_305` | 0.998 | 8 tautologies dropped |

## The sample

The 170-file stride sample of `QF_BV`, both arms, 10 s, six jobs.

| arm | verdicts | counters | dumps |
|---|---:|---:|---:|
| default | 1 differs, the base arm at the cap | 2 differ | 15 differ |
| `NIXIE_BV_ASSERT_ASK=0` against the base with `NIXIE_BV_ASSERT_REFUTE=0` | 0 differ | 0 differ | 0 differ |

The one verdict difference is `spear/…/bin_libsmbsharemodes_vc5331`, `sat`
on both arms alone with the same 1,411 conflicts and 5.59 G instructions,
and nothing decided on it: the base arm's ten seconds ran out under a load
of 20 to 70.

The two counter differences are `Sage2/bench_11153` and
`sage/app12/bench_543` (16 conflicts to 0: refuted at assert time).  The
fourteen dumps: ten cells decided before the blast and so never through the
check-time cascade (`sage/app1/bench_2076`, `bench_2320`, `app12/bench_543`,
`bench_1517`, `bench_2250`, `app2/bench_171`, `app5/bench_400`,
`app7/bench_4093`, `bench_7273`, `app9/bench_2130`), `bench_11153` without
its tautologies, three cells at the cap with some assertions decided, and
that `spear` cell, whose dump the base arm never reached.  The null is
exact: 170 of 170.

**Every decision checked.** `NIXIE_BV_DUMP_ASK` writes each decided
assertion; over the 170 cells the ask decided 686 – 652 tautologies and 34
refutations – and z3 refutes the negation of every tautology and satisfies
none of the 34 (`outputs/s215/check_ask_dump.py`).

## Gates

On the landed binary.  Differential, 270 cells with `--validate-models`:
193 solved, 0 disagreements, 99 `sat` models valid and none invalid.  Paired
probe: the sixteen cells above pair identically (geomean 1.0029), the 25
standing theory and array cells too (1.0005).  Perf gate PASS (the CNF
corpus, which an assert-path change cannot reach; run because the
acceptance names it).  Parity 177 cells, 0 wrong.  `verify`, `test` (10,558)
and `test-doc` green.

## Tests

`bv_ask/tests.rs`:

- every interval over ℤ/2³ and ℤ/2⁴ against every other: `negate` is the
  complement and `implies` the subset relation exactly; `intersect` is empty
  exactly when the sets are disjoint and otherwise the smallest of all the
  ranges holding the intersection;
- every bound rule against the arithmetic: each comparison, each way round,
  every constant, with and without a shifted sum, at widths 4 and 6; and the
  top bits of `x` all zero;
- a property over 4,800 random formulas (eight seeds) with recurring bounds
  and literals, each decision checked on all 32 assignments – whose first
  seed caught `¬(a ⊕ b)` read as `¬a ⊕ ¬b`;
- a conjunction nested 3,000 deep, decided without recursion;
- the three conjuncts as a goal: `sat`, no circuit; a satisfiable neighbour
  kept, with its model checked against the formula;
- the two cells pinned by FNV-64 of their content: decided with no circuit,
  searched with the ask off.

## Reproduction

```sh
B=smt-lib/non-incremental/QF_BV/tacas07
taskset -c 5 perf stat -e cpu_core/instructions/u nixie $B/BBB-32.smt2
NIXIE_BV_ASSERT_ASK=0 taskset -c 5 perf stat -e cpu_core/instructions/u nixie $B/BBB-32.smt2
```
