# The ring pass's polynomials in canonical form

> **Study** – dated 2026-12-15; issue #170, one of the tracking issue's
> bit-vector targets.  One normalization where the polynomial is memoized
> replaces the issue's larger proposal; every decision of the pass is
> unchanged.  `main` at `b6604c54` is the base.

## Question

`ring_poly` gives a bit-vector term's polynomial in the monomial domain, and
memoizes it per term.  Its `add`, `sub` and `not` arms concatenated their
children's vectors, so a memo entry's length followed the term's *tree*: a
shared subtree's monomials once per occurrence.  On the `sage/app12` add-DAG
one node held 2,125,763 entries over 37 atoms, and `bench_315` spent 20.4 G
instructions in the ring pass on a goal it then decided with no search.  The
issue proposed canonical normal forms behind `Rc<[Mono]>`, a two-way merge
for `add`, `u64` coefficients, one memo shared with the rewriter, and the
monomial cap in every arm, with the acceptance: identical preprocessed
output and counters on the 170-file QF_BV sample, `bench_315` under 0.5 G,
`bench_134` `sat` inside 10 s.

## What landed

One line: where `ring_poly` memoizes a polynomial it is first put in
canonical form – sorted by factor list, like terms combined, zero
coefficients dropped.  A memo entry then holds each distinct monomial once,
however deep the term's DAG.  Both consumers of a polynomial
(`eq_poly_identity` and the Gaussian `solve_ring_equations`) sort and combine
before they read it, so every decision is the one the base made.

What did not land, and why.  The cap in every arm would change decisions: a
`mul` whose raw product exceeds 100,000 entries and normalizes below is
declined today and would be accepted; the raw cap stays where it was, in the
`mul` arm.  A two-way merge for `add`, `u64` coefficients and a shared memo
are optimizations of a pass that now costs 41 ms on the issue's worst case;
they can be measured when a goal needs them.

## The issue's cells

| cell | base | canonical | verdict |
|---|---:|---:|---|
| `sage/app12/bench_315` | 20,439 M instructions | 380 M | `unsat`, 0 conflicts |
| `sage/app12/bench_134` | 26,486 M, 4.4 s | 6,426 M, 0.48 s | `sat`, 11,567 conflicts |
| `sage/app12/bench_3` | 27,417 M, 5.4 s | 7,359 M, 0.57 s | `sat`, 12,971 conflicts |

Instructions, user mode, one P-core.  The remaining cost of the two `sat`
cells is the search over the blast, which the pass does not touch.

## The sample

The issue's 170-file list is not in the tree; a deterministic stride sample
of `QF_BV` (46,191 files, `LC_ALL=C` order, every ⌊N/170⌋-th) stands in.  Both
arms per cell, 10 s, `--stats` and `NIXIE_BV_DUMP_PRE` on each run:

| | count |
|---|---:|
| cells | 170 |
| preprocessed dump identical | 170 |
| verdict identical | 168 |
| counter line identical | 168 |

The two that differed, `bench_2864` and `bruttomesso/core/ext_con_056_064_0256`,
are the cap on a loaded host: alone, each has the same verdict and the same
counters on both arms (`unsat` in 52,034 conflicts and in 16,594).  Their
dumps are identical, so the search was the same search.

## Tests

`bv_preprocess/tests.rs`: a sum DAG that doubles at every level, twelve
levels over two atoms at width 16, holds two monomials at its top and no
repeated monomial in any memo entry – 8,192 entries on the base; and the same
shape as a goal, twenty `let`-nested levels at width 64, an equality that
differs by one refuted with no search and one that differs by zero kept
(3.0 s on the base, 7 ms on the fix).

## Reproduction

```sh
B=smt-lib/non-incremental/QF_BV/sage/app12
taskset -c 5 perf stat -e cpu_core/instructions/u nixie $B/bench_315.smt2
```
