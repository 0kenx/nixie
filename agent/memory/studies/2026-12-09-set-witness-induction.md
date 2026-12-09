# Study: the set disequality witness made lazy, the definitional trichotomy dropped, and k-induction over the counters – measured

**Study** – 2026-12-09, on `main` @ `20742b88` (the commits `5ecea9d6`,
`7de6b7a1`, `79135983`, `20742b88`), release binaries built with
`cargo build --workspace --release --all-features`, a machine at a load
average of 7–25 from other work. The inputs are named; every number is
wall clock unless it says instructions.

## 1. The issue's file (#195)

`set.card` of `{1..5} ∩ f` above two, equated to `In@0`, read by a
six-disjunct transition (`card.smt2`, the issue's text verbatim).

| binary | verdict | time | what the search did |
|---|---|---:|---|
| `8d8f4d29` (main before) | `unknown` | 7.3 s | 18 eager witnesses, 26 elements past the counting cap of 24, a cone of 41 past 40 |
| + lazy witnesses, caps raised | `sat` | 112 s | 5.5 M decisions: every `ite` result axiomatized against every constant (810 free atoms), every definitional equality's trichotomy (636 more) |
| + interface-only `ite` axiomatization | `sat` | 34 s | 487 775 decisions, of which 300 000 on the strict atoms of `(= 1 (ite c 1 0))` and of the proxies |
| + no trichotomy for a literal-branch `ite` | **`sat`** | **0.53 s** | 614 conflicts, 74 245 decisions |

The smaller shapes that located the causes: `|{1,2,3,4,5}| > 2` alone took
86 299 decisions before the axiomatization restriction and 65 after;
`|{1} ∪ {2}| > 1` with `In@1 = In@0` added took 400 878 before the
trichotomy drop and 115 after.

**A regression found and reverted on the way.** Skipping the trichotomy
for *every* `ite` result made three QF_ANIA cells of the differential
sample (`20190429-UltimateAutomizerSvcomp2019/avg20_…_3`, `_5`, `_6`)
`unknown`: an `ite` over non-literal branches, under a condition the
search had not decided, had its equality decided false and no ordering
to honour it. The skip is for literal branches only; the three cells are
`sat` again.

## 2. Two store chains over one base (#191's lasso)

`a1 = store(…store(b, i4, v16)…, i9, v9)`, `a2` the same with the two
values swapped, `i9 = i4`, `a1[i9] ≠ a2[i9]` – satisfiable, and z3 takes
17 ms. The extensionality witness was minted for every pair of chain
links whose store-congruence atom the finished branch had assigned false:
n² witnesses and the reads of both chains at each.

| stores | `8d8f4d29` | `79135983` |
|---|---:|---:|
| 4 | 0.33 s | 0.13 s |
| 6 | 4.40 s | 0.27 s |
| 8 | 9.9 s | 0.29 s |
| 10 | 31 s | 1.0 s |
| 12 | 79 s (31 467 conflicts) | 0.38 s (691) |
| 14 | timeout at 100 s | 0.53 s |
| 20 | – | 3.3 s |
| 24 | – | 4.6 s |

The growth past 18 is the flat read-over-write family, quadratic in the
chain; it is polynomial where it was the cube.

**The cost on `EWD840.tla`.** Its 2-step successor query, with the
class-row family over a function updated under a disjunction (every
branch a store spelling equal to the others at the root), reached the
20 000-instance cap in the CLI configuration and answered `unknown`;
the read of the base is bounded now (`7de6b7a1`), the standalone query
is `sat` again (84 s in a debug build against 0.5 s before), and the
cell under the harness stays `Unknown` at 112 s where it agreed at 92 s.
The demand restriction alone moves the same query past 300 s. The array
refinement on that spec is on a knife edge either way; it is the one
agreement the session lost.

## 3. k-induction and the one deadlock query (#156)

The issue's specs under `outputs/perf-scan-2026-12-06/inc/tla/specs/`
(`C1`, `C2`, `C4`, `C8`, `C16`; `Inv == x_i >= 0`), `check --length
--inv=Inv`, deadlocks on (the default), `final` = `20742b88`.

| spec | length | before (`8d8f4d29`) | after | where the time goes now |
|---|---:|---:|---:|---|
| C1 | 160 | 6.54 G instructions | 0.02 s | nothing: the proof at k = 1 in a millisecond |
| C2 | 40 | 265 s | 0.11 s | ditto |
| C2 | 80 | timeout at 300 s | 0.65 s | the full-length deadlock query (0.65 s) |
| C4 | 80 | – | 3.8 s | ditto |
| C8 | 20 | – | 0.63 s | ditto |
| C16 | 40 | timeout at 300 s | 33 s | the full-length deadlock query on the unsliced encoding: 16 counters, a 16-way disjunction a step, 5 375 final-check conflicts to find one path – issue #157's |
| C1, C2 with `Bad == x0 < 3` | 10 | 10 ms | 10 ms | the counterexample at step 3, replayed |

The deadlock pass before the change was depth growing queries; on C2 at
80 it alone was 117 s. One query on the full prefix is `sat` there in
0.65 s, and the scan is skipped.

**Not done, measured:** the SSA/mux encoding of a transition (`x@k+1 =
ite(d_0, …, ite(d_i, x@k + 1, x@k) …)`) on the hand-written shapes: two
counters at 80 steps 0.55 s → 0.04 s, but sixteen at 40 steps 34 s →
timeout (a sixteen-way nested `ite` per variable per step is an
arithmetic term the solver handles worse than the disjunction it
replaces). Cone-of-influence slicing (#157's first half) is the lever the
C16 row asks for, and it was not reached.
