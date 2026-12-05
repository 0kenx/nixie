# Study · Issue #107: the cut verifications' reuse rate, and the cache it justified

**Study** – 2026-12-05, on `main` at `c63aeb04` (the tree the #125 campaign's
fifth block started from).  Issue #107 asked to measure how often a cut's
geometry repeats across the graph propagator's verifications before
deciding on a cache of the cut's crossing edges, with a low-reuse control.
The measurement, the control and the cache it justified are here; the
cache landed in the same block.

## Question

A `Cut` verification (`GraphCertificate::check`, `nixie-theories/src/graph/
proof.rs`) scans every statement edge to find those that cross the closed
set (tail inside, head outside) and must be premise-refuted.  The
propagator re-emits the same cut across the pops of a search.  How much of
the verification work repeats one geometry, and what would a cache keyed on
the geometry save?

## Method

Diagnostic counters in the `Cut` arm (`nixie_theories::graph::cut_reuse_counts`,
a `// stateless:` thread-local set under `std`): checks, statement edges
scanned, crossing edges found, and the distinct (statement, closed-set)
geometries met against the reuses of one – a geometry keyed there by the
statement's edge-list address and a hash of the bitmap.  Two harnesses
read them: an `#[ignore]`d SMT-LIB measurement
(`nixie-solver/tests/graph_cut_reuse_measurement.rs`,
`NIXIE_GRAPH_INSTANCE=<file>`), and the GNF example
(`graph_gnf`, `STATS=1` prints `c cuts:` beside the standing counters).

## The numbers

`bench/fsm_perf` (the FSM synthesis pairs, `gen.py --seed 20260922`):

| instance | verdict | cut checks | edges scanned | per check | crossing edges found | distinct geometries | reuses |
|---|---|---:|---:|---:|---:|---:|---:|
| `fsm_s64_w80_r0` | sat | 6 154 | 109 970 060 | 17 870 | 128 249 | 112 | 6 042 (98.2 %) |
| `fsm_s64_w40_r0` | sat | 6 280 | 56 252 478 | 8 957 | 70 973 | 175 | 6 105 (97.2 %) |
| `fsm_s16_w80_r0` | sat | 1 418 | 6 253 492 | 4 410 | 14 924 | 45 | 1 373 (96.8 %) |
| `fsm_s64_w10_r0` | unsat | 22 | 49 762 | 2 262 | 0 | 7 | 15 (68.2 %) |

The low-reuse control, random GNF instances (`gen_instance.py`, seeds 1
and 2, 25–500 vertices, three reach atoms): 0–182 cut checks and at most
22 646 edges scanned per instance (`gnf_v25_s1`: 158 checks, 5 geometries;
`gnf_v250_*` and `gnf_v500_*`: no cut at all).  A cache buys nothing there,
and costs a lookup per check.

## The cache

Keyed by the identity of the two `Arc`s a cut's crossing edges are a
function of – the statement's edge list and the closed-set bitmap – with
`NoCycleThrough`'s vertex in the key (its region is `closed ∪ {v}`); an
entry holds clones of both `Arc`s, so an address cannot be reused by a
younger pair while cached: a hit is the same edges and the same closed set,
never a hash collision.  Solver-owned (`UserState::cut_cache`), since a
verdict depends on it; bounded at 4 096 geometries, cleared past the cap.
On a miss the one scan collects the crossing ids; on a hit only those ids'
refutations are tested.

Whole-process instructions, release, core 3, verdicts and counters
identical on all 42 FSM synthesis instances:

| instance | before | after |
|---|---:|---:|
| `fsm_s64_w80_r0` | 5.38 G | 2.69 G |
| `fsm_s64_w40_r0` | 2.60 G | 1.24 G |
| `fsm_s16_w80_r0` | 390 M | 240 M |
| `fsm_s16_w40_r1` | 205 M | 131 M |
| the family, geomean of 42 | | 0.698 |
| the shortest-word cells (`s16_w4`, `s32_w4`) | | 0.998–1.007 |

The September profile that ranked the crossing scan first
(`studies/2026-09-23-fsm-remaining-maintenance-costs.md`) put it at a third
of `fsm_s64_w80_r0`; the cache removes half of the instance.

## Soundness pins

`graph::proof::tests`: a cached cut still requires every crossing premise
(the hit re-tests each cited edge's refutation); the key is the statement
and the closed set (another statement with the same bitmap content is
never answered by the first's entry, a changed endpoint is refused before
the cache, another closed set is another geometry); a no-cycle witness is
cached with its vertex (two vertices on one closed set coexist, and the
same leaving edges under two keys are scanned once each); guard and
negation aliases are classified per edge through the cache; the cap
evicts and the next geometry is computed again, correctly.
