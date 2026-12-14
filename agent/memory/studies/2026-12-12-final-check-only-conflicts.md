# Why the enumerated-selector queries stay open: conflicts the final check alone can see

> **Study** – dated 2026-12-12; inputs: `QF_LRA` queries extracted from
> `sally-chc-benchmarks/unified-approx/scenario1_convergence_000.smt2` (the
> first PDR query, `q1`; a later one, `q2`), z3 4.16.0 (binary) and the z3
> source at `/media/data/proj/temp/z3` (`b1168b4`), nixie `f614daad`. It
> answers lead 5 of `2026-12-12-smt-fixed-equality-gap.md`: what z3's engine
> does that we do not. Nothing behavioural landed from it; following two of
> its losses led to `2026-12-12-fifteen-unknowns.md`.

## Question

`q1` is answered `sat` by z3 in 0.05 s with 74 conflicts and by nixie in
neither 2.35 M decisions nor 30 s. The earlier study ruled out z3's
equality propagation, its bound propagation, its phase strategy and its
solver variant as *the* mechanism, each by a parameter sweep. What is left?

## Findings

### 1. z3 never branches on an arithmetic equality the way we do

In z3 the arithmetic solver takes only `<=`/`>=` atoms with a numeral
right-hand side (`theory_arith_core.h`, `internalize_atom` asserts
`is_le || is_ge || is_is_int`). An equality `t1 = t2` is an EUF atom; when
it is asserted the core merges the two enodes, and `arith_eq_adapter` adds
two auxiliary atoms and three clauses (`src/smt/arith_eq_adapter.cpp`,
`mk_axioms`):

```
¬(t1 = t2) ∨ le        ¬(t1 = t2) ∨ ge        (t1 = t2) ∨ ¬le ∨ ¬ge
```

with `le ≡ (t1 ≤ t2)`, `ge ≡ (t1 ≥ t2)`, plus an optional fourth clause
`le ∨ ge` (`smt.arith.add_binary_bounds`), and the core is told to try the
equality, `le` and `ge` **true first** (`set_true_first_flag`: "core should
try true phase first for the equality"). The arithmetic rewriter also has an
`eq2ineq` mode that writes `(= a b)` as `(and (<= a b) (>= a b))` outright
(`arith_rewriter.cpp`, `mk_eq_core`).

So in z3 a true equality is two bounds on the tableau at once, a false one
is a binary clause that a *negative* literal satisfies (one decision gives
the simplex a strict bound), and equality reasoning between terms – two
terms equated to the same numeral, an `ite` equal to its selected branch –
is congruence closure, done at merge time.

### 2. That structure is necessary but not sufficient for us

Rewriting every arithmetic equality of `q1` into the three clauses at the
SMT-LIB level (602 atoms; z3 on the rewritten file: 69 conflicts, 1 762
decisions) leaves nixie at `unknown` in 30 s. The clause shape alone does
not close the gap.

(A earlier probe of this study was invalid and is recorded so it is not
repeated: hiding the numerals `0.0 … 6.0` behind unconstrained constants
made the file "easy" for z3 only because the same regex rewrote the
coefficients of `(* 2.0 c92)` and `(* (- 1.0) i3)` – the instance became
nonlinear and trivial. Rewrite an experiment's variables, never its
numbers.)

### 3. Our search assigns almost everything by decision, then pays a full check per fact

With `NIXIE_TRACE_DECISIONS=1` on `q1` (400 000 decisions, `qprobe`):

| | |
|---|---:|
| variables (legend) | 3 052 – 1 963 inequality, 884 equality, 205 Boolean |
| decision level, median / 90 % / max | 884 / 1 580 / 2 079 |
| conflicts | 215 – 110 at `final-check`, 69 `theory-assign`, 28 Boolean |
| decisions by kind and phase | inequality-false 258 k, inequality-true 101 k, equality 29 k |

The theory notices the inconsistency only once *every* atom is assigned,
then backjumps and walks ~1 800 decisions down again. The conflicts it
finds there are not deep: 52 of the first 56 dumped
(`NIXIE_THEORY_CONFLICT_DUMP`) are

```
¬(x = y) ∧ x = c ∧ y = c          (52; the instance has ~100 two-variable
                                   disequalities between enumerated selectors)
(= x 2) ∧ (= x 0)  (< 4 x) ∧ (= x 1)  (x < 1) ∧ (= x 2)   (4)
```

`q1` is 90 enumerated selectors (`(or (= x 0) … (= x 5))`), ~100 pairwise
disequalities between them, 285 `ite` terms and inequalities: a colouring
sized problem, for which some conflicts are intrinsic.

### 4. Why they are late: three separate reasons, each confirmed by a switch

`pin_propagation.rs` already carries the machinery that would catch them –
the tracker's single-atom bounds on a term (`prop_bounds_of`), the
crossed-pair conflict, a pin deciding a term's `(= x c)` atoms and its
order atoms – and confines it to flattened-table results and set witnesses,
for recorded reasons. Behind four diagnostics (`NIXIE_PIN_CROSS`,
`NIXIE_PIN_LINK`, `NIXIE_PIN_EQ_ALL`, `NIXIE_PIN_ORDER`; the link arm
indexes two-variable equalities between plain arithmetic variables and
decides them from two pins):

| arm (cumulative) | conflicts per 200 k decisions | at `final-check` |
|---|---:|---:|
| none | 215 | 110 |
| `CROSS` | 2 372 | 0 |
| `CROSS LINK` | 2 399 | 1 |
| `CROSS LINK EQ_ALL` | 1 863 | 0 |
| all four | 254 per 100 k | 0 |

So: a one-variable order atom enters the tableau as a slack row
`x − c ◖ 0`, and `check_bound_conflicts` (the O(variables) probe that runs
at assertion time) compares *slack* bounds – a pin is an equality row, so
`(x > 4) ∧ (= x 1)` crosses nothing it can see (fixed by `CROSS`: the
tracker's bounds on `x` cross); two pins with the same value never meet
(`LINK`); with a pin deciding only the table's results' atoms, a pinned
term's order atoms are re-decided from saved phase, one deep round per
`(pin, order)` pair – 2 668 of 3 000 conflicts, nearly all distinct
(`EQ_ALL`, `ORDER`).

The four arms cost nothing: in a profile of the all-four run (below)
`derive_bound_propagations` is under 0.1 % of samples. The module's
recorded objection to generalising it – the Dutertre channel re-run per
tableau entry on QF_UFIDL – is the QF_UFIDL channel's cost, not this
pass's.

### 5. With every shallow conflict made eager, the instance still stays open

`q1` with all four arms: `unknown` at 30 s. The conflicts that remain are
of another kind. In 12 s: 1 532 conflicts, 1 116 at `final-check`; of 1 062
dumped, **918 mention an `ite` term**, 833 have a distinct variable set
(not a loop), e.g.

```
n125 ≤ ite538 ∧ n121 = 2 ∧ n121 = ite537 ∧ ite538 = ite537 ∧ n125 = 3
n91 > ite1115 ∧ n93 ≤ ite1115 ∧ n93 ≥ ite876 ∧ n91 = ite876
```

Each is a fact about a *chain* of equalities through `ite` terms and the
comparisons over the valued class – exactly what a congruence closure
propagates at merge time and what the tracker (single-atom bounds, plain
variables) cannot see. Every one costs a complete assignment plus a final
check: median 6.2 ms per round (baseline: 4.2 ms; 981 such rounds in 8 s,
no end in sight).

Where the time goes (600 000 decisions, `--profile perf` CLI with
`NIXIE_PPROF_TEXT`, SIGPROF sampling – `perf` is blocked on this host):

| stack | share |
|---|---:|
| `final_check` | 65.5 % |
| — `Simplex::check` → `make_feasible` → `pivot` | 44.8 % |
| — `tighten_tableau_bounds` | 17.1 % |
| — arithmetic asserts (the from-scratch replay) | 5.9 % |
| `derive_bound_propagations`, `check_bound_conflicts` | < 0.1 % each |

### 6. What does not explain it

- **Restarts.** The focused schedule restarts when the fast glue EMA
  degrades past 1.10× the slow one: every ~10 conflicts here, each a
  ~2 000-decision re-descent. `NIXIE_FOCUSED_MARGIN=1000` (no focused
  restarts): still `unknown`.
- **The rows a pin makes redundant.** Skipping the tableau row for a
  one-variable bound on a tracker-pinned term: 6.0 ms per final check
  (was 6.2). `NIXIE_ROWPROP=1` (row-driven tightening at assertion time):
  13.0 ms.
- **A true-first phase on the `ite` table guards**
  (`NIXIE_TABLE_GUARD_HINT=1`, alone and with the arms), and
  `(set-option :theory-mode eager)`: `unknown`.

### 7. On the workload the arms are a net loss

Full `LRA-Lin`, 30 s, one release binary, the arms off then on (277 tasks):

| | solved | gains | losses |
|---|---:|---|---|
| arms off | 42 | | |
| all four on | 37 | 3 | 8 |

Gains: `sally/oral_messages/om1_with_relays_general_3_3_validity`,
`sally/tta_startup/simple_startup2.2`, `vmt/cav12/simple_array_inversion-3`.
Losses: `vmt/cav12/kbfiltr_simpl2.cil` (`unsat` → `unknown`),
`vmt/cav12/s3_srvr_{1,3,4,8,10,14,15}` (`sat` → `timeout`). On the 34 tasks
both runs solve, the time ratio on/off has median 1.04 and geometric mean
0.93 (5 tasks more than 1.5× slower, 8 more than 1.5× faster). 0 wrong
answers; the two runs disagree on nothing.

That is the signature of the reverted pass of the previous study (2 gains /
14 losses there, the same `s3_srvr` and `simple_array_inversion` families),
and the arms share with that pass exactly one thing: they make theory
conflicts eager. The arms are free in CPU (section 5), so the loss is a
property of the search – on these satisfiable queries, a search that
completes an assignment and learns from the final check reaches a model
sooner than one that is refused early and restarts. That is an observation,
not an explanation; it was not isolated. The arms were reverted (the patch
is four files, about 130 lines, rebuildable from sections 4–5 in an hour).

Two of the losses were followed further and are not the arms' own doing –
see `agent/memory/studies/2026-12-12-fifteen-unknowns.md`: `kbfiltr_simpl2.cil`
exits through Spacer's "no progress blocking child POB" guard, a
trajectory-dependent `unknown` that the baseline also takes on two tasks.

## Conclusion

Two things keep this class open, and either alone is not enough:

1. **Eager theory combination is absent.** Equalities between arithmetic
   terms – including the `ite` definitions – are EUF facts in z3 and values
   travel along them at merge time; here they reach the arithmetic solver
   only through the final check's replay. The fixed-value classes of the
   previous study were an approximation of this (5.9 s on `q1`); the
   tracker arms above are a cheaper, narrower one that removes the shallow
   conflicts and leaves the chained ones.
2. **Every deep fact costs a from-scratch replay and a full LP** (~6 ms on
   3 052 atoms). The search needs on the order of a thousand such facts
   here where z3 needs 74 conflicts, so a cheaper check alone would not
   close it either – but with eager combination it is what bounds the rest.

Neither is a local fix. The directions worth a classified issue are: an
incremental full check (assert at assignment time under scopes and check
the live tableau, instead of rebuilding it per final check); one-variable
bound atoms as bounds *on the variable* rather than slack rows (z3's
`mk_bound_axioms`; its largest tableau on this instance is 530 rows);
and equality chains with composite reasons in the eager layer. Until then
the `LRA-Lin` slow-query class (155 `sally` tasks, `vmt/cav12`) is out of
reach, and the Spacer-side leads of the previous study are the ones to
take.
Three days later the largest of those families was measured against this
conclusion – same profile, an edge about seven tasks wide, one
micro-optimisation tried and reverted: `2026-12-15-oral-messages.md`.

## Reproduction

```sh
cargo build --release -p nixie-solver --example qprobe
NIXIE_TRACE_DECISIONS=1 RUST_LOG=nixie_sat::decide=debug \
    target/release/examples/qprobe /tmp/sp2/q1.smt2 decisions=400000
NIXIE_THEORY_CONFLICT_DUMP=60 target/release/examples/qprobe /tmp/sp2/q1.smt2 \
    timeout-ms=2000      # /tmp/theory_conflicts/conflictNNNNN.smt2
cargo build --profile perf -p nixie-cli --features pprof-signal
NIXIE_PPROF=/tmp/p.svg NIXIE_PPROF_TEXT=/tmp/p.txt target/perf/nixie q1-capped.smt2
z3 -st tactic.default_tactic=smt q1.smt2     # the kernel alone, with statistics
```

`tactic.default_tactic=smt` matters: the default pipeline preprocesses,
and on a rewritten input can answer without a conflict (one row in the
arithmetic solver), which reads as "solved" and is not.
