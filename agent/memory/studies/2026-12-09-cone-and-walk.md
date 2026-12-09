# Study: the cone of the invariants and the walked behaviour – what the sixteen counters cost, and why (issue #157)

**Study** – 2026-12-09, on `main` @ `3bc51c12` before, branch
`perf/157-coi` after; release binaries, a machine at a load average of
7–15 from other work. Wall clock unless it says otherwise; the
specifications are `outputs/perf-scan-2026-12-06/inc/tla/specs/C*.tla`
(the issue's own), `nixie-tla check --length=40 --inv=…`, deadlocks on.

## 1. Where the forty seconds were

| sixteen counters, length 40 | time | what it was |
|---|---:|---|
| `main`, `Inv0 == x0 >= 0` | 43.8 s | the sweep 9 ms (proved at k = 1, issue #156); **the full-length deadlock query 43.7 s** |
| `main`, `Inv` (all sixteen) | 43.4 s | the same query |
| `main`, `Bad == x0 < 3` | 0.06 s | the violation at step 3 |
| + the cone (`nixie-tla-coi`) | 49.8 s | the sweep 0.5 ms (15 of 16 variables left out); the deadlock query unchanged |
| + the walk (`nixie-tla-157`) | **0.057 s** | the sweep 0.6 ms; the walk 48 ms; no query over the unrolling |

With k-induction in place the invariant sweep was already nothing on these
specifications; everything left was one satisfiable query – *find a path
of forty steps* – and the solver is very poor at it.

## 2. That query, as a solver problem

`Init ∧ Next@0 ∧ … ∧ Next@39` of the sixteen counters, written by hand as
`c16_dl40.smt2` (656 `Int` variables, 640 sixteen-way disjunctions): z3
4.16 answers `sat` in 68 ms, nixie in 44 s.

| input | z3 | nixie, as the checker declares it (no logic) | nixie, `(set-logic QF_IDL)` |
|---|---:|---:|---:|
| 1 counter × 40 steps | 46 ms | 80 ms | 80 ms |
| 2 × 40 | 31 ms | 140 ms | 19 ms |
| 4 × 40 | 61 ms | 920 ms | – |
| 8 × 40 | 49 ms | 3.9 s | 175 ms |
| 16 × 40 | 68 ms | **36.6–44.8 s**, 5 153 conflicts | 1.03–1.14 s, 437 conflicts |
| 16 counters, one path (a **conjunction**, no disjunction) | – | **3.05 s, 889 conflicts** | 44 ms, 0 conflicts |
| the same path, forty incremental `push`/`check` steps | – | **186 s** | 0.44 s |
| `nixie-tla simulate --length=40` on C16 | – | 99 s | 0.45 s (with the structural route, see §4) |

**What the decision trace says** (`NIXIE_TRACE_DECISIONS_FULL=1`,
`RUST_LOG=nixie_sat::decide=debug`, `qprofile`): the search guesses a
complete assignment and lets the theory refute it. Of 17 216 decisions on
the four-counter, ten-step file, 13 000 are on the two strict atoms every
numeric equality is split into (`(> a b)`, `(< a b)` – the trichotomy's
auxiliaries), almost all assigned false; each conflict is found only at
the final check and backjumps to level 1, and the whole assignment is
decided again: 170 segments of ~200 decisions for 168 conflicts. Nothing
propagates while the assignment is being built – a true `and`-gate fixes
its four equalities, and the theory does not make the other three gates of
the step false; the search decides them. z3 propagates (its arithmetic
solver's bound propagation: a fixed `x@0 = 0` and fixed row slacks fix
every later value, and an equality the bounds refute is propagated
false), finds one gate a step, and needs no conflict at all.

The study arm `NIXIE_APROP_ROW=1` (the row-driven propagation of
`2026-11-24-row-driven-arith-propagation-arm.md`) halves it – 21.7 s,
2 563 conflicts on the sixteen – and is not a landing candidate, as that
study recorded. The 5 153 conflicts are the pairwise exclusions of the
sixteen disjuncts at each of forty steps, learned one at a time
(C(16, 2) · 40 = 4 800).

## 3. What was designed, measured, and put aside

* **The slice on the checker's own encoder.** A sweep that starts over on
  the specification after the slice's candidate was refuted must find the
  encoder as a run without a slice would have. It did not: `mis.tla`'s
  two-step **inductive** query took 234 s after the slice had been encoded
  on the same encoder, 18 s on a fresh one. A twin of the encoder (the
  declarations, none of the history) did not fix it; a twin **term
  manager** did: the slice's encoding shifts the order in which the
  specification's terms are created, and the search reads that order (the
  interned term order orients the strict atoms' phases where arrays are
  present). The slice is encoded into a manager of its own.
* **The slice's confirmation, twice.** A pinned query, then the depth's
  plain query built from scratch: `mis.tla` answered `Unknown` at depth 2
  in 8.6 s where the unaided sweep reaches depth 4 – a query built from
  scratch at one depth is weaker than the sweep's own, which asks it with
  every earlier depth's clauses in place (100 s `Unknown` against `Unsat`
  in the sweep). One pinned query now; anything else starts the sweep over.
* **The slice continuing on a solver swapped in mid-sweep.** The first
  design kept sweeping on the specification's transitions from the depth
  of a refuted candidate, with the slice's `Init` term still in the
  solver: the deadlock pass that followed searched a weaker system, and
  `Clocked.tla`'s deadlock at step 5 was **missed** at length 8
  (`NoViolationWithin`). The test `a_candidate_the_slice_invents_is_refuted_by_the_specification`
  at depth 8 caught it before any run did: the forty parity cells were
  0 MISMATCH with that binary in them. A verdict a test finds and a corpus
  does not is why the test is in the tree.
* **The walk on one incremental solver.** A scope a step, what a step
  asserts staying asserted: 4.7 s on the sixteen counters against 48 ms
  for a fresh solver a step – the accumulating conjunction is the general
  path's own weak case (§2, the 186 s).
* **The walk trying every disjunct in a seeded order.** One query a
  disjunct, 55 ms on the sixteen; a disjunct drawn by the seed, then the
  whole action when it is not enabled: two queries a step, 48 ms. A
  hundred-action specification would have paid a hundred queries a step.
* **The SSA/mux spelling** (`x@k+1 = ite(d0, …, ite(di, x@k + 1, x@k)…)`):
  measured before this session and again in principle here – it moves the
  equalities into the arithmetic solver's own case splits and is worse on
  sixteen counters.

## 4. The general path's weak case, and the route that answers it

The pure difference-logic route (the dense integer core as the only
arithmetic engine) is gated on a declared `QF_IDL`. The checker declares
nothing, so its queries take the general path: routing them structurally
gave the column of §2 – 40× on the sixteen counters, 69× on the plain
conjunction, 420× on the incremental steps, and `simulate` 99 s → 0.45 s
– and **wrong models**: a query of three atoms publishes `x1 = 2` for
`x1 = x0 + 1`, on declared `QF_IDL` too (issue #201, with the reproducer
and what narrows it). `Free.tla` (`Next == x' = x + 1`, `Inv == y = 0`)
went `Error` → `Unknown` under it, caught by `tests/bmc.rs` in the
solver's own suite run of the worktree. The routing is reverted; the
route's model builder is the thing to fix first.

## 5. What the acceptance says, and what was measured

| the issue's acceptance | measured |
|---|---|
| the 16-counter spec with a one-variable invariant within 2× of the hand-sliced spec | **not met in wall clock**: 64 ms against 8 ms (8×). The sweep is 0.6 ms against 0.3 ms (2×); the walk 48 ms against 3 ms – it pins each of the sixteen variables at each of its forty steps. Before: 43.8 s against 8 ms. |
| the exponent in the variable count ≤ 1 | 0.75 (`Inv0` over 1 / 2 / 4 / 8 / 16 counters: 8 / 15 / 27 / 52 / 64 ms) |
| the one-counter spec's exponent in `--length` ≤ 1.2 | 0.56 (length 10 / 20 / 80 / 160: 9 / 7 / 16 / 21 ms) |
| traces print every variable at every step | yes: a confirmed candidate is read from the specification's own model (`a_violation_is_found_at_its_step_with_every_variable_in_the_trace`) |
| the Apalache parity suite unchanged | the 40 set- and sequence-heavy cells: 0 MISMATCH, every verdict as on `main` |

Under the load of the day `mis.tla` (`check --length=5 --cinit=AvoidBug`,
a slice of 1 of 7 variables whose two-step query comes back undecided)
runs 286 s to its `Unknown` with the cone, against 151 s and 214 s without
it in two runs of the same morning: the slice's sweep costs 15 s, and the
sweep that replaces it is the unaided one, query for query (its two-step
inductive query 17.9 s against 18.5 s).
