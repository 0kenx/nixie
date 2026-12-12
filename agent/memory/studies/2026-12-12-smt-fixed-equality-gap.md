# The SMT layer behind the `LRA-Lin` gap: fixed equalities, disequality splits, and a reverted propagation

> **Study** – dated 2026-12-12; inputs: CHC-COMP 2026 pinned checkout
> `b4fa7a708e58`, baseline `d6a174e5` (`agent/memory/studies/2026-12-12-spacer-incremental-gg.md`,
> 30 s, `bench/chc/nixie.tsv`: 2 226 / 2 970). Nothing behavioural landed from this
> study: the mechanism it built was measured, found a net loss on the real
> workload, and reverted. Recorded so the next attempt starts at the evidence.

## Question

After `d6a174e5` the largest relative gap is `LRA-Lin` (41 / 277; z3 Spacer
answered 136 of the unsolved ones at the competition) and the largest
absolute one is the
expected-`sat` walk in `LIA-Lin` (249 unsolved, 95 % of a 45-task sample).
Where does the time go, and is the next lever in `nixie-spacer` or in the
SMT solver underneath it?

## Method

- A 311-task stratified sample of the unsolved set (45 per track × expected
  verdict) run for 10 s with `RUST_LOG=nixie_spacer::pdr=debug`, classified
  by the PDR's periodic progress line (level reached, POBs, SMT queries).
- Raw SMT queries extracted from single-predicate transition systems and
  timed against z3 4.16.0 (`-st`, tactic `apply` variants, parameter sweeps).
- The full `LRA-Lin` track at 30 s before/after the mechanism below
  (`bench/chc/chc.py`, 14 jobs, load average ~40–50).

## Findings

### 1. Three failure classes, not one

| class | shape (10 s sample) | where |
|---|---|---|
| sat walk | levels 45–72, ~25 POBs per level, 8–11 queries per POB | `LIA-Lin` `sat`: `s_split_*`, `s_mutants_*`, `extra-small-lia`, `vmt` |
| slow query | the FIRST POB never completes | `LRA-Lin` `sat`: `sally-chc-benchmarks` (155 tasks), `vmt/cav12` |
| incomplete MBP | `Spacer MBP incomplete (N proj vars, 45 keep vars); falling back to concrete cube` | `s_split_15` (82 per 10 s), `s_split_53`, `s_split_10`, `microwave*` |

### 2. The sat walk is PDR converging level by level toward a long counterexample

`extra-small-lia/count_by_2_000.smt2` is five clauses over two predicates;
its counterexample is ~130 steps. The PDR trace
(`RUST_LOG=nixie_spacer::pdr=trace nixie --verbosity trace FILE`) shows it
reach level 60 in 8 s having learned, per level, exactly one new constant
(`LIA-Lin` lemma `C ≥ A + 128`, then `+126`, `+124`, …) on each predicate.
Two costs compound: the POB tree is one level deeper per level, and the
POB cubes accumulate literals – at depth 50 a cube is
`B ≤ A+1 ∧ B ≤ A+3 ∧ … ∧ B ≤ A+99 ∧ B ≥ A+100 ∧ B ≥ A+99`, where
`B ≤ A+1` implies every other upper bound. Nobody prunes dominated literals
before MIC (which runs only once a POB is blocked), so a cube of depth `d`
carries `O(d)` literals and the walk is cubic in the counterexample length.
This is the next `nixie-spacer` lever: a difference-logic dominance pass
(drop `x − y ≤ c` when the cube already forces a bound `≤ c'`, `c' ≤ c`,
directly or along a path) before a child POB is expanded.

### 3. The slow-query class is the SMT solver, not PDR

For `sally-chc-benchmarks/unified-approx/scenario1_convergence_000.smt2`
(one 70-argument predicate, three clauses) the very first PDR query
`Init ∧ T ∧ ¬p(head)` does not return in 30 s. As a standalone `QF_LRA`
problem:

| | decisions | conflicts | time |
|---|---:|---:|---:|
| nixie `d6a174e5` | 2 352 303 (3 s) | 2 641 | unknown at 30 s |
| z3 4.16.0 `apply smt` | 1 220 | 74 | sat in 0.05 s |

z3 stays fast with `smt.arith.solver=2`, `smt.arith.propagate_eqs=false`,
`sat.phase=always_true/false`, `smt.arith.propagation_mode=0` and
`smt.core.minimize=false`: the essential mechanism is not any of those
switches, and it is inside the raw `smt` engine (no preprocessing tactic
is needed). **It was not identified.**

What the query is: 884 equality atoms, most of them enumeration tests
`(= x 1.0) … (= x 5.0)` on selector variables, feeding ~105 nested `ite`
chains. Every conflict nixie learns has one of three shapes, and each is a
consequence of *fixed values* the theory never propagates:

```
¬(a = b) ∧ a = c ∧ b = c        (the search decided a ≠ b before a, b were fixed)
a = c ∧ (> c a)  or  a = c ∧ (< c a)
(= a v) ∧ (> a v)               (v is the ite result a was equated to)
```

Why the solver does not propagate them:

- `ArithSolver::implied_for_row` skips equality rows (`SlackDir::Eq`), and
  `implied_from_eq_pin` propagates only single-term *inequality* atoms off a
  pinned row – "the equality's own atom is never propagated here"; a
  two-term row (`z = x`) never gets bounds at all (a unit-row variable does,
  one check later).
- `TheoryManager::derive_arith_bound_propagations` is armed for `QF_UFIDL`
  only: its reasons come from the bound store, which is insufficient on
  denser logics (the reverted 2026-11-12 `QF_LIA` widening, see the comment
  at `bound_prop_armed`).
- A disequality never reaches the simplex. `process_constraint`'s negative
  equality branch documents the trichotomy clause as unit-propagating once
  the equality is false; it does not – `(a = b) ∨ (a < b) ∨ (a > b)` leaves a
  two-literal clause, so the strict bound lands only when the search gets
  around to that decision.
- Default phase for a never-assigned variable is `false`, so every fresh
  equality is first tried as a disequality.

### 4. What was built, and what it cost

Three channels, all on the `on_assignment` path:

1. **Model-consistent first polarity** – `TheoryCallback::suggest_polarity`
   answers the atom's truth at the simplex point for a variable with no
   saved phase (this needed a `phase_known` side array: the saved and target
   phase arrays are plain `Vec<bool>` and cannot say "never assigned").
2. **Eager disequality split** – a refuted equality queues its
   `(a < b, a > b)` atoms and `suggest_decision` takes one next, on the side
   the point shows.
3. **Fixed-value propagation** – classes under true two-term equalities,
   values from true single-term equalities; every comparison over fully
   determined classes is propagated with the pins and link paths as its
   reason (complete by construction: linear algebra over the rationals over
   asserted equalities, no solver verdict to trust). An LP-probe variant
   (`entailed_comparison_reason`, the `fixed_to_const_reason` pattern) was
   built first and dropped: 0.15 ms per probe priced it out.

Measured on the standalone query, in order: conflicts 2 641 → 970 → 245 →
not solved; the pass cost 94 µs → 7 µs per equality assertion (class-mates
made each pass rebuild ~17 classes; caching them behind the truth values of
their incident link atoms fixed it). The query was solved only after a
liveness bug in the new code was found: `assigned_pol_of` keeps a variable's
last polarity across the backtrack that unassigned it, so the pass both
skipped every atom that had ever been assigned and could read a popped
equality as still true. With a shadow-trail liveness test the query answers
`sat` – in 5.9 s (z3: 0.05 s).

### 5. On the workload it is a net loss, and one result is unexplained

Full `LRA-Lin`, 30 s, all three channels on:

| | solved | gains | losses |
|---|---:|---|---|
| `d6a174e5` | 41 | | |
| with the channels | 29 | 2 (`sally/tta_startup/simple_startup2.2`, `vmt/cav12/bubblesort_init-1`) | 14 (`s3_srvr_{1,2,3,4,8,10,12,14}`, `simple_array_inversion-{2,4}`, `frolloc_lifo_prop1`, `om1_with_relays_agreement_two_faults`, `floppy_simpl3_BUG`, `eventclock3`) |

Every previously-solved task got 2–6.5× slower (`simple_array_inversion-1`
4.1 s → 26.5 s, `s3_srvr_2_BUG` 1.4 s → 6.9 s, `fourslot` 3.8 s → 16.1 s):
PDR's queries are small and many, and a pass per equality assertion is pure
overhead on them. One loss is not a timeout: `sally/hacms/eventclock3`
answers `sat` at 8.9 s on the baseline and `unknown` after 1.5 s (964
queries, no debug assertion) with the channels on – the honesty gate
refusing a candidate. **That is unresolved and blocks any retry**: a
mechanism that makes the gate fire is not understood well enough to ship.
0 wrong answers on the track.

Reverted in full (`nixie-sat`, `nixie-theories`, `nixie-solver`).

## What landed

- `nixie-spacer`: `trace!` events at the PDR decision points (POB entry,
  lemma, reach fact, per-iteration counters), a `debug!` progress line every
  200 POBs that survives the CLI watchdog, and `SpacerStats::max_depth`.
- `nixie-solver/examples/qprobe.rs`: one script under a cooperative limit
  (`timeout-ms=`, `decisions=`, `conflicts=`), printing the solver statistics
  even for a run cut short – the CLI's watchdog exits before they print.
- `NIXIE_DUMP_TERMS` writes each atom's SMT-LIB text after its
  `t2v TermId(var)` mapping, so a decision trace's variable numbers can be
  read without the term table.

`bench/chc/nixie.tsv` is unchanged.

## Leads, in the order worth taking them

1. **Cube dominance in `nixie-spacer`** (finding 2): cheap, local to PDR,
   aimed at the largest class. No SMT-layer risk.
2. **MBP incompleteness** on `s_split_*` and `microwave*` (finding 1): the
   fallback to a concrete cube is a generalization failure with a precise
   repro (`RUST_LOG=nixie_spacer::pdr::mbp=debug` names the projection).
3. **`eventclock3`'s `unknown`** must be explained before the fixed-value
   propagation is retried. The trigger to try afterwards is late activation
   (after N conflicts), which keeps easy queries at baseline cost.
4. **Seven pre-existing reason guards read `assigned_pol_of`**
   (`theory_manager/constraints.rs` ite-triangle pass;
   `theory_manager/combine.rs` bound-propagation and row-propagation paths).
   After a non-root backtrack that is the variable's *last* polarity, not its
   current one. They are safe today only because their reasons come from
   live simplex bounds, which are popped with their scope; a liveness test
   (`trail_idx_of(var).is_some()`) is the honest guard if any of them is
   ever fed reasons from elsewhere.
5. What makes z3's raw `smt` engine solve this in 74 conflicts is answered
   by `agent/memory/studies/2026-12-12-final-check-only-conflicts.md`:
   equalities are EUF atoms there (two auxiliary bounds and three clauses per
   equality, tried true first), and the facts our search pays a from-scratch
   final check for are congruence propagations in z3. That study also
   measures why neither the clause shape nor eager tracker conflicts close
   the instance on their own.

## Reproduction

```sh
cargo build --release -p nixie-cli
RUST_LOG=nixie_spacer::pdr=trace target/release/nixie --verbosity trace \
    chc-comp/extra-small-lia/count_by_2_000.smt2
cargo build --release -p nixie-solver --example qprobe
target/release/examples/qprobe /tmp/q.smt2 timeout-ms=30000
```
