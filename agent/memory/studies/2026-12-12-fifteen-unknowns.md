# Fifteen `unknown`s: two Spacer exits and a model the gate keeps refusing

> **Study** – dated 2026-12-12; inputs: `bench/chc/nixie.tsv` at `f614daad`
> (the fifteen tasks it records as `unknown`, over the three tracks),
> `bench/chc/expected.tsv`, release and debug builds of `f614daad`. Found by
> following two losses of `2026-12-12-final-check-only-conflicts.md` (§7).
> Section 4 is the cause of §2 and the fix that landed for it; §3 is still
> open.

## Question

`bench/chc/nixie.tsv` has 729 timeouts and **15 `unknown`s**. An `unknown` is
the solver declining, not running out of time – what makes it decline, and
is any of it a defect rather than an honest limit?

Throughout, verdicts are the corpus' (SMT-LIB for a Horn clause set): `sat`
is `SpacerResult::Safe`, a proof that every query is unreachable; `unsat` is
a reachable query. So an expected-`sat` task is a *proof* search.

## Findings

### 1. None of the fifteen is a timeout, and ten have a validated `sat` verdict

Each task re-run alone at 45 s with `RUST_LOG=nixie_spacer=debug`:

| expected | run time | last marker | task |
|---|---:|---|---|
| sat | 2.1 s | no progress blocking child POB (PredId 1, level 3) | `aeval/multi-phase/s_split_18` |
| sat | – | no progress blocking child POB (PredId 0, level 3) | `vmt/conc/fib_bench_safe_v1` |
| – | – | `SMT query: UNKNOWN` after 17 ms | `sally/hacms/eventclock4.invalid.01` |
| – | 10.5 s | `SMT query: UNKNOWN` after 31 ms | `sally/hacms/eventclock4.invalid.02` |
| – | 1.4 s | `SMT query: UNKNOWN` after 27 ms | `sally/hacms/eventclock5` |
| sat | 1.1 s | `SMT query: UNKNOWN` after 24 ms | `sally/hacms/eventclock6` |
| sat | 0.2 s | `SMT query: UNKNOWN` after 6 ms | `sally/misc/Ex3` |
| sat | 2.0 s | `SMT query: UNKNOWN` after 28 ms | `sally/misc/wbs_simple_7_7` |
| sat | 11.5 s | `SMT query: UNKNOWN` after 343 ms | `sally/oral_messages/om1_with_relays_agreement` |
| sat | 3.4 s | (untraced) | `sally/oral_messages/om1_with_relays_agreement_faulty_process` |
| sat | 8.1 s | `SMT query: UNKNOWN` after 269 ms | `sally/oral_messages/om1_with_relays_general_3_3_agreement` |
| sat | 2.4 s | (untraced) | `sally/tte_synchro/tte_synchro.cm_clock_distance` |
| unsat | 15.9 s | (untraced) | `sally/tte_synchro/tte_synchro.sm_cm_clock_distance_strict` |
| sat | 27.8 s | (untraced) | `vmt/cav12/s3_srvr_6.cil` |
| sat | 15.9 s | (untraced) | `vmt/cav12/simple_array_inversion-3` |

Ten carry a validated `sat` (or a majority `sat`), one a majority `unsat`,
four no majority verdict. Most stop after a second or two. Three exits:

- **nine** through an SMT query the solver answers `Unknown` in 6–343 ms;
- **two** through Spacer's "no progress blocking child POB" guard;
- **four** by routes not traced here.

### 2. The SMT `Unknown`: a candidate model the honesty gate refutes

`Ex3` is the shortest. Its last two solver calls are an incremental check
(that falls back, as designed) and then a **fresh** solver in
`probe_rule_fresh` (`pdr.rs`, the `smt_base.check_sat()` after
`SmtSolver::with_limits_and_logic`): that one answers `Unknown` in 19 ms,
and the error ends the run. Re-solving the same assertion list right there,
through the same API, returns `Unknown` again – with the caller's limits and
with none. The downgrade happens in `Solver::finalize_unsat_outcome`:
model-blocking clauses are present, so the `unsat` the core reached is
surfaced as `unknown` (upstream #40's rule, correct).

Why blocking clauses were added: `Solver::model_refutation_kind` returned
`Genuine` for the candidates. Printing each refuted assertion with its
leaves' values and the subterms that evaluate to `false`:

```
(=> __sp_ra_1_0_4294967295 (= M (+ O 1)))      M = 2, O = 2          (an assumed Spacer lemma)
(the transition rule, appendix)                O = 1, P = 2,         (= O P): a conjunct of the
                                               M = 3/2, S = −1/2, …  branch the core committed
```

These are not strict bounds losing their δ (the first suspect: the Sally
clocks). They are plain equalities between `Real` variables, true on the
trail and violated by the values the model builder publishes. So the CDCL(T)
search reaches a complete, theory-consistent assignment, builds a model
from it that does not satisfy equalities the core committed, the gate
refutes the candidate, blocks it, and after a few rounds the instance is
`unsat` over its own blocking clauses → `unknown`.

**Not reproduced standalone.** The exact assertions of the failing fresh
query (appendix) are satisfiable through the CLI: as dumped, with the top-level
conjunctions flattened into one assertion per conjunct (as Spacer asserts
them), with `:simplify false`, with `:relevancy 0` and `2`, with
`:theory-mode eager`, under the logics `QF_LRA` (what Spacer selects),
`QF_LIRA`, `QF_UFLRA`, `LRA`, `UFLRA`, and under 14 random permutations of
the variable names. `Context::assert` calls the same `Solver::assert` and
`Context::set_logic` the same `Solver::set_logic`, so assertion route and
logic are not the difference. What the two paths do not share is the
**term arena**: Spacer drives its solvers on the long-lived canonical
`TermManager` of the CHC system. A candidate built from that arena is
refuted; the same formula parsed into a fresh arena is not. Where the
model's values stop agreeing with the tableau that produced them was not
found; it needs an API-level harness (a bare `Solver` driven on terms from
the live arena), not the CLI.

The second of the two leads I wrote down here was the right one –
`ArithSolver::value` lets a snapshot override the live read – but not in the
way I guessed; §4 has what the harness found. The stakes: ten validated-`sat`
tasks answered `unknown` within seconds, and every refuted candidate anywhere
cost a blocking round.

### 3. The "no progress" guard turns a legitimate outcome into `unknown`

`block_at_depth` (`pdr.rs`) recurses on a child POB and ignores the result:

```rust
let _ = self.block_at_depth(child_pob, depth + 1)?;
if after_log == before_log && after_reach == before_reach {
    debug!("Spacer: no progress blocking child POB on {:?} at level {}", …);
    return Err(SpacerError::ResourceLimit);
}
```

The trace of `kbfiltr_simpl2.cil` under the experiment arms of the other
study:

```
pob PobId(2) PredId(0) level 1 depth 1 post (and c1 (not c0) (not c3) c2)
reach PredId(0) += (and (= 0.0 c55) … (< 259.0 c44) …)        ; a concrete state
pob PobId(3) PredId(0) level 1 depth 1 post (and c1 (not c0) (not c3) c2)   ; the same cube again
Spacer: no progress blocking child POB on PredId(0) at level 1
```

The child was reachable and recorded a reach fact (progress); the parent's
re-probe handed back the same cube; the second child is reachable too, but
its reach fact is a duplicate (`add_reach_fact_dedup`), the counters do not
move, and the run answers `unknown` after 0.2 s – where the baseline proves
the task `unsat` in 3.6 s with 59 queries. The same guard ends `s_split_18`
and `fib_bench_safe_v1`.

Three outcomes are "no progress" by construction and are not a loop:

- a child that comes back `Reachable` – its cube has a reachable state, so
  the parent's rule is not blocked and the counterexample may extend;
- a child blocked at step 1 ("already blocked by `F_level`"), which adds no
  lemma;
- a child whose reach fact is a duplicate.

The child's `BlockResult` is the fact; the counters are a proxy for it.
(Not what is wrong on these two tasks: the child's "already blocked" is a
false `unsat` of the LIA solver –
`agent/memory/studies/2026-12-13-false-unsat-lia-divmod.md`.)
Proposed: return `Ok(BlockResult::Reachable)` when the child does, and keep
a guard only against a *repeated child cube* after its POB was blocked
(the one shape that would otherwise not terminate). The top-level
`check_and_block_queries` has the same counter guard and the same fix.

This is trajectory-dependent, which is why the baseline passes
`kbfiltr_simpl2.cil` and the arms' different SMT models did not. It is a
Spacer robustness defect of its own, independent of the SMT layer.

### 4. The cause: a model snapshot with a hole, and the fix

Instrumented at the gate (`model_refutation_kind`'s `Genuine` arm), each
refuted candidate of `Ex3` showed the same facts:

- the **arithmetic solver's own values** violated the committed equality
  (`ArithSolver::value(O) = 1`, `value(P) = ½` with `(= O P)` true on the
  core) – the model builder published what it was given;
- the live tableau held the equality: its row carried a live bound and its
  slack sat at `0`; the tableau called itself feasible, and
  `ensure_feasible_or_conflict()` found nothing to repair;
- the values came from the branch-and-bound snapshot `lia_model`, and for
  `(= O P)` that snapshot had **`O = 1` and no entry for `P` at all**.

Clearing the snapshot before the gate removed every refutation (0 of 244
candidates) and solved `Ex3`; so did a full `ArithSolver::check()` before
the gate. An event log per candidate ruled out the obvious reading – that
the snapshot was old: the refuted candidate had four fresh checks, each
ending in a snapshot, immediately before the gate.

What was wrong was the snapshot's *coverage*. The real pass of
`ArithSolver::snapshot_lia_model` iterated

```rust
for var in 0..self.var_to_term.len() as VarId
```

– the **number of interned terms, used as a range of variable ids**. Those
ids are one space with row slacks and constant columns, so a term interned
after a row gets an id beyond that range and is never snapshotted. That
never happens in a one-shot solve, which interns every term before any row
(dense low ids, a complete snapshot) – and always happens in an incremental
session that asserts over time, which is what Spacer's persistent solvers
are: hence "only on the live arena". `value()` reads the snapshot first and
the live point otherwise, so the model mixed leaf values (low ids, `O = 1`)
with live values (high ids, `P = ½`) from wherever a later probe or
re-homing had moved the point, and two terms the tableau held equal came out
unequal.

The fix is the iteration: the snapshot covers every term's variable
(`term_to_var.values()`). With it `Ex3` is proved in 0.24 s; a Spacer-level
regression test carries the script and fails `Unknown` without the change.

Making it cheap took two more steps, both in the same pass:

- **The narrow `δ₀` first.** The pass instantiated a real at a strict bound
  with `delta_instantiation_exact` – a `BigRational` pass over every
  variable and bound – and narrowed the result afterwards. Under the old
  partial coverage that ran only when a low-id real had an infinitesimal;
  covering every term, it ran on every check. It now takes the narrow
  `Rational64` instantiation (what the live read beside it always used) and
  falls back to the exact one only for the wide states the narrow one
  declines.
- **A narrow leaf point.** The reals of the leaf are kept as their
  `(real, δ)` entries – two `Rational64`s per variable, no allocation – in
  `leaf_reals`, and instantiated when read; `lia_model` keeps the integers
  and the wide values. Both halves are cleared together and both are read
  by `value`, `delta_value_term` and `value_exact`.

Two guards were tried beside it, and dropped:

- *Re-check unconditionally.* `TheoryManager::final_check` re-ran
  `arith().check()` before `Sat` left. It also removed every refutation,
  and cost the satisfiable `LRA-Lin` tasks a median 1.34× and five of them
  their verdict at 30 s (41 → 41, five gains and five losses).
- *Re-check when arithmetic tightened after the last check* (the model-based
  pass's equalities; an interface pin re-tightened once its scope was
  popped; the check loop's last round re-homes without re-checking): a
  counter of strict tightenings in the simplex, saved and restored by
  `push`/`pop`. On its own it leaves `Ex3` at `unknown` – it is not the
  cause. The exposure it addressed is old and small: the model gate still
  refutes a candidate that violates such a bound.

**How this was measured, and how it must be.** Comparing a track run
against the recorded `bench/chc/nixie.tsv` said the complete snapshot made
`LIA` 1.5–2.1× slower and cost it three to six verdicts – and said so
differently on every run, for a change that alters no value. The host is
shared (load average 30–60 from other sessions) and the baseline file was
recorded under some other load; a 30 s verdict near the limit moves with it.
Run interleaved against a binary built from `main`, back to back on the same
tasks, the same tasks show no slowdown at all: on 200 `LIA` tasks
branch/main has median 0.93–1.04 in every size bucket, on 120 `kind2` tasks
1.01, on 40 `llreve` tasks 0.98, and on the six tasks the track runs had
"lost", 0.91 with all six solved. On the `LRA-Lin` tasks the track run had
gained, the same paired run flips 9 of 15 from unsolved to solved, loses
none, and differs on no verdict: `Ex3` `unknown` → `sat` in 0.3 s, three
`bubblesort` and two `simple_array_inversion` tasks → `sat`,
`diskperf_simpl1` → `unsat`, `bubblesort_init-1` 16.2 s → 4.2 s. A track
total is still worth recording; it is not evidence on its own.

On the fifteen: three are now proved (`Ex3`, `simple_array_inversion-3`,
`om1_with_relays_general_3_3_agreement`; all validated `sat`); the other
early SMT `unknown`s are gone – those tasks now search until the limit; the
two "no progress" exits of §3 remain.

### 5. The corpus at 30 s

One full run per commit, `bench/chc/chc.py`, 14 jobs, on the shared host:

| track (tasks) | before | after | gained | lost | wrong / disagreeing |
|---|---:|---:|---:|---:|---:|
| `LIA-Lin` (1 406) | 1 070 | **1 091** | 24 | 3 | 0 / 0 |
| `LIA` (1 287) | 1 115 | 1 113 | 1 | 3 | 0 / 0 |
| `LRA-Lin` (277) | 41 | **46** | 7 | 2 | 0 / 0 |
| **Total (2 970)** | **2 226** | **2 250** | 32 | 8 | **0 / 0** |

`LIA-Lin`'s gains are sixteen `DRAGON_*`, three `MESI_*`, `lifo.c`,
`rtp_vt`, `s_multipl_17`, `svd-some-loop.c` and `svd1.c`, all `timeout` →
`sat`; its commonly solved tasks run at a median 0.94× (306 more than 1.5×
faster). `LRA-Lin`'s `unknown`s fell from 13 to 1. A second run of the same
change an hour earlier read `LRA-Lin` 41 → 53 (13 gained, 1 lost): read §4
on what a track total is worth here. The eight losses, run paired against
the `main` binary: four are solved by both (within a few seconds of the
limit before), two by neither (`16.c`, `metros_2_e1_1116_e7_1440`: the load
of the moment), one is gained by the branch (`libc__strncmp_1`, `sat` in
21 s where `main` runs out), and one is flaky on both –
`aeval-benchmarks/multi-phase/s_split_39` answers `sat` in 40 ms and, in
about one run in forty, searches past the limit (`main`: 2 of 80 runs;
branch: 2 of 60). `bench/chc/nixie.tsv` holds the run above.

## What was ruled out

- A resource limit: `probe_rule_fresh`'s query returns `Unknown` with
  `SearchLimits::default()`.
- The lazy replay: in eager theory mode the same queries return the same
  refutations.
- The difference-logic engines: the pure route needs integer-only input and
  the sparse route a declared DL logic; this is `Real` under `QF_LRA`.
- A late tightening as *the* cause: the conditional re-check of §4 on its
  own leaves `Ex3` at `unknown`.
- An unblameable conflict: the debug build's `debug_assert!`s in
  `terms_to_conflict_clause` do not fire; the refutations are `Genuine`.
- The SMT-layer arms of the other study: with them off, thirteen tasks
  still answer `unknown` (the table is the baseline's).
- Strict-real δ loss as *the* cause: the refuted equalities are
  non-strict. (Strict bounds may still be behind the four untraced exits.)

## Next steps

1. Fix the "no progress" guard as §3 proposes (the two exits that remain);
   check `s_split_18`,
   `fib_bench_safe_v1` and `kbfiltr_simpl2.cil` under the arms. The sound
   refinement behind it: once a child cube is found reachable but does not
   fire the rule, the parent's `k = 0` probe should exclude the known
   reachable body states (`F ∧ ¬R(B₀) ∧ T ∧ post`); its `Unsat` together
   with the `R`-prefix `Unsat` blocks the rule, its `Sat` yields a cube
   that is not already covered.
2. The tasks that now run to the limit: where their counterexample search
   spends its time (the PDR trace events of
   `2026-12-12-smt-fixed-equality-gap.md`).

## Appendix: the fresh query that returns `Unknown` on the live arena

Twenty-two `Real` constants `A … V`; `sat` through the CLI in every
configuration tried. Spacer asserts the first two as one assertion per
conjunct.

```smt2
;; 22 constants, each `(declare-fun |X| () Real)`: A B C D E F G H I J K L M N O P Q R S T U V
(set-logic QF_LRA)
; the frame at level 1 (lemmas; note each (= …) with its <=/>= companions)
(assert (and (<= (/ 0 1) O) (= M (+ O (/ 1 1))) (<= M (+ O (/ 1 1))) (>= M
(+ O (/ 1 1))) (= K O) (<= K O) (>= K O) (= I (/ 1 1)) (<= (/ 1 1) I) (>=
(/ 1 1) I) (<= (/ 0 1) G) (= E (+ G (/ 1 1))) (<= E (+ G (/ 1 1))) (>= E
(+ G (/ 1 1))) (= C G) (<= C G) (>= C G) (= A (/ 1 1)) (<= (/ 1 1) A) (>=
(/ 1 1) A) (not (< (+ G (/ 1 1)) O)) (not (< (+ O (/ 1 1)) G)) (not (and
(< (+ G (/ 1 1)) M) (>= Q U))) (not (and (< (+ O (/ 1 1)) E) (>= Q S)))))
; the transition rule with its lemmas
(assert (and (= J (/ 1 1)) (= I (/ 1 1)) (= F (+ H (/ 1 1))) (= E (+ G (/
1 1))) (= D H) (= C G) (= B (/ 1 1)) (= A (/ 1 1)) (= N (+ P (/ 1 1))) (=
M (+ O (/ 1 1))) (= L P) (or (and (or (and (<= Q (+ T (/ -5 1))) (<= T (+
Q (/ 5 1))) (= O P) (= Q S) (= U V) (= E H)) (and (<= Q (+ V (/ -5 1)))
(<= V (+ Q (/ 5 1))) (= M P) (= Q U) (= S T) (= G H))) (= Q R)) (and (or
(= R S) (= R U)) (<= R S) (<= R U) (not (<= S Q)) (not (<= U Q)) (= O P)
(= S T) (= U V) (= G H))) (= K O)))
; the cube (the POB post)
(assert (and (= J (/ 1 1)) (= F (+ H (/ 1 1))) (= D H) (= B (/ 1 1)) (= N
(+ P (/ 1 1))) (= R V) (= L P) (< (+ H (/ 1 1)) N)))
(check-sat)
```

## Reproduction

```sh
RUST_LOG=nixie_spacer=debug target/release/nixie -v debug -t 45 \
    chc-comp/sally-chc-benchmarks/misc/Ex3_000.smt2      # unknown in 0.2 s
# the 15 tasks: the `unknown` rows of bench/chc/nixie.tsv
```

Instrumentation that located the exits (all temporary, none landed): an
`eprintln!` at each `SolverResult::Unknown` return and assignment in
`solver/check.rs`; the refuted assertion and its false subterms at the
`Genuine` arm of `model_refutation_kind`; the caller's line before each
`check_sat`/`check_assuming_with_core` in `nixie-spacer`; and at the
`Unknown` arm of `probe_rule_fresh`, a dump of `base_assertions` plus a
re-solve through the same API. `std::backtrace` was not usable (one
symbolised frame).
