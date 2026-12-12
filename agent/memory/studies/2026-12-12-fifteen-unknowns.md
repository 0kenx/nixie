# Fifteen `unknown`s: two Spacer exits and a model the gate keeps refusing

> **Study** – dated 2026-12-12; inputs: `bench/chc/nixie.tsv` at `f614daad`
> (the fifteen tasks it records as `unknown`, over the three tracks),
> `bench/chc/expected.tsv`, release and debug builds of `f614daad`. Found by
> following two losses of `2026-12-12-final-check-only-conflicts.md` (§7).
> Nothing behavioural landed from it; it is the first lead to take.

## Question

`bench/chc/nixie.tsv` has 729 timeouts and **15 `unknown`s**. An `unknown` is
the solver declining, not running out of time – what makes it decline, and
is any of it a defect rather than an honest limit?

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
query (appendix) are `sat` through the CLI: as dumped, with the top-level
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

Two leads for that harness, in the order I would try them:

1. **The lazy replay.** In `TheoryMode::Lazy` (the default) each final
   check rebuilds the theory solvers from the *shadow trail*. A literal the
   core committed that is missing from the shadow trail is simply absent
   from the replayed theory – the simplex is then free to give `O ≠ P`.
   The check to write: at a `Genuine` refutation, every atom of the
   refuted assertion that the core committed is on the shadow trail.
2. **Two value sources.** `ArithSolver::value` lets a branch-and-bound
   snapshot (`lia_model`, "the leaf SNAPSHOT wins") override the live read.
   A snapshot taken in one round and read in the next publishes the
   previous candidate's numbers under the new assignment.

The stakes: ten validated-`sat` tasks answer `unknown` within seconds, and
every refuted candidate anywhere costs a blocking round.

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
Proposed: return `Ok(BlockResult::Reachable)` when the child does, and keep
a guard only against a *repeated child cube* after its POB was blocked
(the one shape that would otherwise not terminate). The top-level
`check_and_block_queries` has the same counter guard and the same fix.

This is trajectory-dependent, which is why the baseline passes
`kbfiltr_simpl2.cil` and the arms' different SMT models did not. It is a
Spacer robustness defect of its own, independent of the SMT layer.

## What was ruled out

- A resource limit: `probe_rule_fresh`'s query returns `Unknown` with
  `SearchLimits::default()`.
- An unblameable conflict: the debug build's `debug_assert!`s in
  `terms_to_conflict_clause` do not fire; the refutations are `Genuine`.
- The SMT-layer arms of the other study: with them off, thirteen tasks
  still answer `unknown` (the table is the baseline's).
- Strict-real δ loss as *the* cause: the refuted equalities are
  non-strict. (Strict bounds may still be behind the four untraced exits.)

## Next steps

1. An API-level harness for §2: on the live arena, re-solve the failing
   query with a bare `Solver` and, at a `Genuine` refutation, dump the
   candidate together with the core's committed equalities and the shadow
   trail. Then lead 1 or 2 above.
2. Fix the "no progress" guard as proposed; check `s_split_18`,
   `fib_bench_safe_v1` and `kbfiltr_simpl2.cil` under the arms.
3. Trace the four untraced exits the same way (a `tracing` line at each
   `Err(SpacerError::…)` source, not only in `pdr.rs`: the error propagates
   through `?` from `pdr/inc_smt.rs` and the other modules).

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
