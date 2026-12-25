# The debug-only ledger

> **Record** – a registry of the tree's debug-only checks: every
> `debug_assert!` and every site behind `#[cfg(debug_assertions)]` in the
> production code of the library crates, a row per item saying what the
> checks guard and what the worst outcome in a release build is.  Started
> 2026-12-20 (issue #251); read at the tree it was written against, for the
> tree as it is.  The rule is [`spec/system/verification.md`](../../spec/system/verification.md)
> §2.7; `just debug-only-gate` holds this page to the code and fails on a
> place without a row, on a count that moved and on a stale row.

## 1. What is counted

A *place* is an item of a library crate's production code: the function
that holds a `debug_assert!`, or the nearest item for a `cfg(debug_assertions)`
attribute (alone or inside `all(...)` / `any(...)`; `not(debug_assertions)` is
the release-only twin and is not counted).  Comments, strings and test code
(a `tests.rs`, a `tests/` directory, a `#[cfg(test)]` item) are not counted:
a debug assertion in a test is an assertion.  The count is
`scripts/debug_only_places.py`'s, and the gate's.

## 2. The classes

A row's letter is the worst a release build does when its check is compiled
out and the condition is false:

- **S** – nothing wrong: something in every build prevents it.  A fallback
  the code takes in every build, a construction the callers hold, or a stop.
  The check makes the degraded path loud in debug, or states the
  precondition the callers hold.
- **K** – a wrong value that a check in every build catches before it
  reaches a verdict: the published-model check (`solver.md` §6.2), the `Sat`
  exit's trail check, the certified gate.  The worst outcome is `unknown`.
- **D** – a silent wrong answer, and no check in release would see it.  A
  `D` row is kept debug-only for the cost it names and says what else stands
  between it and a user; a `D` check that costs one comparison is not a row
  but an `assert!` (§3).
- **R** – a wrong message, a statistic, a diagnostic, a heuristic's quality
  or a wasted step: the verdict is not touched.  An uncheckable proof is in
  this class: an artifact's defect, not a wrong verdict.

## 3. What became `assert!`

The rule turns a check whose failure would be a wrong verdict into an
`assert!` unless its cost forbids it.  On 2026-12-20, 123 checks were turned
into stops that hold in every build, every one a single comparison or a
row-materialization check that nothing in release would otherwise see (two
that were `debug_assert!(false, …)` are `panic!` with the same message, the
lint refusing an assertion on a constant):

- preconditions of arithmetic and enclosure helpers (a zero denominator, a
  non-negative input to a root, a finite or positive argument to a
  logarithm or a square root, a field residue below the modulus), a field
  `remainder` with a zero divisor that would loop forever, a primality
  classification below 2, a root atom of a non-root kind, the LRAT checker's
  own assignment;
- the integer simplex's fit checks (`INT_ROW_BUDGET`, positive denominators,
  non-zero entering coefficients) and the scope-depth and lemma-scope
  contracts of the branching and the nonlinear engine; a GMI cut that must
  separate the current point; a column patch on an unassigned variable;
- the SAT core's trail-level lockstep over backtrack, the preconditions of
  the arena (no empty allocation, no shrink to empty, a compaction that
  copies what it measured), a root trail after the lucky phases, the
  embedded sub-solver's contracts and internals, and a sweep core's unit;
- the orchestrator's theory-reason checks (every reason literal true on the
  trail at assignment time, a reason clause that is non-empty and at least
  binary, a forced theory unit at decision level 0), the bit-width
  contracts of the floating-point circuit, a `distinct` witness index left
  pointing at a solved variable, the trail-level lockstep over backtrack, an
  `extract` with `high < low`, and an application of the wrong arity.

## 4. Counted

209 places remain, in 121 items: by class **S** 76, **K** 36, **D** 72, **R** 25; by
crate nixie-sat 99, nixie-theories 52, nixie-solver 47, nixie-core 4, nixie-opt 3, nixie-math 2, nixie-spacer 2, nixie-nlsat 1.  When the census began the tree held 333 (eleven of them
behind compound `cfg`s); 123 became assertions.

## 5. The rows

| crate | file | item | checks | cfg | class | what it guards, and the worst a release build does |
|---|---|---|---:|---:|:-:|---|
| `nixie-core` | `src/ast/manager/builder.rs` | `mk_bv_concat_fallback` | 1 | 0 | S | both operands carry a bit-vector width; when either lacks one the `match` below takes its fallback arm in every build |
| `nixie-core` | `src/ast/manager/builder.rs` | `power_of_two_exponent` | 1 | 0 | S | `c` is nonzero; zero would underflow `bits - 1`, and checked arithmetic aborts in every build (ADR 0032); the callers test zero first |
| `nixie-core` | `src/model/mod.rs` | `add_entry` | 1 | 0 | K | the entry's arity is the interpretation's; a mismatched graph is a wrong model value, and the published-model check (solver.md §6.2) evaluates every assertion before publication. A documented debug-only API contract |
| `nixie-core` | `src/smtlib/parser/build.rs` | `bv_sign_extend` | 1 | 0 | S | the doubling chain built exactly `n` bits: `bits` counts the concatenations just made |
| `nixie-math` | `src/polynomial/arithmetic.rs` | `mul_karatsuba` | 2 | 0 | S | both operands univariate over one variable: the caller routes only such products here and the recursion keeps it so; the two scans would repeat at every recursive call |
| `nixie-nlsat` | `src/solver/witness_algebraic.rs` | `commit_arith_witness_point` | 1 | 0 | S | the caller proves the point satisfies the assigned atoms in every build before committing it; the check evaluates every atom a second time |
| `nixie-opt` | `src/maxsat/oll.rs` | `linear_search` | 1 | 1 | D | the model's cost, recomputed from the SAT model, lies within `lower + charged` and `ub`; a false accounting ends the search with a non-optimal `optimal`. Kept debug-only at the cost of summing every soft clause per model; the maxsat tests' brute-force comparisons hold the accounting in debug |
| `nixie-opt` | `src/maxsat/oll.rs` | `search` | 1 | 0 | S | when the best cost differs from the lower bound the search answers `Satisfiable`, not `Optimal`, in every build: weaker, never wrong |
| `nixie-sat` | `src/chrono.rs` | `compute_backtrack_level` | 1 | 0 | K | the learned clause is unit at the chronological backtrack level; were it not, the missed conflict is caught by the `Sat` exit's trail check or costs search. A scan of the clause per conflict |
| `nixie-sat` | `src/clause.rs` | `compact_arena_forced` | 1 | 0 | D | watcher references agree with the relocated table after a compaction; a disagreement would propagate from moved clauses wrongly. A full consistency scan, affordable only after a rare compaction; the compaction tests hold it in debug |
| `nixie-sat` | `src/invariants.rs` | `<module level>` | 0 | 5 | D | the structural sweeps (`check_clause_database` and its kin), compiled in debug only: a violated watch or trail invariant would be a missed propagation (caught at `Sat`) or a wrong conflict (caught by nothing). A scan of the database per call |
| `nixie-sat` | `src/lib.rs` | `<module level>` | 0 | 1 | D | `mod invariants`, the sweeps above, compiled in debug only |
| `nixie-sat` | `src/memory.rs` | `live_clause` | 3 | 0 | S | an arena reference lies inside the arena, its length fits and its identity is known; references come from the arena's own table, and a violation would be an out-of-bounds read |
| `nixie-sat` | `src/memory.rs` | `live_clause_hot` | 3 | 0 | S | the hot twin of `live_clause`: the same three bounds on every clause the watch kernel touches; kept debug-only for that path |
| `nixie-sat` | `src/proof/mod.rs` | `Proof` | 0 | 4 | R | the proof's shadow record, the debug net of #226: every clause the search uses or deletes is on record with the proof. In release the net is absent, and a regression shows as an uncheckable proof, never as a wrong verdict |
| `nixie-sat` | `src/proof/mod.rs` | `fan_add_derived_clause` | 0 | 1 | R | keeps the shadow record in step at a derived clause's proof event (see `Proof`) |
| `nixie-sat` | `src/proof/mod.rs` | `fan_add_original_clause` | 0 | 1 | R | keeps the shadow record in step at an original clause's proof event (see `Proof`) |
| `nixie-sat` | `src/proof/mod.rs` | `fan_delete_clause` | 0 | 1 | R | keeps the shadow record in step at a clause's deletion (see `Proof`) |
| `nixie-sat` | `src/proof/mod.rs` | `new` | 0 | 1 | R | the shadow record's constructor (see `Proof`) |
| `nixie-sat` | `src/solver/add.rs` | `attach_watchers` | 1 | 0 | S | a freshly added clause has an arena slot; without one the function returns in every build, and `add_clause` guarantees the slot |
| `nixie-sat` | `src/solver/add.rs` | `pre_check_effective_unit` | 1 | 0 | S | a root backtrack never turns a false or undefined literal true: the trail only unassigns |
| `nixie-sat` | `src/solver/bva.rs` | `structured_bva_with` | 1 | 0 | S | the tail of a merged clause group is not empty: the group is built with one (bounded variable addition is off by default) |
| `nixie-sat` | `src/solver/conflict.rs` | `analyze` | 2 | 0 | K | the learned clause asserts at its backtrack level and its other literals sit at or below it; a falsified asserting literal would be a missed conflict, caught at `Sat`. Two scans of the clause per conflict |
| `nixie-sat` | `src/solver/conflict.rs` | `analyze_theory_conflict` | 2 | 0 | K | the same two properties for a theory conflict's clause |
| `nixie-sat` | `src/solver/conflict.rs` | `calculate_minimize_chain_lrat` | 1 | 0 | S | called under an LRAT tracer only; the chain is built from the tracer's ids |
| `nixie-sat` | `src/solver/conflict.rs` | `shrink_flag_position` | 1 | 0 | S | the position sought is within the shrink summary it indexes; an out-of-range index panics in every build |
| `nixie-sat` | `src/solver/congruence/closure.rs` | `add_gate` | 2 | 0 | S | a gate's output is not one of its inputs, and an AND or XOR is over distinct variables; the detector builds gates that way, and the second check is quadratic in the width |
| `nixie-sat` | `src/solver/debug.rs` | `Solver` | 0 | 1 | R | `debug_clauses_containing`, a diagnostic accessor for tests and debug builds |
| `nixie-sat` | `src/solver/eliminate.rs` | `connect` | 1 | 0 | S | an occurrence entry lies within its literal's span; a span is allocated for every literal code |
| `nixie-sat` | `src/solver/eliminate.rs` | `elim_find_definition` | 1 | 0 | S | a shrunken core that kitten no longer refutes aborts the definition elimination (`aborted`) in every build |
| `nixie-sat` | `src/solver/eliminate.rs` | `elim_round_with_budget` | 1 | 0 | D | every occurrence list's length equals its count after a round; a disagreement would mis-count a pivot's clauses. A scan of every occurrence list per round |
| `nixie-sat` | `src/solver/equiv.rs` | `rebuild_watches_and_binary_graph` | 1 | 0 | S | as `attach_watchers`: a known-live clause has an arena slot; without one the clause is skipped |
| `nixie-sat` | `src/solver/factor.rs` | `factor_first` | 1 | 0 | S | the quotient list is empty when factoring starts; every run drains it |
| `nixie-sat` | `src/solver/factor.rs` | `factor_next` | 4 | 0 | S | the counted, the n-counted and the quotient lists are empty when a pass starts and no clause carries a pass mark; every pass drains and unmarks them |
| `nixie-sat` | `src/solver/factor.rs` | `factor_release` | 3 | 0 | S | a release leaves the three lists empty |
| `nixie-sat` | `src/solver/gate_subsume.rs` | `forward_subsume_matching` | 1 | 0 | S | the subsumer's collected literals are as many as it counted: both come from the same scan |
| `nixie-sat` | `src/solver/learn.rs` | `Solver` | 0 | 6 | K | the debug nets: the loud form of a failed reconstruction (`debug_fail_reconstruction`, whose release twin answers `unknown`) and the structural, fixpoint, conflict-clause, restart and learned-LBD sweeps |
| `nixie-sat` | `src/solver/learn.rs` | `assert_learned_clause` | 1 | 0 | K | a learned clause's asserting literal is not already false; were it, the falsified clause would be a conflict the `Sat` exit's trail check catches |
| `nixie-sat` | `src/solver/learn.rs` | `assign_theory_propagation` | 1 | 0 | R | theory reasons are materialized whenever a proof is connected: a proof-side contract, whose breach makes the proof uncheckable, not the verdict wrong |
| `nixie-sat` | `src/solver/learn.rs` | `debug_verify_model` | 0 | 2 | K | the model nets (the live database and the retired clauses against the saved model), debug only; the retired clauses are checked in every build at the `Sat` exits (#226) |
| `nixie-sat` | `src/solver/learn.rs` | `debug_verify_model_input` | 0 | 1 | K | the originals against the trail at the CDCL(T) `Sat` exit, debug only; the same scan runs in every build as `trail_falsifies_live_clause` |
| `nixie-sat` | `src/solver/learn.rs` | `save_model` | 2 | 0 | K | the extension stack's entry layout and the walk's convergence; a model that fails either is answered `unknown` in every build (#226) |
| `nixie-sat` | `src/solver/list_kernel.rs` | `scan` | 1 | 0 | K | a firing watch sits at position 0 or 1 of its clause; otherwise propagation misses, and the `Sat` exit's trail check catches the falsified clause. Per watch callback |
| `nixie-sat` | `src/solver/proof.rs` | `Solver` | 0 | 1 | R | `debug_check_proof_holds`, the shadow record's query; a proof-side check |
| `nixie-sat` | `src/solver/proof.rs` | `connect_drat` | 0 | 1 | R | adopts the stored clauses into the shadow record when a DRAT tracer is attached late (debug only) |
| `nixie-sat` | `src/solver/proof.rs` | `drat_emit_empty_from_seed` | 1 | 0 | S | the LRAT chain is empty before the empty clause's is seeded; the callers seed once |
| `nixie-sat` | `src/solver/proof.rs` | `proof_learn_clause` | 1 | 0 | R | no zero id among a derived clause's hints; a zero would make the LRAT proof uncheckable and leaves the verdict untouched |
| `nixie-sat` | `src/solver/propagate.rs` | `propagate` | 1 | 0 | K | as `list_kernel::scan`: the falsified literal is watched. Per watch callback |
| `nixie-sat` | `src/solver/search_ext.rs` | `solve_with_theory_inner` | 0 | 1 | R | a fixpoint scan under a diagnostic knob (`diag().check_fixpoint`), debug only |
| `nixie-sat` | `src/solver/subsume.rs` | `CLS_LIMIT` | 0 | 1 | R | a smaller clause limit for debug runs |
| `nixie-sat` | `src/solver/subsume.rs` | `subsume_round_impl` | 1 | 0 | R | a reused occurrence scratch is empty; a leftover is a wasted candidate, re-validated when read |
| `nixie-sat` | `src/solver/sweep.rs` | `sweep_empty_clause` | 1 | 0 | S | no empty clause is saved while the formula stands refuted; the caller checks `trivially_unsat` first |
| `nixie-sat` | `src/solver/sweep.rs` | `sweep_equivalence_candidates` | 1 | 0 | S | a partition pair never holds the INVALID separator; if it did, the function answers `false` in every build |
| `nixie-sat` | `src/solver/sweep.rs` | `sweep_one_variable` | 6 | 0 | S | the sweeper's lists are empty and its partition ends with INVALID when a variable starts; the previous variable's pass leaves them so |
| `nixie-sat` | `src/solver/sweep.rs` | `sweep_partition_remove` | 1 | 0 | S | a removed partition has at least two members: it is a class of equal candidates |
| `nixie-sat` | `src/solver/sweep.rs` | `sweep_save_core` | 1 | 0 | S | the core slot is empty before it is saved; each save is followed by a read that empties it |
| `nixie-sat` | `src/solver/sweep.rs` | `sweep_schedule_outer` | 2 | 0 | S | a variable scheduled is not already scheduled and is active; `sweep_schedule_inner` keeps the schedule so |
| `nixie-sat` | `src/solver/walk.rs` | `walk_round` | 1 | 3 | K | the walk's occurrence counts agree with the binary implication graph after a round (the three cfg sites are debug traces); a stale edge mis-walks, and a wrong candidate model is refused by the published-model check. A recount per round |
| `nixie-sat` | `src/solver/watch_kernel.rs` | `advance` | 1 | 0 | S | the compaction cursor never passes the write head or the list; it advances by construction |
| `nixie-sat` | `src/solver/watch_kernel.rs` | `scan` | 2 | 0 | K | the firing literal is watched, and a write happened before `COMPACT`; per watch callback |
| `nixie-sat` | `src/trail.rs` | `lit_val_hot` | 1 | 0 | S | the literal's code indexes the value array, sized for every variable; an out-of-range code panics in every build |
| `nixie-sat` | `src/trail.rs` | `requeue_last_propagated` | 1 | 0 | S | a literal was dequeued before it is requeued; the propagation head is positive after the first dequeue |
| `nixie-sat` | `src/trail_propagation.rs` | `append` | 2 | 0 | S | the trail position indexes the level info and the assignment array has room; both are sized with the trail |
| `nixie-sat` | `src/trail_propagation.rs` | `assign_undefined` | 2 | 0 | S | the literal is unassigned when it is assigned undefined; the callers test the value first. Per assignment |
| `nixie-sat` | `src/trail_propagation.rs` | `propagation_value` | 1 | 0 | S | the literal indexes the value array, sized for every variable |
| `nixie-sat` | `src/trail_propagation.rs` | `requeue` | 1 | 0 | S | the propagation head is positive, as for `requeue_last_propagated` |
| `nixie-sat` | `src/watched.rs` | `fill` | 2 | 0 | S | the literal indexes the cursor array and the write stays within its counted span; the span was counted in the pass before |
| `nixie-sat` | `src/watched.rs` | `scan_split` | 1 | 0 | S | the CSR layout's primary span ends where its secondary begins; a layout invariant rebuilt by construction |
| `nixie-solver` | `src/context/model_fmt.rs` | `func_interp_reading` | 1 | 0 | S | two interpretation entries that disagree demote the reading from a function to a relation in every build; the check fires only for a caller that required a function |
| `nixie-solver` | `src/context/model_fmt.rs` | `removed_array_arm` | 1 | 0 | R | an oracle for a removed code path: the array renderer answers nothing for a non-array constant. Were it to, a row would be missing from a printed model, with certified values untouched. A second evaluation per constant |
| `nixie-solver` | `src/invariants.rs` | `Solver` | 0 | 1 | D | the solver's structural sweep (`check_all_invariants`), debug only: a violated invariant would be a missed constraint (caught at `Sat`) or a wrong conflict (caught by nothing). A full scan per call |
| `nixie-solver` | `src/solver/bv_unified.rs` | `Solver` | 0 | 1 | D | compiles `debug_verify_unified_circuits` in debug only |
| `nixie-solver` | `src/solver/bv_unified.rs` | `debug_verify_unified_circuits` | 1 | 0 | D | every bit-blasted circuit evaluates to its reference semantics under the model: a wrong blast is caught for `sat` by the published-model check and for `unsat` by nothing. An evaluation of every circuit per check |
| `nixie-solver` | `src/solver/check.rs` | `check_assuming_with_core` | 1 | 0 | K | no numeric-equality split is queued when a check ends; a dropped split would leave a `distinct` under-enforced, and the published-model check evaluates it before publication |
| `nixie-solver` | `src/solver/check.rs` | `check_core` | 1 | 0 | K | the same at the core check's exit |
| `nixie-solver` | `src/solver/check.rs` | `finalize_qf_sat` | 0 | 1 | D | calls the circuit verification at a quantifier-free `Sat` in debug only |
| `nixie-solver` | `src/solver/check.rs` | `run_cdcl_t_round` | 0 | 1 | R | a per-round statistics trace under `tracing`, debug only |
| `nixie-solver` | `src/solver/check_nlsat.rs` | `dispatch_nl_solver` | 1 | 0 | K | the nonlinear dispatcher fills one witness channel, not both; a model missing values is caught by the published-model check |
| `nixie-solver` | `src/solver/encode/distinct.rs` | `encode_distinct_injective` | 1 | 0 | S | a fresh witness name that collides with a user symbol sends the `distinct` to the pairwise encoding in every build |
| `nixie-solver` | `src/solver/model_builder.rs` | `<module level>` | 0 | 2 | K | `debug_verify_dt_model` and its evaluator, debug only; the published-model check evaluates every assertion in every build |
| `nixie-solver` | `src/solver/model_builder.rs` | `debug_verify_dt_model` | 1 | 0 | K | a reconstructed datatype model falsifies no assertion; the same evaluation runs in release before publication |
| `nixie-solver` | `src/solver/scope.rs` | `pop` | 0 | 1 | D | calls `debug_assert_scope_restored` after a pop, debug only |
| `nixie-solver` | `src/solver/theory_bv_encode.rs` | `<module level>` | 0 | 9 | D | the circuit verifier's machinery (its reference evaluator and helpers), compiled in debug only |
| `nixie-solver` | `src/solver/theory_bv_encode.rs` | `debug_verify_bv_circuits` | 1 | 0 | D | a bit-blasted circuit disagrees with its reference semantics: caught for `sat` by the model check, for `unsat` by nothing. An evaluation of every circuit node per call |
| `nixie-solver` | `src/solver/theory_manager.rs` | `<module level>` | 0 | 1 | R | `mod debug_scan`, the env-gated violation scanner of the negated-atom hunt, debug only |
| `nixie-solver` | `src/solver/theory_manager/conflict_clause.rs` | `terms_to_conflict_clause` | 5 | 0 | S | a reason that names an unassigned atom, leans on a stale explanation, lacks a justification or yields the empty clause falls back in every build: the full-assignment conflict, or `None`, which the solver answers `unknown` |
| `nixie-solver` | `src/solver/theory_manager/registry.rs` | `TheoryRegistry` | 0 | 1 | R | `euf_ref`, an accessor for tests and debug builds |
| `nixie-solver` | `src/solver/trail.rs` | `<module level>` | 0 | 1 | D | the `impl` holding `debug_assert_scope_restored`, compiled in debug only |
| `nixie-solver` | `src/solver/trail.rs` | `debug_assert_scope_restored` | 14 | 0 | D | a pop restores the trail, the assertions, the atoms, the quantifier counts, the route flags and the encode depth of the scope it returns to; a leak corrupts later checks. Fourteen comparisons, some over sets, per pop |
| `nixie-spacer` | `src/pdr.rs` | `probe_rule` | 1 | 0 | S | a rule without a body is never probed: `block_at_depth` settles it before the probe |
| `nixie-spacer` | `src/pdr/global_guidance.rs` | `normalize_ineq` | 1 | 0 | R | scaling by the denominators' lcm gives integers; a non-integer would only skew a guidance ranking, which steers the search and never a verdict |
| `nixie-theories` | `src/arithmetic/simplex/bounds.rs` | `Simplex` | 0 | 1 | D | compiles `audit_by_corners` in debug builds with std |
| `nixie-theories` | `src/arithmetic/simplex/bounds.rs` | `audit_by_corners` | 1 | 0 | D | a bound derivation agrees with an enumeration of the corners; a wrong bound is a wrong conflict or a missed one. An enumeration per audit |
| `nixie-theories` | `src/arithmetic/simplex/bounds.rs` | `propagate_bounds_in` | 1 | 3 | K | no narrow row is left marked when the scan flag is clear (stale marks skip or revisit rows, and a missed propagation is caught at `Sat`); the three cfg sites are debug traces. A tableau scan per call |
| `nixie-theories` | `src/arithmetic/simplex/check.rs` | `check` | 1 | 1 | D | a definitional invariant holds at convergence (`slack = Σ a·x` for every row): a broken row is a wrong bound. An evaluation of every row at convergence, debug only |
| `nixie-theories` | `src/arithmetic/simplex/mod.rs` | `born_entering_row` | 1 | 0 | D | the leaving row's terms are zero-free before its normalization; a zero numerator would normalize into a wrong coefficient, and the casts below truncate silently. Kept debug-only: a scan of the row per pivot (the fit checks around it are assertions) |
| `nixie-theories` | `src/arithmetic/simplex/mod.rs` | `substitute_row_ff` | 2 | 0 | D | the leaving and the entering rows' numerators stay within the integer row budget, so the later `as i64` casts cannot wrap. Kept debug-only: a scan of both rows per pivot (the O(1) fit checks in the same function are assertions) |
| `nixie-theories` | `src/arithmetic/simplex/pivot.rs` | `Simplex` | 0 | 1 | D | compiles `debug_verify_columns` in debug only |
| `nixie-theories` | `src/arithmetic/simplex/pivot.rs` | `debug_verify_columns` | 5 | 0 | D | the column index agrees with the tableau (every row's literals in their columns, every slot live, nothing stale listed); a stale column is a row a pivot misses, a wrong tableau. A scan of the columns per pivot |
| `nixie-theories` | `src/arithmetic/simplex/pivot.rs` | `pivot` | 1 | 2 | D | a literal's delta, recomputed along the pivot, equals the propagated one; a divergence is a wrong tableau. The two cfg sites guard the recomputation and the column verification; a recount per pivot |
| `nixie-theories` | `src/arithmetic/simplex/rows.rs` | `column_push_known` | 1 | 0 | D | a row is not pushed twice into a column; a duplicate would pivot a row twice. `contains` scans the column, in the pivot path |
| `nixie-theories` | `src/arithmetic/simplex/scope.rs` | `Simplex` | 0 | 1 | R | `debug_verify_invariant`, an audit query kept under std or debug for the tests |
| `nixie-theories` | `src/arithmetic/simplex/todo.rs` | `Simplex` | 0 | 3 | D | the helpers `column_of_len`, `debug_check_violating_choice` and `debug_check_bound_conflict_choice`, debug only |
| `nixie-theories` | `src/arithmetic/simplex/todo.rs` | `bound_conflict_among_marked` | 0 | 1 | D | calls the bound-conflict choice check in debug only |
| `nixie-theories` | `src/arithmetic/simplex/todo.rs` | `find_violating` | 0 | 3 | D | calls `debug_check_violating_choice` at each return in debug only: the chosen row is violated at the current point, and a wrong choice is a wrong conflict. An evaluation of the row per choice |
| `nixie-theories` | `src/arithmetic/solver.rs` | `check` | 1 | 1 | D | the reason-id canary (debug only, std): a simplex conflict reason with no recorded term would shrink a core, and release falls back to the full set of reasons, an imprecise but valid core. The cfg site is the atom-row canary at the head of `check`, where `std` is (its exact arithmetic is): the debug build looks at every row at every check and answers `unknown` on a detached one, and release checks the rows each of `check`'s three refutations names (`refutation_names_a_detached_row`), where `std` is as well; a detached row reached by another path to `unsat` (an assertion's own conflict, propagation) would still refute through it. Until 2026-12-25 it was a `debug_assert!` - a stop in debug, nothing in release - and a QF_LIA goal with constants near 2^62 answered `unsat` where z3 had a model |
| `nixie-theories` | `src/arithmetic/solver/diag.rs` | `ArithSolver` | 0 | 1 | R | `debug_describe_term`, a diagnostic |
| `nixie-theories` | `src/arithmetic/solver/lia.rs` | `check_bound_conflicts` | 1 | 0 | S | a reason id without a recorded term yields the full unsat core in every build: an explanation never loses a cause |
| `nixie-theories` | `src/arithmetic/solver/propagate.rs` | `atom_slack_hit` | 2 | 1 | D | the fast memo's hit equals the slow path's (same slack, same liveness); a diverged memo propagates a wrong bound. Kept debug-only: the check recomputes the slow path's key and lookups |
| `nixie-theories` | `src/array/axioms.rs` | `instantiate_array_axioms` | 1 | 0 | S | `ensure_atom` registers the atom it is given; the check reads it back |
| `nixie-theories` | `src/bv/bool_ir.rs` | `new` | 1 | 0 | S | the constant-true literal is built first and takes index 0: the constructor's first act |
| `nixie-theories` | `src/cp/feasibility.rs` | `augment` | 1 | 0 | S | every vertex is matched when `augment` runs; the matching is completed before. A scan of the assignment per augment |
| `nixie-theories` | `src/diff_logic/dense_core.rs` | `pop` | 1 | 0 | S | a pop without a push returns in every build: no edge is stranded |
| `nixie-theories` | `src/euf/solver.rs` | `EufSolver` | 0 | 1 | R | `debug_app_nodes`, a diagnostic accessor |
| `nixie-theories` | `src/euf/solver.rs` | `pop` | 1 | 0 | D | a pop restores the term-to-node map; the check clones the map and compares. Kept debug-only at the cost of a clone per pop |
| `nixie-theories` | `src/euf/solver/congruence.rs` | `insert_signature` | 1 | 0 | D | a signature is not inserted twice; the second would overwrite the first's node and merge classes wrongly. Kept debug-only: the probe hashes a cloned argument list per insertion |
| `nixie-theories` | `src/euf/solver/explain.rs` | `try_explain_equality` | 4 | 0 | S | a failure of the proof-forest walk marks the explanation incomplete (`complete = false`) in every build, which the caller treats as no explanation |
| `nixie-theories` | `src/graph/mod.rs` | `bits_from_members` | 1 | 0 | S | a member indexes the vertex count; an out-of-range index or shift panics in every build |
| `nixie-theories` | `src/graph/mod.rs` | `run_graph` | 1 | 0 | D | a reach the backward pass reports impossible is impossible; otherwise a graph constraint is accepted or rejected wrongly. Kept debug-only: a reachability query per reach |
| `nixie-theories` | `src/nl_dpll.rs` | `try_dpll_nia_case_split` | 1 | 0 | R | no split alternative holds the split term itself: such an alternative re-pushes its own frame until the case budget is gone (2,000 frames, about five seconds on an AProVE goal) and the driver concedes `None`; a wasted budget, the verdict untouched |
| `nixie-theories` | `src/trans/mod.rs` | `push_node` | 1 | 0 | S | a node is pushed at the end of the term array: the slot is the array's length by construction |
