# Study: the open ends of the relevancy arm – seven readers of a partial assignment (issue #157)

**Study** – 2026-12-11, `main` @ `0bc37a54` before, branch
`perf/relevancy-open-ends`. The arm is `NIXIE_SAT_RELEVANCY=2` (the typed
knob `SolverConfig::knobs::sat_relevancy`): the search stops when no clause
is unsatisfied and leaves the atoms nothing needs unassigned.  The two
studies of 2026-12-10 made the search and four of its readers honor that;
this one is the rest.  On `main` under the knob, 2 676 of nixie-solver's 2
698 tests passed and 21 failed; after, 2 705 in both modes (the known
bit-vector differential times out under the load).

## 1. What the arm's red tests were, and what each was

| test (the arm, `main`) | what happened | where the fix is |
|---|---|---|
| `upstream034_nested_interfaces::boolean_array_indices_follow_sat_polarities_and_scopes` | `(select a (not (>= x y)))`: the Boolean bridge read the index's value from the **polarity stamp** – "set at some point" – of an atom the search had unassigned, merged the index's node with `false` by it, and the conflict clause named a literal not on the trail (the clause builder's debug net; in release `unknown`) | `theory_manager/boolean_bridge.rs` reads the live value; `encode/term.rs` keeps a compound Boolean argument relevant (it had no atom of its own to keep) |
| `array_field_of_datatype::a_string_array_field_reads_its_string` | the class of `b` was merged with its own store; the model builder resolved it to `(store ((as const ..) "") 1 "issued")` and installed that for `b`; `(get-model)` printed `b` as the bare constant, because the context's "installed array value" test admits literal elements only and a `StringLit` is not one – then the honesty net read the assertion false: `unknown` | `context/model_fmt/array_model.rs`: `is_installed_array_value` also admits the model builder's closed array values (strings, constructor applications) |
| `array_unrolling_store_alternatives::a_token_rings_deadlock_query_settles_within_the_budget` | the array numeric partition asked CDCL for the arrangement of two extensionality witnesses the candidate co-located; the split's equality is minted with no clause but its trichotomy, which under the arm lends it no relevance until assigned: it was left alone, the next candidate co-located the pair again, and the round found it already asked for and answered `unknown` (exhaustion) | `check.rs` `refine_arrangement_splits` keeps the equality (as `refine_colocated_splits` does); `theory_manager/array_numeric_partition.rs` no longer asks for a pair the e-graph keeps apart |
| `upstream034_model_interfaces::arrays_used_only_as_function_arguments_get_separating_reads` | `(get-value ((distinct a b)))` echoed its term: the model distinguishes the two arrays only at an index neither names, over `(_ BitVec 1)`, and the printed-model reading enumerates no index of a finite sort (over an infinite one a differing default is an index neither names – only that case was read) | `context/model_fmt/printed_eval/ground_values.rs`: `Bool` and bit-vector index sorts up to ten bits are enumerated |
| `upstream034_nested_interfaces::boolean_index_campaign_matches_exhaustive_two_element_models` | as the first row: the Boolean indices are compound arguments | the same two fixes |
| `distinct_encoding::large_distinct_int_incremental_rechecks_stay_consistent` | forty distinct integers, then `x2 = x3` – a genuine `unsat`, `unknown`.  The candidate read `x1` and `x2` at one value under a committed `x1 ≠ x2`: the trichotomy's strict atoms were **parked** while the equality was unassigned and their deferral memoised for the epoch, which the equality's assignment did not change; the model builder declined to move a side an assertion pins, the collision gate refuted the candidate, and the block made the later refutation an `unknown` | `check.rs` (the refutation site) + `model_eval.rs`: before blocking, the strict atoms of every collided committed-false equality are kept, and the next search decides them |
| `upstream034_nested_interfaces::numeric_array_arrangements_work_beyond_small_range_enumeration` | `0 ≤ x ≤ 12` with a read at `x` and at each `k`: thirteen refutations of `x = k`, each leaving a strict atom parked; the arithmetic solver's infeasibility detection never closed | the same fix |

The first two rows name the model's readers; the rest are atoms the search
minted for the search to decide and then, under the arm, did not.

## 2. The long way round on the last row, and why it was not taken

The first fix for the parked strict atoms was in the SAT core: a strict atom
of a noted trichotomy is never memoised as irrelevant, because its
relevance is a function of its equality's value and an assignment changes
that within an epoch.  It made every red test green.  It also cost the arm
its own queries: on the six generated array-update queries (best of three at
a load of 35–65), `arr4` went 0.72 s → 1.94 s (2 744 → 6 781 decisions, 53 →
134 conflicts) and `arr6` 6.68 s → 7.78 s.  Every equality the arm decided
false – thousands on those queries – had its strict atoms decided at the end
of each descent, each one an order the arithmetic solver then had to place.

So the SAT core keeps its memo (the change there is only that
`keep_relevant` says whether the mark was new), and the solver asks for the
strict atoms where the need shows: the collision gate.  A candidate that
reads two terms the core keeps apart at one value is the one case the model
builder does not repair itself (a side an assertion pins); its pairs' strict
atoms are kept and the search is re-run, before the block that would turn a
later refutation into `unknown`.  Under the arm only: the plain search
orders every such pair in its own descent.

| query | `main`, arm | this branch, arm |
|---|---:|---:|
| `arr1` … `arr3` | 0.61 / 0.11 / 0.80 s | 0.21 / 0.22 / 0.88 s |
| `arr4` | 0.72 s | 0.76 s |
| `arr5` / `arr6` | 4.48 / 6.68 s | 4.05 / 6.43 s |

(The first three are load noise either way; `arr1` is 0.15 s on both at a
load of 35.)

## 3. Two defects of the plain search the arm exposed

* The Boolean bridge's stale stamp: under the plain search the final check
  sees a complete assignment, so the stamp is the live value.  The reader is
  now correct in its own terms.
* The printed-model reading of arrays over a small finite index sort: under
  the plain search the model happened to distinguish the two arrays at an
  index one of them names.  A model that does not is as valid, and the
  reading stopped open for it.

## 4. The checker carries the knob

`nixie-tla-check` builds its solvers from a typed configuration and reads no
environment – the knob did not reach it, and every measurement of the arm
in the checker so far came from a one-line hack.  `SolverSettings`
(`nixie-tla-check/src/settings.rs`) is the typed configuration every query
site builds from (`Bmc::new_solver`, the fairness, progress and prove
queries): `--sat-relevancy=N` sets it.  `FunExcept1.tla`
(`check --inv=Sanity`): `unknown` in 1.6 s under the arm, where the plain
search runs past 120 s.

## 5. Gates

* nixie-solver lib and integration: **2 705 pass with the knob off and 2
  705 with it on** (2 706 each; the `bv_odd_width_blast_differential` cell
  times out under the load, as on `main`).  nixie-sat 1 159; nixie-tla and
  nixie-tla-check 733.
* Tests of the fixes, knob on: `nixie-solver/tests/relevancy_open_ends.rs`
  (seven, one per row of §1); `ground_values/tests.rs` (the finite index
  sorts, and the limit past ten bits).  Without the fixes the seven fail.
* clippy (`-D warnings`, the two forced lints) and rustfmt clean on the
  files touched.
* The parity harness under `--sat-relevancy=2`: §6.
* The z3 differential under `NIXIE_SAT_RELEVANCY=2`: §6.

## 6. The arm against the oracle and against z3

A load of 35–65 throughout (`outputs/perf-rel4-2026-12-11/`); the knob-off
runs are this branch's gate for the plain search, which the bridge, the
partition and the printed-model reading also changed.

| run | knob off | knob on |
|---|---|---|
| parity: knob off, the 253 cells; knob on, the 40 standing cells and the 9 the plain search times out on (+ `Fix365_ExistsSubset2`) | **0 MISMATCH**, every class and every cell as in the 12-11 standing (`parity.log`) | **0 MISMATCH**, every cell in `main`'s class: seven of the nine time out as on `main` (`MC_ERC20`, `MC_LamportMutexTyped`, `PizzaOrder`, `Test1182`, `TestReqAckVariants`, `y2k` ×2), `FunExcept1` and `pr.tla` answer `unknown` in seconds where `main` times out (still inconclusive: undecided, not decided), `Fix365_ExistsSubset2` stays `NoError` (`parity-arm.log`, `parity-arm-timeouts.log`) |
| z3 differential, 266 cells, 60 s, models validated | 0 soundness flags, 0 disagreements; 99 `sat` (94 models valid, 8 with no model text), 101 `unsat`, 36 `unknown`, 30 timeouts; against the `0bc37a54` run one verdict change (`5.smt2` timeout → `sat`), four cells read slower by >2× and none of them so in a paired run (`diff.log`) | 0 soundness flags, 0 disagreements; 98 `sat` (97 models valid – more than the plain search's 94 –, 4 with no model text), 99 `unsat`, 39 `unknown`, 30 timeouts; against the knob-off run twelve verdict changes: four recovered (three timeouts and an `unknown` to `sat`), three to timeouts near the limit, two `unsat` → `unknown` (`iso_icl050`, `gensys_icl_sk004`: the quasigroup classification's QF_UF cells, where the arm's refusal to complete an assignment costs the answer), two `sat` → `unknown` (`iso_brn056`, `xs_30_50`) (`diff-arm.log`) |

The checker under the real flag, `F16.tla` (the function of sixteen
counters the hack used to measure): `--length=3` 65.8 s → 0.8 s,
`--length=6` past 120 s → 7.1 s.

## 7. What it takes to make the arm the default

Not this study's call.  The arm answers `unknown` on cells the plain search
decides (two `unsat`, two `sat` in the differential; the QF_UF family's
timeouts) and `unknown` where a reader still refuses a partial assignment;
each is honest, none wrong, and the plain search decides four cells of the
differential the arm does not (three QF_UF, one QF_UFLIA).  The next steps
are those refusals, one reader at a time, with the differential under the
knob as the measure.
