# Study: relevancy reads a partial assignment – the four readers that had to learn it, and the six that have not yet (issues #157, #31)

**Study** – 2026-12-10, morning, `main` @ `f3943d1f` before, branch
`perf/sat-relevancy-model` (the commit `7a9590c8`). The queries are the
previous study's (`/tmp/nx-session/g/`, `gen.py n [sets] m k`): a store
chain of `m` zeros, each step one of `m` entries incremented under a
disjunction. Release binaries in the shared `target/`; a load of 16–30.

## 1. What the arm answered before this, and why

`NIXIE_SAT_RELEVANCY=2` (no completion) answered three of the six generated
queries `unknown` – *model not certified: assertion N is false* – and
failed 24 of nixie-solver's 2 692 tests. Every failure had one of four
causes; none was the search's.

**The saved model was total.** `Solver::save_model` writes every
unassigned variable as false before cadical's extension walk (the walk's
convention), and the solver's readers take that for a decision: the
Boolean pass of `build_model` records `(= a b) → false` for an equality the
search never looked at, and the evaluator then reads the entry instead of
the terms; `array_pair_separation` sees a separated pair; the set model
reads `defaulted false` entries. The one-step query's refused model carried
the writes of all sixteen disjuncts. The walk needs the false; nothing
after it does: the branchable variables the search left unassigned are
restored to `Undef` after it, and the readers fall to their "no entry"
arms – the theory's values, or free.

**Atoms the solver mints for the search to decide have no clause.** An
interface equality (`mk_interface_eqs`: "encoded so the next search must
decide the pair's arrangement"), an arrangement split, the variable of a
user propagator (the FSM and CP registrations): relevancy's clause test
cannot see them. Seven FSM tests answered `unknown`. A variable that was
never in a clause is decided as before (`relevancy_occurs`, every literal
of each clause at its attach); a propagator's watch and a Boolean used as
a term (a `select` index, a function's argument) are kept
(`Solver::keep_relevant`).

**A trichotomy added as a demand is not a tautology to leave alone.**
`refine_colocated_splits` adds `(= a b) ∨ (< a b) ∨ (> a b)` because the
arithmetic solver's model collided the pair: the search is to order it.
Under the arm the equality stays unassigned and the clause is skipped
("lends relevance by the equality's value alone") – `distinct` over nine
integers or more answered `unknown` through the injective-map encoding's
collision rounds. The equality is kept with the clause.

**The quantifier loops read a total assignment.** The array update under a
`forall` answered `incomplete`. A quantified goal runs the plain search
(`Solver::set_relevancy`, read at each `check_core_solving`).

## 2. After

| query | `main` | `2` |
|---|---:|---:|
| one update of sixteen entries | 2.5 s | 0.14 s |
| two | 22 s | 0.09 s |
| three | 53 s | 0.71 s |
| four / five / six | timeouts (120 s) | 0.50 s / 3.9 s / 5.9 s |

Under the knob: 2 694 tests, 2 688 pass (24 failed before). With the knob
off, as by default: nixie-sat 1 159 and nixie-solver 2 694 pass.

## 3. The six that remain, and what each is

| test | what happens |
|---|---|
| `array_field_of_datatype::a_string_array_field_reads_its_string` | the search decides `b = store(b, 1, "issued")` – satisfiable: it says `b[1] = "issued"` – and the renderer cannot build a class merged with its own store (it gave `b` and `sf q0`, one class, two values). The datatype-field path's "points carried both ways to a fixpoint" handles the cycle; `array_class_value` does not. |
| `distinct_encoding::large_distinct_int_incremental_rechecks_stay_consistent` | `distinct x1..x40`, then `x2 = x3`: the theory does not refute `x2 = x3` against `f(x2) = m2 ≠ m3 = f(x3)` before the evaluator does; the blocked model makes the genuine `unsat` an `unknown` (`blocking_clauses_present`). The CLI without `--features` answered `unsat` on a binary from before `relevancy_occurs`; on the current tree every build answers `unknown`. |
| `array_unrolling_store_alternatives::a_token_rings_deadlock_query_settles_within_the_budget` | the token ring's deadlock query (the other session's #191 reproducer) under the arm exceeds its budget; not chased. |
| `upstream034_model_interfaces::arrays_used_only_as_function_arguments_get_separating_reads` | QF_AUFBV: `(distinct a b)` is left unevaluated by `get-value` – the atom the arm leaves unassigned, where the evaluator has no array comparison to fall back on. |
| `upstream034_nested_interfaces::boolean_index_campaign_matches_exhaustive_two_element_models` | Boolean-indexed arrays under `:theory-mode eager`; not chased. |
| `upstream034_nested_interfaces::numeric_array_arrangements_work_beyond_small_range_enumeration` | `0 ≤ x ≤ 12` with a read at `x` and at each `k`: the congruence lemmas decide `x ≠ k` thirteen times and the arithmetic solver's infeasibility detection for thirteen disequalities in a thirteen-point interval does not close (`incomplete`). |

The first two name the model builder and the theory's refutation order;
the last three are the interface machinery's own demands on a total
assignment.

## 4. Found on the way

* `rehome_does_not_adopt_a_pin_as_the_atoms_own_bound` accepted one of two
  models: `x4 = x3` satisfies `(or (= x3 x4) (> x4 x3))` as well as
  `x4 > x3` does. The arm's phase finds it; the range is the chain's now.
* The first "no clause" test counted only *watched* clauses and binary
  spans, so the third literal of every trichotomy (never a watch until one
  is falsified) read as clauseless and was decided: two tests passed under
  that accident and two failed. The exact rule – in no clause ever – is
  what the arm means.
* The parity harness under the arm (`NIXIE_SAT_RELEVANCY=2`, a binary
  from before this study's fixes): in the first 66 cells `EWD840` and
  `Fix365_ExistsSubset2` turned `Unknown` where `main` agrees with the
  oracle; the run was still going at the time of writing. With this
  study's fixes the checker has not been re-run (it builds its solvers
  from a typed configuration; the knob does not reach it).

