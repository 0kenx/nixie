# Issue #50 – a set witness with integer elements: its bounds propagate eagerly

## The shape

Follow-up to #49, whose fix removes the fresh witnesses for pairs of sets
that are both *confined*. A pair with an **unpinned** side keeps its
witness – a state variable's set `done@k`, constrained only through the
transition relation, paired with a singleton `{1}` – as it must: "a has an
element other than 1" has no named element to offer. With `Int` elements
each such witness `k` carries

```text
(k ∈ done@k) ⊕ (= k 1)            the extensionality axiom, ~(= done@k {1})
(or (= k 1) (< 1 k) (> 1 k))      the numeric equality's trichotomy
(or (= k 2) (< 2 k) (> 2 k))      ... and the one for {2}
(or (= k k') (< k k') (> k k'))   ... and the one against every other witness
```

The issue's reproduction through the front end (two processes,
`Node = {1, 2}`, `WF` per member, `PROPERTY AllDone`) dumped its depth-2
lasso query as 39 lines of SMT-LIB. Release `nixie --stats` on it,
`main` @ `420124ad`:

| | time | decisions | conflicts | propagations |
|---|---:|---:|---:|---:|
| the depth-2 lasso query | **74 s** | 4 203 269 | 15 952 | 38 463 837 |

`NIXIE_TRACE_DECISIONS=1`: 4 962 conflicts in the first 150 s, 4 797 of
them at the **final check**, clauses of 2 to 11 literals, decision levels
up to 850. `NIXIE_THEORY_CONFLICT_DUMP`: the first conflicts are two
literals each –

```text
(= 2 w) ∧ (= 1 w)          (not (< 1 w)) ∧ (not (> 2 w))       w = _nixie_set_ext_…
(> 1 w) ∧ (< 1 w)          (= 2 w) ∧ (> 2 w)
```

– a pin against an order atom on the same witness, and two pins.

## Why the eager paths do not see them

* A one-variable atom `x ◖ c` enters the simplex as a **slack row**
  `x − c ◖ 0` (`ArithSolver::assert_le` and siblings); the variable's own
  bounds are never tightened by it. So the simplex's crossed-bound probe
  (`check_bound_conflicts`, run after every arithmetic assertion) sees
  nothing of `k ≥ 2` against a pin `k = 1` until a pivot or a row-driven
  tightening – which run at the final check.
* The bound-propagation channel (`derive_arith_bound_propagations`, the
  z3 `:arith-bound-prop` analogue) does read the one-variable **tracker**
  bounds (`record_prop_bound`, `note_fixed_var`), but is armed for
  QF_UFIDL alone, **skips assigned atoms**, and **excludes equality
  atoms** (a `not(=)` is a disjunction, never a single comparison).
* The equality watches (`drain_forced_eq_atoms`) propagate an equality
  atom when the e-graph makes its sides equal or apart – and the e-graph
  is told no IntConst disequalities (`intern_term_for_congruence`
  deliberately adds none), so `(= w 2)` does not make the e-graph refute
  `(= w 1)`.

So the SAT core committed the witnesses' atoms inconsistently and each
inconsistency was refuted at the final check, two literals at a time, with
nothing propagated between: a search that keeps deciding without learning
(0.004 conflicts per decision).

## Two experiments that did not land

* **Arming the existing channel for set-bearing problems.** With
  `bound_prop_armed` forced on: 1 746 596 decisions and 5 156 conflicts in
  118 s – fewer conflicts, each paid for with a longer propagation pass,
  and the equality pairs untouched. With the channel proper armed for sets
  (not the `Tighten` flag alone): 104 conflicts and `sat` in 0.13 s on the
  lasso, **and `unknown` on `finite_sets_relations::join_witnesses_freely`**
  – the honesty net read the candidate model false. That is the channel's
  own documented limit (its reasons are single-atom consequences only on
  the difference-logic family; on denser logics they can be an insufficient
  subset of the true justification), and the reason it stays gated.
* **Propagating from pins of every plain integer variable.** The first
  version of the fix propagated from any genuine pin `(= x c)`: the lasso
  was decided in 37 conflicts, and `join_witnesses_freely` and the two
  `set.choose` regressions answered `unknown` the same way – those terms
  (the join's `set-join` witnesses, the cardinality slacks, the `choose`
  proxies) are pinned by axiom encodings whose atoms the propagation does
  not see, and their candidate models failed publication. The channel is
  now written for the `set-ext` witnesses alone.

## The fix: the witnesses' bounds decide their atoms

`nixie-solver/src/solver/theory_manager/pin_propagation.rs`. Armed where
the QF_UFIDL channel is and for every problem with a set or bag term
(`Solver::has_set_or_bag_terms`, monotonic); acting on the `set-ext`
witnesses only.

1. **The tracker is the state.** After a pin (`note_fixed_var`) or an
   order atom over witnesses (`record_prop_bound` inside `assert_le/ge/
   lt/gt`), `ArithSolver::prop_bounds_of` reads the lower and upper bounds
   on the witness, each with the atom that recorded it; a strict bound
   keeps its infinitesimal (`k < 2` is `(2, −δ)`).
2. **Crossed bounds are a conflict** by the two bounding atoms.
3. **Every atom over witnesses is re-evaluated** against the bounds: a
   one-variable atom `coef·x ◖ c` by the range `coef·x` takes over the
   interval; an arrangement atom `coef·x + coef'·x' ◖ c` (two witnesses)
   over the box of the two – when both are bounded, it is decided. An atom
   is propagated only when the whole box decides it (holds everywhere, or
   fails everywhere); otherwise it is left to the search. Its reasons are
   the atoms that recorded the bounds it used.
4. **An atom already assigned the other way is a conflict** by the bounds
   and that atom.

Sound in both directions: each clause `¬B₁ ∨ … ∨ ¬Bₘ ∨ A` is a tautology
of arithmetic over the cited atoms (interval arithmetic is exact; nothing
is assumed about integrality), and a conflict is the empty clause over such
atoms. Two guards keep it honest in the incremental search:

* **Liveness is the level map** (`is_level_assigned`), not the polarity
  stamp – the stamp outlives a backtrack ("was set at some point"), and
  reading it as liveness built a conflict clause with an unassigned
  literal in it (the conflict-clause builder's debug net caught it; a
  release build would have learned it).
* **A reason must be a live Boolean atom** (`term_to_var` and
  `reason_literal_is_live`): a bound recorded by a theory-internal reason
  cannot be cited, and such a crossing is left to the final check, which
  explains it through the tableau.

The index of atoms over witnesses, by witness, is built once per manager
from the maps it borrows (atoms minted mid-search rebuild the manager).

## Measured

| the depth-2 lasso query | time | decisions | conflicts |
|---|---:|---:|---:|
| `main` | 74 s | 4 203 269 | 15 952 |
| pins of every plain integer variable (not landed) | 0.21 s | 5 644 | 98 |
| the channel armed for sets (not landed) | 0.13 s | 6 656 | 104 |
| **the witnesses' bounds** | **0.16 s** | **244** | **19** |

Through the front end, the issue's reproducer (`Node = {1, 2}`,
`SPECIFICATION Spec`, `PROPERTY AllDone`), release `nixie-tla`, the
budget of 2 000 conflicts the issue used:

| `--length` | before (the issue) | after |
|---|---|---|
| 1 | 1 s | 0.03 s |
| 2 | about a minute, `Unknown` | 0.33 s, `NoError` |
| 3 | not in 120 s | **1.06 s, `NoError`** |

The issue reports 1–3 s for the same module with model values
(`{n1, n2}`, an uninterpreted element sort): the integer nodes are now the
faster of the two.

## Gates

* `nixie-solver::set_element_witness_storm` (3 tests): the dumped query
  `sat` within the 2 000-conflict budget and under a thousand conflicts;
  the pin/order and double-pin shapes `unsat` on either assignment order;
  the consistent arrangements `sat` (nothing is forced that is not).
* `nixie_solver::solver::theory_manager::pin_propagation::tests`: the
  interval decisions themselves, strict bounds over the rationals included.
* `nixie-tla-check::fairness::quantified_fairness_with_integer_nodes_answers_at_every_length`
  – the issue's reproducer through the front end.
* The set-, arithmetic-, arrangement- and relation-focused solver suites
  (`join_witnesses_freely` and the two `set.choose` regressions among
  them), the TLA crates, and the parity harness with the new binary: see
  the landing note.

## What it does not do

* Pins of terms that are not `set-ext` witnesses are not propagated (the
  experiment above): the join, cardinality and `choose` encodings' own
  atoms are theirs to keep consistent.
* The arrangement atoms between two *free* witnesses (neither bounded) are
  decided by nothing here; a bounded pair is.
