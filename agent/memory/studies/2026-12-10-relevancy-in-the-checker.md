# Study: the checker under the relevancy arm – a false deadlock, a storm, and a set that printed as ∅ (issues #157, #205, #31)

**Study** – 2026-12-10, afternoon, `main` @ `982a8872` before, branch
`perf/relevancy-checker` (`b210d23f`, `915bd24d`). The arm reached the
checker through a one-line experiment (its solvers are built from a typed
configuration; `Solver::new()` replaced by a solver under
`NIXIE_SAT_RELEVANCY`) – not in the tree. The cells are the nine the full
parity standing times out on (`Exit124`), run with the harness's own
preparation (`outputs/perf-rel-2026-12-10/runcells.py`), at a load of
15–35.

## 1. What the arm did to the timeout cells, before this study's fixes

| cell | `main` | arm, first build |
|---|---|---|
| `FunExcept1` (`--inv=Sanity`) | timeout | **Deadlock at step 4** in 74 s – a verdict the oracle contradicts |
| `MC_ERC20`, `MC_LamportMutexTyped`, `PizzaOrder`, `Test1182`, `TestReqAckVariants`, `y2k` ×2 | timeouts | timeouts |
| `pr.tla` | timeout | `unknown` in 4.5 s |
| `Fix365_ExistsSubset2` | OK | `unknown` in 0.6 s |

The deadlock: `prefix_4 ∧ Next@4` answered `Unsat` in the persistent
solver while the dumped query answers `sat` on the plain search, and
nothing answers on the fresh CLI under the arm (300 s). The trace of the
latter shows why nothing converges: the set reduction runs over a growing
root set – `[set-reduction] sets=6, 15, 23, …, 79; eqs=2 … 2 149;
witnesses=2 149` – until the pair budget fires (`incomplete`). Two cells of
the arm's first parity run (below) had gone `Unknown` the same way.

## 2. The storm: `refine_set_disequalities` read `Undef` as false

```rust
this.atoms.term_to_var.get(&atom).map(|&v| this.sat.model_value(v) == LBool::True)
```

`value(..) != Some(false)` was the question "is this equality denied"; for
an unassigned atom the closure answered `Some(false)` – denied – and a
differing-element witness was minted for every set equality the search had
left alone: each round's clauses `(= a b) ∨ (k ∈ a ⊕ k ∈ b)` name new sets
(the witness memberships), the reduction counts them, and the next round
mints for them. The arm's whole point is that those equalities are left
alone. `b210d23f`: the reader answers `None` for an unassigned atom
(`context::tests::relevancy_mints_no_set_witness_for_an_unassigned_
equality`, `unknown` without the fix).

With the storm gone, `FunExcept1` answers `unknown` in 0.7 s ("undecided:
the solver could not decide the 8-step successor query") and
`Fix365_ExistsSubset2` OK in 0.5 s. **What made the storm's refutation
false was not identified**: a minted witness clause is valid, and so is
every axiom of the reduction; that a proved `Unsat` came out of it is
unexplained, and the arm stays off by default for that reason among the
others. The reproduction is the first build's binary against
`FunExcept1.tla` (`outputs/perf-rel-2026-12-10/nixie-tla-rel3`, kept).

## 3. The cells that still time out, and where the time is

`MC_ERC20` under the arm, `NIXIE_TLA_TIMES=1`: the invariant sweep is over
in 4 s (inductive at `k = 1`), then "deadlock pass: the full-length query"
– 2.4 s to assert, and the check of `Init ∧ Next@0..4` does not return in
100 s, on either search. Dumped (`full_d5.smt2`, 2.1 MB: five transitions
of 85–340 KB each) it answers nothing in 100 s under both knobs; the
one-step query alone answers `sat` in 1.2 s under the arm and 43 s on the
plain search (§4). So the shape that blocks the ERC-20 cell is the
five-step satisfiable query over functions of sets – the "general path's
satisfiable queries over sets and functions", unchanged by the arm. The
same holds for `MC_LamportMutexTyped`, `Test1182`,
`TestReqAckVariants` (their laps end at the full-length query);
`PizzaOrder` and `y2k` spend their time in *unsatisfiable* invariant
queries (35 s at step 2; 183 s at step 18) that the arm does not touch.

## 4. The set that printed as ∅ (issue #205; `915bd24d`)

The one-step ERC-20 query under the arm answered `unknown` – *model check
failed: assertion 1 reads false* – where the plain search answers `sat`.
The exact reader read `Init` false because the printed model had
`allowance@0$dom = ∅` and `allowance@0` keyed by built-in tuples while
`Init` spells TLA's pairs. On `main`, with the plain search, the same
model is printed (`(get-model)`: `allowance@0$dom = ∅`;
`(get-value ((set.member «Alice, Alice» allowance@0$dom))`: `true`) and
published, because the reader takes `(= allowance@0$dom …)` through its
atom. The minimal reproduction is three lines:

```smt2
(declare-datatype Pair ((mk (a Int) (b Int))))
(declare-const S (Set Pair))
(assert (= S (set.union (set.singleton (mk 1 2)) (set.singleton (mk 3 4)))))
```

`sat`, `(set.member (mk 1 2) S)` = `true`, `(get-model)`: `S = (as set.empty
(Set Pair))`. Three causes, each found by the one before (the commit says
them): the element's value was the built-in tuple (another sort; the
install refused the sort silently), the parse-back did not know the set's
element constructor, and an element may spell a constant the model values.
Fixed; the ERC-20 one-step query answers `sat` in 1.2 s under the arm.

## 5. The parity under the arm

The arm's first build (before §2 and §4), the corpus's first 64 cells:
0 MISMATCH, the classes level with `main`'s on the same cells (15
inconclusive both), one cell each way – `y2k_instance` (19) `Exit124` →
`Agree-Ok`, `Fix365_ExistsSubset2` `Agree-Ok` → `Unknown` (§2). After §2:
the same 64 cells, 0 MISMATCH, no class change against `main`. After §4
the harness was not re-run; the cell runner's ten cells are §1 and §3.

## 6. Where this leaves the arm

Off by default, as before. To land: the false refutation of §2 explained;
the six tests of the previous study (two moved: the token ring's deadlock
budget and the incremental `distinct` are still red under the arm; the
join over a singleton operand and the Boolean-index arrays under `eager`
went green with the exact no-clause rule); then the differential under the
arm and the cells of §3, which need the satisfiable-query road (A4 or
relevancy's theory-aware step), not the arm itself.
