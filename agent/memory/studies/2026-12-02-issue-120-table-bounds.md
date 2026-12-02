# Study – issue #120: an equality-`ite` table read at a constant is refuted by the bounds on its result

**Study** – 2026-12-02. The inputs are the issue's reproducer (a right-spine
equality-`ite` table of `n` rows over a free `q`, read through
`(not (>= … 0))`), #82's quantified points (`(forall ((x Int)) (! (>= (f x)
0) :pattern ((f x))))` with `n` points `(= (f c_i) i)`), the 25 SMT probe
cells of `bench/perf_gate/smt_probe_ab.sh`, a 265-cell stride sample of the
in-repo SMT-LIB extract (11 logics, 25 cells each where the extract has
them; 20 s cap; one P-core per job), the 270-cell Z3 differential
(`bench/differential/bench_diff.py`), the CNF perf gate and `just parity`.
Measured at `8376bf0d` (`main`, the base) and at the candidate, both
`cargo build --release -p nixie-cli`; user-mode instructions under `perf
stat` on one core.  The machine ran under a load of 11–15 from other
sessions throughout, so wall-clock figures are context, and every verdict
difference the cap could explain was re-run alone.

## Question

The issue names two candidate fixes, to be measured separately: a two-sided
equality propagation during the search (an equality atom `(= x c)` decided
by the arithmetic bounds on `x`, the bound's antecedent atoms as its
reason), or a table encoding whose row conditions follow the bounds.  The
first is what landed; the second was not built.  The question this study
answers is the first one's scope: every numeric term, or the table's result
alone.

## What landed

`nixie-solver/src/solver/theory_manager/pin_propagation.rs` indexes the
`(= r v)` atoms of a flattened equality-`ite` table's result `r` (the
`ite-table` variable `Solver::flatten_eq_ite_tables` mints) under `r`, and a
bound on `r` – a pin, a one-variable order atom, either polarity – decides
them with the propagation tracker's single-atom bounds: `v` outside
`[lower, upper]` is a propagated `¬(= r v)`, `r` pinned at `v` a propagated
`(= r v)`, the bounding atoms the reason.  The witnesses' channel of issue
#50 is unchanged beside it.  In the reproducer `r < 0` refutes every row at
the root: `¬(= r vᵢ)` for all `i`, the rows' clauses give `¬(= q kᵢ)`, and
the default's clause is false – one level-0 conflict, no decision.

| reproducer | rows | base | candidate |
|---|---:|---|---|
| decisions | 10 / 20 / 40 / 80 / 160 | 2 797 / 11 891 / 50 656 / 158 276 / 817 736 | 0 / 0 / 0 / 0 / 0 |
| conflicts | 10 / 20 / 40 / 80 / 160 | 47 / 93 / 215 / 297 / 843 | 1 / 1 / 1 / 1 / 1 (the root conflict) |
| propagations | 10 / 20 / 40 / 80 / 160 | 4 278 / 17 200 / 75 132 / 235 774 / 1 179 254 | 27 / 57 / 117 / 197 / 357 |

#82's points, whose publication certificate runs the same table read under
a 100 000-decision budget: `unknown` at `n = 80 / 160 / 320` (0.43 s /
0.30 s / 0.53 s) before, `sat` at 0.04 s / 0.10 s / 0.24 s after (z3
`sat`).  Pinned by `nixie-solver/tests/ite_table_bounds.rs`: the root
refutation under a one-decision limit, the satisfiable siblings, a bound
established by a decision, and the points at every size.

## The gates on the candidate

* **Probe cells** (25, counters paired): 24 bit-identical in
  conflicts / decisions / propagations / theory props; instruction geomean
  1.0017 (the index build and two lookups per one-variable assertion).  The
  one shifted cell is `QF_AUFLIA/cvc/dlx-pc` at its 2 000-conflict budget –
  it carries a flattened table: decisions 3 611 781 → 3 567 599,
  instructions 1.011, verdict unchanged.
* **265-cell sample**: no verdict mismatch on any cell the cap does not
  explain; the four cells whose verdict line differs under load
  (`QF_UFIDL/pete2/f6`, `QF_AUFLIA/storecomm/…_00060_004`, two `QF_BV`
  Sage2 cells) are counter-identical when run alone (`f6`: 10 594
  conflicts, 350 988 decisions, 11.6 s on both arms; the QF_BV dispatch is
  untouched).  Instruction geomeans per logic over the both-decided cells:
  0.9999 – 1.0026.  The propagation is inert on every cell without the
  shape.
* **Differential** (270 cells, z3 4.16.0): 190 solved, 190 agree, 0
  soundness disagreements, identical to the base on every cell.
* **Perf gate** against the base binary: conflicts 1.000, decisions 1.000,
  wall 0.98 on all 9 cells, PASS.  **Parity**: 176 of 177 decisive
  comparisons agree, 0 disagreements, the tracked record unchanged.
* `just verify` green; `just test` 11 742 of 11 746 with the four load
  timeouts the #96 handoff records; `just test-doc` 116 pass, 30 ignored.

## The general scope: measured, and confined

The propagation was first built over every numeric term's `(= x c)` atoms
– the natural two-sided equality propagation, sound by the same argument –
and measured before being confined.  Two results decided the scope.

**QF_UFIDL pays per propagated disequality.**  Each propagated `¬(= x c)`
makes the atom's trichotomy clause `(= x c) ∨ (< x c) ∨ (> x c)` binary,
the search decides a strict atom from it, the atom enters the tableau, and
every entry re-runs the Dutertre channel (`derive_arith_bound_propagations`,
armed for QF_UFIDL alone).  `QF_UFIDL/20210312-Bouvier/vlsat3_f30` at a
fixed 3 000-conflict budget: 3.17 G → 21.3 G instructions (decisions 161 k
→ 46 k, theory props 297 k → 409 k); the profile is that channel at 62 %
and its `propagate_bounds_in` at 21 %, this module's derive at 1.5 %.
`QF_UFIDL/pete2/c7_i`: 30 G / 2.06 s → 131 G / 11.8 s, `unsat` both.  In a
40-cell QF_UFIDL sample under load (8 jobs, 20 s cap) the base solved 11
and the general candidate 10.  Skipping the Dutertre derive after a
*negative* equality – which changes no arithmetic state – was measured
bit-identical in counters on the base (and 5 % cheaper) and brought the
candidate to 14.7 G on `vlsat3_f30` (4.6×) and 24 G / 1.6 s on `c7_i`
(better than the base); it is not landed here, being a schedule change to
a channel this issue does not own.

**The join regression is a coin the search flips.**  With the propagation
over the `rel.join` middles' atoms,
`issue71_combination::a_join_over_a_singleton_operand_keeps_its_witness`
answered `unknown`: the candidate model gave both sets empty (the synthesis
rolled back), `(set.member (tuple 1 2) r)` read false, and the honesty net
withheld it – the search had reached a candidate the reduction admits (its
cardinality is blind to a join's splits) and the synthesis declines, where
the unprompted search had not (305 k decisions, 1 236 conflicts, `sat`).
Excluding the set reductions' terms from the index made it pass again –
until the scope was narrowed to plain variables, when it failed once more:
under the full scope it is the tuple selectors' `(= c (sel k))` atoms that
carry the search to a publishable model.  A goal whose `sat` rests on that
trajectory is not a foundation for a propagation's scope; the set
encoding's admitted candidates are.

So the scope is the table's result, and the module's docs record both
results.  The general propagation is one predicate away
(`TheoryManager::propagates_equality_atoms_of`) for whoever takes up the
Dutertre channel's per-assertion cost and the join's admitted candidates.

## Artifacts

* None kept: the binaries, the sample, the differential and the profiles
  were under `/tmp/i120` and are removed at the end of the session;
  `precompile/` is as the session found it.
