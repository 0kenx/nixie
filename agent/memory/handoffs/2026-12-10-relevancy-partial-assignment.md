# Handoff – relevancy reads a partial assignment; six open ends; the checker does not see the knob yet

**Handoff** – 2026-12-10, morning, after `2026-12-10-sat-relevancy-arm.md`.
Branch `perf/sat-relevancy-model`, on `main` @ `f3943d1f`; the commit
`7a9590c8`. The study is
[`../studies/2026-12-10-relevancy-partial-assignment.md`](../studies/2026-12-10-relevancy-partial-assignment.md).

## What landed (still off by default)

`NIXIE_SAT_RELEVANCY=2`: the saved model keeps `Undef` for the variables
the search left unassigned; a variable in no clause ever is decided; the
watches of a user propagator, a Boolean used as a term and a demanded
trichotomy's equality are kept (`Solver::keep_relevant`); a quantified
goal runs the plain search. The six generated array-update queries:
`sat` in 0.09–5.9 s (main: 2.5 s, 22 s, 53 s, three timeouts). Under the
knob 2 688 of 2 694 nixie-solver tests pass (24 failed before); with it
off, 2 694 do, and nixie-sat's 1 159.

## The six open ends of mode `2` (study §3)

**All closed – `2026-12-11-relevancy-open-ends.md`** (the commit
`ae650951`; under the knob 2 705 of nixie-solver's tests pass, as with it
off, and the checker carries the knob as `--sat-relevancy=N`).  The list as
it stood:

1. A class merged with its own store (`b = store(b, 1, "issued")`): the
   renderer cannot build its value – `array_class_value` needs the
   fixpoint the datatype-field path already has.
2. `distinct x1..x40` then `x2 = x3`: the theory does not refute before the
   evaluator blocks, and the genuine `unsat` surfaces as `unknown`.
3. The token ring's deadlock query under the arm exceeds its budget.
4. `(distinct a b)` for BV arrays left unevaluated by `get-value`.
5. A Boolean-index campaign under `:theory-mode eager`.
6. Thirteen disequalities in a thirteen-point interval: the arithmetic
   solver's infeasibility detection does not close (`incomplete`).

## What it takes to make the arm the default

* The six above, then the z3 differential under `2` (`bench_diff.py
  --validate-models`) and the parity cells whose timeouts are this shape.
* The checker: `nixie-tla-check` builds its solvers from a typed
  `SolverConfig` and reads no environment – the knob does not reach it. The
  experiment that measured `F16.tla` (63 s → 2.0 s at `--length=3`, a
  timeout → 7.9 s at 6) was a one-line hack; a landing carries the knob
  through the checker's own configuration.
* Mode `1` (complete the assignment before the final check) is correct and
  costs the plain search's price; `2` is the one to land.

## Gates on this commit

Knob off: nixie-sat 1 159 pass; nixie-solver lib and integration 2 694
pass, the `bv_odd_width_blast_differential` cell timing out under the load
as on `main`; clippy (`-D warnings`, the two forced lints) and rustfmt
clean on the crates touched. The parity harness under `2` (a binary from
before these fixes): 0 MISMATCH in the first 66 cells, two `Unknown`s
where `main` agrees (`EWD840`, `Fix365_ExistsSubset2`); the full run was
still going at the time of writing – `outputs/perf-rel-2026-12-10/
parity-mode2b.log`.

## For the next session

* `git checkout <file>` to drop a debug edit drops every edit in the file:
  this morning it silently removed the `refine_colocated_splits` fix, and
  the distinct queries regressed until the test list disagreed with the
  CLI. Stash the one hunk, or re-apply from the diff.
* A `--features` build is not a different solver: the "default" binary that
  disagreed with every feature build was stale.
* `cargo fmt --all` dirties six of the other session's files on `main`
  (`tlc_operators.rs`, `set_theory/{cardinality,mod}.rs`,
  `set_model.rs`, `set_refinement.rs`, `finite_sets_model.rs`): revert them
  by name.
