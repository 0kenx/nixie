# Handoff – relevancy as a study arm, the full parity standing, and what is next

**Handoff** – 2026-12-10, after midnight, after
`2026-12-09-array-lemma-equality-both-ways.md`. Branch
`perf/sat-relevancy-arm`, on `main` @ `f8341690`. The study is
[`../studies/2026-12-10-sat-relevancy.md`](../studies/2026-12-10-sat-relevancy.md).

## What landed

`a75e4ebe`: `NIXIE_SAT_RELEVANCY` (off by default; typed through
`SolverConfig::relevancy`) – the search decides a variable only while some
clause of its is unsatisfied, z3's `th_relevancy`, with the trichotomy
family's clauses lending relevance by their equality's value alone, parked
variables dated by an epoch of three monotone counters, and two modes:
`1` completes the assignment before the theories' final check (correct,
the plain search's cost), `2` does not (15–130× on a satisfiable query
over array-valued state; a reader of a total assignment may then refuse
the model: `unknown`, never a wrong `sat`).

With the knob off, as by default: nixie-sat 1 156 pass, nixie-solver lib
829 and the array/LIA integration slice 254 pass; clippy and rustfmt
clean on the crates touched. The parity standing is `main`'s.

## Why it matters, in one line

The general path cannot find a model of a function updated under
`\E i \in 1..16`: `f' = [f EXCEPT ![i] = @ + 1]` never finished a
`--length=6` check; 937 478 of 989 241 decisions were on free strict
atoms. Every TLA+ module with a function or record has the shape.

## The full parity standing (main @ f8341690, load 40–70)

253 cells, **0 MISMATCH**: 180 agree, 11 declined (the 12-06 list,
unchanged), 18 inconclusive, 44 oracle failures. Nine of the eighteen are
`Exit124` on exactly the shape above: `FunExcept1`, `MC_ERC20`,
`MC_LamportMutexTyped`, `PizzaOrder`, `pr`, `Test1182`,
`TestReqAckVariants`, `y2k_instance` ×2. The log:
`outputs/perf-parity-full-2026-12-10/parity.log`.

## Next, in order

1. **Make mode `2` land**: the readers of a total assignment learn to see
   the variables the search left unassigned – `save_model` keeps them
   marked, `build_model`'s Boolean pass, `array_pair_separation`,
   `publish_array_reads`, the set model's atom entries and the renderer's
   class values either ask the theory's values or treat the atom as free
   (study §5). Then the differential under `2` and the parity's nine
   `Exit124` cells, and the checker reading the knob through its typed
   configuration. The SAT-core side is done and tested; this is the
   solver's side.
2. The general path's satisfiable queries over sets and functions beyond
   this shape (A4 of the row-driven arm) – unchanged.
3. #157's last line (the walk's cost at a cold check) – unchanged.
4. #20's decline list, #30's Quint front end, #31 tracking.

## For whoever runs gates next

* `cargo` on this box is a slot scheduler; builds queue behind other
  projects'. Do not `pkill -f` a pattern that appears in your own command
  line (it kills the shell running it). Keep a pid file.
* The full parity run is `MAX_CELLS=253` on `run_parity.sh`; ~70 min at a
  load of 50, the oracle cached under `precompile/`.
* `nixie-tla-check` builds its solvers from a typed `SolverConfig` and
  reads no environment: a solver knob is invisible to the checker unless
  it is carried through the checker's own configuration.
* `cargo fmt --all` dirties three of the other session's files on `main`
  (`nixie-tla-check/tests/tlc_operators.rs`,
  `nixie-solver/src/solver/set_theory/{cardinality,mod}.rs`); revert them
  by name after formatting.
