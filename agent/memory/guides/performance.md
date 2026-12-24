> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `a0997bc6`
> (2026-11-28) with the `nixie` binary built with default features; a
> statement here may be stale by the time you read it – re-run the example.

# Performance: tuning a run

The rules for *measuring* a change are in
[`spec/system/measurement.md`](../../../spec/system/measurement.md); this
page is about getting a single run to finish. No speed-up numbers are
given: a number measured on one corpus is not a promise about yours.

## 1. Declare the logic you actually use

`(set-logic QF_LIA)` (or `solver.set_logic("QF_LIA")`) does two things: it
rejects a formula outside the logic, and it lets the solver route on a
known fragment instead of collecting capabilities. Leave it out or use
`ALL` when the formula mixes theories.

## 2. Pick a preset before tuning anything by hand

```sh
nixie --preset thorough problem.smt2     # SMT presets: fast, balanced, thorough, minimal
nixie --preset cadical problem.cnf       # SAT presets: default, industrial, random, cryptographic, hardware, aggressive, conservative, glucose, minisat, cadical
```

A preset is a complete named configuration. For SAT input, `cadical` is the
one that turns in-processing on.

## 3. Bound the search deterministically

```smt2
(set-option :max-conflicts 200000)       ; the reproducible bound
(set-option :timeout 60000)              ; milliseconds; a sanity bound on a host with a clock
```

A conflict budget produces the same answer twice; a timeout does not. On
wasm only the budget works.

## 4. Reuse a solver across queries

`push` an assertion, `check`, `pop`, `push` the next one: learned clauses,
theory state and encodings survive the scopes. A fresh `Solver` per query
pays the encoding every time.

## 5. Simplify before solving – when it helps

The solver's preprocessing is on by default (`SolverConfig::simplify`,
`--simplify` on the CLI). Running the tactic pipeline yourself
(`nixie_core::tactic::registry::default_registry()`, `create_managed("simplify")`)
on a formula that is mostly constants can shrink it before the encoder
sees it; on a formula that is already minimal it costs a pass. Measure:
the preprocessing is a heuristic change like any other.

## 6. Use the theory's fragment

- Bit-vectors: keep widths as small as the problem allows; prefer
  equalities to constants and `bvand`/`bvor` with constants, which the
  rewriter uses, over chains of arithmetic.
- Arrays: a goal with long store chains is solved by axiom instantiation;
  fewer intermediate arrays mean fewer instances.
- Integers: bounds on every integer variable let branch-and-bound close;
  an unbounded integer variable with a tight equality is the hard case.
- Quantifiers: a finite range (`(and (>= x 0) (<= x 10))` in the body) or
  a ground instance to anchor on.

## 7. Measure a change properly

A change to the search is chaotic; the matched-null, multi-seed,
deterministic-counter protocol of [`benchmarking.md`](benchmarking.md) is
the only way to tell a gain from a reshuffle. For where a run spends
its conflicts, the CLI's `--stats` prints the main core's counters and, on
their own line (`; bv-stats:`), the embedded bit-vector engine's, and
`just flamegraph` profiles the `bench-profile` harness (criterion); a
profile of the CLI itself is `cargo flamegraph -p nixie-cli -- problem.smt2`
once `cargo-flamegraph` is installed.

## 8. Memory

`--memory-limit N` (MB) bounds a run from the CLI; `SolverConfig` carries
the same limit for the library. A goal that encodes to a large circuit or
a large instantiation set is bounded before it is slowed down: the limit
ends in `unknown`, which is the honest answer.
