# Study – a printed table's points: expanded to rows, read by rows

**Study** – 2026-12-02. The inputs are #82's quantified points (`82-q-{40,
80,160,320}`: `(forall ((x Int)) (! (>= (f x) 0) :pattern ((f x))))` with
n points `(= (f c_i) i)`), the validity queries `vq40`/`vq80` (the same
table under a universal, refuted), the 25 SMT probe cells of
`bench/perf_gate/smt_probe_ab.sh`, the 75-cell sweep of the #71–83 pass,
the 276-cell stride sample of the in-repo SMT-LIB extract (20 s cap, 3
jobs, one P-core per job) and `just verify`.  Measured at `26fa1219`
(`main`, the #120 fix) and at the candidate, both `cargo build --profile
perf -p nixie-cli`; user-mode instructions under `perf stat` on one core.
The machine ran under a load of 11–15 from other sessions throughout.

## Question

With #120 landed the points at n ≥ 80 answer `sat`, but `82-q-320` still
cost 3.53 G instructions for a `sat` whose search makes no decision (0
conflicts, 0 decisions): where does the rest go, and is any of it a
defect?

## Where it went

Instrumented with a thread-local phase label on `TermManager`'s
substitution (scratch, removed): the search is 960 substitution calls of
five steps each; `certify_printed_goal` is 2 896 calls and 1.25 M
substitution steps.  A `perf` profile is term construction end to end –
`SubstContext::resolved`, `substitute_cached_keep`, `intern`,
`get_children`, the fresh maps' `reserve_rehash` (a substitution cache is
allocated per call and grows from empty), `free_vars_with` – not the
solver.  Two pieces, both the printed table:

1. **The ground points built the table.**  `expand_printed_functions`
   replaced `(f c_i)` by the table applied to the *symbol* `c_i`:
   `PrintedFunction::apply` folds a guard `(= v pⱼ)` only when `v` is a
   literal, so each of the 320 applications built 320 `=` and 320 `ite`
   terms, and the caller's `substitute(expanded, printed)` walked the 320
   rows back down to the one row `c_i`'s value selects.  Done at every
   publication (`assertion_holds`, the publication net, the two
   `expanded_goal`s of `certify_printed_goal`), twice (two MBQI rounds).
2. **The query-free certificate substituted the chain per point.**
   `quantifier_decision` enumerates a `forall x Int`'s domain (the body's
   literals and their neighbours) and substitutes the body at every
   point; with the table expanded into the body, every instance walks all
   320 rows to fold to one (1 926 steps × ~215 points × three calls).

A third of the remaining cost is the search and the solver-backed
certificate on a 320-row table (the floor with the query-free certificate
disabled: 0.51 G at n = 320); the rest is above.

## What landed

* `5980892c` – `expand_printed_functions(term, funcs, constants)`: an
  application's arguments are read through the printed constants before
  the table is applied, so `(f c)` with `c` printed `v` meets the table
  as the literal `v` and the chain folds to its row, interning nothing.
  The callers substitute the same map one step later, so no result
  changes; the goal reading's `reads` are collected from the unexpanded
  assertion as well, since a constant resolved inside an argument leaves
  the expanded term (`assertion_holds`'s memo would otherwise be reused
  across a change of `c`'s value).
* `325db684` – `printed_eval::table_reads`: the body's maximal `ite`
  chains whose rows read a bound variable against numeral keys are found
  once per quantifier, and each point's substitution map carries the chain
  head mapped to its row (the first row whose key equals the value, else
  the `else`), so the chain is one lookup and the walk is the body around
  it.  A row value or an `else` that reads the variable, a key that is not
  a numeral, or an order guard makes the chain no table: substituted as
  before.  The instances are the terms the generic substitution produced
  (pinned point for point in `a_chain_of_numeral_rows_is_one_table_read`).

| cell | `26fa1219` | `5980892c` | `325db684` | z3 |
|---|---:|---:|---:|---|
| 82-q-40 | 44.3 M | 38.6 M | 38.6 M | sat |
| 82-q-80 | 303 M | 147 M | 111 M | sat |
| 82-q-160 | 988 M | 396 M | 253 M | sat |
| 82-q-320 | 3.53 G | 1.21 G | 0.64 G | sat |
| vq40 (validity) | 0.83 G | 0.18 G | 0.18 G | unsat |
| vq80 (validity) | 3.81 G | 0.98 G | 0.98 G | unsat |

Growth per doubling of n: 2.9× / 3.3× / 3.6× before, 1.7× / 2.3× / 2.5×
after – the remaining superlinear share is the floor (the search's own
320-row arithmetic and the solver-backed certificate's table query), not
the publication.

## The gates

* **Probe cells** (25, counters paired against `26fa1219`): all 25
  bit-identical in conflicts / decisions / propagations / theory props;
  instruction geomean 1.0004.
* **75-cell sweep**: the 71 cells without a printed table are
  bit-identical in instructions (1.000 to the digit); the four `82-q`
  cells 0.872 / 0.365 / 0.256 / 0.181.
* **276-cell sample**: no verdict mismatch; instruction geomean 1.0000 on
  every both-decided cell of every family but two that vary run to run
  on both arms (`QF_NIA/1429`: 0.68–0.84 G either arm; the certificate's
  own budget) and three load timeouts that decide identically alone
  (`xs-11-17-5-2-4-4` 148.8 G, `f6` 251.3 G, `iso_icl_repgen_sk001`
  168.8 G).
* Regression set: `q80*` `sat`, `q40m`, `nbe`, `mr`, `sum6`, `t1`, `s2`,
  `t5`, `t6` `sat`, `rodin` `unsat`, verdicts unchanged, instructions
  within 1.05×.
* `just verify` green (this page's commit); 1 084 solver tests matching
  `printed|model_fmt|certif|expand|published|table|ite_|issue|mbqi|
  quantif|model` green on the candidate.

## Verification of #120 (independently, before this)

`26fa1219` against `54d5a354`: the reproducer refuted at the root (0
decisions at every size; 0.64 G / 2.04 G / 12.3 G → 16 M / 30 M / 60 M
at 40 / 80 / 160 rows); the points at 80 / 160 / 320 `unknown` → `sat`;
probe cells 24 of 25 counter-identical and `dlx-pc` shifted at its 2 000-
conflict budget (verdict unchanged, 1.0099), geomean 1.0036 under load;
the sweep verdict-identical except the three wins, `81-concat-*` 0.93–0.94
as a side effect (those cells carry tables), the small cells +75–80 k
instructions (the pin index build per run; 1.014–1.021 on 4 M cells); the
276-cell sample no mismatch, geomean 1.0076 under load, one lost / one
won under load and counter-identical alone.

## Artifacts

* None kept: the binaries, the sample and the profiles were under
  `/tmp/nixie-perf` and `/tmp/nixie-120-target` and are removed at the
  end of the session.
