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

## The complexity, measured (the follow-up question)

Is `82-q` still superlinear, and is it the algorithm or a constant?  Measured
at `09e7adb5` over n = 320 … 2 560, with the goal split into its pieces:
`82-q` (points + universal), `pts` (the n points alone: search and
publication, no certificate), `tab` (the certificate's own n-row table
query, the #120 reproducer's shape).

| n | `82-q` | `pts` | `tab` |
|---:|---:|---:|---:|
| 320 | 636 M | 219 M | 126 M |
| 640 | 1.68 G | 588 M | 271 M |
| 1 280 | 8.65 G (`unknown`) | 1.89 G | 605 M |
| 2 560 | 31.5 G (`unknown`) | 6.64 G | 1.44 G |
| per doubling | 2.6× → 3.6× | 2.7× → 3.5× | 2.15× → 2.4× |

The certificate's query is near-linear; the points alone are quadratic
(ratio → 4×); and from n = 1 280 the certificate declines on
`MAX_GOAL_NODES` (4 096) – `unknown` at 3.5× the cost of the `sat` it
would have produced.  Counters on the n = 2 560 points name the three
quadratic loops:

* `PrintedFunction::apply` scanned every row of the table for each of the
  n ground points, constructing a `BigRational` per comparison: n²
  comparisons (6.5 M), 45 % of the run.  **Fixed** (`c9975add`): a
  one-argument table is indexed by numeral value and read by lookup; like
  literal kinds compare as they are.  `pts` 2 560: 6.64 G → 4.11 G.
* `fresh_value` scanned for the smallest unused value from zero for every
  constant of a minting pass: the k-th fresh value cost k hashes of a big
  numeral, n²/2 of them (1.6 G, 41 %).  **Fixed** (`5f4e88d4`): the pass
  resumes its scan per sort where it stopped – every value below was in
  use and stays so – minting exactly the same values.  `pts` 2 560: → 2.10 G;
  1 280: → 0.75 G.
* `Simplex::find_violating` runs once per arithmetic assertion (n + 11
  times) and scans every basic row each time: 19.8 M row visits ≈ 3n²,
  a third of what remains (23.7 % + its `Ratio<i64>::cmp` 10.8 % in the
  profile).  **Not changed** – the simplex's check schedule, issue #126
  (a violation todo of the basic variables whose assignment moved, as
  z3's simplex keeps; 5 % of cycles on a search-dominated UFLIA cell, so
  a fix for the many-assertions-no-conflict shape, to be measured as one).

After the two fixes `pts` grows 2.05× / 2.48× / 2.78× per doubling – the
simplex's n² is what is left, with a small constant; `82-q` at 40 / 80 /
160 / 320 / 640 costs 37.5 M / 106 M / 235 M / 565 M / 1.40 G.  Raising
`MAX_GOAL_NODES` to 16 384 (measured, not landed: the cap keeps a large
benchmark from paying for a certificate that would decline) turns the
1 280 / 2 560 cells into `sat` at 4.05 G / 12.5 G instead of `unknown` at
8.65 G / 31.5 G.

## Gates on the two complexity commits

* Probe cells against `09e7adb5`: 25 of 25 counter-identical, geomean
  1.0002.  75-cell sweep: the 71 cells without the shape bit-identical,
  `82-q-*` 0.89–0.97.  276-cell sample: no mismatch, 1.0000 on every family
  but `QF_NIA` (the run-to-run `1429`) and `QF_UF` +0.0017 (a `gensys` cell
  at +0.87 %, traced to the None path of `numeric_literal_equality` and
  folded into `c9975add`: +0.11 % after).  Solver test suite 2 610 green,
  the three known load timeouts aside.

## The universal certified by its rows (`a2f79b2a`), and the fold walk (`b1cf4ac0`)

The raised-cap experiment left two `sat` verdicts on the table at 1 280 and
2 560 points.  The direct route: a variable the body reads only through
numeral-keyed tables and numeral equalities has an *exact* domain – every
integer key of a table reading it (every key over `Real`), every numeral it
is equated with outside a table, and one value above them all.  Each point
selects a row or the `else` of every table reading the variable and fixes
every equality, and the body depends on the variable through nothing else,
so its truth at these points is its truth everywhere.  `domain_of` returns
that domain marked exhaustive, and `quantifier_decision`'s enumeration
certifies the universal with no validity query and no goal-size cap (the
cap lives in the solver-backed certificate the query-free one precedes).
The simplified body of a table under a comparison turned out to have its
first row peeled into a disjunct `(= x k)` – an equality outside the chain
– so the equality keys are part of the domain; a variable read in any
other way keeps the literal sampling.  Pinned: a negative default and a
negative effective row refute, a shadowed negative row never selects, an
`Int` variable's non-integer key selects nothing, a body reading `x`
outside its tables is not decided by the rows, an existential over a table
is decided exhaustively, the peeled row is read as a row.

Profiling the n = 2 560 cell afterwards found a third quadratic loop, in
the same path: `fold_closed_subterms` walked every node's whole subtree
twice – an unmemoized `has_quantifier` (a duplicate of the manager's
`contains_quantifier`, with a fresh set per walk) and a free-variables
walk – 63 % of the run's cycles.  Now one post-order pass: the manager's
memo for quantifier-freedom, the children's open-variable flags except
under a binder, where the node's own free variables are collected once.

| n | `9066b186` | `a2f79b2a` | `b1cf4ac0` | verdict |
|---:|---:|---:|---:|---|
| 40 | 37.5 M | 37.5 M | 37.5 M | sat |
| 80 | 106 M | 76 M | 69 M | sat |
| 160 | 235 M | 172 M | 145 M | sat |
| 320 | 565 M | 433 M | 329 M | sat |
| 640 | 1.40 G | 1.11 G | 0.70 G | sat |
| 1 280 | 6.88 G | 3.37 G | 1.77 G | unknown → **sat** |
| 2 560 | 24.4 G | 11.3 G | 4.87 G | unknown → **sat** |

Growth per doubling at the end: 2.1× / 2.2× / 2.5× / 2.75× – the simplex's
per-assertion scan (#126) is now 42 % of the 2 560 cell (`find_violating`
28.6 % + its comparisons 13.5 %); nothing else is above 3 %.

Gates on the two commits against `9066b186`: probe cells 25 of 25
counter-identical (1.0002); the 75-cell sweep verdict-identical, the 71
cells without the shape bit-identical, `82-q-*` 0.52–0.97; the 276-cell
sample no mismatch, every family 1.0000 but `QF_NIA` (`1429`, the
run-to-run cell, 0.70 G → 0.32 G this time) and the `f6` load timeout that
decides identically alone; the regression set (`q80*`, `q40m`, `nbe`,
`mr`, `sum6`, `rodin`, `vq*`, `t1`, `s2`, `t5`, `t6`) verdict-unchanged;
solver test suite 2 615 green, the three known load timeouts aside; `just
verify` green.

## The substitution-map clone per assertion: counted, A/B'd, not landed

Source derivation: `certified_by_evaluation` calls `substitute(assertion,
printed)` once per ground assertion, and on a root miss `substitute` cloned
the whole printed-constant map before walking (even with the assertion
already folded) – n calls × n entries.  Counted on `82-q` (a scratch
counter at the clone site): 2 247 root calls copying 104 645 entries at
n = 320; 17 927 calls copying 6 571 525 entries at n = 2 560 – the derived
6.55 M to the digit.  The A/B with a borrowed root map (an enum over the
caller's map or the scope's own; owned only for a filtered copy or a
binder scope):

| cell | `85e194b1` | borrowed root |
|---|---:|---:|
| 82-q-2560 | 4.867 G | 4.867 G |
| pts-2560 | 2.097 G | 2.095 G |
| 71-eq-400 | 162.76 M | 162.61 M |
| 78-dag-80 | 14.67 M | 14.94 M |

The clone is a memcpy: nothing measurable at scale (≤ 0.06 %), and the
enum's branch in `resolved` – the hottest lookup – costs 1.8 % on a
small-map cell.  Not landed; the derivation was right about the count and
wrong about the cost.  (Had the map been large per entry, or the clones
per node rather than per call, the picture would differ; neither is the
case here.)

## Artifacts

* None kept: the binaries, the sample and the profiles were under
  `/tmp/nixie-perf` and `/tmp/nixie-120-target` and are removed at the
  end of the session.
