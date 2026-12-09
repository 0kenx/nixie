# Study: the dense potential's missing anchor, and the route an undeclared input never took (issues #201, #157)

**Study** – 2026-12-09, on `main` @ `0097f383` before, branch
`fix/201-dl-model` after; release binaries, a machine at a load average of
8–35 from another session's corpus runs. Wall clock unless it says
otherwise. Scripts: `outputs/perf-201-2026-12-09/dl_model_fuzz.py` (random
satisfiable difference-logic instances with the model read back and every
atom checked) and `time_cells.py` (two `nixie-tla` binaries, corpus cell by
corpus cell) on the dev box.

## 1. The model that was not one (#201)

The pure difference-logic route's model is the closure's potential:
`value(v) = −min_w d(v, w)`, the negated row minimum of the shortest-path
closure – a feasible assignment up to one shift for every node alike. It
was published raw, and the shift was whatever put the least reachable node
at zero.

`(= x0 0) /\ (= x1 (+ x0 1)) /\ (< y1 0)`, declared `QF_IDL`. Edges:
`zero → x0` (0), `x0 → x1` (1), `x1 → x0` (−1), `y1 → zero` (−1). Rows:
`zero`'s minimum is −1 (to `y1`), `x0`'s −1, `x1`'s −2 (through `zero` to
`y1`), `y1`'s 0 (it reaches nothing but `zero`, at −1). The raw potential
is `zero = 1, x0 = 1, x1 = 2, y1 = 0`: every edge satisfied, and a reader
that takes its variables from it and the constant `0` from itself reads
`x1 = 2` for `x1 = x0 + 1`. Relative to the zero node it is `0, 0, 1, −1`.

What the three readers made of it: the CLI's published-model certificate
refused the model and answered `unknown` for a `sat` query under
`get-model`; the library has no gate, and `nixie-tla` read a counterexample
whose states did not replay (`Free.tla`: `Error` → `Unknown`); and in the
solver's own harness the three atoms printed `x0 = 0, x1 = 2, y1 = 0` – a
mix, the simplex owning `x0` (pinned by its atom) and the potential owning
the other two.

Random satisfiable instances (1–7 variables, 1–10 atoms, a model asked for
and every atom checked in it), declared `QF_IDL`:

| | before | after |
|---|---:|---:|
| plain, 200 | 141 right, **59 refused** | 200 right |
| a variable declared after a check, 4 seeds × 200 | 117–152 right, **48–83 refused** | 800 right |
| the same, declared `QF_UFIDL` (not the route: the sparse engine and the simplex) | 800 right | 800 right |

The fix is one subtraction: `dense_value` reads the potential relative to
the zero node, which the `TheoryManager` names when the pure route is
taken (`DiffLogicSolver::dense_set_zero_node`). Beside it a degraded core
is no model provider at all: `dense_value` is `None` once `dense_disable`
ran, and `break_dl_purity` runs it – an atom the core rejected is the
simplex's from then on. On the shapes tried (`(= c 2^42)` beside a chain
and a strict atom) the simplex was already the model's source.

## 2. The route an undeclared input never took

The route is gated on a declared `QF_IDL`; an API-level caller declares
nothing. Measured on the sixteen counters of issue #157, before the fix
had a name:

| query, undeclared | general path | `(set-logic QF_IDL)` | after (structural) |
|---|---:|---:|---:|
| forty steps, a sixteen-way disjunction each | 44 s, 5 153 conflicts | 1.03 s, 437 | 0.9–1.0 s |
| forty steps, one path (a conjunction) | 3.05 s, 889 conflicts | 44 ms, none | 40–60 ms |
| forty incremental `push`/`check` steps | 186 s | 0.44 s | 0.47 s |
| `nixie-tla simulate --length=40` | 99 s | – | 0.40 s |
| sixteen counters, `Bad == x0 < 3`, the confirmed candidate | 57 ms | – | 9–16 ms |

Through `nixie-tla`, whose every query is undeclared: the three TLA crates'
suite in 11 s against 15 s; `Free.tla`, `Countdown.tla` and `Funs.tla`
`Error` as on `main` (they were the first routing attempt's victims, the
day's first `Error` → `Unknown`).

**What an undeclared input must show.** Everything a declared `QF_IDL`
promises, read off the terms: every arithmetic atom a difference, integers
only, no function application, no `ite` result, no quantifier – and
Booleans and integers alone (`StaticFeatures::only_booleans_and_integers`,
an allow-list). The route is one engine for all the arithmetic of a check
and is combined with no other: the closure can hold `x = y` through two
edges with no atom to tell congruence closure. Probed with the tracing
line of the route (`nixie-dl-route`):

| undeclared probe | route without the allow-list | with it |
|---|---|---|
| `(= (select a i) 5) /\ (< i 3) /\ (= j (+ i 1))` | taken | not taken |
| a set's cardinality beside a difference (an `ite` result) | not taken | not taken |
| string literals and a string variable beside differences | taken | taken |
| an uninterpreted-sort constant beside differences | taken | taken |
| a Boolean `ite` over differences | taken | taken |

Without the allow-list the array probe took the route until the first atom
that read the array broke purity and replayed into the simplex; the shapes
that could have fooled it answered right (`(= x 1) /\ (= y 1) /\
(distinct (select a x) (select a y))`: `unsat`). A configuration the route
was never built for is not one to keep because nothing broke.

## 3. Gates (both commits, the tree of `8f143cb3`)

* nixie-solver, nixie-sat, nixie-theories, nixie-core, every feature:
  7 722 pass; the two bit-vector differentials time out under the load, as
  on `main`.
* The z3 differential sample, 270 cells, **every model validated by z3**:
  201 solved, 0 disagreements, 94 `sat` models valid and none invalid (6
  the validator's own 10 s timeouts). Per cell against the sample's
  previous run (`20742b88`): two cells now `unknown` on `main` itself and
  from `3bc51c12` – QF_ANIA `avg20_true-unreach-call.i_3` and QF_AUFLIA
  `swap_invalid_t3_pp_sf_ai_00003_007`, both `sat` to z3 (built at
  `3bc51c12` and at `0097f383`: `unknown`; they were `sat` at `20742b88`);
  one QF_IDL `timeout` → `sat` and one QF_ANIA `timeout` → `unsat`, both
  load.
* Random instances, undeclared, through the route: 600 plain and 600 with
  a variable declared after a check, none wrong.
* The Apalache parity harness, the 40 set- and sequence-heavy cells: **0
  MISMATCH**, every verdict as on `main` (`mis.tla`'s `AvoidBug`:
  `Exit124` → `Unknown`, inside the 300 s now).
* The same 40 cells, `nixie-tla` of `main` against the route, twice each:
  no verdict moved and no cell's time by more than 1.5× + 5 s; 565 s
  against 573 s in all. The corpus's specifications are not the route's
  shape – sets, functions and sequences beside their integers – and the
  route leaves them where they were.
