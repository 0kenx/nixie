# Handoff – the dense potential's anchor (#201) and the route for an input that declares no logic

**Handoff** – 2026-12-09, afternoon, after
`2026-12-09-issue-157-cone-and-walk.md`, whose first task this one took
up. Branch `fix/201-dl-model`, on `main` @ `0097f383`; the study with every
number is
[`../studies/2026-12-09-dense-dl-model-and-route.md`](../studies/2026-12-09-dense-dl-model-and-route.md).
Artifacts on the dev box: `outputs/perf-201-2026-12-09/` (the binaries
compared, the two scripts, the gates' logs).

## What landed

| commit | what |
|---|---|
| `30e1adf8` | **#201**: `DiffLogicSolver::dense_value` reads the closure's potential **relative to the zero node** (named by the `TheoryManager` when the pure route is taken), and a degraded core is no model provider (`None` after `dense_disable`, which `break_dl_purity` now calls). Of 200 random satisfiable difference-logic instances with a model asked for, 59 were refused; with a variable first declared after a check, 48–83 of 200; none now |
| `8f143cb3` | **the route, on the structure alone**: an input that declares no logic takes the pure difference-logic route when it is what a declared `QF_IDL` promises – every arithmetic atom a difference, integers only, no function application, `ite` result or quantifier – **and Booleans and integers alone** (`StaticFeatures::only_booleans_and_integers`, an allow-list). `nixie-tla`'s every query is such an input or is left where it was |

What the route buys, undeclared: sixteen counters over forty steps, 44 s →
1.0 s; the same as one conjunction, 3.05 s → 40–60 ms; forty incremental
steps of it, 186 s → 0.47 s; `simulate --length=40`, 99 s → 0.40 s; the
three TLA crates' suite, 15 s → 11 s. The corpus's own specifications are
not the shape (sets, functions and sequences beside their integers): no
cell of the 40 moved in verdict or time (565 s against 573 s).

## Gates (the tree of `8f143cb3`)

* nixie-solver, nixie-sat, nixie-theories, nixie-core with every feature:
  7 722 pass (the two bit-vector differentials time out under load, as on
  `main`).
* The z3 differential sample, 270 cells, with **`--validate-models`**: 201
  solved, 0 disagreements, 94 `sat` models valid, none invalid.
* The three TLA crates with every feature: 893 pass.
* The Apalache parity harness, the 40 set- and sequence-heavy cells: 0
  MISMATCH, every verdict as on `main`.
* Clippy with the workspace's flags on the four solver crates, all
  targets; rustfmt on every file of this branch. **`just fmt-check` is
  red on `main` for a file that is not this branch's**:
  `nixie-tla-check/tests/tlc_operators.rs:217` came unformatted in
  `eaf1353f` or earlier (the other session's); left alone so as not to
  collide with its worktree.

## Found on the way, not this branch's to fix

* **Two cells of the differential sample answer `unknown` on `main` since
  `3bc51c12**` (the other session's #191 fix): QF_ANIA
  `avg20_true-unreach-call.i_3` and QF_AUFLIA
  `swap_invalid_t3_pp_sf_ai_00003_007.cvc`, both `sat` to z3 and `sat` on
  `20742b88`. Built and run at `3bc51c12` and at `0097f383`: `unknown` on
  both; the second in 0.0 s (a construct declined, not a budget). Not the
  route (neither logic takes it) and not the model fix (both binaries
  without the route answer the same). Worth a `git bisect` inside
  `3bc51c12`'s own hunks (the unguarded class-row form and the demand
  filter) by whoever owns #191.

## Where the issues stand

| issue | state |
|---|---|
| #201 | **fixed** (`30e1adf8`), to be closed with the route beside it |
| #157 | the cone and the walk landed; the walk's 8× against the hand-sliced specification is the open line |
| #31 | the tracker; the two cells above belong on it |
| #197, #198, #199, #200 | the other session's, filed today (sets, strings, binders) |
| #20, #30, #186 | as the previous handoffs leave them |

## The next session's first tasks

0. **#157's last line**: walk the cone first – a behaviour of the slice,
   the variables outside it free, is found in a fraction of the steps, and
   the specification completes it in one pinned query; widen to the
   specification's walk when it cannot.
1. **The general path's satisfiable queries** (study §2 of the #157
   handoff): now that integer-counter specifications leave it, what
   remains on it is the sets-and-functions corpus, where a path query of
   the same shape costs 44 s against z3's 68 ms. The row-driven arm's A4
   slice, or a theory relevancy à la z3's `th_relevancy`.
2. **The two differential cells** on `main` since `3bc51c12`.
3. The full 253-cell standing on a quiet machine.
