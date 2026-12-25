# Handoff – near-limit constants: one random goal in eight stopped the solver and one in two thousand answered wrongly; the crashes are 94% closed, the wrong answer `unknown`, and the harness sees a crash now

**Handoff** – 2026-12-25, on `main` @ `24ce581f` plus the tree of this
landing. Before it:
[`2026-12-24-the-nia-cells-and-the-splitters-loop.md`](2026-12-24-the-nia-cells-and-the-splitters-loop.md).

## Read this first

1. **A wrong answer hid behind a `debug_assert!`.** `g241` - seven QF_LIA
   atoms, constants near 2^62 - is `sat` (z3's model checked by hand), and
   the shipped solver answered `unsat`: an atom row detached from its
   defining row, the LP refuted through it. The simplex's atom-row canary
   saw it in a debug build and stopped; in release nothing stood between the
   row and the verdict. The ledger row said so in advance: "caught for `sat`
   by the model check and for `unsat` by nothing." A refutation that names a
   detached row answers `unknown` in every build now. The cause of the
   detaching is unfound (next 1).
2. **A fuzzer that compares exits does not find wrong answers.** The crash
   count was 243 and told nothing of `g241`; comparing every verdict with
   z3's did. `KEEP_ALL=1 fuzz.py` keeps every goal for that pass.
3. **A crash was an `unknown`.** `bench_diff.py`'s `parse_status` filed any
   exit but the cap's, with no verdict line, as an undecided cell. A solver
   that aborts in a tenth of a second sat among the timeouts and never failed
   a gate. It is `crash` now, counted, printed, and exit 1 in any arm.
4. **The 64-bit rational's own rounding overflows near the limits of the
   type.** `num-rational` 0.4.2's `floor` and `ceil` add or subtract the
   denominator before dividing (issue #143, open; `master` too). A two-atom
   QF_LIA goal with a 19-digit bound stops the solver on `main`; one random
   goal in eight does. Round through `nixie_math::rational::r64`, never
   `.floor()` / `.ceil()` / `v - v.floor()` on a `Rational64`. The big
   rational's are safe.
5. **Fuzz the regime, seeded, and compare by count.**
   `python3 bench/near_limit/fuzz.py BIN /tmp/nl 2000 11`: `main` 243, this
   tree 14 in a debug build and 15 in release (two more that a debug build
   answers before its search reaches the overflow). A fix is a round when the count moves and the kept files are a
   subset.
6. **A test that cannot fail for its stated reason is not a test.** The
   minimized leaf passed at the engine with the fix reverted, because the
   split-point cap concedes before the value the old crash needed exists.
   Mutate, and if nothing falls, the input does not pin the line: the fuzz
   goal whose crash is that frame does (`g1021`).
7. **`timeout` everything, z3 included.** On the minimized leaf z3 ran the
   rest of an hour while the solver beside it had a cap.
8. **A dev build unwinds (exit 101); a release one aborts (134).** A
   minimizer keyed on the return code sees no crash in a dev build: key on
   the panic text.
9. **Don't hand a parenthesized result to `i64::try_from`** - `.ok()` first;
   and a set of dictionaries is not hashable. Both cost a round trip.
10. **`git stash push -- <file>` is the quick mutation** for one file while a
   build cache is warm; `git stash pop` straight after, and `git stash list`
   empty before the next.
11. **The primary checkout is another session's** (TLA work, landing fast:
   #330–#332 moved `main` three times under one PR). Work in a worktree off
   `origin/main`, rebase before the PR, check what a new landing touched
   before re-gating.

## What landed

- `nixie-math/src/rational/r64.rs` (+ `tests.rs`): `floor`, `ceil`, `round`,
  `frac`, `floor_i64`, `ceil_i64`, `round_i64` - total for every value of
  the type; six tests.
- `nixie-theories`: every 64-bit `.floor()` / `.ceil()` / `v - v.floor()` on
  the arithmetic paths moved onto it (the LIA branch-and-bound, the cuts, the
  heuristics, presolve, utils, the simplex's integer patching, `delta`,
  `solver/value`, `solver/lia`, the NLA engine and `int_root`,
  `nl_model_search`, `nia_cdcl`). The direct integer overflows:
  `add_eq`'s negation, the model search's span product and window, the
  `-cn` at a unit bound. `add_expr_scaled` is checked (the model search's
  `build`: 93 of the 243).
- `nixie-theories/src/arithmetic/solver.rs`: the atom-row canary's per-row
  test is one method (`detached_atom_rows`, `atom_row_detachment`); the debug
  build keeps looking at every row at the head of every check and answers
  `unknown` instead of stopping; every build checks the rows each of
  `check`'s three refutations names (`refutation_names_a_detached_row`) and
  answers `unknown` there. The ledger's row for `check` rewritten (one
  assertion, one cfg site, still D: another path to `unsat` is uncovered).
- `nixie-theories/src/arithmetic/nla/engine/branch.rs`: `interval_width`
  subtracts through the checked helper (an unrepresentable width is the
  unbounded case); `bound_atom`, `sign_cases`, `value_cases` return `Option`;
  `MAX_SPLIT_POINT` (2^48): a value split is not made beyond it.
- `nixie-solver/tests/near_limit_literal_regressions.rs` (ten goals that
  aborted `main`, answered, a verdict being z3's; and `g241`, z3's `sat`, so
  `sat` or `unknown`, never `unsat`) and the engine's leaf test
  (`nla::engine::tests::a_search_that_grows_its_own_values_concedes_instead_of_overflowing`).
- `bench/differential/bench_diff.py`: `crash` as above; three tests, a
  mutation fails exactly them. `bench/near_limit/`: the fuzzer and its
  README with the table.
- The study:
  [`2026-12-25-near-limit-constants.md`](../studies/2026-12-25-near-limit-constants.md).

## Gates

The pinned sample, both arms, 10 s cap: `main`'s arithmetic 179 solved / 179
agreeing / 0 disagreeing / 0 crashing; this tree 180 / 180 / 0 / 0, the one
change a cell gained from the cap. Counters identical on 33 LIA cells both
binaries finished. The seed's 2,000 goals against z3: no wrong verdict (one
before), 15 crashes in release (243 before); 3,000 VeryMax cells at 3 s: no
crash on either. `just verify` green (its first two runs stopped at clippy
and rustdoc on style in the new code); `just test` 11,014 run, 11,014
passed (5 slow), 21 skipped; `just test-doc` green, 85 passed; the thirteen
fast gates green; the differential's 23 unit checks green.

## Per row

**Yesterday's next 1 (a complete procedure for small bounded conjunctions)** -
not started; this came out of digging its first example and is larger.

**Yesterday's next 2-4** (the Tseitin dispatch; the symbols after
elimination; the carry-overs) - not started.

## Artifacts (dev box, gitignored)

`outputs/s411/bin/`: `nixie-fix-dev`, `nixie-fix2-dev`, `nixie-fix3-dev` (the
three rounds, dev), `nixie-fix` (release, this tree),
`nixie-mut-dev` (the branch-and-bound pair reverted - `g1021` dies there);
`outputs/s411/diff/` (both arms, this tree's harness); `outputs/s411/sweep.*`
(3,000 VeryMax cells at 3 s on `main`: no crash). `/tmp/s411/`: `fuzz.py`,
`fz_main/`, `fz_fix/`, `fz_fix2/`, `fz_fix3/`, `fz_mut/` (the kept crashers
per round), `sig.py` (crash signatures), `leaves/` (the Stroeder cell's
sixteen leaves), `min_atoms.smt2`, `lia/` (the hand goals). `/tmp` does not
survive a reboot: the goals that matter are in the regression file.

## Next, in order

1. **Why the row detaches on `g241`.** The wrong `unsat` is `unknown` now;
   the cause is not found. The diagnostic names the row (`atom row v57
   reason=TermId(92)`: slack `-80818/125` where its key form reads
   `90307/125`); which pivot consumed the row, and whether the intern's
   rescale-into-width (constants near 2^62 are its occasion) or the re-homing
   sweep in `assert.rs` loses the relation, is the question. Minimize the
   goal the way the leaf was minimized.
2. **The other paths to `unsat` through a detached row.** The exits guarded
   are `check`'s three. An assertion's own conflict and propagation can
   refute through a detached row too; the ledger row says so and stays D.
   Extend `refutation_names_a_detached_row` to them, or show they cannot.
3. **Make `LinExpr::add_term` and `add_constant` fallible.** They are the one
   unchecked addition every assertion path shares (the nine left under
   `assert_cmp`, and the long tail). Callers in the hundreds; the honesty
   gate that turns the parser's overflow into `unknown` does the same for
   them. Then re-run the fuzzer: the count should reach 0, or name what is
   left.
4. **A bound derived from a product** (yesterday's next 1): the finite-domain
   stage's boxes come from direct bound atoms only.
5. **Compare verdicts at every solver landing, not only exits**: the
   seeded thousand against z3, until the wrong count and the crash count are
   both 0 - then make it a gate against `just verify`.
6. The carry-overs: the Tseitin dispatch given the splitter's per-leaf
   simplification; the 150-symbol gate after elimination; the rewriter's work
   counter; `c7idw_s`; the seed-0 fixed point.
