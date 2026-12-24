# Handoff – the 25 QF_NIA cells: four ways the stack says `unknown`, one of them a loop, the loop closed

**Handoff** – 2026-12-24, on `main` @ `4377313b` plus the tree of this
landing. Before it today:
[`2026-12-24-the-embedded-engines-counters-and-the-76-at-60s.md`](2026-12-24-the-embedded-engines-counters-and-the-76-at-60s.md).

## Read this first

1. **A reason string is not a mechanism.** `(:reason-unknown incomplete)`
   is the context's default text for any `unknown` no stage explained. The
   nonlinear pipeline's stages trace themselves under
   `RUST_LOG=nixie_theories::nlsat=debug`; read that before writing "the
   arithmetic declines at the door" - yesterday's study did, and it was
   wrong. Study:
   [`2026-12-24-the-nia-cells-and-the-splitters-loop.md`](../studies/2026-12-24-the-nia-cells-and-the-splitters-loop.md).
2. **"Budget exhausted with every leaf refuted" is not "one frame short".**
   Lift the budget and watch: 200,000 frames in 65 s on a goal whose one
   disjunction has 35 branches. A budget hit exactly is a loop until shown
   otherwise, and this one was: a negated arithmetic equality was classed as
   Boolean structure, and the splitter's only alternative for it was itself.
3. **A split alternative must never hold the split term itself.** The
   driver now asserts it in debug builds; the assertion caught the second
   instance (`¬(distinct a b c)`) under mutation.
4. **Two leaf failures look alike in a verdict.** The real engine's greedy
   search stopped on one leaf with 365 of 400 resamples unspent (the trail
   of blamable frames ran dry) and on another with all 400 spent. Print the
   counters at the leaf before raising any budget: for the first, no budget
   helps. None of the three levers (frames, resamples, symbol gate) decided
   one of the 25.
5. **Never run a differential arm while building.** A QF_IDL cell read
   0.10 s to 7.27 s beside my own test builds; alone it is 0.19 s against
   0.12 s. Verdicts are the differential's word; its times were noise.
6. **`pkill -f` with a pattern that occurs in your own command line kills
   your own shell** (exit 143, nothing else touched). `pgrep -af` first.
7. **In the dev shell `cargo test` is refused** and routed to the archive:
   `just t <pkg> 'test(/re/)'`. The filter is interpolated into a nextest
   `-E` expression, so a bare word fails to parse (rc 94, "failed to parse
   filterset").
8. **`bench_diff.py --bin`**, not `--nixie`; per-cell results are in
   `results.jsonl` (keys `res`, `s`), not in `summary.json`.
9. **`m.mk_not(m.mk_eq(..))` does not compile** in a test: the manager is
   borrowed mutably twice. Build the inner term in a local.

## What landed

- `nixie-theories/src/nlsat.rs`: `has_boolean_structure` follows the sort
  under a `not` - `¬(a = b)` and `¬(distinct …)` over Booleans are splits,
  over arithmetic leaves.
- `nixie-theories/src/nl_dpll.rs`: `¬(distinct a₁ … aₙ)` over arithmetic
  splits into its pairwise equalities; the arm that repeated a negated
  comparison is gone; a debug assertion holds every alternative to "not the
  split term itself"; the module doc states the rule.
- Tests: `nlsat::tests::{arithmetic_disequality_is_a_leaf_and_boolean_disequality_a_split,
  a_case_with_an_arithmetic_disequality_is_refuted_not_re_pushed,
  negated_three_way_distinct_splits_into_its_pairs}` and
  `nixie-solver/tests/nia_disjunctive_dispatch.rs::{disequality_in_every_case_still_decides_the_disjunction,
  negated_three_way_distinct_over_integers_is_decided}`; two mutations each
  caught by the tests written for them.
- The study: the four classes of the 22, the loop, the levers, and what is
  missing.

## Gates

The pinned sample, both arms, 10 s cap: 189 solved, 189 agreeing with z3, 0
disagreeing, 81 at the cap - identical on both; one verdict moves, `unknown`
to `timeout` on an undecided cell. `just test` 10,987 run, 10,987 passed
(5 slow), 21 skipped; `just test-doc` green, 85 passed; the fourteen fast
gates green (`emrep-check` fails on `main` by itself: five old studies and
`bench/tla_parity/LevelDump.java`); `just verify` green (its first run
stopped at the debug-only ledger, which wanted a row for the new assertion;
the row is there and the census is made true - it said 77 `S` rows where the
tree held 76).

## Per row

**Yesterday's next 1 (why the NIA arithmetic declines its 25 cells)** -
answered, and the premise corrected: nothing is declined at the door; the
cells leave a four-stage pipeline at four different stages, one of them a
loop, now closed. None of the 25 is decided by it.

**Yesterday's next 2-5** (the rewriter's work counter; the 39 cap-bound
cells; `c7idw_s`; a bit-vector cells file for the probe) - not started.

## Artifacts (dev box, gitignored)

`outputs/s410/`: `bin/nixie-scratch` (env-overridable constants, for the
levers), `bin/nixie-nia1` (the fix), `diff/{base,fix}` (both arms),
`e0-e123.txt` (the levers), `toys/` and the gates' logs. `/tmp/s410/`:
`nia.txt` (the 25), `trace.txt` (stage per cell).

## Next, in order

1. **A complete procedure for small bounded conjunctions.** (The question
   that stood here - why the CDCL(T) fallback starts no search - is closed
   in the study §4: the honesty gate answers `unknown` at the root by
   design, CDCL(T) has no nonlinear theory, and the relaxation engine
   behind `NIXIE_NIA_CDCL` leaves the toys `unknown` too.)
   `x·y = 9 ∧ x, y ≥ 2 ∧ x ≠ 3` is `unsat` and `unknown` on both builds.
   The finite-domain stage wants bounds on every variable; a product with a
   sign and a constant bound tightens the box implicitly. Derive the bound,
   feed the enumeration. The stage is `ania_ground.rs`
   `try_decide_finite_domain_nia`: `GroundProblem::boxes()` reads only the
   bounds `collect_atom` took from direct bound atoms - no propagation, and
   nothing from a product. The shape: a fixed-point tightener over the
   atoms, a linear atom solved for each of its variables against the
   interval of the rest, and `x·P = c` with c nonzero and P's sign known
   giving `x = c / P` as `[⌈c / P_hi⌉, ⌊c / P_lo⌋]` (floor and ceiling
   divided, integers) - its tests the two-variable toys, its gate a fresh
   differential. And read why the relaxation engine is off by default before
   turning to it.
2. **The Tseitin dispatch against the splitter.** Per-leaf Gaussian
   simplification and 28-atom leaves decide what 227 atoms at once do not;
   either give the dispatch the splitter's simplification or learn a
   blocking clause across refuted cases.
3. The 7 cells behind the 150-symbol gate (224-2,976 raw): count the
   symbols after elimination before raising anything.
4. The carry-overs: the rewriter's work counter (`bench_66`'s seconds);
   the 39 cap-bound cells; `c7idw_s`'s cycle choice; the seed-0 fixed point;
   a bit-vector cells file for the probe.
