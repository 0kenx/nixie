# Store chains remeasured after #145 and #159 (#158)

Measured 2026-12-19. `main` at `ea7be8da` (solver identical to `7b254f27`),
frozen as `outputs/s215/bin/nixie-s145i`. "Then" is `precompile/750bab4b/nixie`,
the binary the issue was filed against. The box ran at load 50+, so nothing here
is a wall clock: conflicts, lemmas and rounds, which are deterministic. Every
verdict was compared with z3 4.16.0 (0 disagreements on 24 + 8 + 6 cells) and
the nine `sat` models of the new families were validated assertion by
assertion with z3 (`outputs/s215/check_model.py`).

Cells: `bench/store_chain/gen.py` (new; reproduces the measured files byte for
byte) and the issue's own ladder `outputs/perf-scan-2026-12-06/arr/gen/ax_N.smt2`.
Counter script `outputs/s158/measure.py`, raw tables `outputs/s158/*.tsv`.

## 1. The issue's ladder: the cascade is gone

`ax_N`: two chains of N stores over uninterpreted index and element sorts,
read at `sk(L, R)`, asserted different. All `sat`.

| N | conflicts then | conflicts now | lemmas then | lemmas now | rounds now |
|---:|---:|---:|---:|---:|---:|
| 8 | 45 | 22 | 159 | 68 | 9 |
| 12 | 65 | 33 | 303 | 117 | 13 |
| 16 | 328 | 84 | 515 | 154 | 17 |
| 20 | 1,188 | 114 | 788 | 227 | 21 |
| 24 | 297 | 135 | 1,091 | 258 | 25 |
| 28 | 195 | 177 | 1,517 | 314 | 31 |
| 32 | **99,856** | **102** | 1,922 | 434 | 33 |
| 40 | 9,572 | 558 | 3,121 | 559 | 43 |

Against the row's targets at 32 stores: conflicts under 1,000 **met** (and
through N = 40); lemmas at most 128 **not met**, 434, about 13.5 N. The pass
still instantiates one store pair per round (`ARRAY-STORE-PAIRS` reports
`visited` 1, 2, 3, … on successive rounds), so the N + 1 rounds the issue
described are unchanged; what changed is that each round is cheap now.

## 2. Repeated writes and aliased indices

`bench/store_chain/gen.py`, Int indices and elements with all-pairs
distinctness. `rep`: L's last write puts a different value (`eN`) on index 1.
`alias`: the same, and index N is declared equal to index 1. Each with an
`unsat` twin whose right chain has the same final content as the left.

| family | N | z3 | conflicts now | lemmas now | rounds |
|---|---:|---|---:|---:|---:|
| base sat | 8 / 16 / 24 / 32 | sat | 257 / 1,045 / 7,452 / 22,037 | 143 / 260 / 774 / 1,046 | 12 / 17 / 27 / 33 |
| rep sat | 8 / 16 / 24 / 32 | sat | 421 / 2,249 / 15,353 / 38,979 | 130 / 313 / 814 / 1,094 | 11 / 22 / 28 / 35 |
| alias sat | 8 / 16 / 24 / 32 | sat / unsat / unsat / unsat | 138 / 139 / 8,218 / 658 | 70 / 67 / 798 / 131 | 9 / 1 / 26 / 1 |
| alias unsat | 8 / 16 / 24 / 32 | unsat | 14 / 76 / 188 / 524 | 34 / 65 / 98 / 129 | 1 |
| base, rep unsat | 8 / 16 / 24 / 32 | unsat | 1 | 34 / 65 / 98 / 129 | 1 |

("Then": `base` sat 2,841 / 43,077 and a timeout at 300 s from N = 24; `rep`
sat 4,538 / 54,673 and timeouts. The `unsat` twins were the same then.)

Two readings.

- **The `unsat` twins meet both targets** at every size: one conflict, one
  round, 4N + 2 lemmas. A chain equality that holds is settled outright; the
  repeated write and the aliased index do not disturb it.
- **An `alias` twin flips with the seed.** With index N equal to index 1 the
  chains are equal exactly when R's `eN` write lands after its `e1` write, so
  the twin built to be `sat` is `unsat` at N = 16 and above. The twin names are
  construction intents; the verdict column is z3's.

## 3. What is left is the integer index

The `ax` ladder and `base` sat are the same two chains. The ladder has no
distinctness assertions and uninterpreted sorts; `base` has 120 of them and
`Int`. To separate the two, the same `base` and `rep` files with every
assertion kept and only the sorts changed (`--sorts uf`):

| N | `base` Int | `base` uf | `rep` Int | `rep` uf |
|---:|---:|---:|---:|---:|
| 16 | 1,045 | 84 | 2,249 | 103 |
| 24 | 7,452 | 135 | 15,353 | 228 |
| 32 | 22,037 | 102 | 38,979 | 286 |

The `uf` columns are the ladder's numbers exactly: the distinctness literals
cost nothing, and **arithmetic owning the index equalities costs 10–200×**.
The shape the issue was filed for is solved; the shape that remains is the
integer-index one, which is what the corpus's `_ai_` cells are:
`storecomm_invalid_t1_pp_nf_ai_00050_008` and `t3_pp_nf_ai_00060_002` still
answer `unknown` at 300 s (z3: `sat`).

**Two levers, measured and inert on the conflict count.**

- #145's deferral, widened by a one-line experiment to declared QF_AUFLIA
  (live: final checks logged proposals of 43, 9, 7, 6, 3 pairs): 1,045 → 1,051,
  7,452 → 9,836, 22,037 → 21,645, `rep` 2,249 → 2,778. The order literals of
  the distinctness equalities are not what the search wastes itself on.
- `NIXIE_SAT_RELEVANCY=1`: 1,045 → 1,183, 7,452 → 12,486, `rep` 2,249 → 2,827.

**Where the search is.** On `base` sat at N = 16, the first 6,000 decisions:
362 on assertion atoms (120 distinctness equalities, 242 order literals),
**5,638 on atoms the encoder never saw at assertion time**, which here can only
be lemma mint: interior chain equalities and reads at witness points. Round 0
alone mints 67 lemmas and costs 322 of the 1,045 conflicts; by round 4 it is
642; the last 13 rounds add about 30, and a further 375 are spent after the
last lemma is minted. At N = 24, 7.8 M of 8.1 M propagations are theory
propagations, for 4.6 M decisions.

**Lemma classes on `base` sat, N = 16** (260): 133 read a chain at the `sk`
point, `(t = i15 ∧ t ≠ i1) ⇒ select(L, t) = e15`, one per store level; 55 are
store-congruence instances under all the distinctness literals; 19 `ax1`; 16
store congruence as implications.

## 4. Not done

- The lemma count: 434 at N = 32 against 128, and one pair per round.
- The integer-index cost: not root-caused. Next is where the theory
  propagations come from on `base` sat (which atoms, which theory), with the
  `uf` twin as the control.
- The discipline of de Moura & Bjørner that the issue proposes: not started.
- Wall clocks and the 270-cell differential with model validation: the box was
  loaded; nothing here changes a solving path, so no gate was due.

## 5. The integer index, root-caused (second pass)

Same day, same binaries, same loaded box; counters only. The generator's
`--sorts uf` changed two sorts at once. Split (`outputs/s158/gen_mix/`):
indices uninterpreted with `Int` elements, and `Int` indices with
uninterpreted elements.

| N | both `Int` | indices uf, elements `Int` | indices `Int`, elements uf | both uf |
|---:|---:|---:|---:|---:|
| 16 `base` | 1,045 | **1,096** | 285 | 84 |
| 24 `base` | 7,452 | **8,201** | 702 | 135 |
| 32 `base` | 22,037 | **18,738** | 1,277 | 102 |
| 16 `rep` | 2,249 | **1,419** | 492 | 103 |
| 24 `rep` | 15,353 | **9,880** | 1,460 | 228 |
| 32 `rep` | 38,979 | **29,263** | 2,704 | 286 |

It is the **elements**: arithmetic owning the values read from the chains.
The `Int` index is a second, smaller factor (84 → 1,277 at N = 32).

**Where the conflicts come from** (`base` sat, N = 16; a temporary trace at
every place the theory manager raises a conflict, binary `nixie-s158b`):

| | `Int` elements | `Int` indices, uf elements | both uf |
|---|---:|---:|---:|
| arithmetic at the final check | **901** | 121 | 0 |
| theory, at assignment | 92 | 139 | 74 |
| clause (assertion walk) | 52 | 25 | 10 |

901 of the 1,045 are `ArithSolver::check` finding the *complete* assignment
infeasible. The conflict terms are **cycles of order literals among the
indices and the read point**: `(< i13 i14) ∧ (< i14 i15) ∧ (< i15 t) ∧
(> i13 t)`, 2 to 10 literals, dominated by `(< i_k i_{k+1})` and `t` against
each `i_k`. Every one runs through `t = sk(L, R)`, an application. Each
disequality `i_a ≠ i_b` becomes `<` or `>`, the search commits orders
freely, and the cycle is found hundreds of decisions after it closes (the
sample conflicts sat at decision levels 79–98): 290 K decisions for 1,045
conflicts, against 16 per conflict when both sorts are uninterpreted.

**Why it is late, in the code's words.** In the general LIA mix no
difference engine runs: the dense one "serves the pure difference-logic
route only", the sparse one is for the declared difference logics and
"never for the general LIA mix" (`diff_primary_check`). Order atoms go to
the simplex, and at assignment time arithmetic runs only "a cheap
crossed-bound probe here, full LP solve at `final_check`" – because "a full
`arith.check()` here re-solved the LP from a stale assignment on every arith
literal – 50%+ of runtime on the SVC `dlx` / `pp-*` goals". That is #147's
row, and the store chains are its counter-example.

**Four levers, measured inert on the conflict count** (each confirmed live):

- #145's deferral at assertion time, widened to QF_AUFLIA: 1,045 → 1,051,
  7,452 → 9,836. With no trichotomy clause the order atoms come from
  arithmetic's own disequality handling instead.
- The deferral extended to the equalities lemmas mint, reads included
  (`check.rs`, the trichotomy loop after each lemma round; 1,096 → 1,035 on
  the uf-index twin, 936 / 8,396 / 21,764 on `base`).
- `NIXIE_SAT_RELEVANCY=1`: 1,045 → 1,183, 7,452 → 12,486.
- The sparse difference engine forced on for QF_AUFLIA: 1,088 / 7,849 /
  18,114. It catches more at assignment (92 → 271) and the total holds: it
  takes "plain numeric" endpoints only, and the cycles run through `t`.

**The eager LP solve, sized and not landed** (`nixie-s158d`, `-158e`).

| cell | off | strict atoms, all | strict atoms, non-plain endpoint |
|---|---|---|---|
| `base` sat 16 | 1,045 / 290 K | 668 / 63 K | 1,018 / 124 K |
| `base` sat 24 | 7,452 / 4.6 M | 1,930 / 322 K | 2,868 / 560 K |
| `base` sat 32 | 22,037 / 23.0 M, 54–60 s | 28,853 / 4.4 M, **805 s** | 34,348 / 5.0 M, **588 s** |
| `rep` sat 16 | 2,249 / 655 K | 1,123 / 81 K | 1,171 / 104 K |
| `dlx-dmem` | 3,265 / 1.44 M | 3,565 / 215 K | 3,566 / 238 K |
| `dlx-pc` | 5,021 / 3.4 M | 6,028 / 483 K | 5,347 / 481 K |
| `pp-invariant` | 92 / 23 K | 2,002 / 111 K | 387 / 20 K |

conflicts / decisions. The search shrinks 5–14× on the store chains and
6–7× on `dlx`, and `pp-invariant` regresses; at N = 32 the wall goes the
other way, tenfold, with 4.6× fewer decisions: a full simplex solve per
strict atom is too dear once the tableau is large. Soundness spot-check of
the first variant: `dlx-dmem`, `dlx-pc`, `pp-invariant` `unsat` as z3, the
three `sat` models validated. The second variant's verdicts were not
separately checked. Nothing of this is on a branch.

**What would make it cheap:** a cycle test that runs at assignment time and
takes an application-valued endpoint – the difference engine over the
purified proxies of `Int`/`Real` applications and reads, instead of the
simplex. That is #147's budgeted feasibility check in its cheapest form,
and the control to hold it to is `pp-invariant` and `dlx-*`.

## 6. The cheap cycle test, measured and not landed (#147)

The form proposed in §5, built as a two-line experiment (`outputs/s147/any_endpoint.patch`,
binary `outputs/s215/bin/nixie-s147a`, switch `NIXIE_DL_ANY_ENDPOINT=1`): the
sparse difference engine forced on under declared QF_AUFLIA, and any
`Int`-sorted term accepted as an endpoint (`diff_primary_check`'s
"plain numeric" rule relaxed). A node is a term: two terms congruence proves
equal stay apart, which can only miss a cycle, never invent one.

| cell | off | on |
|---|---|---|
| `base` sat 16 | 1,045 / 290 K | 735 / 73 K |
| `base` sat 24 | 7,452 / 4.6 M | 4,823 / 756 K |
| `base` sat 32 | 22,037 / 23.0 M, 112 s | 19,149 / 2.7 M, 91 s |
| `rep` sat 16 | 2,249 / 655 K | 1,704 / 128 K |
| `dlx-dmem` | 3,265 / 1.44 M | 2,784 / 970 K |
| `dlx-pc` | 5,021 / 3.4 M | 5,079 / 2.43 M |
| `pp-invariant` | 92 / 23 K | 284 / 60 K |

conflicts / decisions; the one wall pair under load ~30. Decisions fall 4–8×
on the chains and `dlx-dmem`; conflicts 13–35 % on the chains; N = 32 keeps
its wall where the eager simplex solve lost it tenfold; `pp-invariant`
regresses (still instant). `pp-dmem` is `unknown` both ways.

**Soundness, everything run with the switch on:**

- The 24 store-chain cells agree with z3; `dlx-dmem`, `dlx-pc`,
  `pp-invariant` `unsat` as z3; three `sat` models validated.
- Differential, QF_AUFLIA (30-cell sample, `--validate-models`):
  0 disagreements, 0 invalid models; trusted 25 → 27, unknowns 5 → 3, par2
  124.7 → 106.9 (`outputs/s147/diff_{off,on}`).
- `repro_disjunctive_lia`: 10 of 10 – the invariant the code cites against
  feeding the engine from a general mix holds. The `nixie-solver` suite:
  778 + 1,917 tests pass.

**Why it is not landed:** no wall on a quiet machine; no whole-logic counter
comparison; `pp-invariant`'s regression unexplained; and the engine's cost on
a large all-different clique inside a general mix is the hazard the code
records ("quadratic checks over a quadratically growing tableau"). **Next:**
land it as a knob (default off) after a quiet-box A/B on all of QF_AUFLIA with
`pp-*` and `dlx-*` as controls and the three `storecomm_invalid_*_ai_*` cells
as targets; a test that fails without the rule; then the #147 row.

## 7. Landed, as a knob and off by default

`NIXIE_DL_ANY_ENDPOINT` (`SolverKnobs::dl_any_endpoint`): under a declared
`QF_AUFLIA` the sparse difference engine runs beside the simplex, and
`diff_primary_check` takes any `Int`-sorted term as an endpoint.  The rule
reads the round's knobs and its declared logic, so no other logic's
trajectory moves: the default path is `main`'s to the counter.

- Tests (`tests/store_chain_order_cycles.rs`, fixture
  `tests/fixtures/store-chain-base-sat-16.smt2`, the measured goal): under
  the knob, `sat` in under 900 conflicts and 150,000 decisions (735 /
  73,133); on the default path, exactly `main`'s 1,045 / 290,135.  Both
  fail-to-pass checks were run: with the endpoint rule alone reverted the
  first test fails (1,088 conflicts, the engine on and still blind to `t`),
  with the routing alone reverted it fails too (1,045); the default-path test
  passes under both, as it should.
- Gates on the landed tree: `just verify`, `just test` (10,674 run, all
  passed), `just test-doc`, `env-gate`; the differential on QF_AUFLIA with
  the switch on (`nixie-s147b`): 0 disagreements, 9 of 9 models valid,
  trusted 27 against 25 off.
- Off by default because of what §6 lists: no wall on a quiet machine, no
  whole-logic counter comparison, `pp-invariant` 92 → 284.  Turning it on
  is the #147 row's next step, on that evidence.

## 8. A correction, and how to run a suite with a knob on

**The suite runs reported in §6 and §7 as "with the switch on" were not.**
Knobs are declared literals in `SolverKnobs::default()`; only the CLI's
`from_env()` reads the environment, and a `Context` built in a test does
not. `NIXIE_DL_ANY_ENDPOINT=1 cargo test` ran the suite with the switch
off, and so did the `repro_disjunctive_lia` run. The CLI differential and
the cell checks in §6 were real (the CLI reads the environment).

The method is to flip the knob's declared default in a scratch build. Run
that way, `cargo nextest run --workspace --all-features --lib --bins
--tests --no-fail-fast` with `dl_any_endpoint` defaulted on: **10,674 of
10,674 pass**, `repro_disjunctive_lia` included. The claim stands; it now
has its evidence. `--no-fail-fast` matters: the recipe stops at the first
failure.

## 9. #148's first slice, measured and not landed

`NIXIE_ARITH_COLUMN_BOUND`: a single-variable atom with a unit coefficient
bounds its own column (`x ≥ c` is `set_lower(x, c)`), and interns no slack
row. Diff `outputs/s148/column_bound.patch`, binary `nixie-s148a`
(default off). Pinned to the P-cores (`taskset -c 0-7`; retired
instructions, identical across repeated runs):

| script | off | on |
|---|---:|---:|
| `growing0_500`, the zero-constant control | 5.57 G | 5.04 G |
| `growing_500` | 8.26 G | 5.45 G |
| `growing0_1000`, the control | 21.92 G | 19.76 G |
| `growing_1000` | 32.85 G | 21.56 G |

The issue's first acceptance is met: the positive-constant scripts land
within 2 % of the control. The off column reproduces the issue's control
figures (5.57 / 21.89 G at `750bab4b`).

**And it is broken.** With the knob on, the CLI answers `unknown` on the
Horn route's own tests (`nixie-cli/tests/horn_route.rs`, four of them): the
HORN logic is compiled to CHC and solved by the spacer, whose SMT queries
build their solver from the defaults, and PDR ends at level 0 with a
"reach" and no SMT call. The trace shows one column taking `x ≥ 11`, then
`x ≥ 0`, then `x ≤ 0` for three different reasons; `set_lower` is monotone
(the tripwire "weaken-lo" returns), so no bound is lost there, and why the
route degrades is **not known**. The wide differential is clean (180
cells over eight QF logics: 0 disagreements, 0 invalid models), so the
damage is confined to that route.

Clearing the flag when a round returns (the model builder, the case
splitter and the goal view share the solver between rounds) did not help.
Not landed. Next: what the spacer's queries see differently, with the
Horn tests as the regression; then the rest of #148's acceptance (a rows
counter, `vhard7`, the LIA probe cells).

### 9.1. The cause, reduced to two assertions

With the knob on the CLI answers `unknown` on
`(set-logic QF_LIA) (declare-const x Int) (assert (= x 0)) (assert (>= x 11))`,
and likewise on the three-atom form, the strict `(> x 10)`, and the Horn
body with a predicate. Not a wrong `sat`: the published-model check refuses
the model. A push/pop sequence is fine.

The trace of the two-assertion goal (`RUST_LOG=debug`): the equality pins
the column itself, lower and upper 0 under one reason. `x ≥ 11` then
crosses it and the crossing is planted. Then `x ≥ 0`, the equality's own
lower-bound atom, arrives: the tripwire fires ("weaken-lo 0 over live
11"), and the next write puts the lower bound back to 0 under that atom's
reason. The column has lost `x ≥ 11`, the model reads `x = 0`, and the net
refuses.

On the row path this cannot happen: every atom keeps its own slack, and
re-assertion and pops go through the atom memo and the row journal, which
the column path bypasses. A bound written straight onto a shared column
does not survive the order in which the search re-asserts atoms.

**For the next attempt.** The column path has to keep the row path's
re-assertion and pop discipline (the `atom_slack` memo and the `atom_rows`
journal), or a crossing has to be answered with a conflict at the write
rather than left pending for a probe that runs only after some atoms. The
two-assertion goal is the regression test; `horn_route.rs` is the wider
one. Only then the rest of #148's acceptance.

### 9.2. The cause found, two corrections, and where the slice stands

**The cause.** `Simplex::set_lower_value` and `set_upper_value` are not
monotone: a weaker bound replaces a stronger one. The "weaken-lo" tripwire
in front of them only logs. Two readings of mine in §9.1 were wrong: it
does not refuse the write, and its `return` belongs to the statement after
it. On the row path that is harmless, since every atom keeps its own slack
pinned at 0; on a shared column `x ≥ 11` is undone by the next `x ≥ 0`.

Reduced at the solver's own API, knob on, before the fix:
`x ≥ 11, x ≥ 0, x ≤ 0` and `x ≥ 11, x ≥ 0, x = 0` answer `Sat`.

**Three corrections, built as the second version**
(`outputs/s148/column_bound_v2.patch`, default off):

1. under the knob a weaker bound is refused (`Simplex::monotone_bounds`).
   Sound by assertion order: a weaker bound asserted after a stronger one
   sits at the same or a higher level and is popped first; a stronger one
   replaces it and the trail restores the old.
2. a crossing on a column that sits in no row is replanted at the
   consumers: `check()` and the probe sweep stale crossings and re-derive
   only rows, so a term with no row was never looked at. The set of bounded
   columns is cumulative, because the crossing can arise from another
   path's write, and is cleared on reset (a column remembered across a
   reset panicked the bound arrays).
3. after a write the assignment is normalised, so a non-basic column takes
   its bound's value and a model reads a value within it.

**With the knob genuinely on** (declared default flipped):
`a_column_bound_never_weakens_a_stronger_one` (four orders, each with and
without the probe), the four ground goals of §9.1, the Horn twins, and the
suite: 10,716 of 10,717.

**Two things keep it off `main`.**

- `nixie-tla-check` `sequences::a_sequence_variable_holds_every_length_it_is_given`
  fails: the checker read a counterexample back and its own replay refused
  it ("`Init` is FALSE"): a model that does not satisfy the formula, caught
  downstream. The BMC query it dumps (`NIXIE_TLA_DUMP_QUERY`) answers
  `unknown` in the CLI in both arms, so it does not reproduce in process.
  The shape is a datatype with an `Int` field read through a selector whose
  atoms bound the selector term's column. Unconfirmed hypothesis: the model
  builder asks arithmetic for a term's pinned value through its rows and
  misses a column-only bound when it builds the datatype value.
- The gain is gone (instructions, pinned to the P-cores):

| script | off | first version | second version |
|---|---:|---:|---:|
| `growing0_500` | 5.58 G | 5.04 G | 8.55 G |
| `growing_500` | 8.27 G | 5.45 G | 8.96 G |
| `growing0_1000` | 21.93 G | 19.76 G | 47.56 G |
| `growing_1000` | 32.88 G | 21.56 G | 49.36 G |

Correction 3 runs the full normalisation after every such assertion, linear
in the tableau: quadratic on `growing`. The first version was fast because
it skipped that work, and wrong because of it. **Next:** the same correction
locally, the one column snapped and only its rows updated; then the model
builder's read of a column-only bound, with the TLA test as the regression.

### 9.3. Once per check instead of once per assertion: no gain, same failure

The normalisation of §9.2's correction 3 moved from the write to the LP
solve's success branch in `ArithSolver::check`, once per check
(`outputs/s148/column_bound_v3.patch`, default off). The regression test
and the Horn twins hold. Instructions, pinned:

| script | off | on |
|---|---:|---:|
| `growing0_500` | 5.58 G | 6.41 G |
| `growing_500` | 8.27 G | 6.82 G |
| `growing0_1000` | 21.93 G | 30.51 G |
| `growing_1000` | 32.88 G | 32.31 G |

and the `nixie-tla-check` sequence test still fails.

Two conclusions for whoever picks this up. (1) The first version's speed
was the skipped work and nothing else: every correct variant built so far
costs about `main` on `growing` and more on the control, so the win #148
predicts from "no row, no pivot" is not reached by a column bound alone
with this simplex; the assignment normalisation is the price, and it wants
a local form (the one column, only its rows) or a reason to need none.
(2) The TLA model is not an unsnapped column: it is wrong after a
normalisation that precedes every read, so it is in how a datatype's
selector term gets its value. Start from the model builder, not the
simplex. Nothing of this is on a branch.
