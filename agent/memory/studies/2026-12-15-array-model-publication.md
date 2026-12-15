# Two publication defects behind `unknown` on satisfiable array goals

> **Study** – dated 2026-12-15; the recheck issue #159 asks for (the nested
> store equality and the two differential cells, three validated models on a
> fresh build), the two defects it found in the publication of an array
> model, and what closing them measured.  `main` at `ea6c20fb` is the base.

## Question

The tracking row: recheck the nested store equality and both original files
after `b95ea636`; a spot check had answered `sat` for `swap`, `unknown` for
the small example and nothing in 10 s for `storecomm`.  Require three
validated models on a fresh build.

## The recheck

A fresh release build of `ea6c20fb`; z3 4.16.0 validates each model as
`declarations ∧ model ∧ ¬assertion` being `unsat`.

| input | nixie | model |
|---|---|---|
| `QF_AUFLIA/swap/swap_invalid_t3_pp_sf_ai_00003_007` | `sat`, 0.05 s | valid (17 assertions) |
| the nested store equality (`outputs/perf-scan-2026-12-06/arr/mem/m2_U.smt2` of the issue) | `unknown` in 8 ms: "assertion 1 reads false under the candidate model" | – |
| `QF_AUFLIA/storecomm/storecomm_invalid_t1_pp_sf_ai_00050_005` | `unknown` in 2.5 s: "assertion 32 is false" | – |

So one of three, and two defects, each in `nixie-solver/src/context/model_fmt`
– the renderer the honesty net reads a candidate through.  Neither touches
the search: both candidates were models of every lemma the search asserted,
and the net refused the model it had printed.

## Defect 1: a read no lemma carries prints as a point

The nested store equality, in the abbreviations of the lemma trace: `M1` is
`M` with its row at `b0` written at `o0`; the assertion is `N = store(M1, b1,
store(select(M1, b1), o1, xx))` over an uninterpreted index sort `I` and
element sort `E`.  The search answers `sat` with `b0 = b1`, and 27 lemmas in
five rounds (the trace and the solver-instance probe agree on both numbers).
The printed model gave `M`'s row at `b0` thirteen points and `N`'s row at
`b1` fifteen, and at eight of the indices they share the two values differ –
where the assertion makes the two rows one row outside `o0` and `o1`.

Where the points came from.  An element of an uninterpreted sort has no
literal, so `build_class_values` names it by a witness per congruence class,
and the renderer prints every `select` term the term manager holds as a point
of the class it reads.  Fifteen extensionality witnesses existed in the
manager and one is in the lemmas.  The other fourteen were minted by the
*encoder*: `encode_depth_eq` creates the witness and its two reads for every
array-sorted equality it encodes, and a pair nothing separates leaves them
unasserted – `check_array_extensionality` reads them only once the closure
interns them.  Each such read was a class of its own (`class_key` falls back
to the raw term id), got a witness of its own, and printed as a point of its
array: two reads at one witness index, one on each row, with two different
witnesses.  The probe that shows it is one `eprintln` in that loop: the
interned reads carry a class representative, the encoder's carry a raw id.

The fix: a `select` of an uninterpreted sort that the congruence closure
never interned names no element.  It gets no witness, the renderer drops the
entry (`push_entry` drops a value it cannot spell), and `(get-value)` of such
a read answers from the array as printed.  The reads a goal constrains are
all interned – they sit in an atom – and keep their witnesses; so does every
application class (`#P2b-40`) and every read the input makes (`#P2b-89`,
`#P2b-43`), which the suite's pins cover.

## Defect 2: the range-nesting limit also cut store chains

`storecomm_invalid_t1_pp_sf_ai_00050_005`: 205 symbols, 1,329 assertions,
two 50-link store chains over `a1`.  The printed `a_855` was `a_854` with
`(15 ↦ -1)` written – and without `a_854`'s points at 33 and 32, which are
`a1`'s.  `ARRAY_MODEL_NESTING_LIMIT = 32` is documented as the depth the
renderer follows an array *range* that is itself an array, a work limit for
the explicit heap walk; but the background of a `store` member
(`lookup(store_base, sort, depth + 1, …)`) and the inherited parts of an
array a store is written over (`lookup(term, sort, depth + 1, …)`) passed
the same sort one level down, so a chain consumed the limit one link per
level.  `a1` sits at depth 32 from `a_855` and was cut off; `a_854`, one
level up, still reached it.  The solver-side builder scopes the limit
correctly (`array_value_of` increments it only when the element sort is an
array); the renderer did not.

The fix: the two chain lookups pass the depth through unchanged.  A chain is
finite, each link is one memoized request, the cycle guard (`path.contains`)
and the 100 000-request cap stand as they were.

## Result: the three inputs

| input | base | fixed | instructions, user, one P-core |
|---|---|---|---:|
| nested store equality | `unknown` | `sat`, model valid (1 assertion) | 14.4 M → 11.9 M |
| `swap_…_00003_007` | `sat` | `sat`, model valid (17 assertions) | 109.5 M → 109.5 M |
| `storecomm_…_00050_005` | `unknown`, 2.5 s | `sat` in 4.0 s, model valid (1,329 assertions) | 29.5 G → 29.2 G |

The nested equality's model is five lines: `c16 = @uc_E_0`, `xx = @uc_E_1`,
`b0 = b1 = @uc_I_0`, `o0 = @uc_I_1`, `o1 = @uc_I_2`, and `M`, `N` as three
stores each.

## Result: the families

Every file of `QF_AUFLIA` (1,303) and `QF_ANIA` (157), base and fixed run
back to back per file, 8 jobs, 10 s cap, host at load 50–75:

| family | n | base sat / unsat / unknown / timeout | fixed | changes |
|---|---:|---|---|---:|
| `storecomm` | 648 | 171 / 324 / 63 / 90 | 241 / 324 / 0 / 83 | 71 |
| `storeinv` | 38 | 11 / 20 / 0 / 7 | 11 / 20 / 0 / 7 | 2 |
| `swap` | 302 | 148 / 153 / 0 / 1 | 148 / 153 / 0 / 1 | 0 |
| `20170829-Rodin` | 294 | 50 / 244 / 0 / 0 | 50 / 244 / 0 / 0 | 0 |
| `cvc`, `check`, `array_benchmarks` | 21 | 1 / 16 / 0 / 4 | 1 / 16 / 0 / 4 | 0 |
| `QF_ANIA` | 157 | 23 / 6 / 53 / 75 | 23 / 6 / 53 / 75 | 0 |

The 71 `storecomm` changes: 62 `unknown → sat`, 9 `timeout → sat`, all on
`storecomm_invalid_*` with 40–60 stores, and one `unknown → timeout`
(`t3_np_sf_ni_00040_009`).  The two `storeinv` changes are one each way.
No `unsat` moved, and no verdict moved both ways between `sat` and `unsat`.
All 71 new `sat` models validate in z3 (one combined query per file; the
largest 1,894 assertions).  The two changes that are not gains are the cap:
alone under a 60 s cap `…00040_009` answers `sat` in 1.9–4.0 s on the fixed
binary and `unknown` on the base, and `storeinv_invalid_t3_pp_nf_ai_00008_001`
answers `sat` in 7–10 s on both.

`QF_ANIA` is unchanged because its arrays are over `Int`: an unasserted
witness read there is an arithmetic leaf the simplex values, not a witness.

## Result: the pinned differential

`bench/differential/bench_diff.py --validate-models`, 270 cells, 10 s, both
arms back to back on the same host (load 70+):

| arm | solved | agree z3 | disagree | sat (models valid) | unsat | emission failed | PAR-2 |
|---|---:|---:|---:|---:|---:|---:|---:|
| base `ea6c20fb` | 189 | 189 | 0 | 96 (95) | 93 | 1 | 1 751 s |
| fixed | 192 | 192 | 0 | 99 (96) | 93 | 3 | 1 709 s |

Six cells differ.  `storecomm_invalid_t1_pp_sf_ai_00050_005` is the fix:
`unknown → sat`, model valid.  The other five are ~10 s cells moving between
`sat`, `timeout` and a failed emission (`hash_sat_08_03`, `hash_sat_05_12`,
`bench_134`, `super_queen97-1`, `xs_40_50`; none has an array).  No invalid
model on either arm.

## Gates

`just test` 10 500 passed; `just verify`, `just test-doc` green.  The perf
gate (`run_gate.sh`) runs DIMACS, a path that builds no `Context` model and
executes neither changed function; the gates that apply to a change in shared
solver code are the differential above and the paired SMT probe
(`spec/system/measurement.md` §2.3).  `smt_probe_ab.sh`, both standing sets,
`EXPECT_TRAJECTORY_SHIFT=1`: 25 cells, instruction geomean 1.0000 (0.9997 to
1.0002), every verdict and every search counter identical – the search is
untouched, as the change is in publication only.  Three tests in
`nixie-solver/tests/array_model_publication.rs` pin the three shapes; each
answers `unknown` on the tree without the fix.

## What this does not do

- The model filter and the encoder still mint terms a goal never asserts; the
  renderer now ignores the reads among them.  Minting them lazily (a witness
  only for a separated pair) would be the change at the source, and it
  touches the search's atom set, so it is its own measurement.
- The re-sort of `2026-11-26-losing-class-list-model-rows-ground-collector.md`
  was held back by `swap_sf_two_skolem_chains_is_sat` landing on this gap's
  `unknown` side.  The gap is closed; whether the re-sort is a gain is
  unmeasured, and belongs with the #145 measurement that issue names it for.
- `QF_ANIA`'s 53 `unknown` and 75 timeouts are the nonlinear dispatch
  (#141–#160), not publication.

## Reproduction

```sh
B=smt-lib/non-incremental/QF_AUFLIA
cargo build --release -p nixie-cli
python3 outputs/s215/check_model.py outputs/s215/m2_U.smt2          # dev box, gitignored
python3 outputs/s215/check_model.py $B/storecomm/storecomm_invalid_t1_pp_sf_ai_00050_005.cvc.smt2
outputs/s215/ab_family.sh <base-binary> target/release/nixie 10 out.tsv \
    smt-lib/non-incremental/QF_AUFLIA smt-lib/non-incremental/QF_ANIA
python3 bench/differential/bench_diff.py --bin target/release/nixie --label s159-cand --validate-models
```

`check_model.py` declares the `@uc_S_n` witnesses and asserts them pairwise
distinct per sort before it asks z3: a nixie model says distinct witnesses are
distinct elements, and without that z3 identifies them and rejects a correct
model.
