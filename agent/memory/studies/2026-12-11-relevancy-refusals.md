# Study: the arm's refusals – a watch that moved, an equality nothing needed, and two that stay (issue #157)

**Study** – 2026-12-11, night, `main` @ `61178ed8` before, branch
`perf/relevancy-refusals`. The arm is `NIXIE_SAT_RELEVANCY=2`.  After the
previous study its differential against z3 answered `unknown` on four cells
the plain search decides – three of the quasigroup classification
(`loops6/iso_icl050`, `loops6/iso_brn056`, `qg7/gensys_icl_sk004`) and
`wisas/xs_30_50` – and this study is those four.  Three are decided now;
two stay refusals, each for a reason worth writing down; and the first fix
surfaced a fifth reader that had been hiding behind it.

## 1. Three cells, one net: "assertion reads false under the candidate model"

The three quasigroup cells refused in the printed-model net:
`model not certified: model check failed: assertion 3 reads false under the
candidate model`.  In `iso_brn056` the assertion is the unit axiom,
ending in

```smt2
(or (= e0 unit) (= e1 unit) (= e2 unit) (= e3 unit) (= e4 unit) (= e5 unit))
```

and the candidate gave `unit` a witness of its own.  The trace of the last
descent: the search decided `(= e0 unit)`, `(= e2 unit)` and `(= e1 unit)`
false – three of the six – and stopped.  The other three were unassigned,
and the clause was not satisfied.

The relevance memo said they need not be decided.  `Solver::relevant(v)`
looks at the clauses `v` is *watched by*; a variable whose clauses are
watched by other literals is parked with a stamp – the search epoch, "the
trail's backtrack count plus the clause database's and the binary graph's
ever-added counts" – on this premise (study 2026-12-10): *within an epoch
that can only stay true: an assignment satisfies clauses, never
unsatisfies one, and a clause is added only with a new epoch*.  The premise
is false for watches.  When `(= e1 unit)` was decided false, the clause's
watch moved off it – onto `(= e3 unit)`, an unassigned literal that was
parked, with a stamp the assignment did not change.  `relevant(233)`
stayed `false` by memo; the watch lists of the three held the clause at
the end of the search (`SCRATCH-END code=463 … entries=[(4320, 458)]`),
and nobody looked again.

### The fix: date a deferral by the watches placed on its lists

`nixie-sat`'s `WatchLists` keeps a `TouchTable` under the relevancy search
only: every watch placement – `WatchLists::add`/`push_only`, and the
propagation kernels' destination pushes (`VecDest`, `CsrPartsDest`) –
dates the literal's list, and a deferral's stamp
(`RelevancyStamp { base, pos, neg }`) is the epoch and the two dates of
the variable's lists.  A watch moved onto a variable re-dates it; the next
drained-heap rescan finds the clause.  Nothing is written under the plain
search (one `Option` check on the hot paths), and the plain search's suite
is as before.

| cell | plain | arm, before | arm, after |
|---|---|---|---|
| `loops6/iso_icl050` | `unsat` 0.02 s | `unknown` | `unsat` |
| `loops6/iso_brn056` | `sat` 0.04 s | `unknown` | `sat` |
| `qg7/gensys_icl_sk004` | `unsat` 18.5 s | `unknown` 0.24 s | `unsat` 25 s |

The six generated array-update queries, best of three at a load of 60–70:
`arr1` 0.15 → 0.16 s, `arr2` 0.11 → 0.11, `arr3` 0.63 → 0.62, `arr4`
0.52 → 1.51, `arr5` 3.92 → 2.21, `arr6` 5.85 → 6.30.  `arr4` pays for
deciding what the arm used to leave alone; `arr5` gains more than it loses.

## 2. The fifth reader: an equality nothing needed

The suite under the knob then failed
`upstream034_generated_model_values::nested_array_enum_witnesses…`: with
`(distinct (h (select a x)) (h (select a y)))` asserted and `x = 3`,
`y = 1` in the model, the two rows printed as different spellings of one
array – `(store ((as const ..) ea) 0 ea)` and `((as const ..) ea)`, the
first a store of `ea` over `ea` – and the net read the `distinct` false.
Before §1 the cell had been answered `unknown` earlier, by the memo; now
it reached the net and the net refused it.

A committed `f(A) ≠ f(B)` says `A ≠ B`: the plain search decides
`(= A B)` in its own descent (a care split, or a free choice), the
conflict `A = B → f(A) = f(B)` teaches it otherwise, and the array
theory's extensionality then turns `A ≠ B` into a differing read.  Under
the arm nothing needs that equality – congruence lives in the e-graph, not
in a clause, and arrays have no trichotomy – so it stays unassigned and the
model builder gives both rows one value.

`check_array_numeric_partition` now asks for the arrangement of every pair
of arguments of distinguished applications the search has not decided: a
live disequality whose classes hold applications of one function, one
argument each (`f(A) ≠ f(B)` is `A ≠ B`; with more, the tuples differ and
no single argument follows – and the reads of the array theory are all
binary), the argument not numeric (the care graph's, by arithmetic value),
not already decided, not apart.  Under the arm only: the plain search
decides these itself.  The first version asked for every argument of every
distinguished application: a flood on the token ring and the array cells
(`1 vs 0`, `"white" vs "black"`, every pair of store chains) that spent the
arrangement rounds and answered `unknown` on tests the arm decided before.

## 3. Two that stay

* **`wisas/xs_30_50`**: `unknown`, *unverified function interpretation*,
  in 47 s (plain: `sat` in 6 s; before §1: `unknown`, *incomplete*, in
  0.6 s).  The repair Ackermannizes two functions (one round, two
  collisions) and then the function certificate fails closed:
  `(format 17)` has no value, because `(= (format 17) percent)` was left
  unassigned.  The certificate declines an obligated application without a
  result on purpose – the test
  `popped_numeric_function_obligations_do_not_poison_the_outer_scope` pins
  it, and it is right: `(= (f 4) 0)` asserted, a model with no `f(4)` prints
  a table that reads the else-value at 4.  A relaxation (skip the
  application, the printed table answers it) made the cell `sat` and that
  test false; reverted.  The honest road is the search deciding the
  applications the goal constrains, which is the same question as §2 for
  results rather than arguments.
* **`lia_branch_lemma_channel_recovers_the_ray_class_instance`**: `unknown`,
  *incomplete* (plain: `sat`, ~12 s).  The arithmetic search abstains; the
  branch channel mints one atom and re-solves, and the second abstention
  carries no branch request.  One knob-on test red, in the other direction
  from before §1, where it passed.

## 4. Gates

* nixie-solver lib and integration: **2 707 with the knob off** (the known
  `bv_odd_width_blast_differential` timeout under the load) and **2 706
  with it on** (the same timeout, §3's ray cell).  nixie-sat 1 159;
  nixie-tla and nixie-tla-check 734.
* Tests: `relevancy_open_ends.rs` `a_watch_moved_onto_a_parked_literal_…
  decides_it` (the two quasigroup cells, knob on; skipped where the corpus
  is absent) and `arguments_of_distinguished_applications_are_arranged`.
  clippy and rustfmt clean.
* The parity harness and the z3 differential, knob off and on: §5.

## 5. The oracle and z3

A load of 30–70 (`outputs/perf-rel5-2026-12-11/`); the knob-off runs are this
branch's gate for the plain search, which §1's table leaves untouched (one
`Option` check where watches are placed).

| run | knob off | knob on |
|---|---|---|
| parity: the 253 cells / the 40 standing cells + the ten the plain search times out on | **0 MISMATCH**, every class as in the standing; one cell differs per cell, `pr.tla` `Exit124` → `Unknown` (still inconclusive: undecided in 300 s instead of killed) | **0 MISMATCH**, every cell as in the previous arm run (`parity-arm.log`) |
| z3 differential, 270 cells, 60 s, models validated | 0 soundness flags, 0 disagreements, 101 `sat` (94 models valid), one verdict change against the `61178ed8` run (`5.smt2` `sat` at 59.1 s → timeout at 60: the limit under the load) | 0 soundness flags, 0 disagreements, 103 `sat` (96 models valid), 101 `unsat`, 37 `unknown`, 29 timeouts; against the previous arm run eight verdict changes: the three quasigroup cells decided, `avg20.i_4` and `5.smt2` recovered to `sat`, `xs_40_50` timeout → `sat`, and two `sat` → `unknown` (`xs-17-09-4-3-5-5`, `xs_25_25`: §3's certificate, on two more wisas cells).  Against the plain search the arm now leaves five cells it decides (`vhard7`, `hash_sat_06_17` to timeouts; the three wisas cells to the certificate) and decides six it does not |

## 6. The third wisas reader, and why it is left open

The certificate's refusals are all one shape: `(select_format k)` without a
value because its three atoms (`(= adr_medlo (select_format k))` and the
two order atoms) were left unassigned.  The honest road is the search
deciding them, and it was built and taken back out: keeping every atom of
every point of an obligated application (58 on `xs_30_50`), re-solving, and
asking again made `xs_25_25` `sat` in 40 s and left the others at 200 s and
more – against the plain search's 0.4–7 s on the same cells.  Under the
arm these cells are slower than the plain search even when it wins: the
atoms it must decide to make the certificate pass are most of the formula's.
A model-level certificate (the printed table answering an unvalued point,
the assertions read under it, as the net reads them for value sorts) would
decide them without the search; that is the next reader, and a study of its
own.
