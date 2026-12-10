# Study: relevancy in the search – what a satisfiable query over array-valued state spends its time on, and the three things that stand between a study arm and a landing (issues #157, #31)

**Study** – 2026-12-10, after midnight, `main` @ `f8341690`, branch
`perf/sat-relevancy-arm` (the commit `a75e4ebe`). Release binaries built in
the shared `target/`, a machine at a load of 35–70 from another session's
runs; every figure is one run, paired with `main`'s binary in the same
minute. The generated queries are in the scratch directory `/tmp/
nx-session/g/` (`gen.py n [sets] m k`): `f@0` a store chain of `m` zeros,
each step `f@{s+1} = store(f@{s}, i, f@{s}[i] + k)` for one `i` of `m`, as a
disjunction; `F16.tla` the same as a TLA+ module (`f' = [f EXCEPT ![i] = @
+ 1]` under `\E i \in 1..16`, `Inv0 == f[1] >= 0`).

## 1. The symptom

| query | `main` | z3 |
|---|---:|---:|
| one update of sixteen entries | 2.4 s | 42 ms |
| two | 18 s | 44 ms |
| three | 48 s | 57 ms |
| four, five, six | timeouts (120 s) | 70–141 ms |

`F16.tla` never finished `--length=6`; `--length=2` took 14.8 s. The
invariant sweep is over in 45 ms; the deadlock pass's first satisfiable
query is the time. This is the shape of nearly every TLA+ specification –
a function or record updated at one of a set of indices under a
disjunction – so the checker's `--length` is bounded by it on real modules.

## 2. Where the time goes

The decision trace of the one-step query (`NIXIE_TRACE_DECISIONS_FULL=1`,
`RUST_LOG=nixie_sat::decide=debug`, with a legend over the atoms minted
during the search): **989 241 decisions for 3 389 conflicts; 937 478 of the
decisions on strict atoms**, `<` and `>` of trichotomies over lemma-borne
equalities between reads – `select(f@1, j) = select(store(f@0, i, …), j)`
from the congruence lemmas, their `ite` results, the extensionality
witnesses. 1 452 distinct strict atoms, each decided ~645 times. They are
free: their equality's clause is satisfied (the antecedent of its lemma is
false), nothing else constrains them, and VSIDS offers every unassigned
variable. Each decision visits the theories; random orders over
unconstrained terms close cycles; the conflict comes at the final check,
a full descent later.

## 3. The arm (`NIXIE_SAT_RELEVANCY`, off by default)

z3's `th_relevancy`: decide only what an unsatisfied clause names.

* **Relevance.** `Solver::relevant(v)`: a binary implication or a watched
  clause of either of `v`'s literals is unsatisfied. A clause it only
  occurs in has its two watches on unassigned literals while unsatisfied
  (a BCP fixpoint leaves a false watch nowhere), so it is decided through
  them and a watch moves to `v` the moment one is falsified.
* **The trichotomy family.** Without more, a trichotomy clause is an
  unsatisfied clause like any other and keeps its three literals relevant.
  `Solver::note_trichotomy` records an equality's two strict atoms where
  the clause is emitted; those clauses then lend relevance by the
  equality's value alone – the strict atoms once it is false, never the
  equality. This is the half that matters: with the plain clause test the
  decisions stayed on the strict atoms (36 977 for the one-step query);
  with it, 0.19 s.
* **Parking.** An irrelevant variable is parked with its epoch – the
  trail's backtrack count plus the clause database's and the binary
  graph's ever-added counts, each monotone, their sum the date – out of
  the heap until a drained heap rescans the parked and finds a clause of
  one unsatisfied again. Within an epoch an assignment only satisfies
  clauses; a clause is added or a literal unassigned only with a new one.
* **Completion.** `1`: before the theories' final check every unassigned
  variable is assigned its saved phase, one decision level each. `2`: no
  completion; the theories and the model builder read the partial
  assignment. A pure SAT solve completes regardless.

| query | `main` | `1` | `2` |
|---|---:|---:|---:|
| one update | 2.4 s | 2.3–4 s | 0.19 s |
| two | 18–21 s | 15 s | 0.07 s (once `unknown`) |
| three | 48–62 s | 66–72 s | 0.36 s (once `unknown`) |
| four / five / six | timeouts | timeouts | 6.4 s / 4.2 s / 24 s (`unknown` once each) |

`F16.tla` under `2`, with a one-line experiment that reads the knob in the
checker: `--length=3` 63 s → 2.0 s, `6` timeout → 7.9 s, `10` → 82 s, `20`
and `40` still timeouts. (The checker builds its solvers from a typed
configuration and reads no environment; the experiment is not in the tree.)

## 4. The three things found on the way

1. **One level for the whole completion is unsound.** The conflict analyses
   resolve a level down to its one decision literal; a level holding
   several gave a learned clause that was no consequence of the formula,
   and a satisfiable two-step update answered `unsat`. One level each is
   correct – and costs the plain search's price: the completed atoms reach
   the theories and are refused there (28 229 conflicts for the one-step
   update, against 300 without the completion).
2. **A clause's literals are not in the order they were added.** The
   watchers reorder them; the first trichotomy test took the equality's
   position for a mark, missed the clause, and the saved model falsified a
   trichotomy (`solve_with_theory() reported Sat with a model that violates
   ORIGINAL clause`). The family is recognised by its atoms now, in any
   order, and a learned clause that merely holds a noted equality is any
   other clause.
3. **`save_model` writes every unassigned variable as false** (the
   total-model base layer cadical's `External::extend` needs), and the
   solver's readers take that for a decision. Under `2` the one-, three-
   and six-step queries answered `unknown` – *model not certified* – with
   a model that carries the writes of every disjunct: the Boolean pass of
   `build_model`, the array pair separation (`== False`), the renderer's
   class, `[set-model] … (defaulted false)`. The honesty net refuses every
   one (never a wrong `sat`), and that is what keeps `2` a study arm.

## 5. What a landing takes

The readers of a total assignment, asked to see `Undef`: the model saved
with the unassigned variables marked (`save_model`), and each reader either
asking the theory's values for an atom the search left alone, or treating
it as free. About fifty `model_value(` reads in twenty files; the ones on
the array path are `build_model`'s Boolean pass, `array_pair_separation`,
`publish_array_reads`, the set model's atom entries, the renderer's class
values. Then the corpus (`bench_diff.py`, `--validate-models`) under `2`,
and the checker reading the knob through its typed configuration.

## 6. The parity standing, meanwhile

`main` @ `f8341690`, the 253-cell Apalache parity harness at a load of
40–70: **0 MISMATCH** – 116 Agree-Ok, 35 Agree-Violation, 8 stutter, 12
oracle-defect stutter, 9 refused, 11 declined (the same list as on 12-06:
the carried library's four, `Paxos` ×2, `TestBags`, `factorization`,
`FoldSetInInit`, `InfDomFun`, `NeedForTypesWithTypes`), 18 inconclusive
(`Exit124`: `FunExcept1`, `MC_ERC20`, `MC_LamportMutexTyped`, `PizzaOrder`,
`pr`, `Test1182`, `TestReqAckVariants`, `y2k_instance` ×2; `Unknown`:
`Bug1682`, `Consensus_epr`, `FunExcept2`, `mis` ×2, `Repeat`, `SafeMath`
×2, `TestBagsExt`), 44 oracle failures. The `Exit124` cells are the shape
of §1.
