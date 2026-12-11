# Handoff – the arm's refusals: a watch that moved, an equality nothing needed, two that stay (issue #157)

**Handoff** – 2026-12-11, night, after
`2026-12-11-relevancy-open-ends.md`. Branch `perf/relevancy-refusals` on
`main` @ `61178ed8`. The study is
[`../studies/2026-12-11-relevancy-refusals.md`](../studies/2026-12-11-relevancy-refusals.md).

## What landed

* **The relevancy memo was dated wrong** (study §1): a deferral of a variable
  was "irrelevant until the epoch changes", and an assignment changes no
  epoch – but a falsified watch of an unsatisfied clause *moves* onto an
  unassigned literal, and that literal is relevant from then on.  The
  quasigroup unit axiom, `(or (= e0 unit) … (= e5 unit))` with three
  disjuncts decided false, left the other three parked; the model gave
  `unit` its own witness and the printed-model net refused the candidate.
  `nixie-sat`'s `WatchLists` dates every watch placement (`TouchTable`,
  under the arm only) and a deferral's stamp reads the two dates of its
  variable's lists.  Three differential cells the plain search decides are
  decided under the arm now (`loops6/iso_icl050`, `loops6/iso_brn056`,
  `qg7/gensys_icl_sk004`).
* **A fifth reader the first fix uncovered** (study §2): a committed
  `f(A) ≠ f(B)` says `A ≠ B`, and under the arm nothing decides `(= A B)`
  – congruence lives in the e-graph, not a clause; arrays have no
  trichotomy.  The model builder gave two rows one value, two spellings of
  the constant array.  `check_array_numeric_partition` asks for the
  arrangement of the arguments of distinguished applications: one argument
  each, not numeric, not decided, not apart, under the arm only.  (A first
  version asked for every argument of every distinguished application: a
  flood on the token ring and the array cells that answered `unknown` where
  the arm had decided.)
* Two that stay (study §3, §6): the three wisas cells (`xs_30_50`,
  `xs_25_25`, `xs-17-09-4-3-5-5`) – *unverified function interpretation*,
  the function certificate declining a point the search left unvalued; and
  the ray-class instance – *incomplete*, an arithmetic abstention with no
  branch request.  The certificate's contract is right (a relaxation that
  made the wisas cells `sat` broke
  `popped_numeric_function_obligations_do_not_poison_the_outer_scope` and
  was reverted); deciding the atoms it needs was built and taken back out –
  40–200 s against the plain search's 0.4–7 s on the same cells.

## Gates

* **nixie-solver lib and integration: 2 707 with the knob off, 2 706 with it
  on** (the `bv_odd_width_blast_differential` timeout under the load; under
  the knob also the ray cell, §3).  nixie-sat 1 159; nixie-tla and
  nixie-tla-check 734.
* `relevancy_open_ends.rs`: `a_watch_moved_onto_a_parked_literal_decides_it`
  (the two quasigroup cells, knob on; skipped where the corpus is absent)
  and `arguments_of_distinguished_applications_are_arranged`.  clippy and
  rustfmt clean.
* **The 253-cell parity, knob off: 0 MISMATCH**, every class as in the
  standing; `pr.tla` `Exit124` → `Unknown`.  Under `--sat-relevancy=2`: the
  forty standing cells and the nine timeout cells (+ `Fix365_ExistsSubset2`),
  0 MISMATCH, every cell as in the previous arm run.
* z3 differential, knob off: 0 soundness flags, 0 disagreements, one verdict
  change at the 60 s limit.  Knob on: 0 soundness flags, 0 disagreements,
  96 models validated; eight verdict changes against the previous arm run –
  five recovered, two `sat` → `unknown` (the wisas certificate), one
  timeout → `sat`.  Against the plain search the arm leaves five cells it
  decides and decides six it does not (study §5).
* The arm's own queries: `arr4` 0.52 → 1.51 s (it decides what it used to
  leave alone), `arr5` 3.92 → 2.21 s, the others level.

## Open, in order

1. **The function certificate on an unvalued point** (study §6): three
   wisas cells under the arm.  The next reader is a model-level one – the
   printed table answering a point, the assertions read under it – not the
   search deciding the atoms (measured slower than the plain search).
2. The ray-class instance under the arm: the arithmetic search abstains with
   no branch request after one minted atom.  One knob-on test red.
3. Whether the arm becomes the default (previous handoff): five cells
   undecided against six decided, plus the parity cells' timeouts.
4. `NIXIE_THEORY_CONFLICT_DUMP` cannot print arrays or sets; the nine
   timeout cells' full-length queries: both as before.

## Tools of the night

* The watch lists at the end of a search are read with a scratch print in
  `search_ext.rs` before `final_check` (codes, values, entries, touches);
  the relevance decision with one in `Solver::relevant` per variable (watch
  lists of both polarities, the DB clauses containing the variable).  Both
  are taken out; the study says what they showed.
* `pkill -f` a pattern that occurs in your own command line kills the shell
  that runs it – twice tonight, once with the test chain in the same
  command.  Kill by pid from `ps`, in a command that names nothing else.
* `git checkout <file>` drops every edit in the file: the arrangement
  function was rewritten from scratch once that way.
* The runs: `outputs/perf-rel5-2026-12-11/` (`nixie-rel5`, `nixie-tla-rel5`,
  the `nixie-tla-arm` wrapper for the harness, both differentials, both
  parities, the suites).
