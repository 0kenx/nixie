# Handoff – issue #120: the table's bounds

**Handoff** – 2026-12-02, on `main` after `8376bf0d` (the session started
there). Issue #120 asked for a fix – and the measurement of the two
candidate fixes it names – for an equality-`ite` lookup table read at a
constant being refuted one row per full re-descent of the vocabulary
(50 656 decisions at 40 rows, 158 276 at 80, 817 736 at 160; z3 none), which
turned #82's quantified points at n ≥ 80 into `unknown` under the
publication certificate's 100 000-decision budget.  The measurements are in
the study `2026-12-02-issue-120-table-bounds.md`; this page says what
landed, where the issue's acceptance stands, and what the next session
should read first.

## What landed

| commit | what |
|---|---|
| (this) | `theory_manager/pin_propagation.rs`: the `(= r v)` atoms of a flattened equality-`ite` table's result `r` are indexed under `r` and decided by the tracker's single-atom bounds on `r` – `v` outside `[lower, upper]` a propagated `¬(= r v)`, `r` pinned at `v` a propagated `(= r v)`, the bounding atoms the reason; the witnesses' channel of #50 unchanged beside it.  `nixie-solver/tests/ite_table_bounds.rs` pins the reproducer (refuted at the root under a one-decision limit, at 40 / 80 / 160 rows), the satisfiable siblings, a bound established by a decision, and #82's points at 80 / 160 / 320 (`sat`, was `unknown`) |

## Where the issue's acceptance stands

| the issue | state |
|---|---|
| the reproducer answers without the quadratic re-descent | **met**: 0 decisions, one level-0 conflict, propagations linear in the rows (27 / 57 / 117 / 197 / 357 at 10 / 20 / 40 / 80 / 160) |
| #82's points at n ≥ 80 publish `sat` | **met** at 80 / 160 / 320 (0.04 s / 0.10 s / 0.24 s; was `unknown` at 0.43 s / 0.30 s / 0.53 s) |
| the two candidate fixes measured separately on the 276-cell sample and the probe cells | the equality propagation **was**, at two scopes (below); the table encoding was **not built** – the propagation at the table's result is the theory-level form of the same idea and left the encoding untouched |

## The scope decision, in one paragraph

The propagation was built over every numeric term's `(= x c)` atoms first.
On QF_UFIDL each propagated disequality activates its trichotomy clause,
and the strict atoms decided from it re-run the Dutertre channel:
`vlsat3_f30` at a fixed 3 000-conflict budget cost 6.7× the instructions
(4.6× with the Dutertre derive skipped after a negative equality, a change
measured bit-identical on the base and not landed), `c7_i` 2.1 s → 11.8 s.
And `a_join_over_a_singleton_operand_keeps_its_witness` answers `unknown`
or `sat` with the trajectory: the set reduction admits candidates its
synthesis declines, and a propagation anywhere moves the search between
finding one and not.  So the scope is the `ite-table` result: the issue's
shape, inert on every cell without it (265-cell sample: 0 mismatches,
instruction geomeans 0.9999–1.0026 per logic; probe cells: 24 of 25
counter-identical, geomean 1.0017; differential identical to the base on
all 270 cells; parity 176/177 with 0 disagreements; perf gate 1.000 /
1.000 / 0.98 PASS).

## Gates at this commit

* `just verify` green (build, clippy with warnings denied, rustfmt,
  rustdoc, the ten gates, the `no_std` configuration and smoke run, both
  wasm profiles, `member-check`).
* `just test`: 11 742 of 11 746 – the four load timeouts the #96 handoff
  records (`order_network_random_differential`,
  `odd_width_identity_pairs_hold`, `memory_alias_shape_converges`,
  `memory_alias_shape_with_guard_clauses_both_polarities`), none in a
  path this change touches; `just test-doc` 116 pass, 30 ignored.
* The three new pins fail on the tree without the fix (`unknown` at the
  one-decision limit; the points `unknown`).
* The perf gate ran against a release binary of `8376bf0d` built before the
  change; the pinned `BASELINE` is still the September commit the #96
  handoff says wants re-pinning.

## The next seams

1. **The Dutertre channel's per-assertion cost** (`derive_arith_bound_
   propagations`: a worklist scan and a tableau tightening after every
   arithmetic assertion, including the negative equalities that change no
   arithmetic state – 5 % of `vlsat3_f30` for nothing).  Skipping it there
   was bit-identical on the two cells measured; with that cost paid, the
   general two-sided equality propagation is one predicate away
   (`TheoryManager::propagates_equality_atoms_of`), and its next obstacle
   is the next item.
2. **The set reductions' admitted candidates**: a join middle the
   cardinality is blind to lets the search reach an assignment the model
   synthesis then declines (`set_theory/mod.rs`, "the join's derived
   elements, BEFORE cardinality").  Every trajectory perturbation near that
   family is a coin flip on `a_join_over_a_singleton_operand_keeps_its_
   witness`; closing the admission (not the propagation) is the fix.
3. The order atoms of a table's result (`(<= r v)`, `(>= r v)`, the
   trichotomy of `(= q kᵢ)`) are still the search's once the rows are
   refuted; the witnesses' `PinAtom::Order` channel decides the same
   shapes from the same bounds and could be widened to the table's result
   the same way, measured on the cells that carry tables (`dlx-pc`).

## Artifacts

* None kept: the binaries, the sample, the differential, the profiles and
  the fuzz runs were under `/tmp/i120`; `precompile/` is as the session
  found it; `fuzz/target` is gitignored and was removed after the smoke.
