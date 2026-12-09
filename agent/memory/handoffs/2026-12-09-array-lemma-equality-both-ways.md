# Handoff – the two differential cells `3bc51c12` lost, and what is next

**Handoff** – 2026-12-09, night, after `2026-12-09-issue-157-walk-cost.md`.
Branch `fix/array-lemma-equality-both-ways`, on `main` @ `e2616acb`. The
study is
[`../studies/2026-12-09-array-lemma-equality-both-ways.md`](../studies/2026-12-09-array-lemma-equality-both-ways.md).

## What landed

The finite-disjunction extensionality clause and the adjacent-swap clause
each introduce an array equality `(= a b)` the core may decide TRUE for
free; a true array equality is a congruence merge the lazy theory may have
no read to refute. Both clauses state their reverse now, **on demand** – in
a round whose candidate decides the equality TRUE. The `swap` cell
`swap_invalid_t3_pp_sf_ai_00003_007` and the Automizer cells
`avg20_true-unreach-call.i_2`/`.i_3` answer `sat` again; cells that never
make the merge are as before (`cs_dekker` 49.7 → 41.1 s, `floppy2_..c_7`
3.2 → 2.6 s, one run each at load 55–70).

Tests: `nixie-solver/tests/array_lemma_equality_both_ways.rs` (the reduced
shape, `unknown` without the fix; the `swap` cell; the `avg20` cell).

## Left as it is

* A TRUE `(= S1 S2)` the store-congruence instance introduces
  (`(= b1 b2) ∧ (= i1 i2) ∧ (= v1 v2) → (= S1 S2)`) is still free when a
  premise fails. A reverse exists only with reads (`S1 = S2 ∧ i1 = i2 →
  v1 = v2` is valid; `S1 = S2 → b1 = b2` is not). No cell of the sample
  showed it.
* `MAX_REVERSE_COINCIDENCES = 16`: a one-sided index is compared with every
  index of the other chain; a larger coincidence list leaves that
  condition's reverse out.

## Open threads, in the order the earlier handoffs leave them

1. #157's last line (the walk's per-atom cost at a cold check) – solver
   side; see the walk study.
2. The general path's satisfiable queries over sets and functions (A4 of
   the row-driven propagation arm, or theory relevancy) – not started.
3. A full 253-cell parity on a quiet machine: every run this evening was at
   load 40–70; verdicts 0 MISMATCH, times not comparable.
4. #20's decline list, #30's Quint front end, #31 tracking.
5. The other session's: #203 (cardinality scaling), #197–#199 (sets and
   strings), worktree `nixie-wt-203`.

## For whoever runs gates next

* `cargo` on this box is a slot scheduler (`/media/data/proj/mitos/scripts/
  cargo-slot/cargo`); builds queue behind other projects' builds.
* Do not `pkill -f` a pattern that appears in your own command line – it
  kills the shell running it (twice this evening). Use a pid file.
* The differential's 60 s timeout is not meaningful above a load of about
  40: `gryzzles.39.lp` is `sat` in 80–87 s on both binaries.
