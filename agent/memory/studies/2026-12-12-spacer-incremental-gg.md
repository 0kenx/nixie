# Spacer incremental assumption CDCL(T), CHC preprocessing, and global guidance

> **Study** – dated 2026-12-12; inputs: CHC-COMP 2026 pinned checkout
> `b4fa7a708e58` (`LIA-Lin` 1 406, `LIA` 1 287, `LRA-Lin` 277; 2 970 tasks),
> baseline `05b262dd` (`agent/memory/studies/2026-12-11-spacer-mbp.md`, 30 s)
> and `eldarica-2.3.tsv` (Eldarica 2.3 from `9c3addb`, 30 s).

## Question

How much of the remaining CHC-COMP 2026 gap after `05b262dd` (1 809 / 2 970
solved, with `LRA-Lin` trailing Eldarica 11 vs 20) is closed by:

1. SAT-level assumption solving with theory integration and exact assumption
   UNSAT cores (`nixie-sat::Solver::solve_with_theory_assumptions` and
   `nixie-solver::Solver::check_assuming_with_core`), driving persistent
   per-rule (`RuleSolver`), `Init`, and frame solvers with activation-literal
   monotonic frame gating and UNSAT-core-first MIC;
2. Sound CHC preprocessing (forward reachability + backward COI pruning,
   non-recursive helper predicate inlining, and rule-local DER) plus Bool DER
   in `nixie-core::tactic::mbp` and nested-modulus flattening / 30-bit
   coefficient guard in LIA MBP;
3. Global guidance (CAV 2020 ray convex-hull linear extrapolation and
   pushable single-bound widening), budgeted Houdini `Init`-conjunct seeding,
   equality-to-inequality cube strengthening, lightweight 1-level CTG,
   syntactic/linear lemma subsumption, and independent fresh-solver fixpoint
   verification before declaring `Safe`?

## Method

- Release build (`cargo build --release -p nixie-cli`), run via
  `bench/chc/chc.py run --solver nixie --bin target/release/nixie --timeout 30 --jobs 14`
  per track on a 20-thread host (load average ~40–60).
- Verified with `bench/chc/chc.py compare bench/chc/nixie.tsv bench/chc/eldarica-2.3.tsv`
  and checked pairwise against both `expected.tsv` and the prior `05b262dd`
  `bench/chc/nixie.tsv`.

## Results (30 s per task)

| track (tasks) | Eldarica 2.3 sat / unsat | `05b262dd` sat / unsat | **nixie now sat / unsat** | nixie `unknown` | nixie timeout | wrong / disagree |
|---|---:|---:|---:|---:|---:|---:|
| `LIA-Lin` (1 406) | 451 / 213 (664) | 522 / 369 (891) | **661 / 409 (1 070)** | 2 | 334 | 0 / 0 |
| `LIA` (1 287) | 467 / 284 (751) | 532 / 375 (907) | **713 / 402 (1 115)** | 0 | 172 | 0 / 0 |
| `LRA-Lin` (277) | 16 / 4 (20) | 7 / 4 (11) | **26 / 15 (41)** | 13 | 223 | 0 / 0 |
| **Total (2 970)** | **934 / 501 (1 435)** | **1 061 / 748 (1 809)** | **1 400 / 826 (2 226)** | **15** | **729** | **0 / 0** |

Per-track comparison against `05b262dd` and Eldarica 2.3:

- **`LIA-Lin`**: 1 070 solved (median 0.62 s), +179 net over `05b262dd`
  (+209 gained, −30 lost), +406 (+61.1 %) ahead of Eldarica (491 unique nixie
  solves, 85 unique Eldarica solves, 579 both); unknowns dropped 22 → 2.
- **`LIA`**: 1 115 solved (median 0.14 s, 9.1× faster than `05b262dd`'s
  1.27 s median), +208 net over `05b262dd` (+215 gained, −7 lost), +364
  (+48.5 %) ahead of Eldarica (391 unique nixie solves, 27 unique Eldarica
  solves, 724 both); 0 unknowns.
- **`LRA-Lin`**: 41 solved (median 6.93 s), +30 net over `05b262dd`
  (+31 gained, −1 lost; 3.73× baseline), +21 (2.05×) ahead of Eldarica
  (28 unique nixie solves, 7 unique Eldarica solves, 13 both).
- **Soundness**: 0 contradictions against `expected.tsv`, 0 disagreements
  with Eldarica 2.3 or `05b262dd`, 0 errors.

## Remaining gap

- `LRA-Lin` solves 41 of 277 (vs Z3 Spacer competition 176): large
  `sally-chc-benchmarks` (`approx.*`, `tte_synchro`, `azadmanesh-kieckhafer`)
  still spend >50 % of CPU inside `nixie-theories::arithmetic::simplex::Simplex::pivot`
  on 40+ real variables with dozens of nested `ite`s.
- Remaining `LIA-Lin` / `LIA` timeouts are mostly multi-variable non-shift
  invariants requiring Farkas / Craig interpolation directly from simplex
  conflict proofs or non-linear synthesis invariants.

## Verdict

**Land.** Solved count increases +417 (+23.1 %) over `05b262dd`
(1 809 → 2 226 / 2 970) and surpasses Eldarica 2.3 on every track by +791
overall (+55.1 %) with zero wrong answers, zero errors, and zero disagreements.
