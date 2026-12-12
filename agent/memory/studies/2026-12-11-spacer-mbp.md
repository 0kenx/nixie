# Spacer MBP (Loos–Weispfenning + Cooper) and multi-predicate / nonlinear CHC solving

> **Study** – dated 2026-12-11; inputs: CHC-COMP 2026 pinned checkout
> `b4fa7a708e58` (`LIA-Lin` 1 406, `LIA` 1 287, `LRA-Lin` 277; 2 970 tasks),
> baseline `eldarica-2.3.tsv` (Eldarica 2.3 from `9c3addb`, 30 s) and
> PR #209 point-cube baseline (`706e5409`, 30 s).

## Question

How much of the CHC-COMP 2026 gap reported on `706e5409` (209 / 2 970 solved,
2 283 refused, 272 `LRA-Lin` timeouts) is closed by:

1. model-guided Loos–Weispfenning (LRA), Cooper / Omega dark shadow (LIA),
   and Boolean implicant / `ite` projection in `nixie-core::tactic::mbp`
   (issue #207),
2. routing `nixie-spacer` through `MbpEngine` with rule normalization
   (auxiliary variables in init/query, non-variable/repeated predicate args),
   and
3. multi-predicate linear and non-linear (reach-fact + frame) PDR solving
   plus 0-arity predicate parsing in `ChcCompParser`?

## Method

- Release build (`cargo build --release -p nixie-cli`), run via
  `bench/chc/chc.py run --solver nixie --bin target/release/nixie --timeout 30 --jobs 14`
  on a 20-thread host (load average ~30–40).
- Verified with `bench/chc/chc.py compare bench/chc/nixie.tsv bench/chc/eldarica-2.3.tsv`
  against all competition verdicts in `bench/chc/expected.tsv` and pairwise
  against `bench/chc/eldarica-2.3.tsv`.

## Results (30 s per task)

| track (tasks) | PR #209 (`706e5409`) sat / unsat | Eldarica 2.3 sat / unsat | nixie + MBP/Spacer sat / unsat | nixie `unknown` | nixie timeout | wrong / disagree |
|---|---:|---:|---:|---:|---:|---:|
| `LIA-Lin` (1 406) | 193 / 16 (209) | 451 / 213 (664) | **522 / 369 (891)** | 22 | 493 | 0 / 0 |
| `LIA` (1 287) | 0 / 0 (0) | 467 / 284 (751) | **532 / 375 (907)** | 1 | 379 | 0 / 0 |
| `LRA-Lin` (277) | 0 / 0 (0) | 16 / 4 (20) | **7 / 4 (11)** | 7 | 259 | 0 / 0 |
| **Total (2 970)** | **193 / 16 (209)** | **934 / 501 (1 435)** | **1 061 / 748 (1 809)** | **30** | **1 131** | **0 / 0** |

Per-track comparison against Eldarica 2.3 and PR #209:

- **`LIA-Lin`**: 891 solved (median 0.49 s), +687 gained over `706e5409`
  (5 lost near the 30 s boundary), +227 ahead of Eldarica (423 unique nixie
  solves, 196 unique Eldarica solves, 468 both).
- **`LIA`**: 907 solved (median 1.27 s), +907 over `706e5409` (previously
  100 % refused), +156 ahead of Eldarica (253 unique nixie solves, 97 unique
  Eldarica solves, 654 both).
- **`LRA-Lin`**: 11 solved (median 2.32 s), +11 over `706e5409` (2 unique
  nixie solves, 11 unique Eldarica solves, 9 both; matches all 4 of
  Eldarica's `unsat` solves).
- **Soundness**: 0 contradictions against `expected.tsv` (both validated and
  unchecked majority verdicts), 0 disagreements with Eldarica 2.3, 0 errors.

## Remaining gap

- `LRA-Lin` solves 11 of 277 (vs Eldarica's 20): many `sally-chc-benchmarks`
  have 30–50 Real/Bool state variables and large disjunctive transition
  relations where per-query `nixie-solver` LRA latency dominates, and 7 tasks
  hit `nixie-solver`'s strict-real model-verification `Unknown`.
- 22 `LIA-Lin` tasks return `unknown` (mostly multi-phase `mod`/`div` loops
  whose iterated projection modulus exceeds the 256-bit guard or hits
  `nixie-solver` `Unknown`).

## Verdict

**Land.** Solved count increases 8.66× over the point-cube baseline
(209 → 1 809 / 2 970) and surpasses Eldarica 2.3 by +374 tasks (+26.1 %)
with zero wrong answers, zero errors, and zero disagreements.
