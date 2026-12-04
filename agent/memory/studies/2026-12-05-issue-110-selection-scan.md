# Study · Issue #110: the Buchberger selection scan's share of the cascade

**Study** – 2026-12-05, on `main` at `68a68db2` (the tree the #125 campaign's
fourth block started from).  Issue #110 asks to index the critical-pair
priorities of `grobner_basis_inner` (`nixie-math/src/ff/grobner.rs`): the
selection loop recomputes the `(degree, DEGREVLEX lcm)` key of every pending
pair at every selection, and charges one budget unit per candidate scanned.
The proposal is a tournament tree over the pair slots with the key computed
once per enqueued pair.  This page records what the scan costs today; the
change is not landed.

## Question

How much of the Gröbner cascade's work – time and charged budget – is the
selection scan, on the shapes the cascade still runs on?

## Method

Two diagnostic counters in `grobner.rs` (`gb_selection_counts`, a
`// stateless:` thread-local pair under `std`): the keys the selection
computed and the selections it made.  `ff_gb_scale_regression::
gb_selection_scan_share_on_dense_quadratics` (an `#[ignore]`d measurement,
run with `-- --ignored --nocapture`) builds dense random quadratic systems
over BN254 (five quadratic terms per equation, a constant) at the budget
the CLI hands the cascade, in a debug build:

| system | outcome | selections | keys computed | keys per selection | share of the budget charged to scans |
|---|---|---:|---:|---:|---:|
| 8 × 8, budget 2²² | budget exhausted, 1.09 s | 459 | 299 258 | 652 | 7.1 % |
| 10 × 10, budget 2²⁴ | budget exhausted, 0.54 s | 506 | 400 651 | 792 | 2.4 % |
| 12 × 12, budget 2²⁶ | budget exhausted, 0.98 s | 607 | 654 081 | 1 078 | 1.0 % |

The boolean-style shapes tried beside them (`xᵢ² = xᵢ` for twelve and
sixteen variables with eight random quadratics) reach no verdict within
budgets of 2²²–2²⁶ in a debug build – minutes either way – and the scan's
share could not be read off them.

The families of `bench/ff` that motivated the issue (the chain 64 × 96
profile that "spent 700 s in scan-side LCM churn" at the September
revision) are decided by the linear path on `main` now: every
`sparse_*`, `chain_*` and `planted_*` goal of the corpus answers `sat` in
at most 0.04 s (release, core 3), the cascade never running.

## Verdict

**Not landed.**  On the shapes where the cascade runs, the scan is 1–7 %
of the charged budget and a comparable share of the time: inside the
neutrality band of `spec/system/measurement.md` §3, and an effect that
small does not justify a new structure in a soundness-critical loop.  The
index would also change the budget's accounting (a charge per selection
instead of per candidate), moving the fallback and `unknown` rates at the
normal budget for a gain the table above bounds at a few per cent.

The counters stay (`nixie_math::ff::grobner::gb_selection_counts`) with
the measurement test, so the question is re-asked at a revision where the
cascade's share grows – a nonlinear corpus that reaches it, or a faster
reduction that makes the scan the larger term.
