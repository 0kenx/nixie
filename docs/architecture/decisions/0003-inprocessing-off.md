# 0003 – Inprocessing is off by default

**Date:** 2026-09-07 (recorded 2026-11-28) · **Status:** accepted; the
gating policy is open

## Context

In-processing (vivification, bounded variable elimination, subsumption
rounds inside the search) is the SAT core's largest lever on the
clause-database-heavy tail and its largest hazard on model finding. An
earlier version of the off-default blamed a soundness defect inherited from
upstream v0.3.2; the clause-management fixes of 2026-08 closed it, and
`docs/studies/2026-08-inprocessing-soundness-recheck.md` records 0 verdict
mismatches against a real CaDiCaL on 80 SATCOMP files with in-processing on.
The remaining reason is performance, measured on the 54-file standing
corpus with deterministic counters
(`docs/studies/2026-09-04-inprocessing-standing-corpus.md`): solved-at-cap
50 → 42 under the full bundle, strongly bimodal – the mid-search rounds win
2–6× conflicts-to-verdict on the heavy tail and destroy phase-guided model
finding on 9 satisfiable files.

## Decision

`Config::enable_inprocessing` is `false` in every preset except the CaDiCaL
one (which runs the effort-scheduled bundle). The soundness history stays
written down (`nixie-sat/src/config_presets.rs`) so the off-default is never
cited for the wrong reason.

## Consequences

- A landing that wants the mid-search rounds on by default needs a *gating
  policy* – which instances, by which measured feature – not a flip of the
  default. The pre-search one-shot beyond default ELS+BVE is a measured
  no-op (bit-identical trajectories) and is not the lever.
- SATCOMP-style comparisons state the preset they ran; `--preset cadical`
  is the in-processing configuration.
