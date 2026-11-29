# 0027 – The model pipeline is named once, and a stage has one module

**Date:** 2026-11-29 · **Status:** accepted · **Extends:** [0006](0006-theory-seam.md)

## Context

A `sat` answer is only as good as the model behind it, and the model was
built in pieces no module owned: a model type in the term language, two
modules called builder and two called completion in the orchestrator (one
pair a "phase 2 enhancement" no path reached), an evaluator, five layers
that each vouch for the candidate under different notions of "done", and a
renderer. Decision 0006 named theory combination as the tested code in
`TheoryManager` because that is where it was written; model construction
had no such statement, and a theory that needed to publish a value touched
five places in two crates. The regression record agreed on where the risk
was: the model regression files are the largest family in the orchestrator.

## Decision

1. **The pipeline is named once**, in the solver page: candidate →
   completion → evaluation → certification → publication. Each stage has
   one owner module: `solver::model_builder` chooses the values the
   theories provide, `mbqi::model_completion` fills the unassigned
   constants, `solver::model_eval` evaluates a term under a candidate, the
   certification layers (`solver::certification`,
   `solver::array_completion_certify`, `mbqi::model_certify`,
   `mbqi::model_checker`, with the theory plug-ins of
   `nixie_theories::checking`) prove the candidate satisfies the
   assertions, and `context::model_fmt` prints it.
2. **A stage's name belongs to one module.** A second builder or a second
   completion under the stage's name is deleted with its tests, not kept
   as capability; the orchestrator's unused `model::{builder, completion,
   minimizer}` is the first to go (ADR 0023's rule).
3. **The certification layers are one checker's strategies.** They share
   one contract – a candidate is published only when every active
   assertion is decided true under it, and otherwise the verdict is
   `unknown` – and the layers are recorded as the strategies of that one
   checker; merging them behind one entry point is the open step this
   decision names, to be taken with the per-theory values moving behind
   the theory boundary.

## Consequences

- A reader of the solver page finds the five stages and their modules; a
  change to what a candidate contains knows which layer checks it.
- A theory that publishes a value touches the candidate, the completion and
  one certification strategy – three places, down from five – until the
  third rule's step is taken.
- The model regression files run unchanged: the deletion removed a module
  nothing called.
