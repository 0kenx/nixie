# Issue #51 – whether the lasso models stuttering: decided, and what it changed

## The question

`--temporal` built its lasso over `Next` with **no stuttering step**, as
Apalache's `LoopEncoder.addLoopLogicToNext` does. In TLA+ a specification
is `Init /\ [][Next]_v`, `[Next]_v` is `Next \/ UNCHANGED v`, and every
behaviour may stutter forever in any state it reaches. So:

* `<>(x = 2)` under `Next == x' = x + 1` from `0` was "no lasso of k step(s)
  or fewer violates" at every `k`, where TLC reports the stuttering
  counterexample;
* the fairness landed for #47 excluded a stutter only when the
  specification spelled it as an explicit action (`x' = x`), and `WF`'s
  ordinary role – ruling out the stutter that keeps an enabled action from
  being taken – could not be played;
* parity with the pinned oracle was kept by this: Apalache's `ManyBoxes`,
  `LongLoops` and `NoLoopsNoProblems` "Liveness" cells pass on a cycle whose
  first state violates the property once stuttering is allowed.

## The decision

**The lasso carries the stuttering step. It is the default.** `--no-stutter`
builds the lasso over `Next` alone, as Apalache does, for a parity run of
the other kind, and every answer it gives says so.

Why the default and not the option:

1. *A wrong bound is the unsound direction.* "No violating lasso within the
   bound" for a property that a stuttering lasso of one step violates is a
   false statement about TLA+'s behaviours – the bounded checker's version
   of a wrong `unsat`. The project's rule is to decline rather than
   approximate; here the exact construction is one disjunct, so there was
   nothing to decline.
2. *`WF` exists for this.* #47 assumed fairness on the lasso so that a
   liveness property under `WF_vars(Next)` could be checked; with no
   stuttering step in the lasso the assumption had nothing to rule out and
   the acceptance scenarios had to spell a stutter as an explicit action.
   With the step, a loop that stutters in a state where the action is
   enabled is unfair by the ordinary definition, and #47's examination rules
   it out unchanged.
3. *Apalache is the oracle, not scripture* (the tracking issue's ground
   rule). The cells that flip are the oracle's defect, with reproducers in
   the parity harness's known-defects list, as the tableau defect's are.

What it costs: the meaning of every existing `--temporal` answer without a
fairness assumption. A liveness property that an `<>` leads is now refuted
one step into the first state that falsifies its operand, as in TLC – and
the counterexample line says that the loop stutters, which is the hint that
a fairness assumption is the usual fix.

## What was built

* [`nixie_tla_syntax::SafetyForm::subscript`]: the `v` of the `[][Next]_v`
  conjunct, kept beside the action for a liveness check. A bounded safety
  check still does not read it (the module's argument: a stuttering step
  adds no state).
* [`nixie_tla_check::temporal::Stuttering`]: `Allowed` (the default) or
  `Excluded` (`--no-stutter`). `temporal::encode` takes the stuttering step
  as a kernel equality and conjoins `Next \/ unchanged` as the rewritten
  transition relation. Everything else is as it was: `__InLoop` may turn
  true on a stuttering step, the tableau reads it, a fairness accumulator is
  not set by it (`<A>_v` requires `v` to change), the loop closes on the
  **whole** state.
* [`Bmc::prepare_temporal_spec`]'s `SpecRoles::subscript`: a
  `SPECIFICATION`'s subscript is lowered where the formula was written;
  under `INIT`/`NEXT` the stuttering step leaves **every** state variable of
  every loaded module unchanged, which is TLC's reading of the two-name form.
  A primed subscript (`[Next]_x'`, not a TLA+ formula) is declined by level
  when a caller hands one to the checker directly; through a configuration
  `safety_form` already declines it.
* [`Bmc::loop_stutters`]: how many of the loop's steps (the closing one
  included) leave every specification variable unchanged. The counterexample
  line carries `; the loop stutters` when any does, and the outcome and
  bound lines under `--no-stutter` name the semantics they are about.
* The parity harness: `OracleDefect-Stuttering` (oracle `NoError`, Nixie
  `Error` on a replayed stuttering lasso) and `Agree-Violation-Stuttering`
  (both `Error`, Nixie's replayed lasso stutters; its length is not
  comparable), apart from `MISMATCH`. Reproducers in its methodology.

## Soundness

* **The stuttering step is the specification's.** `[Next]_v` stutters on
  `v`, not on the whole state: under a `SPECIFICATION` whose subscript names
  some of the variables, a step that keeps those and moves another is a step
  of the specification, and the lasso has it (`the_stuttering_step_leaves_
  the_subscript_unchanged_and_nothing_else`). Building the disjunct over
  every variable would have been an under-approximation – the direction that
  hides counterexamples.
* **Replay unchanged.** A stuttering lasso is replayed by the evaluator step
  by step like any other, with the rewritten `Next` and the loop close
  re-evaluated on the last state; the ITF `loop` field is read off
  `__InLoop` as before. Every `Error` in the parity table below was
  replayed.
* **Fairness unchanged.** `taken` is the evaluator's on each cycle step and
  `ENABLED` the solver's on each cycle state (#47); a stuttering step never
  passes `<A>_v`, so a stuttering loop at a state where `A` is enabled is
  `WF`-unfair, and one where it is not enabled is fair – which is exactly
  TLA+'s `WF`.
* **Mixed loops.** A loop that mixes stuttering and moving steps is never
  the shortest violation of a property over **state** predicates: deleting a
  stuttering step from a closed walk leaves a closed walk over the same
  states, and a property built from `[]`/`<>` over state predicates cannot
  tell the two apart (its truth on an ultimately periodic word depends on
  the suffix of the period at each position, which duplication of a state
  leaves unchanged). With **action** leaves under a temporal operator it
  can be told apart (`[]<>(x' # x)`), and then the lasso is found like any
  other. What the stuttering step adds is the loop that stutters *entirely*.

## Measured

The 26 `--temporal` cells of Apalache's suite, pinned 0.63.0, cached
oracle, release binary, 2026-11-28:

| class | stuttering (default) | `--no-stutter` |
|---|---:|---:|
| Agree-Ok | 5 | 14 |
| Agree-Violation | 2 | 5 |
| Agree-Violation-Shorter | 0 | 5 |
| Agree-Violation-Stuttering | 8 | 0 |
| OracleDefect-Stuttering | 11 | 0 |
| Inconclusive | 0 | 2 |
| **MISMATCH** | **0** | **0** |

* **The oracle's `NoError` on 11 cells is TLA+'s `Error`, and each is the
  one-step stuttering lasso**: `LongPrefix`, `LongLoops`, `ManyBoxes`,
  `ManyDiamonds`, `DiamondBox`, `BoxDiamond`, `NestedTemporalInBool`,
  `TemporalPropsOverActions`, `LetIn` (their `Liveness` cells) and
  `NoLoopsNoProblems` (both cells). `NoLoopsNoProblems`'s `FalseLiveness`
  is the one that is violated without stuttering too: `x` grows past 52 in
  four steps and `y` never passes 100 – a behaviour the oracle cannot close
  into a lasso at all ("the system does not have loops"), found here as
  four steps and a stutter.
* **Two `Inconclusive` cells are decided** (the `Range`-over-`Int` family
  #29 recorded as its remaining four): the stuttering counterexample is
  one step, and the query that timed out is never asked.
* Under `--no-stutter` the encoding is byte-identical to the one the
  2026-11-27 standing was measured with.

## Gates

* `nixie-tla-check::stuttering` (11 tests), `fairness` (8, one now pinned
  under both readings), `temporal_props`, `frames`' lasso tests and
  `cli` under `Stuttering::Excluded` where the oracle is cited, and the
  TLA+ reading in the new file; 736 tests over the three TLA crates: 734
  pass, the pre-existing `bmc::a_pluscal_bound_the_spec_cannot_exceed_holds`
  timeout (unchanged on `main` before this change).
* Workspace clippy, rustfmt and rustdoc on the three crates.

[`nixie_tla_syntax::SafetyForm::subscript`]: ../../nixie-tla-syntax/src/behavior.rs
[`nixie_tla_check::temporal::Stuttering`]: ../../nixie-tla-check/src/temporal.rs
[`Bmc::prepare_temporal_spec`]: ../../nixie-tla-check/src/bmc.rs
[`Bmc::loop_stutters`]: ../../nixie-tla-check/src/bmc.rs
