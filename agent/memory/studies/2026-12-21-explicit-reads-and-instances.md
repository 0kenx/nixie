# The explicit engine on the `mitos` corpus: what a checked predicate reads, and what an instance binds

> **Study** – dated 2026-12-21; `main` at `96c78034` is the base. The
> corpus is `sig-id/mitos` at `a606930f1` (the branch of its #1885, which
> replaces TLC with nixie-tla 0.4.1 in its `tla`, `tla-sanity` and
> `fsm-model` recipes); every run is `nixie-tla check --engine=explicit`,
> a debug build of the fix on 2 to 8 threads. Three wrong answers and
> four refusals are found, each fixed and pinned; the measurements are these.

## Question

#1885's author ran nixie-tla 0.4.1 over every model of the corpus: 459 of
482 configurations through lowering, `Init` and the first 300 states, and
three models refused – `Product` (9 configurations: a conjunction of
instanced `[][…]._vars` properties "has no kernel form"), `Hosted` (7:
`Runs == I!Runs` meets `<>`), `BuiltServices` (7: `RestartIsOwed =>
WF_vars(Restart)` "cannot be checked as written"). And one mutant of
`BuiltWatches` that TLC fails passed: the checker "can miss invariant
violations". What in nixie is each of these, and what else is behind them?

## Method

- **The configurations.** Each model's own `.cfg` and every
  `<Model>.<name>.check.cfg`, as `just test tla` runs them: the constants
  through the file, the properties through `PROPERTIES`, the library
  through `NIXIE_TLA_LIB` (`scripts/formal/tla-library`).
- **Front end only, every configuration.** All 535 configurations of
  `spec/formal` with `--max-states=300`: a run that ends in `NoError` or
  in the budget's `Unknown` passed; anything else is a failure.
- **The three models, whole.** `Product` (9), `Hosted` (7),
  `BuiltServices` (7), to the end of their state spaces, with their
  properties and invariants.
- **The sanity of a model.** `just test tla-sanity <Model>` as the recipe
  writes it: every mutant must fail the invariant or property its first
  line names, and every `Reach_*` invariant must be reached in the model's
  own configuration or one of its others. Run on `BuiltWatches` (19
  mutants, 14 goals), `BuiltServices` (19, 17), `Hosted` (5, 6), `Mutexes`,
  `Rings`, `Tokens`, and `Product` (42, 41).
- **The box.** 20 cores at a load of 60 to 100 from other sessions
  throughout; the times are what that box gave, not a measure of the
  engine.

## What was wrong

| | Site | Defect | Seen as |
|---|---|---|---|
| 1 | `explicit/actions.rs`, `reads_of` | a checked predicate's read set left out its **monotone** reads: `\A t \in died : t \in told` reads `told` only as "holds its members", which conflicts with no addition – right for one action against another, wrong for a verdict kept by the predicate's values, since a removal from `told` turns it false | **a false proof**: `counted` going `{1} → {}` with the invariant `\A s \in {1} : s \in counted` evaluated once and kept, `NoError` where TLC reports the violation; and under `--reduce`, the addition to a set the invariant is a subset of was **invisible**, sat in a proper ample set alone, and the violating state was never reached (R11) |
| 2 | `lower/frames.rs`, `Frame::PushInstanceCtx` | a member **with arguments** through a substituting instance took the substitution values off the value stack as the arguments and the arguments as the first names' values: each name got the value pushed before its own, shifted by the arity | **a false proof or a false violation, per specification**: `I!F(1)` through `I == INSTANCE M WITH c <- 5`, `F(t) == v * c + t`, steps `v + 2` for `v * 2 + 1`; `Hosted`'s `I!Live(0)` read the kernel's record `k` as the integer pinned for `Faults` (R12). `instance_members_may_take_arguments` could not see it: `Add(a) == a + c` gives the same sum either way |
| 3 | `nixie-tla-syntax/behavior.rs`, `Walk::fold` | a guard of the specification's fairness was folded from the **declared constants alone**: a definition standing for one (`RestartIsOwed == Returns`) did not fold, and the conjunct was refused. Folded through the definition but not through the configuration's `x <- Def` replacement, it was read as the module's own `Returns` while the lowering had `Mut_NoRestart`: the guarded fairness was **assumed** where the specification had none | a refusal (exit 75) on `BuiltServices`; then, in this session, **a false proof** of `EveryTriggerAnswered` on the `NoRestart` mutant – found by the sanity run before the change landed, fixed with it (R13) |
| 4 | `nixie-tla-syntax/behavior.rs` again, `mentions_name` in `lower.rs` | a definition whose body calls **another module's** operator of the same name through an instance was counted as self-referential: `HoldReq(l) == Drives(l) /\ ExOnly(P!HoldReq(l))` | `Hosted`: marked recursive, called under `with_recursive_calls` instead of inlined, and its action-level body read as a guard: `undecided`, "reads `flight'` before the action assigns it" |
| 5 | `lower/temporal.rs`, `temporal_walk` | a temporal property's member **through an instance** (`I!Runs`) was not temporal to the walk: the level report of the instantiating module cannot resolve `I!Runs` and reads `Runs` as constant-level, and the ordinary lowering met the `[]`/`<>` | the refusals of `Hosted` (7 configurations, `<>`) and `Product` (9, a conjunction of instanced `[][…]_vars`: "a subscripted action has no kernel form") |
| 6 | `bmc.rs`, `all_state_variables` | the state variables were every `VARIABLE` **every module of the spec** declares, an instantiated module's included – though every one of those is substituted, and none is ever free | `Product`'s and `Hosted`'s `Init` "does not determine `able'`/`fresh'`": a variable no action assigns, because it is not one of the state |
| 7 | `explicit/search.rs`, `enabled_oracle` | `ENABLED A` required the witness to assign **every** variable, as `Next` must | `Product`'s `HubIsNeverRefused`: `ENABLED K!Spawn` of the hub's action on its own, `undecided` with `b_got'` undetermined at the initial state |

Defects 1, 2 and 3 are wrong answers; the rest are refusals of correct
specifications. Each is fixed, and each has a pin that fails without it.

## What each fix is

1. **`reads_of` keeps the monotone reads.** For a checked predicate – an
   invariant, a `[]P` conjunct, a step conjunct – a monotone read is a read:
   the memo is keyed by it, and an action that writes the set is visible to
   the reduction. The footprint's monotone reading stays where it was made
   for: one action against another.
2. **The substitutions come off the stack first, then the arguments.** The
   frames expand the arguments below the substitution values, so the last
   name takes the first value off, and the last parameter the next. An
   operator parameter's argument comes off to keep the stack and binds
   nothing, as before.
3. **A guard is folded through the configuration's replacements first**, a
   declared constant next, a zero-argument definition last
   (`safety_form_configured`); the chain of definitions is capped
   (`MAX_GUARD_DEFINITIONS`). `nixie-tla` and the tests resolve a
   replacement to the definition it names, where it is written.
4. **A qualified name is not a recursion** (`mentions_name`).
5. **A temporal member of a named instance is walked through the instance**
   (`Lowerer::temporal_member`): the instance's context pushed as the frame
   machine pushes it, the body walked with the module's own level report
   (`Lowerer::with_levels` gives the walk the specification's reports; a
   module it does not hold is checked on its own), and a bare name inside
   the body the instantiated module's own definition before the root's.
6. **The state variables are the root's `EXTENDS` closure** (`extends_closure`).
7. **`Gen::for_enabled`**: a witness need not be complete.

A refusal names what it read, too: `the conjunct `HoldReq` reads `flight'`
before the action assigns it` (`nixie_tla::describe`), where it named the
first variable the action left.

## What was measured

**The corpus, front end only:** 535 of 535 configurations pass (`NoError`
or the budget's `Unknown`); before, 23 were refused.

**The three models, whole** (states; seconds on the threads named; every
property proved):

| Model | Configurations | States | Time |
|---|---|---|---|
| `BuiltServices` | 7 | 7,416 to 295,710 | 1.6 s to 32 s on 4 |
| `Hosted` | 7 | 64,514 to 380,086 | 26 s to 106 s on 4 |
| `Product` | 9 | 5,310 to 1,174,290 | 68 s on 8 to 377 s on 4 |

`Product`'s own configuration is 680,175 states, depth 27, 3.7 M generated.

**The sanity of a model:** every mutant fails as it must and every goal is
reached for `BuiltWatches` (19, 14), `BuiltServices` (19, 17), `Hosted`
(5, 6), `Mutexes` (13, 12), `Rings` (2, 4) and `Tokens` (5, 4);
`Product`'s 42 mutants all fail as they must, and 25 of its 41 goals were
reached when the harness under them was cut (the rest are the open end
below). `BuiltWatches` is #1885's "fails one mutant": it was defect 1.

**No model value, no coverage report.** `--dump` writes a model value as
the string `ModelValue_<name>` where TLC writes the bare name; no compared
configuration uses one. There is no coverage report. Both are left.

## Verdict

The three wrong answers are rows R11, R12 and R13 of
[the soundness record](../soundness-record.md); the refusals are declined
specifications that now check. What is left:

- **`Product`'s `Reach_*` goals**: 16 of the 41 are not reached yet, each
  a full run of a configuration of 5,000 to 1.2 M states, under the load
  of the day (`Reach_RecordOfTwoSteps`, `Reach_KilledUnderTheMutex`,
  `Reach_ZombieUnderAHoldThatDied`, `Reach_ZombieKeepsWhileOneWaits`,
  `Reach_RivalToldTheOwnerDied`, `Reach_WokenForTheEnd`,
  `Reach_HeldSleeperHasMail`, `Reach_ZombieClosedItsIn`,
  `Reach_ZombiePinsItsSpace`, `Reach_DiesOutsideWithTwo`,
  `Reach_MadeElsewhere`, `Reach_TrapOutlivesItsThread`,
  `Reach_TrapEndsWithItsTask`, `Reach_ZombieHasAnOpenTrap`,
  `Reach_EveryPartMoved`, `Reach_ZombieHoldsAnEntry`).
- **A model value in `--dump`**, and a coverage report (above).
- **A member with arguments that is temporal-level** (`I!Liveness(t) == [](…)`):
  still a leaf, as an unqualified parameterised temporal operator is.
- **Higher-order parameters through an instance** bind nothing, as at the
  root; the opaque reference comes off the stack now, and the body's
  application of it is refused by name.
