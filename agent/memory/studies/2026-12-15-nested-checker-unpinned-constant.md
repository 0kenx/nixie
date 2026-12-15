# The nested checker's "no relevant falsifier" is an unpinned constant

> **Study** – dated 2026-12-15; issue #168's diagnosis corrected by
> measurement.  Nothing behavioural landed: the fix the issue proposes was
> built, gated and measured inert on every cell it names, and withdrawn.

## Question

One universal over twelve Booleans, `(=> (and (not x1) … (not x12)) c)`,
stays `unknown`; z3 answers `sat`.  The issue reads it as the nested
checker discarding the falsifier its own auxiliary solve found – it
re-enumerates an odometer capped at 256 combinations to find the point
again, and 4,096 corners are too many – and proposes reading the bound
variables' values from the auxiliary model.  Does that close the
reproducer and the six `UF/wintersteiger` cells?

## What the trace says

Instrumented at the mining gate, one round of the reproducer:

| point | body after substitution | completed evaluation |
|---|---|---|
| the odometer's only sample, all `true` | `true` | `true` |
| the auxiliary solve's point, all `false` | `c` | `c` |

The auxiliary solve answers `Sat` with every Skolem `false` – and that
answer is not a falsifier of the model.  `c` occurs nowhere but under the
quantifier, so it never enters the SAT core and the completed model holds
no value for it; `CompletionEval` keeps an unpinned free constant "as
itself (its own representative in the nested goal)", so the refutation
goal `¬body[sk]` is satisfiable by *choosing* `c := false*.  The point is
then put through the completion evaluation, which reads the body as `c`
and refuses it.  Two facts follow: the odometer's cap is not what loses
this falsifier (the odometer has one Boolean sample, `true`, because the
model distinguishes no other value), and no reading of the auxiliary
model's Skolems can recover a point whose falsity lives in a symbol the
model has not pinned.

The positive cube, `(=> (and x1 … x12) c)`, is `sat` in one round on
`main`: its enumerative sample point (all `true`) makes the antecedent
hold, the instance `c` enters the SAT core, the next model pins `c`, and
the quantifier is certified by evaluation.  The negative cube's only sample
point makes the antecedent false, so nothing ever pins `c`.  With two
Booleans the goal is `sat` before MBQI runs.

## What was built, and measured

`aux_refute` returned its point (each Skolem's value in the auxiliary
model, when it reports one for every Skolem), and the `Sat` arm tried that
point through the same `mine_at` gate the odometer points go through – on
the decline path only, so the change is inert wherever mining already
succeeds.  Sound by the gate: a point the completion does not read `false`
at is no falsifier, whatever the auxiliary solve said.

| cells | base | with the point |
|---|---|---|
| the twelve-Boolean cube | `unknown`, 14 rounds | `unknown`, 14 rounds |
| `UF/wintersteiger/fmsd13/fixpoint/*` (10) | `sat` 2, `unknown` 8 | `sat` 2, `unknown` 8 |

z3: `sat` on all ten.  Withdrawn.

The wintersteiger cells are a second shape: one universal over fourteen
Booleans whose body is built from uninterpreted predicates.  There the
interpretation's freedom is the predicates' else tables, not a constant,
and the completion's choices there did not satisfy the body in fourteen
rounds on either arm.

## What would close them

The completed model must be *total* over the goal's free constants before
the nested check runs: a constant the ground model leaves unassigned gets a
value of the model's own (the sort's default, or – better – one the nested
check shows satisfies the quantifier), and the published model must print
that same value.  With `c` pinned to either value the negative cube is
`sat` in at most one instance (`c := true` certifies by evaluation;
`c := false` mines the all-false point, and the instance forces `c`).
For the predicates, the completion's else tables are the lever, and that is
the model-completion pipeline the set family's convergence was tuned on –
a measurement of its own, not a patch on the checker.  Both belong under
#168; neither is the odometer.

## Reproduction

```sh
cat > cube12.smt2 <<'SMT'
(set-logic UF)
(declare-fun c () Bool)
(assert (forall ((x1 Bool) (x2 Bool) (x3 Bool) (x4 Bool) (x5 Bool) (x6 Bool)
                 (x7 Bool) (x8 Bool) (x9 Bool) (x10 Bool) (x11 Bool) (x12 Bool))
  (=> (and (not x1) (not x2) (not x3) (not x4) (not x5) (not x6)
           (not x7) (not x8) (not x9) (not x10) (not x11) (not x12)) c)))
(check-sat)
SMT
nixie --stats cube12.smt2            # unknown, mbqi_rounds=14
RUST_LOG=nixie_solver::mbqi=debug nixie cube12.smt2 | grep '\[mc\]'
```
