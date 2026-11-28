# TLA+ bounded model checking – methodology

## What this measures

`nixie-tla-check::bmc` is the first path in the repository that runs a TLA+
specification all the way to a solver verdict: parse → lower → infer types →
encode → CDCL(T). This harness (`nixie-tla-check/examples/bmccheck.rs`) runs it
over the external corpora and reports **why each specification could not be
checked**, not just how many were.

The breakdown is the point. A single coverage percentage says nothing about
what to build next; a table that names the blocking construct sizes the
remaining work directly.

## What a verdict means, and what it does not

| Outcome | Claim |
|---|---|
| `Violation { step: k }` | a counterexample of exactly `k` steps exists |
| `NoViolationWithin(k)` | **no** counterexample of `k` steps or fewer exists |
| `Unknown(why)` | the solver did not decide |

`NoViolationWithin` is deliberately not called `Safe`. Bounded model checking
is a bug finder: a `k`-step search that finds nothing is silent about step
`k+1`. There is no `Safe` variant in the enum, so it cannot be reached for by
accident. Proving an invariant needs O2's CHC lowering to `nixie-spacer`.

## Three ways a verdict can be about the wrong specification

Every one of these was found by reading the specifications behind reported
violations rather than by trusting the count. A checker that is *correct* about
the formula it was handed can still answer a question nobody asked.

### 1. `ASSUME`

A TLA+ specification is claimed to hold **under its assumptions**, which are
usually the only thing pinning down a `CONSTANT`. Ignoring them turns "this
invariant holds for the intended parameters" into "…for every value of `N`" – a
strictly harder claim that fails on correct specifications. The resulting
`Violation` is a real model of the encoded formula and a false alarm about the
specification.

`Bmc` asserts every `ASSUME`. One it cannot lower, type or encode is **dropped
and counted**, never approximated: dropping weakens the search, so it can
manufacture a counterexample but never hide one. `dropped_assumptions()`
surfaces the count – and since the honesty gates (below) a violation found
under a dropped assumption is `Unknown`, never exit 12. Fully ground
assumptions are evaluated rather than asserted, and a false one aborts the
check by name.

### 2. Apalache's `ConstInit`

A specification run with `--cinit=ConstInit` pins its constants in a definition
rather than an `ASSUME`, so a checker reading only `ASSUME` sees completely
arbitrary constants. `Bug1023.tla` in Apalache's own test suite is exactly this
shape, and it produced a violation before the convention was supported.
`Bmc::prepare` takes extra constraint definitions for this; the harness picks
up `ConstInit`, `CInit` and `ConstantInit` when present.

### 3. The `.cfg` file

TLC's configuration can replace a `CONSTANT` **or a definition**:
`ConfigReplacements.tla` replaces `Value`. A verdict reached without reading
the `.cfg` may be about a different specification. The harness reads it by
convention when `<Spec>.cfg` sits beside the module (`NIXIE_BMC_NO_CFG=1` is
the control that ignores it): its constants, its constraints, its roles.
Since 2026-11-26 (issue #46) that includes `SPECIFICATION Spec` – the formula
is read for the `Init`/`Next` it names, in the module that defines it, the
way `nixie-tla check --config=` reads it; a formula with a clause other than
fairness is blocked by name, and fairness is not assumed (this harness checks
invariants). An `INVARIANT` the file names resolves wherever a bare name
does in the module, including through `EXTENDS`. `PROPERTY` lines are not
acted on by this harness.

### 4. The function domain an SMT array does not carry

A TLA+ function has a domain; an SMT array is total. Two consequences, both in
the same direction:

* `f[x]` outside `DOMAIN f` is *undefined* in TLA+ and gets some value from the
  array, admitting behaviours the specification does not have;
* TLA+ function equality compares domains and the values on them, while array
  equality compares every index, so array equality is **stricter**. In a
  positive position that costs nothing – the out-of-domain entries are free
  variables and the solver picks witnesses that agree – but under a negation it
  lets two TLA+-equal functions be told apart.

So a `Violation` may be spurious and `NoViolationWithin` stays sound, the same
asymmetry as a dropped assumption. `Encoder::domain_unmodelled()` reports when
a verdict was reached through it.

## The frames' containment obligation (2026-11-26)

`NIXIE_BMC_PARANOID=1` runs the `--paranoid` probe (issue #20, step 6) at
every step of every module: `Init /\ Trans_{<k} /\ ~(v@k \subseteq U_k)` must
be `Unsat` for every framed set and function variable, and a `Sat` or
`Unknown` blocks the module by name with the probe's answer ("is falsified"
is a frame unsound on that specification; "is undecided" is the budget).
Roughly twice the query count. The first sweep (907 modules) found one
falsified frame and, on the way, a skolem witness that was one rigid
constant for the whole unrolling; both are fixed, and the sweep is written
up in `agent/memory/studies/2026-11-26-tla-20-paranoid-sweep.md`.

## Level checking is part of correctness here, not tidiness

An invariant must be a **state** predicate. `UnchangedAsInv1663.tla` has
`Inv == UNCHANGED x`, an *action*. Encoded at depth 0 with no transition
asserted, the next-state value is unconstrained, so `~Inv` is trivially
satisfiable and the checker reported a violation – a faithful reading of the
formula and a meaningless statement about the specification.

`Bmc::prepare` now rejects it: `Init` and `Inv` must be at most `State`, `Next`
at most `Action`. The gate is **one-sided**, matching the rest of this front
end: `trusted_level_of` returns `None` when a level depends on an unresolved
name, and an unproven level is never grounds for rejection. Only a level that
was *proved* too high is.

## How to run it

```bash
export NIXIE_TLA_LIB=../temp/communitymodules/modules
cargo run --release -p nixie-tla-check --example bmccheck -- $(find ../temp/tlaplus-examples ../temp/apalache -name '*.tla')
```

`NIXIE_BMC_DEPTH` sets the bound (default 4).

The harness **sorts its input paths**, and `Bmc::prepare` sorts the names it
declares, so two runs over the same corpus are byte-identical. Neither was true
at first: `find` returns directory order, which is not stable between
invocations, and `Inference::free_names` comes off a `HashMap` – between them
every `SortId`, `TermId` and reported example shifted from run to run. The
counts were in fact stable throughout, but that is something to *establish*
rather than assume; a measurement that cannot be reproduced byte for byte
cannot be compared against the next one.

The harness finds `Init`/`Next`/`Inv` by convention, which is a deliberate
approximation: the authoritative source is the `.cfg`, and until that is parsed
the numbers describe the specifications the convention happens to match, not
the corpus as a whole. `with an Init/Next/Inv triple` is reported separately
for exactly that reason.

## Bags (2026-09-19)

The `Bags` standard-module vocabulary (`SetToBag`, `EmptyBag`, `BagToSet`,
`BagIn`, `CopiesIn`, `(+)`, `(-)`, `\sqsubseteq`) lowers to the module's own
definitions (`Bags.tla`) as kernel function expressions – a bag *is* a
function whose range is the positive naturals, which is also exactly how the
evaluator and TLC represent one. What that means for BMC:

| shape | status |
|---|---|
| ground construction (`SetToBag({1,2})`, `EmptyBag` in `Init`) | encodes |
| symbolic reads (`CopiesIn(e, token)`, `BagIn(e, token)`, `token[e]`) | encodes |
| ground algebra in invariants (`(+)`, `(-)`, `\sqsubseteq` over ground bags) | encodes |
| **updates** of a state bag (`token' = token (-) SetToBag({e})`) | **encodes** (issue #20 step 5) – the function definition over `DOMAIN token` instantiates over the domain's **key universe**, each candidate guarded by `k \in DOMAIN token@step`; see `frames.rs` `fun_universe` |
| quantifiers over `DOMAIN` of a symbolic bag | **encodes** – same key universe, same guard |

Both former declines are closed (issue #20 step 5): a function-valued state
variable now gets a **domain-key universe** from its assignment sites
(`b' = [x \in S |-> e]` contributes `elements(S)`;
`b' = [b EXCEPT ![k] = v]` inherits the keys; `b' \in [S -> T]` pins them
to `elements(S)`), iterated to a fixpoint exactly as the set frames are,
and a `DOMAIN b` in a quantifier or constructor position instantiates over
it, presence solver-mediated. The `Bags` module's own operator chains
(`(-)` through `LET`, `CopiesIn`) still meet the type-inference limitation
recorded above them; the *kernel* shape the chains lower to is closed.

The remaining vocabulary (`BagCardinality`'s `Sum`, `SubBag`, `BagUnion`,
`BagOfAll`) is TLC-exact in the *evaluator* (semantic parity covers it) and
stays opaque to the encoder – their definitions need `CHOOSE` or recursion,
and are declined by name.

Corpus reality check: bag usage in `tlaplus-examples` + Apalache is thin –
7 files mention the vocabulary, 1 has the Init/Next/Inv triple (`Nano.tla`,
blocked on PlusCal lowering, not on bags). TLA+-lowered specs are therefore
not yet a bag-theory workload at any useful scale; the bag-theory corpus
question stays open on the solver side (see the bags handovers).

## `ApaFoldSet` order-independence audit (2026-11-24)

TLA+ specifies no order for folding a set, so an `ApaFoldSet` only has a
value when the operator's n-fold composition commutes (associative and
commutative in the usual case). Apalache documents the same requirement and
does not enforce it; Nixie enforces it, because the encoder folds in
candidate order while the evaluator folds in ascending order, and the two
answered differently on `F(a, b) == (a + 1) * (b + 1)` over `{3, 2}` – `15`
versus `16` – with the disagreement surfaced as "possibly spurious" rather
than refused.

**Decision.** The encoder classifies the lowered operator before folding
(`nixie-tla-check/src/encode.rs`, `set_fold_order_independent`), into shapes
whose composition provably commutes:

* the element parameter unused (the operator is `g(acc)`; iterating one
  function is order-free);
* homogeneous `+` / `*` chains with the accumulator as a bare leaf at most
  once – `a + b + c`, the `Sum`/counting idiom;
* `\cup` / `\cap` / `/\` / `\/` chains over bare accumulator leaves
  (idempotent, so repeats are harmless) – `FoldSetSet`'s `p \cup q`;
* `Max`/`Min`-shaped conditionals;
* the function-update idiom `[f EXCEPT ![x] = e]` where the index is the
  element itself and the accumulator is read only as `f[x]` – every element
  writes its own index once, so every read sees the original value
  (`Antipatterns`' `addOneInCdm`, `FoldSetFun`).

Anything else over a set with more than one member **declines** (exit 75):
an answer that depends on the order the members happen to be written in is
not a property of the specification. A set expression with at most one
member as written (`{}` or `{e}`) folds any operator, every order being the
same order; `ApaFoldSeqLeft` is exempt – a sequence's order *is* specified.

**Corpus effect.** None. Every corpus specification whose fold the audit
classifies keeps its verdict (`FoldSetFun`, `FoldSetFunBad`, `FoldSetSet`,
`FoldSetSetBad`, `ERC20`); every one it declines was already declined for an
unrelated reason: `FoldSetSeq`/`FoldSetSeqBad` (which fold with `Append`,
genuinely order-dependent) were already blocked by "a set and a non-set were
compared" – the fold-base sort defect – and `Antipatterns`/`FoldSetInInit`
by a non-literal range and by `SUBSET`. `FoldSetSeq.tla` – "the result is one of the six permutations" –
would decline even with the base sort fixed, which is the honest reading of
that invariant: no tool should answer an order-exposing claim from an
arbitrary order, and the *bad* twin (which Apalache answers 12, from its own
one fixed order) is a known divergence, not a hidden one.

## The honesty gates around exit 12 (2026-11-24)

`Outcome::Violation` is now reported **only** for a counterexample that was
read back as TLA+ values and replayed end to end by `nixie-tla`'s evaluator.
Three provisional outcomes become `Outcome::Unknown` (exit 255) instead:

* a search that ran with dropped assumptions – the count is in the reason;
* a model that could not be decoded;
* a trace that decodes but does not replay (the encoding and the evaluator
  disagree, which is a defect report, not a verdict).

A contradictory assumption set is its own outcome, `AssumptionsUnsatisfiable`
(also exit 255): `NoViolationWithin` over an empty behaviour set would read as
"the invariant holds" when in fact there was nothing to check. Fully ground
assumptions are *evaluated* at prepare time on the substituted constants – a
false one aborts with `assumption violated`, a true one asserts nothing – and
membership over a standard infinite set (`N \in Nat \ {0}`, the `EWD840`
shape) now encodes structurally instead of dropping.

**Corpus effect** (depth 4, `NIXIE_BMC_CONFLICTS=20000`): the violation count
drops to exactly the replayed-confirmed subset; every formerly
violation-with-caveat spec moves to `undecided` with its reason named, and
`EWD840.tla` moves from an unreplayable violation to `no violation within 2`
after the string-`ite` model fix below.
