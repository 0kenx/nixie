# Issue #20 – the three universes the `--paranoid` probe could not state

## Where #20 stood

The plan (steps 1–6) was complete and the `--paranoid` corpus sweep had run
(`2026-11-26-tla-20-paranoid-sweep.md`, beside this one): 907 modules, 30 stopped by the probe, of which
three were neither falsified nor undecided but **could not be stated** –
`Bug1682.tla`'s `messages`, `Bug20190118.tla`'s `msgs` and
`CigaretteSmokers.tla`'s `dealer`: "containment could not be stated; a named
gap".

## What "could not be stated" was

`NIXIE_TLA_DEBUG_DROPS=1` now names the element and the stage (the refusal
used to be a bare `None`):

```text
[frame] `messages` at step 0: the universe of 15 member(s) does not encode as
        one native set: a function domain whose members do not share one sort
[frame] `dealer` at step 0: the candidate SetEnum([Str("ModelValue_matches"),
        Str("ModelValue_paper")]) encodes at sort Some(SortId(5)), not the
        element sort SortId(4); the obligation cannot be stated
```

Two different causes.

### `messages` and `msgs`: one-tag variants at their own sort

Both are function-valued state variables whose keys are **variant values**
(`Message` in Bug1682, a `Prepared | …` row in Bug20190118). The frame
analysis reads assignment sites syntactically, and the candidates it names
are one-tag `Variant` nodes – fresh `Rc`s the roles never mention – whose
*own* inferred type is a one-tag row, a different datatype sort from the
merged row the variable's element sort names. The quantifier path
(`Encoder::frame_members`) has long built such an element **at the merged
row's datatype** ("A one-tag `Variant` element is built at this sort: left
at its own, the universe would hold members of several one-tag datatypes
that the set's element sort cannot hold"). `Encoder::universe_set_at` –
the probe's `U_k` as one native set – did not: it read every element as it
stood, and `native_set_of` refused the whole set at the first member of
another sort.

The fix shares the wrapping: `Encoder::member_value` builds a one-tag
`Variant` element at the target sort when the target's datatype has a
constructor for its tag and the payload encodes at the constructor's
payload sort; both `frame_members` and `universe_set_at` call it. With it,
`Bug1682.tla --length=1 --paranoid` states the obligation for `messages`
and goes on to the query (an honest `undecided` at the budget, as the module
was without the probe), and `Bug20190118.tla --length=0 --paranoid` states
`msgs`'s and reaches the next variable's, `tmPrepared`'s, which is
*undecided* at the budget – the "23 undecided obligations" class, solver
capacity (#49/#50's shape), not a gap in stating.

A member at another sort than the element's is still declined, never left
out: a candidate the analysis named might be the one member that escapes.

### `dealer`: a model value in an annotated domain

`CigaretteSmokers.tla` annotates `dealer` at `Set(Set(INGREDIENT))` with
`INGREDIENT` an uninterpreted type, and its `.cfg` pins
`Ingredients = {matches, paper}` – two **model values**, which the
configuration lowers to strings under a reserved prefix. The candidate the
frame names is that substituted `{matches, paper}`, whose node sort is the
one inference gives it on its own (`Set(Str)`), while the variable's
element sort is `Set(INGREDIENT)`: the same set of names at two sorts.
Stating the obligation needs the candidate rebuilt at the element sort with
its model values read as the uninterpreted constants they denote – the way
`fairness::value_literal` reads a `Value::Str` at an `Uninterpreted` sort –
through nested structures. **Not done**: a named remainder, with the
diagnosis above.

## Gates

* `nixie-tla-check::variants::the_paranoid_probe_states_a_universe_of_one_tag_variants`
  – a `Set(MESSAGE)` frame under `--paranoid`: the obligation is stated and
  discharged where it was refused.
* The TLA crates: 750 tests, 750 pass (the PlusCal bound test among them
  this time).
* `NIXIE_TLA_DEBUG_DROPS=1` on the three modules: the two variant-keyed
  ones state their obligations; `dealer` names its element and sorts.

## 2026-11-29: the third universe is stated

`dealer`'s diagnosis above was wrong: the candidate was not a model value
at the wrong sort but a *set of ingredients* offered for a set-of-ingredients'
**member** universe – the frame analysis read `v \in S` through `S`'s
members. The reading, the `Init` fixpoint it led to, and the corpus A/B:
[`2026-11-29-tla-20-dealer-set-of-sets.md`](2026-11-29-tla-20-dealer-set-of-sets.md).

