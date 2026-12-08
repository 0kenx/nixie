# 2026-12-08 — Lexical scope in the lowerer, trace invariants, powers, sets of sets

Issue #20's decline worklist, fourth session. Cells moved to agreement with
the oracle: `Bug1136.tla`, `Invariants.tla` ×2 (trace invariants),
`Slicer5.tla`, `OptionTests.tla`, `TestFiniteSetsExt.tla`. Each of the last
three was a defect of the front end wearing a decline's clothes.

## The lowerer resolved an operator body's free names in the caller's scope

`OptionTests.tla` declined as "a bare `LAMBDA` has no kernel form". That was
the symptom of a missing module (below); with `Option.tla` carried, the next
message was the defect: `Option.tla`'s

```tla+
OptionFunApp(__f, __o) ==
  LET __app(__x) == __f[__x] IN
  OptionMap(__app, __o)
OptionMap(__f(_), __o) == LET __caseSome(__x) == Some(__f(__x)) IN … OptionCase(__o, __caseSome, __caseNone)
```

gave "`__f` takes 1 argument(s) but was given 0": the body of `__app` – a
`LET` definition, lowered where it is *applied*, inside `OptionMap`'s body –
resolved its free `__f` to `OptionMap`'s operator parameter `__f(_)`, not to
`OptionFunApp`'s function. The lowerer inlined with **dynamic** scope: a
scope stack pushed and popped around each inlined body, so a free name of the
body was whatever the use site bound. Where the names did not clash by
arity, the wrong binding lowered silently: `F(g(_), y) == g(y) + y` called as
`LET y == 1 IN F(LAMBDA w: w + y, 2)` read the lambda's `y` as `F`'s `y = 2`.

The fix is the textbook one: an operator body carries the environment of its
**definition**. `Binding::Op { params, body, env }` and `Frame::Inline {
…, env }` hold a snapshot – the scope frames in force where the `LET` was
entered or the `LAMBDA` written, and the definitions the `LET`s in force had
installed (a nullary `LET` name resolves through `defs`, not through a scope
frame) – and `enter_scoped` installs it in place of the use site's scopes
until the body is lowered. A top-level definition has no environment to
install and keeps the ordinary push. The snapshot is taken at the `LET`
(`enter_let`), not at the use: `LET y == 1 IN LET h(w) == w + y IN LET y ==
100 IN F(h, 2)` must read `h`'s `y` as 1.

`tests/lexical_scope.rs` pins the three shapes and the `OptionFunApp` one.

## A polymorphic definition was typed once

With scope right, `OptionTests.tla` failed to type check: "Int and Set(Str)
cannot be the same type, near `IF … THEN … ELSE …`". A nullary definition
whose body is polymorphic – `None == Variant("None", UNIT)`, typed
`None(UNIT) | a` with a fresh row variable – is lowered **once** and shared
between its uses (the cache that keeps `A == B + B` with `B == C + C` from
doubling at each level). The inference types a shared node once, by pointer,
and the variable resolved at the first use and clashed at the second. The
same for `Empty == {}` used as `Set(Int)` and as `Set(Str)`.

Such a body is not shared: `polymorphic_body` names the constructs that give
a fresh variable no name of the body fixes (`{}`, `<<>>`, the `Variants`
operators, `EmptyBag`, `Gen`, `Guess`, an unbounded `CHOOSE`) and the cache
is skipped for them. Apalache's inlining never shares, so each use gets its
own variable there.

## `Option.tla` is carried; a missing module is an error

`EXTENDS Option` resolved to nothing: the module is not among the carried
texts, `LoadedSpec::missing` recorded it and **nothing read the field**, and
the lowerer treated `OptionMap` as an opaque operator – whose arguments are
lowered as values, and a `LAMBDA` is not one. `Option.tla` is now carried as
it stands (plain TLA+ over `Variants`), `Apalache` and `Variants` join the
loader's built-in list, and the binary reports a missing module by name with
the directories it searched, as SANY does. The library API (`Bmc::prepare*`)
takes a `LoadedSpec` as loaded; a caller that builds one with
`LoadedSpec::single` follows no `EXTENDS` and gets the same silence – the
tests that need the carried modules load through `Loader::with_library`.

A signature's parameter list takes a variant row unparenthesised while here:
`(Some(a) | None(UNIT), a => b, UNIT => b) => b` was read as the end of the
first parameter. `|` binds tighter than `=>`, in every type position now.

## Trace invariants (Apalache's third kind)

`Invariants.tla`'s `TraceInv(hist)`: an operator of one parameter, a
constant-level predicate, bound at every state to `<<[v |-> s_0.v, …], [v |->
s_1.v, …], …>>` (`SeqModelChecker.applyTraceInv`). The body is lowered with
its parameter free and the check binds it at each step to the states so far
as a **structural tuple of records** (`Bmc::encode_invariant_at`): `hist[1].In`
is then the very term of `In` at step 1, with the candidates and frames that
term already has, and the replay binds the parameter to the states the model
read back. `hist[Len(hist)]` is a component read: `Len` of a structural
tuple is a literal once encoded. What is not a trace invariant is refused in
Apalache's terms – by level, by arity, and by the parameter's type (its
annotation, the inferred type when unannotated).

Two dead ends, for the record. A state variable `__hist` grown by `Append` in
`Next` turns every read into `select(store …)` under a record selector,
opaque to the set reduction: every query `Unknown`. And the reader skipped the
solver's extensionality witnesses by the encoder's `@` prefix alone; one that
the model placed in a set made the trace unreadable ("a set membership the
model did not decide") – they carry `\nixie.` too.

## `^`: exact to 16, unknown beyond

`Bug1136.tla` (`exp = base^power`) agrees. A symbolic exponent is the chain
`e = 0 ? 1 : e = 1 ? b : … : e = 16 ? b^16 : c`, the powers named with their
product equations as side constraints (a product under an `ite` is an atom
the solver has no linear reading of) and `c` one rigid unknown constant per
occurrence. That is Apalache's `^` where the exponent is small and a
**superset** of its models beyond: every true model extends by reading each
`c` as its true power, so an `Unsat` is a proof, and a `Sat` is replayed with
the true `b^e` – one resting on `c` is refused, `Unknown`, never a false
`Error` (`PowLong.tla` in the tests: `Inv` holds through `e = 16`, is
`Unknown` at 30, and the half of the invariant that fails by `power < 17`
alone is a real violation at 17).

An uninterpreted function would be the exact shape and was the first attempt:
the solver has no reading of a product and a function symbol in one query
(`(* b b)` with `(t b e)` anywhere: every query `Unknown`), nor of an array
with a product. A ground power is folded in unbounded integers now
(`SafeMath.tla`'s `2^256` is past the evaluator's `i128`); its queries are the
solver's `Unknown` anyway – the Euclidean `mod` axioms want an `i64` divisor,
and the linear core is `i64` throughout.

The deadlock pass asserts the side constraints as one conjunction as the
invariant sweep does: the preprocessing runs after each assertion, and the
chain's 16 equations one at a time left the successor query running for
minutes.

## A prime in `Init` names the initial state

`Slicer5.tla`'s `Init == state = "Init" /\ n' = 0 /\ k' = 2`. Apalache's
`InitPrimed` pass reads the primes in the initial state, and the oracle
reports its violation at state 1; with `n'` read at the next state instead,
`B` would be disabled for one step (`k@1 = 2` against `k' = 4`) and the
violation would move to state 2. `Init` may be action-level and is stripped
of its primes, with a note.

## A set of sets as a value

`TestFiniteSetsExt.tla`'s `kSubset(k, S)` is a filter over `SUBSET S` whose
members are sets, and three places needed them as single terms: `reify` of a
set whose members are sets (each member reified as the set it is, at the one
element sort they share; the empty subset, which a filter keeps under a false
guard, takes the sort from a sibling); `{} \notin kSubset(1, {1, 2, 3})`,
membership as the reified element's equality with each reified candidate
under its guard; and an element that is a set, reified at the set's element
sort where the term has none of its own. `kSubset(0, T) = {{}}` is in the
tests.

## The family that remains: elements of sets read from function variables

`mis.tla` ×2, `Fix365_ExistsSubset2.tla`, `TestBags.tla` and `Paxos.tla`'s
`Inv` decline as "a set-valued term with no candidate list to enumerate"
(`NIXIE_TLA_DEBUG_DROPS=1` names the term):

* `VariantFilter { tag: "Val", set: msgs'[n] }` (mis.tla): a variant filter
  over a set read from a **function-into-sets state variable**,
  `msgs: A -> Set(MESSAGE)` – `(select msgs_1 1)` is a native set term with no
  candidates.
* `Powerset(msgs[2])` (Fix365): the same read, under `SUBSET`.
* `FunDef { bag_e ∈ DOMAIN(acc) ∪ DOMAIN(e) … }` (TestBags): a bag-union
  fold whose accumulator's domain is a union of two function variables'
  domains; the key universes exist per variable, the union of the two lists
  does not.
* `Paxos.tla`'s `votes[a]`: a function whose values are **images over a
  symbolic base** (`{ <<m.bal, m.val>> : m ∈ { mm ∈ VariantFilter("M2b",
  msgs) : … } }`), read as a value: the image has no candidates to reify.

The frames pass derives a universe per set variable and a key universe per
function variable; what these need is a **range universe** for a function
into sets (the members of every `f[a]`, closed under the assignments, the
same fixpoint and poisoning discipline), read at the `FunApp` arm as
candidates guarded by membership in `select(f, a)`. The Paxos shape needs
more: an image over a symbolic base has no candidate list at all, and
membership in one is an existential – `y ∈ { e(x) : x ∈ S }` as `∃x (x ∈ S ∧
y = e(x))`, which `symbolic_membership` already does for `Filter`, `SetBin`
and `VariantFilter` but not for `Map`, and never where a single term is
needed (a function value's graph element).

## Standing

See the handoff for the per-cell table with the final binary.
