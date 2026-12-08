# A set through a mux kept no model – the three findings behind every `Unknown` after a function update

Study – 2026-12-07, on `main` @ `42efa87a` plus `e00e6d1b`, release
binaries, `nixie-solver`'s test suite (2 616), the 79-cell subset of the
parity corpus.

## The question

`Test951.tla` (`myfun' = myfun @@ [e \in 2..4 |-> 42]`, one function
variable, no sets of its own) declined at depth 7 with "the solver could not
decide the 6-step successor query", after the session's encoder work had made
its query four times smaller per step. What does the solver do with a set
that reaches it under an `ite`?

## The shape

The encoder writes every function update as an array of stores over a
domain that is a union of guarded singletons:

```smt2
(assert (= myfun@1$dom (set.union (ite (set.member 1 myfun@0$dom)
                                     (set.singleton 1) (as set.empty (Set Int)))
                                  (set.singleton 2) (set.singleton 3) (set.singleton 4))))
(assert (= myfun@1 (store myfun@0 1 (ite (set.member 1 myfun@0$dom)
                                         (select myfun@0 1) 42)) …))
```

and a bounded check is a chain of them. Every query that needs a *model*
(a successor, a deadlock search) must build a value for each `…$dom`, and
every query that needs a *refutation* must reason through the chain.

## Finding 1 – the reduction never saw the mux's equalities

The set reduction (`solver/set_theory`) runs on each assertion **before**
the non-Boolean `ite` elimination (`solver/encode/term.rs`), and the `ite`
over sets is eliminated like any other: a fresh variable `v` with
`(=> c (= v {1}))` and `(=> (not c) (= v ∅))`. Two equalities the reduction
never saw, and `set.member` is no congruence-closed symbol – nothing tied
them to the memberships. With `c` true, `(= v {1})` was forced and
`(= v ∅)` stayed a free Boolean; the search phased it **true** in its model
completion; the model builder read both as committed class merges, put `∅`
and `{1}` in one class, and declined the sort (`model not certified:
assertion 6 is false`, `unknown`).

Reproducer, in `nixie-solver/tests/set_mux_model.rs` (`a_domain_through_a_mux_yields_a_model`):
five declarations, one union through an `ite`, one store chain.

The fix is the second reduction pass: the assertion path (`encode/assert.rs`)
re-runs `reduce` on the muxed assertion when a set `ite` was eliminated, so
the two new equalities are surveyed and get their membership agreement.
With it, `(= v ∅)` is forced false by the atoms, and the model builder sees
one class.

## Finding 2 – a class read the wrong peers

With the pairs consistent, `dom@0` still printed as `set.empty` while its
atoms said `{1, 2}`. `set_model::structural_value` took the peers of the
term the walk *started* from (`t`) for every opaque operand it met on the
way (`cur`): a union over the mux variable `v` looked for a value among the
union's own peers – the domain variable and the union itself, neither
valued yet – instead of among `v`'s (its singleton), and so left `v`, the
union and the domain unassigned. The peers are looked up per `cur` now, and
the pass folds compounds before opaque terms (an opaque term without a
value at that point is exactly one whose value is a compound's).

## Finding 3 – the implicit pairs were insurance against nothing

`Bug1682.tla` (a `messages` variable over 45 variant terms) minted 170
witness elements at depth 1: 114 000 axioms, the pair budget exceeded,
the honesty gate up. Every pair was a set **variable** against a
constructor term (`(messages@1, {m})` for each of 45 transitions). The
comment in `reduce` says why such pairs exist: a merge the search makes
through another theory (an array select merged with a constructor) is
invisible to the membership atoms. But a *variable* merges with nothing
except through an equality atom, and an equality atom is surveyed. Only an
opaque **application** – a `select`, an uninterpreted function, a datatype
selector – can be merged congruentially, and only those are paired now.

Two things went with the witnesses: the cost, and a wrong answer waiting
to happen – each pair's `(= x {e})` atom was free in the search, and a
completion that phased it true made the model builder merge a variable with
a constructor it was not equal to. The join test that failed on `main`
(`issue71_combination::a_join_over_a_singleton_operand_keeps_its_witness`)
passes; `join_value_prints` and `product_value_prints_pairs` expected the
garbage (a 26-member join; `(set.union` in a one-member product's spelling)
and now expect the exact composed value.

## Finding 4 – a subset of a confined set is a bound

A next-state variable under a disjunction of updates has no pin: its
equality is under the disjunction. `Bug1682.tla`'s 45 transitions each
assert `messages' = messages ∪ {m}` under an `or`; each of the 45 pairs
minted a witness. But `messages' ⊆ Message` is asserted, and `Message` is
confined to its 45 terms, so every difference between `messages'` and
`messages ∪ {m}` lies in `Message ∪ support(messages)`: the witness is
drawn from there (`pinned_supports` returns upper bounds beside pins; a
side with no support contributes its bound). The clause is valid by the
same argument as the pin: `a \ b ⊆ a ⊆ c` and `b \ a ⊆ b`.

In `Bug1682.tla` the containment obligation for the next state is inside
the *negated* invariant (`¬(Inv ∧ messages' ⊆ U)`), so it is not a fact of
the stack and the bound does not apply there; the cell stays a timeout at
depth 1. Where the obligation is asserted (`pr.tla`'s frames, the
containment checks under `--paranoid`), it does.

## In the encoder: one candidate per ground value

`f @@ g` over `DOMAIN f ∪ DOMAIN g`: `f`'s frame held `2` under
`2 ∈ DOMAIN f` and `g`'s domain held `2` outright, and the union's
candidate list had both – seven stores a step, four of them guarded, the
domain a seven-fold union. `merge_members` names each ground value once,
its presence the disjunction (`2`'s guard is `true`), and the function
constructor's store and the domain's singleton lose their `ite`. The CNF
of a depth-3 chain: 10 976 variables and 43 741 clauses before, 869 and
2 713 after (a pure-array chain of the same depth is 396 and 310: the sets
were the growth).

## What was measured

| cell | before | after |
|---|---|---|
| `Test951.tla` (`--inv=Inv`, depth 10) | timeout (300 s) | **`NoError`, 29 s** – the oracle's |
| `Fix365_ExistsSubset3.tla` (depth 10) | timeout | **`NoError`, 168 s** – the oracle's |
| `Bug1682.tla` (`--init=Inv --inv=Inv --length=1`) | Declined → timeout | timeout: 44 pairs under the negated invariant's disjunction (finding 4's caveat) |
| `pr.tla` (`--length=2`) | Declined → timeout | timeout: the *encoder's* frame obligations grow 0.14 s → 3.3 s → 11.9 s per step (`\E Active \in SUBSET Sinks`), then the deadlock search |

Per step of `Test951.tla`, the invariant query: 0.07 s, 0.34 s, 1.7 s,
8.1 s before (×5 a step); 0.05 s, 0.2 s, 0.4 s, 0.7 s after.

The solver's suite: 2 612 pass, 3 time out (`bv_odd_width_blast_differential`,
`injective_repair::memory_alias_shape_with_guard_clauses_both_polarities`,
`array_ground_tests::memory_alias_shape_converges` – none names a set; they
timed out on `main` too, under this machine's load); the set, model,
cardinality, relation, `issue*`, ite and mux tests: 873 pass. The three TLA
crates: 779 pass.

## One set, two spellings

`Guess(S)` (`TestSets.tla`: `S == Guess({T \in {SetEmpty, Set263, Set1357} :
3 \in T})`, `S \in {Set263, Set1357}`) produced a spurious violation that
the honesty net published and the replay refused. The filter's member
`Set263` – `{2, 6} \cup {3}` on the native path – was the term
`(set.union (set.union {2} {6}) {3})`, and the literal's `Set263` on the
arena's path, reified through `native_set_of`, the same elements in a
sorted order. Two terms for one set, no equality atom between them, and the
reduction relates no pair of *structured* terms: the guess equaled one and
was asked for membership in the other.

The net did not refuse the model: the SAT assignment held `(= g t1')` true
and `(= g t1)` false with `t1'` and `t1` extensionally equal, the model
builder gave `g` the canonical value, and the printed-model check read the
membership through that value – consistent as printed, false to the
assertion only through the two terms' identity, which the check has no
reasoning for. A structured pair's equality is left to the search in this
design; the encoder's remedy is to never produce two spellings: a set
literal, a reified candidate list and a set operation over candidate lists
are built in one canonical order of their members, so the same elements are
the same term wherever written (`668d452b`).

**The remedy over-reached, and the full run said so.** Rebuilding every
native `\cup`, `\cap` and `\` over its candidates wrote a frame's whole
universe out with its guards – `s \cup {x}` for a framed `s`, one union
term before, a hundred guarded singletons after: `SetSndRcv.tla`,
`Invariants.tla` and `TestReqAckVariants.tla` grew past the harness's 5 GB
cap (`Exit134`, a `MISMATCH`), and four agreeing cells timed out. Only two
literals are rebuilt now (`members_all_present`), which is all the canonical
order was for; a guarded side is combined as it stood, and the eight cells
are at the previous full run's verdicts. The lesson is the frames' own: a
candidate list is a *superset* of a set's members, and writing one out is
not the same as naming the set.

`Guess` itself follows `ChooseOrGuessRule`: a fresh member, and for an
empty `S` the type's default value (`DefaultValueFactory`: `0`, `FALSE`,
`None`, `{}`, the empty function) – the same at every occurrence, which is
what `TestGuessEmpty`'s `x <= 0 \ / x > 0` with `x == Guess({})` needs.
The replay's pick is the smallest member; a violation through another pick
does not replay (`Unknown`).

## The full corpus, twice

All cells under the harness, two concurrent capped runs each time, counted per
cell: the corpus lists 253 entries under 251 ids (two ids appear twice), and
the harness runs such an id in both shards, so counting *lines* adds two
agreements twice – which the first version of this table did (99/28).

| binary | Agree-Ok | Agree-Viol. | Declined | Inconclusive | MISMATCH |
|---|---:|---:|---:|---:|---:|
| the baseline (`5cfdc494`) | 75 | 24 | 45 | 34 | 0 |
| `e00e6d1b` (the solver's fix) | 95 | 26 | 38 | 19 | 0 |
| `0e3853b9` = `aac05fae` (the generator, one spelling per set; the carried library, the sequence window) | 96 | 27 | 32 | 23 | 0 |
| `70733a8a` (a function as a value, the non-AC fold, three solver fixes, the axiom budget) | **106** | **29** | 23 | 20 | **0** |

(The other classes – Stuttering 8, Refused 9, OracleDefect 12, OracleFailed
44 – did not move.) No agreement lost against the baseline in either run;
every move to the oracle's own verdict. Between the two runs the generator
moved five declines to agreements, and three cells that agreed at
`e00e6d1b` timed out at 300 s in the second run, under a load average of 80
from another project's builds: alone they answer `NoError` in 157–295 s
(`Fix365_ExistsSubset3.tla` took 168 s in the first run's conditions). The
second run also contains the over-reach of the canonical spelling and its
repair: with the first version, three cells died past the cap and four
timed out; with the repair, the cells above.

## Diagnostics this leaves

The solver's diagnostics are `tracing` targets (ADR 0028), read through
`RUST_LOG` by a binary that installs a subscriber – `nixie-tla` and
`examples/qprofile` both do when `RUST_LOG` names a target:

* `nixie_solver::sets=debug`: per reduction, the sets, elements per sort,
  equalities, relations, witnesses (fresh and confined), axioms, and which
  budget fired, and the time of each reduction over the assertion stack;
  at `trace`, the pins, the upper bounds, the top-level set equalities and
  every axiom.
* `nixie_solver::model=debug`: what the model builder read – each set's
  candidates, peers and value, the committed equalities with their SAT
  variable and value, each declined check, each rollback; the time of the
  model build and of its set pass; the model the honesty net refused, with
  every membership atom's SAT value.
* `examples/qprofile`: one script, its answers, the time and the statistics.
* `NIXIE_TLA_DUMP_QUERY` writes the invariant query before its check.

## `pr.tla`: the same shape under a disjunction, and why it is different

`pr.tla` updates three functions **into sets** per node under `\E Active
\in SUBSET Sinks` (`out' = [u \in Nodes |-> IF u \in Active THEN rev[u]
ELSE out[u] \ {s \in Active : u \in rev[s]}]`, and `in'`, `to_rev'`
likewise): 16 candidates for `Active`, 4 keys, 3 functions – 192 set-valued
`ite`s a step, each under the disjunction rather than at the top level.
The mux variables are pinned by nothing there (the pins and the upper
bounds of finding 4 read *top-level* conjuncts), so every one of their
conditional equalities is a relation with a **fresh** witness:

| reduction over | sets | elements | set equalities | fresh witnesses | axioms |
|---:|---:|---:|---:|---:|---:|
| `Init` | 50 | 6 | 3 | 46 | 6 765 |
| the first transition | 282 | 128 → 213 | 169 → 428 | 207 → 291 | 199 427 → 673 862 |
| the second transition | | | | | 1 005 710 |

and the pair budget fires (`incomplete`), so the honesty gate makes the
cell `Unknown` whatever the search would find. The witness cannot be
guarded by the mux's condition: when the condition is false the equality is
free, and a model in which the variable equals the *other* branch still
differs from this one. What would make it cheap is the witness minted when
the disequality is **asserted** – the theory solver this reduction's module
doc says the design has no consumer for. The encoder's share is smaller:
`solver.assert` of the transitions took 0.14 s, 3.3 s, 11.9 s at steps 0,
1, 2 – the reduction above, re-surveying the whole stack each time
(`nixie_solver::sets=debug` names it).

## What remains, with its reproducer

1. The witness under a disjunction without an asserted bound
   (`Bug1682.tla` at depth 1): the eager reduction mints a witness per
   related pair; a lazy one would mint it when the disequality is asserted.
   That is the theory-solver shape the reduction's module doc says this
   design has no consumer for.
2. The frame obligations of a binder over a powerset (`pr.tla`'s
   `\E Active \in SUBSET Sinks`): the transition's encoding grows ×3.5 a
   step in the encoder, before the solver is asked anything.
3. A membership atom under a quantifier (`x \in SUBSET Nat` with a set
   variable on the left) – unchanged by this session.
