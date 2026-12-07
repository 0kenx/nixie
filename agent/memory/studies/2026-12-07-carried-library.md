# The carried library: Apalache's rewired community modules (2026-12-07)

*Agent memory — written by the coding assistant on 2026-12-07, from this
session's work on issue #20 (`0kenx/nixie`). Paths are into
`nixie-tla-check/` and `nixie-tla/src/` unless said otherwise.*

## What

`nixie-tla` carries Apalache's own texts for the community modules in its
binary (`library/*.tla`, `src/library.rs`, `Loader::with_library`), so that
`EXTENDS SequencesExt`, `Functions`, `FiniteSetsExt`, `Folds` or `BagsExt`
resolves without an installed library — as in Apalache, which finds them in
its jar. The texts are the `__rewire_*_in_apalache.tla` files of Apalache
0.63.0's `src/tla`, renamed to the module names they stand in for.

Before, those five `EXTENDS` went unresolved (no `NIXIE_TLA_LIB` in the
harness), and an *unresolved* operator is typed by a **monomorphic**
signature per name (`Inference::opaque_ty`): `ToSet` used at `Seq(Int)` in
one test and `Seq(Str)` in another produced `type mismatch: Str and Int
cannot be the same type` — which the decline table had been reading as "the
type checker's own refusal". It was a missing module, misreported. The two
cells are encoding declines now, by the operator that stops them.

## Soundness: the dummies must never win

`__apalache_folds.tla` and `__apalache_internal.tla` carry *dummy* bodies
for the operators Apalache binds in its kernel: `__ApalacheFoldSet` is
`__v`, `__ApalacheMkSeq` is `<<>>`, `__NotSupportedByModelChecker` is
`CHOOSE x \in {}: TRUE`. With the texts on the search path and the folds
not yet read by name, **`TestBagsExt.tla` reported an `Error` (exit 12)
where the oracle says `NoError`**: `SumBag` folded the dummy and the
comparison with the literal failed. A false counterexample from a wrong
lowering, published because the evaluator replayed the same wrong term.

So every `__Apalache*` name is read by what it *is*, before any definition
is inlined (`lower/frames.rs`: `__ApalacheMkSeq` → `FunDef` over `1..N`
with the operator's body under its parameter; `__ApalacheSeqCapacity` and
`__NotSupportedByModelChecker` → `Frame::OpaqueAs`; `fold_kind`:
`__ApalacheFoldSet`/`__ApalacheFoldSeq` as the folds). A local `LET` or
parameter of the same name still wins, as for `ApaFoldSet`.

* `__ApalacheSeqCapacity(s)` is `Len(s)`: Apalache's sequences are
  fixed-capacity arrays, and every carried module uses the capacity one way
  — `__ApalacheMkSeq(Capacity(s) (+ 1), F)` trimmed by `SubSeq` — so any
  capacity ≥ the length gives the same answer. The evaluator reads it as
  `Len` too, which is what makes `1..Capacity(s)` over a literal *ground*.
* `__NotSupportedByModelChecker(msg)` is refused by its own message where
  it is reached (the encoder); a definition nobody calls costs nothing, as
  in Apalache. `TestFolds.tla` (`MapThenFoldSet`) is refused by both tools
  again — `Agree-Refused`, as at the baseline — where the dummy had made
  it `Unknown`.
* `__ApalacheMkSeq : (Int, a => b) => (Int -> b)` — the function on `1..N`
  it lowers to. The sequence operators take a function on a finite, fully
  present domain as the `FunAsSeq` cast at the domain's size (`SubSeq` of
  `Reverse`'s raw sequence).

## The inference and the encoder, fixed on the way

* **Annotations.** `(a => Bool)` — an operator parameter *with* its
  parentheses, as `FiniteSetsExt.tla` writes `Quantify`'s signature — did
  not parse (`Parser.sig`): the bare spelling did.
* **Signature checks read the right file.** An operator signature was
  checked at its offset in the *root* module's text, whatever module wrote
  it: `SequencesExt.tla`'s `Reverse(__s)` was reported against the zero-ary
  definition at that offset of `TestSequencesExt.tla`. Read in the owning
  module now.
* **Where a type error is.** `Str and Int cannot be the same type` names
  the innermost node whose type was being built (`Inference::where_`,
  `near …`), rendered shallowly — an inlined definition prints as its name.
  `head_of_kera` knows the compound shapes now; it printed `...` for most.
* **An empty function against `<<>>`.** `[i \in 1..0 |-> e] = <<>>` left
  the function typed as the *empty tuple*, a 0-field datatype with no
  element sort to build at. The tuple survives a meeting with a function
  as the more precise shape of a literal — except the empty one, which has
  no component to be precise about: the function survives, its domain
  `Int`. And a `FunDef` whose inferred sort is a sequence datatype (a
  function handed to `SubSeq`) builds at `Int -> e`.
* **A tuple read at a symbolic index** is the sequence it also is: `s[i]`
  inside `ToSet`'s `{ s[i] : i \in DOMAIN s }`, at the literal's `Seq(e)`
  sort or the one sort every component has. A heterogeneous tuple is
  refused as before.
* **A set fold with a sequence base** starts the accumulator in the
  sequence shape, as a sequence fold already did: `SetToSeq`'s
  `Append(<<>>, e)` yields a one-element sequence, and an `ite` between
  that and the empty tuple has no one shape to be.

## Standing

Individually, 39 of `TestSequencesExt.tla`'s tests, 65 across
`TestBagsExt`/`TestCommunityFunctions`/`TestFiniteSetsExt`/`TestBags`
answer `NoError`, none `Error`; the cells' `AllTests` still decline, by the
operators that stop them:

| stopper | tests |
|---|---|
| `DOMAIN s` of a sequence that is not a literal tuple (as a value) | `ToSet` of `FunAsSeq`, `ReplaceFirstSubSeq` ×15, `LongestCommonPrefix`, `SubSeqs` |
| `SubSeq(literal, m, n)` with symbolic bounds | `SubSeqs`, `Prefixes`, `CommonPrefixes`, `IndexFirstSubSeq` ×12 |
| `1..n` with a non-ground `n` (a symbolic `Len`) | `Zip` ×9, `IsSuffix` ×4, `InsertAt` ×4 |
| a non-AC `ApaFoldSet` (Apalache folds in *some* order) | `SetToSortSeq` ×4, `SetToSeq` ×2 |
| `FunAsSeq` of an `Int -> Int` function as a value; `\o` of a non-literal | `ToSet6-9`, `FlattenSeq` |
| `[S -> T]` as a value | `Injection`, `Surjection`, `Bijection`, `kSubset` (powerset) |
| `^` with a symbolic exponent | `ProductBag` |

## Then: `DOMAIN`, `SubSeq`, and equality over the window (`aac05fae`)

* `DOMAIN s` of the sequence datatype is `1..len` as a candidate list when the
  constructor carries a literal length (`Reverse(<<1, 2, 3>>)`, `SubSeq(s, 1,
  3)`, `__ApalacheMkSeq(3, F)`), and declines as before at a symbolic one.
  `ToSet(<<>>)`, `SubSeqs`, `IndexFirstSubSeq` answer.
* `SubSeq(literal, m, n)` with a symbolic bound is the literal as the
  datatype sequence it also is, so the window arithmetic applies.
* **Equality of two sequences with literal lengths is pointwise over their
  windows.** The datatype's structural equality compares the graphs and the
  offsets, which is not TLA+'s: `SubSeq(<<1, 2, 3>>, m, 3) = <<2, 3>>` has
  another graph than the literal's and was reported unequal for every `m` – a
  counterexample the replay refused (`Unknown` where `NoError` is right:
  `TestIsStrictPrefix3`, `TestIndexFirstSubSeq1` were exactly that). With a
  symbolic length the structural equality stands: exact for two whole
  sequences over the shared base array, which is every assignment to a state
  variable (`h' = Append(h, e)`), stricter than TLA+ only for a window against
  a fresh literal, and that counterexample the replay refuses. The quantified
  pointwise form (`∀i ∈ 1..len: funₚ[offₚ + i] = fun_q[off_q + i]`) was tried
  there and the solver cannot instantiate it: a growing queue's first step
  went from decided to undecided, and the model could not be read back. Not
  used; it is the honest shape when a solver can carry it.

The stoppers that remain in `TestSequencesExt.tla`:

| stopper | tests |
|---|---|
| a set of windowed sequences against a set of literals (`SubSeqs`, `Prefixes`, `CommonPrefixes`) – symbolic lengths in a set | ~12 |
| `1..n` with a non-ground `n` (a symbolic `Len`) | `Zip` ×9, `IsSuffix` ×4, `InsertAt` ×4 |
| a non-AC `ApaFoldSet` (Apalache folds in *some* order) | `SetToSortSeq` ×4, `SetToSeq` ×2 |
| `\o` of a non-literal right side (`FlattenSeq`) | ~4 |
| `FunAsSeq` of an `Int -> Int` function as a value | `ToSet6-9` |

The next one to take is the non-AC fold: Apalache's semantics is "some
order" (an arbitrary enumeration of the set), which is a fold over a
*permutation* the solver chooses – an existential over orders, sound for
`NoError` (every order checked), reporting a violation under some order as
Apalache does.
