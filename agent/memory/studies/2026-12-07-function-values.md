# A function is a value; two solver fixes it forced (2026-12-07)

*Agent memory — written by the coding assistant on 2026-12-07, from this
session's work on issue #20 (`0kenx/nixie`). Paths are into
`nixie-tla-check/`, `nixie-solver/src/solver/` and `nixie-tla/src/` unless
said otherwise.*

## The shape

A function is carried through the encoder as a **pair** – a domain term (a
native set) and a graph (an SMT array) – because every function operator
reads both, and because a function-typed state variable is exactly that: an
array variable and a `$dom` variable, framed by the key universe. The pair
was refused wherever a *single term* was needed: "a function where a single
value is needed" – a member of a set of functions (`test1.tla`'s
`w = [{1, 2, 3} -> {1, 2, 3}]`), a record field (`Bug540.tla`'s
`clients`), a key of another function (`Test1226.tla`'s `funToFun`), a
tuple component. Five corpus cells, and the carried library's `Injection`
family.

Now a function reifies, when a single term is needed, into a **datatype**
`(@fun (@ad (Set d)) (@aa (Array d r)))` – `sorts::fun_sort`, named by its
fields like every struct here – and `Encoder::normalize_fun` unpacks it for
every operator that needs the pair (`f[x]`, `DOMAIN f`, `EXCEPT`,
`f \in [S -> T]`, `IsABag`, `=`). The unpack **names** the domain as a fresh
set variable equated to the `@ad` selector: a selector the formula never
mentions would be an opaque term only EUF decides, and the set reduction
pairs variables with constructors, not unmentioned selectors.

Sorts: in a *member* position a function's sort is the datatype
(`sorts::member_sort_of` – a set's element, a tuple's component, a record's
field, a sequence's element, and a function's own domain and range: a
function of functions needs its domain variable at the same sort the keys
reify to); a function in its own right – a variable, a constructor's result –
stays the pair's array. The two meet only through `reify` and `normalize_fun`.

`[S -> T]` **as a value** enumerates up to 64 functions over two literals
(`Kera::FunSet`), one member per choice of a value per key over the shared
base; a domain that is a conditional is two function sets under the
condition (`EmptyFunctionSet.tla`: `[IF empty THEN {} ELSE {1} -> {}]`);
the frames analysis (`frames.rs`, `elements`) reads the same enumeration, so
a set-of-functions variable has a universe and a quantifier over it is
instantiated. The decoder reads a function value back as a function
(`trace.rs`), and a domain point of a sort `encode_index` cannot rebuild – a
set, a function – is selected through the term it was read from.

## Standing

`Bug540.tla`, `test1.tla`, `OracleFunSet.tla` (a function set inside a
singleton set), `Test1226.tla`, `Verifier_functionComparison.tla` and
`EmptyFunctionSet.tla` agree with the oracle; `MC_LamportMutexTyped.tla`
encodes and times out. `tests/function_values.rs` (9) pins: a set
of functions as a value and read back, the degenerate function sets, a
function of functions, a function keyed by sets, a record with a function
field, a function returning a function, a conditional domain, an empty
`Init`.

Two limits, stated: a function on `1..n` decodes as the sequence it also is
(`Value::fun`'s normalisation, right for sequences), and the replay's
structural `Value` equality then compares a tuple with a function – equal in
TLA+, not in the evaluator; and a multi-level `EXCEPT` on a record variable
(`[r EXCEPT ![f][3] = 9]`) is still lowered as a non-literal index.

## Two solver fixes it forced

**A set under another theory's term** (`0c225329`). A set-sorted term that
sits as an argument of a datatype constructor, or as a value stored in an
array, is compared by *that* theory's congruence: two constructor
applications made equal decompose into an equality of their set fields, an
equality no formula states. The set reduction surveyed only asserted atoms
and paired opaque applications with constructors; two *constructor*
spellings of one set under a datatype were left to EUF, which is free to
keep them apart:

    (= (@p {1} ∪ {2})) (@p {2} ∪ {1}))   →   (not …) answered `sat`

A wrong answer, reachable from any record with a set-valued field whose two
spellings differ. Such terms are surveyed as **exposed** (`Survey::exposed`)
and pair like opaque ones, whatever their shape (`implicit_pairs`), so the
extensionality witness applies. `tests/set_under_datatype.rs`.

**An array alias another theory derived** (`25e3bd19`). The datatype theory
merges a record's field selector with the constructor's array when the record
is equated with a constructor term; the array axiom builder saw only a
syntactic store under a read, or an *asserted* `var = store` alias. So

    r = (@r (@f (store (store b 1 7) 2 8)))   ∧   select(@f r, 1) ≠ 7

went `unknown`: one level of read-over-write is decided by the syntactic
check, the chain never was (one store under a constructor was fine, two were
not – `min7` vs `g` in the scratch notes). Phase 1.2 of
`instantiate_array_axioms` now asks the live equality state for a store term
merged with a read's array and records it as an alias – a **guarded** one,
never an asserted fact, since a merge in the current branch need not survive
the search – and the alias path unfolds the chain under its guard.

## The scaling wall it reached: a set axiom budget

`MC_LamportMutexTyped.tla` (`network: Int -> (Int -> Seq(MESSAGE))`) encodes
now and took the set reduction to 300 sets and 280 elements and witnesses –
550 000 axioms a pass, re-minted onto every new assertion (the reduction
conjoins its axioms onto each), and a 512 MB allocation that failed:
`Exit134`, which the harness counts as a mismatch. The query was `Unknown`
all along (the pair budget had fired). So:

* a reduction past `set_axiom_budget` (200 000, `NIXIE_CAPS`) stops at the
  next pass boundary and reports itself incomplete;
* once it has, the solver mints **no more** set axioms (`Reduction::
  axiom_budget`, `set_axiom_budget_fired`, monotonic) – every later pass
  would re-mint the same hundreds of thousands, and the verdict is `Unknown`
  (or a trusted `Unsat` on fewer axioms) either way;
* a function value's domain selector gets one named set variable per
  *selector term*, not per read (`network[x]` at each `x` and step was 236
  fresh opaque terms the reduction paired with every other);
* the encoder's definitional side constraints are asserted as one
  conjunction, since the reduction re-runs after each assertion.

The cell is a timeout now, not a crash (`Inconclusive`, not `MISMATCH`). The
reduction's per-assertion re-minting is the scaling wall itself: it predates
this work, and the axiom budget is a bound on its cost, not a fix.
`tests/set_axiom_budget.rs`.

## A parity find: an empty `Init` is a deadlock

`Verifier_functionComparison.tla` has `Init` unsatisfiable (a function on
`{<<"s1">>}` equal to the empty function) and the oracle reports
`Deadlock`, exit 12. The checker said `NoError` – vacuously true: no
behaviour exists. Apalache reports the absence of an initial state as a
deadlock at state 0, and a reader of its outcome learns the one thing worth
knowing; the deadlock pass now does the same (`find_deadlock`, `empty_init`),
with the reason said out loud. At `--length=0` the deadlock pass asks no
question (`j < depth`), so the find needs a bound of 1 – as the default is.
