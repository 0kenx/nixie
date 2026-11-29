# Theories: `nixie-theories` and `nixie-nlsat`

**Scope.** One solver per theory, the `Theory` trait they implement, and
the obligations every one of them owes the orchestrator. The combination of
theories is the orchestrator's ([`solver.md`](solver.md) §5); the
explained user propagator and its clients are in
[`extension-points.md`](extension-points.md).

## 1. Obligations of every theory solver

1. **The trait.** A theory solver implements `nixie_theories::Theory`:
   `id`, `name`, `can_handle(term)`, `assert_true(term)`, `assert_false(term)`,
   `check()`, `push()`, `pop()`, `reset()`; a check answers `Sat`,
   `Unsat(terms)` (the asserted terms that refute the assignment),
   `Propagate(pairs)` or `Unknown` ([`extension-points.md`](extension-points.md) §1).
2. **Refutations are exact.** `Unsat` SHALL be returned only when the
   asserted set is inconsistent in the theory's standard model; a
   relaxation's infeasibility, an exhausted enumeration or a numeric
   approximation SHALL answer `Unknown`.
3. **Explanations are valid.** Every propagated literal and every conflict
   SHALL carry an explanation – the asserted terms from which it follows in
   the theory – that is itself inconsistent or entailing without the
   theory's internal state. An explanation the SAT core cannot evaluate is
   a defect.
4. **Models are theory-true.** A value a theory contributes to a model
   SHALL satisfy every assertion the theory owns under the theory's
   semantics; the orchestrator validates the assembled model against the
   original assertions before publishing it
   ([`overview.md`](overview.md) §3).
5. **Scope discipline.** `push` and `pop` SHALL restore exactly the state
   of the pushed scope, including internal caches whose contents depend on
   asserted terms; `reset` SHALL return to the freshly-built state. A
   theory that cannot retract a fact SHALL rebuild on the next check rather
   than keep a stale one.
6. **Fragments are declined, never approximated.** A term outside a
   theory's decided fragment makes the check that contains it `Unknown` –
   or is handled by another theory that decides it. A theory SHALL NOT
   treat an atom it does not understand as an unconstrained Boolean.
7. **Purity.** `#![forbid(unsafe_code)]`; no stream; the environment only
   through the snapshot.
8. **A theory's ground passes are the theory's.** A pass over the whole
   asserted goal – a definite-conflict scan before the search, a
   concrete-model finder instead of it – is a method of
   `nixie_theories::goal::Goal` (or a view naming what else it reads) in
   the theory's directory (`array::ground_check`, `bv::ground_check`,
   `datatype::ground_check`, `fp::{ground_check, model_finder}`,
   `string::ground_check`). It answers `true` only for a refutation (a
   scan) or a verified model (a finder), reads no orchestrator state the
   view does not name, and leaves none behind (ADR
   [0030](../ADRs/0030-theory-passes-live-with-their-theory.md)).

## 2. EUF

1. Congruence closure over an E-graph: union-find with path compression,
   congruence over function applications, disequality tracking with
   conflict production.
2. Merged terms are explained by the congruence proof; a disequality that
   becomes false yields a conflict whose explanation is the merge path.
3. Uninterpreted sorts are distinct from every built-in sort; a value of an
   uninterpreted sort in a model is a named element of a finite carrier.

## 3. Linear arithmetic

### 3.1 Reals (LRA)

1. Decided by the revised simplex algorithm for SMT (Dutertre and de Moura):
   a tableau over basic and non-basic variables, bounds with infinitesimals
   for strict inequalities, `assert_upper`/`assert_lower` with pivoting to
   restore feasibility, an explanation (a Farkas-compatible set of bounds)
   for every conflict and every propagated bound.
2. Every row operation is exact rational arithmetic; a bounded tableau is
   always feasible, and an unbounded variable is never chosen as a pivot.
3. Branch selection (Dantzig, Bland, steepest edge) affects the trajectory,
   never the answer.

### 3.2 Integers (LIA)

1. Branch-and-bound over the LRA tableau: a basic variable whose value is
   fractional yields two branches (`x ≤ ⌊v⌋`, `x ≥ ⌈v⌉`); cuts (Gomory,
   mixed-integer rounding, Chvátal–Gomory, root cutting planes) are
   asserted before the branching to close the relaxation.
2. An infeasible integer problem ends with a conflict; a feasible one with
   an integer assignment of every integer variable; the search is finite
   on a bounded problem and `Unknown` under its budget otherwise.
3. Integer division and modulo follow SMT-LIB (Euclidean); `divisible` is
   a divisibility constraint on the term.

### 3.3 Mixed (LIRA)

One tableau carries real and integer variables; integrality is a per-
variable property taken from the term's sort, and the branching applies
only to integer variables. The mixed solver is the default when no logic is
declared or the logic is `ALL`.

### 3.4 Difference logic and UTVPI

1. Integer and real difference logic (IDL, RDL) are decided by negative-
   cycle detection over the constraint graph (Bellman–Ford with a potential
   function); an explanation is the cycle.
2. UTVPI (`±x ± y ≤ c`) is decided by the doubled-graph construction.

## 4. Bit-vectors

1. **Semantics** are SMT-LIB's fixed-size bit-vector semantics: operations
   modulo `2^n` with arbitrary-precision intermediates, shifts by widths
   beyond the operand width, unsigned and signed comparisons, `bvudiv` by
   zero defined as the standard specifies, and arbitrary widths.
2. **Decision** is by bit-blasting into the SAT core after word-level
   rewriting: a gate layer with AND, NOT and XOR-style structural hashing,
   constant folding, strength reductions, and a memo so that a shared
   sub-term is blasted once.
3. **Abstraction with refinement** MAY replace an exact circuit for
   multiplication and division by a cheaper relation refined from
   counterexamples; the refinement terminates in the exact circuit, and an
   `Unsat` at any abstraction level is sound because every exact model
   satisfies the abstraction. A `Sat` is accepted only after the candidate
   assignment has been evaluated against the exact semantics.
4. **A dispatch owns the whole goal or declines it**: a pure QF_BV goal
   MAY take the dedicated bit-vector path, which solves it completely,
   including equalities over bit-vector terms; a goal with atoms outside
   the path's fragment takes the general combination path. A path never
   solves part of a goal and leaves the rest to another.
5. Model values are arbitrary-precision bit patterns of the declared width;
   no value is truncated to a machine word.

## 5. Arrays

1. **Axioms.** `select(store(a, i, v), i) = v` (read-over-write), `i ≠ j ⇒
   select(store(a, i, v), j) = select(a, j)`, congruence (`a = b ⇒
   select(a, i) = select(b, i)`, store congruence) and extensionality
   (`a ≠ b ⇒ select(a, k) ≠ select(b, k)` for a witness index `k`).
2. **Lazy instantiation.** The theory adds ground instances of these
   axioms as lemmas when a candidate assignment violates them; a round
   that adds lemmas re-checks the goal, and the loop terminates with
   `Unsat` when a round refutes every candidate, with `Sat` when a
   candidate satisfies every instance, and with `Unknown` when the round
   or instantiation budget is spent.
3. **Ground completeness obligation.** For the quantifier-free extensional
   array fragment the instantiation SHALL be exhaustive within its budget:
   every pair of stores on the same array and every index that appears in
   the goal is considered.
4. **Models.** An array's value is a finite set of stores on a default
   element, or a constant array; a model is published only if the original
   `select`/`store` terms evaluate to true under it.

## 6. Strings

1. **Semantics** are SMT-LIB's: strings are finite sequences of Unicode
   code points. The surface is `str.++`, `str.len`, `str.at`, `str.substr`,
   `str.prefixof`, `str.suffixof`, `str.contains`, `str.indexof`,
   `str.replace`, `str.to.int`, `str.from_int`, membership in a regular
   expression through `str.in_re`, and the `re.*` constructors.
2. **Decision** combines word-equation solving with length reasoning over
   the integer theory and regular-expression reasoning by derivatives and
   automata; a conflict is an unsatisfiable set of length constraints, an
   inconsistent equation set, or an automaton emptiness.
3. A string variable's value in a model is a concrete string that
   satisfies every assertion, including the regular-expression
   memberships, under an independent check.

## 7. Datatypes

1. Algebraic datatypes with constructors, testers and selectors; a
   datatype value is a constructor application whose arguments are values
   of the argument sorts.
2. Occurs check: `x = cons(x, …)` is inconsistent and detected as such.
3. Exhaustiveness and distinctness of constructors and testers are
   decided exactly; a selector applied to the wrong constructor is an
   uninterpreted value constrained only by the datatype's axioms.

## 8. Floating point

1. **Semantics** are SMT-LIB's FloatingPoint theory over IEEE 754: formats
   `(_ FloatingPoint eb sb)`, the five rounding modes of `RoundingMode`,
   classification predicates, comparisons (total order aside from NaN),
   and every operation's special-value behaviour (NaNs, infinities, signed
   zeros, subnormals).
2. **Decision** is by bit-blasting into bit-vectors: each operation's
   circuit is the reference construction (unpack, align, add or multiply,
   round once with guard, round and sticky bits, pack). A symbolic rounding
   mode is a five-way case split.
3. **The hybrid dispatch** MAY take a goal of symbolic FP arithmetic:
   it propagates the nine value classes (NaN, ±0, ±subnormal, ±normal,
   ±infinity) and the comparison order directly, builds an abstraction in
   which each arithmetic result is constrained only by its class, and
   refines each violated definition with its exact circuit, at most once
   per operation. Its obligations: a `Sat` is accepted only after every
   original definition evaluates to true under the candidate; an `Unsat`
   at any refinement stage is sound because every exact model satisfies
   the abstraction; no hybrid state survives a check.
4. A goal with an operation, format or construct outside a dispatch's
   fragment takes the general bit-blasting path, which decides the whole
   theory; a format beyond a concrete validator's range (binary128 beyond
   the hybrid dispatch's) is routed there rather than truncated.
5. A `Sat` model's floating-point values are printed in SMT-LIB notation
   for their format, and a value is never printed at a width other than
   its own.

## 9. Sets and bags

1. **Sets** are finite sets with the SMT-LIB surface `set.empty` (of a
   declared element sort), `set.union`, `set.inter`, `set.complement`
   (within a declared universe), `set.insert`, `set.member`, `set.subset`,
   `set.card` and `set.choose`.
2. **Bags** are finite multisets: `bag.empty`, `bag.subbag`, `bag.count`,
   `bag.member`, `bag.card`, `bag.setof`, `bag.choose`, and the
   comprehensions `bag.map`, `bag.filter`, `bag.fold`, `bag.partition`,
   `bag.all`, `bag.some`.
3. `set.choose` and `bag.choose` denote a member of a nonempty set or bag:
   a choose's value is a function of its argument's value (congruent chooses
   agree), the chosen element is a member whenever the set or bag is
   nonempty, and an equality that pins a choose keeps its pin.
4. Cardinality is the exact finite cardinality; a set or bag in a model is
   an explicit finite collection whose cardinality agrees with `set.card`/
   `bag.card`.

## 10. Sequences

1. **Sorts and terms.** `Seq T` with `seq.empty`, `seq.unit`, `seq.++`,
   `seq.len`, `seq.nth`, `seq.extract`, `seq.update`; types nest.
2. **Semantics** follow the sequence theory reference of CVC5: zero-based
   indices, empty, singleton and concatenation with their finite-sequence
   meanings, extensional equality, `seq.nth` unspecified out of bounds,
   `seq.extract` empty outside the sequence or for a non-positive length,
   `seq.update` length-preserving and clipping past the end.
3. **Decision** is the exact finite-shape reduction: a sequence variable
   whose length is fixed by an asserted equality with a numeral, or by a
   defining equality in the positive conjunction, is represented by that
   many fresh elements; observations are reduced to element constraints;
   the reduced formula is solved by an isolated ordinary solver
   configuration; no native sequence term escapes into that solver.
4. **Fragment.** Outside the fragment – a free symbolic length, a symbolic
   index, an out-of-bounds `nth`, a sequence-valued `ite`, a sequence
   through an uninterpreted function, a sequence inside an array, set, bag
   or datatype, a quantifier over sequences, a closed logic other than
   `ALL` – the check is `Unknown`; an unsupported operator or an ill-sorted
   term is an error.
5. **Materialization limit.** A deterministic limit bounds the expansion
   (elements and work items); exceeding it is `Unknown`.
6. **Models.** A sequence variable's value is a native `seq.empty`/`seq.unit`/
   `seq.++` term; an independent interpreter re-evaluates the original
   assertions with a separate implementation of `extract` and `update`
   before the model is published.
7. **Proofs and cores.** The reduction exports no sequence proof rule: a
   proof-enabled or certified check of a sequence goal is `Unknown`, and no
   unsat core is claimed for one.

## 11. Finite fields (`QF_FF`)

1. **Surface** matches CVC5's: the sort `(_ FiniteField p)` with `p` an
   arbitrary-precision numeral (a prime or a prime power) and
   `(_ BinaryField k)` for the binary extension `GF(2^k)`; the literals
   `#f<value>m<modulus>` (also `(as ff<value> (_ FiniteField <modulus>))`);
   the functions `ff.add`, `ff.mul` (n-ary), `ff.neg`, and for binary
   fields `ff.bitsum`; `=` and `distinct` as the only predicates. There is
   deliberately no subtraction, division or inverse: `a − b` is
   `(ff.add a (ff.neg b))`, division is written multiplicatively. The
   logic names are `QF_FF` (fields alone) and `QF_UFFF` (with uninterpreted
   functions).
2. **Decision** for a conjunction is by Gröbner-basis methods over the
   field (the Metitelin/OKTB-style procedure): the ideal is computed with
   cofactors recorded; the system is inconsistent iff the constant 1 lies
   in the ideal; otherwise a model is read from a triangular form or by
   enumeration, bounded by the field order.
3. **Certificates.** A refutation MAY carry a first-class certificate:
   ideal-membership cofactors (`Σ cᵢ fᵢ = 1`, re-encoded and re-multiplied
   by the gate) or a pigeonhole count (`distinct` over more terms than the
   field's order). A refutation without a certificate (exhaustive
   enumeration, branch exhaustion) is valid uncertified and `Unknown` in
   certified mode.
4. **Combination** with uninterpreted functions (`QF_UFFF`) is by batch
   congruence closure over field terms with the field solver as the
   oracle for the function tables.
5. **Binary extension fields** are represented by a polynomial basis with
   a documented representation identity; arithmetic is exact in that
   basis. An arithmetic refutation over a binary field has no exported
   certificate and becomes `Unknown` in certified mode.

## 12. Transcendentals (`QF_NRT`): δ-satisfiability

1. **Fragment.** Ground, quantifier-free goals over `Real` built from
   `+ − * /`, `exp`, `log`, `sin`, `cos`, `atan`, `sqrt`, numeric `ite`,
   the comparisons and `distinct`, under arbitrary Boolean structure.
   Ground uninterpreted functions over the reals are admitted through
   Ackermannization before the Boolean abstraction.
2. **δ-satisfiability.** A constraint `e ⋈ c` is decided against the
   δ-weakened bound `c ± δ·(1+|c|)` for the `δ` of `(set-option :delta d)`.
   * `unsat`: the weakened conjunction under every Boolean assignment is
     proved empty by interval pruning – a true refutation, because
     weakening only adds solutions.
   * `delta-sat`: a witness point satisfies every constraint within δ; it
     is a model of a δ-perturbation of the formula, printed as
     `delta-sat`, never claimed exact.
   * `unknown`: otherwise, and on budget exhaustion.
3. **Architecture.** dPLL over the arithmetic atoms (a Tseitin encoding
     into a private SAT instance) composed with interval constraint
     propagation per assignment: forward evaluation and backward
     contraction over the shared term DAG with outward-rounded enclosures
     ([`foundations.md`](foundations.md) §2.3), branching on the widest
     variable, blocking clauses over the implicated atoms.
4. **Soundness invariants.** Transcendental nodes stay inline (no
   purification proxies, so δ applies once per constraint); the witness
   publication check is exact rational arithmetic against the weakened
   bounds; pruning bounds carry a few ulps of slack, which is sound for
   `unsat` and leaves the witness demanding the true δ.
5. **Totalizations.** `log(x)` for `x ≤ 0` is `−∞`; `sqrt(x)` for `x < 0`
   is `0`; division by an interval that may contain zero is the whole
   line and blocks the verification of any constraint it feeds.
6. **Options.** `:delta` (a non-negative number, default `0.001`),
   `:trans-max-branches`, `:trans-max-propagations`; exhaustion of either
   budget is `Unknown`.

## 13. Nonlinear arithmetic: `nixie-nlsat`

1. **Real closed fields** (`QF_NRA`, the real part of `QF_NIRA`) are
   decided by cylindrical algebraic decomposition with the McCallum or
   Collins projection, sample points from isolating intervals, and a
   variable ordering heuristic; a `Sat` carries algebraic witness values
   (an isolating interval and a root index) through the orchestrator's
   algebraic-value channel to `(get-model)` and `(get-value)`.
2. **Integers** (`QF_NIA`) are decided by branch-and-bound over the real
   relaxation with cuts and case splits; an exhausted decomposition on a
   pure integer case is a proof of emptiness.
3. **A nonlinear atom is decided by `nixie-nlsat`, or the check is
   `Unknown`.** A relaxation (nonlinear terms over an LP, interval
   bounds, a sum-of-squares certificate) guides the search; its
   infeasibility is never a verdict.
4. **The `nlsat` feature** compiles the cell-decomposition core in or out.
   Without it a goal needing the core answers `Unknown`, never a wrong
   verdict; the linear theories are unaffected
   ([`architecture.md`](architecture.md) §4.8).

## 14. Pseudo-Boolean and finite-domain constraints

1. Cardinality and pseudo-Boolean constraints over Boolean literals are
   decided by encoding into the SAT core (totalizer, sorting networks,
   sequential counters – `nixie_sat::CardinalityEncoder` and the theory
   crate's `pb` module) or by native propagation; they add no function
   symbols to the SMT-LIB surface beyond `distinct`.
2. Finite-domain global constraints (all-different, table, regular,
   circuit, cumulative) are Rust-API constraints through the explained user
   propagator ([`extension-points.md`](extension-points.md) §4), not an
   SMT-LIB theory.
