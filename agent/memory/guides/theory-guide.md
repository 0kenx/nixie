> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `a0997bc6`
> (2026-11-28) with the `nixie` binary built with default features; a
> statement here may be stale by the time you read it – re-run the example.

# Theory guide

What each theory accepts, how it decides, and what to expect. The
semantics and obligations are in [`spec/system/theories.md`](../../../spec/system/theories.md);
this page records how the tree behaves. Every example was run against the
binary named in the header; the "today" column is what to re-verify.

## EUF and the arithmetic theories

| Theory | Logic(s) | Decided by | Today |
|---|---|---|---|
| Uninterpreted functions | `QF_UF`, `UF…` | congrence closure | decided |
| Linear integer arithmetic | `QF_LIA`, `LIA` | simplex with branch-and-bound and cuts | decided on bounded goals; `unknown` on some unbounded ones |
| Linear real arithmetic | `QF_LRA`, `LRA` | simplex with infinitesimals | decided |
| Mixed | `QF_LIRA`, `ALL` | one tableau, per-variable integrality | decided |
| Difference logic | `QF_IDL`, `QF_RDL` | negative-cycle detection | decided |
| UTVPI | – | doubled graph | decided |
| Nonlinear integers | `QF_NIA` | branch-and-bound over a relaxation, cuts | often `unknown` on hard goals |
| Nonlinear reals | `QF_NRA`, `QF_NIRA` | cylindrical algebraic decomposition (`nlsat`) | `x² = 2` gives an algebraic witness; `x² + y² = 1 ∧ x = y` answers `unknown` today |

```smt2
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (= x y))
(assert (> (f x) (f y)))          ; unsat: congruence
(check-sat)
```

An algebraic value prints as `(root-obj poly index)`, an isolating interval
with a root index; `(get-value (x))` shows it.

## Bit-vectors

Decided by bit-blasting after word-level rewriting. Widths are unlimited;
`(_ bv1024 10)` wraps as the standard says; `bvudiv x 0` is the all-ones
value.

```smt2
(set-logic QF_BV)
(declare-const x (_ BitVec 8))
(assert (= (bvudiv x #x00) #x01))   ; unsat: bvudiv by zero is #xff
(check-sat)
```

The dedicated bit-vector path takes pure `QF_BV` goals; a goal with
arithmetic or arrays takes the general combination path.

## Arrays

Read-over-write, congruence and extensionality, instantiated lazily.

```smt2
(set-logic QF_AX)
(declare-const a (Array Int Int))
(declare-const i Int)
(assert (= (select (store a i 5) i) 5))   ; the axiom itself
(check-sat)                               ; sat
```

A `QF_AX`/`QF_ALIA` goal with long store chains is decided, at a cost that
grows with the chain depth.

## Strings

Word equations, lengths and regular expressions. The fragment decided today
is narrow: a goal that needs a length parity argument answers `unknown`.

```smt2
(set-logic QF_S)
(declare-const s String)
(declare-const t String)
(assert (= (str.++ s t) "abc"))
(assert (= (str.len s) (str.len t)))      ; unknown today (3 is odd)
(check-sat)
```

`(get-value ((str.len s)))` prints the term rather than a numeral today –
read the length from the model's string instead.

## Floating point

Bit-blasted per SMT-LIB semantics, with the hybrid dispatch for symbolic
arithmetic ([`fp-hybrid.md`](fp-hybrid.md)). Decided on concrete-heavy
goals; many symbolic goals answer `unknown` today.

## Datatypes

```smt2
(set-logic QF_DT)
(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))
(declare-const l List)
(assert (not (= l nil)))
(assert (= (head l) 7))
(check-sat)                               ; sat
(get-value (l (head l)))                  ; ((l (cons 7 nil)) ((head l) 7))
```

The grammar wraps every constructor in its own parentheses (§4.6 of
[`getting-started.md`](getting-started.md)); parametric datatypes are not
accepted.

## Sets and bags

Finite sets and bags with cardinality; decided on goals whose shape is
fixed by the assertions.

```smt2
(set-logic ALL)
(declare-const s (Set Int))
(assert (= (set.card s) 3))
(assert (set.member 4 s))
(assert (not (set.member 6 s)))
(check-sat)                               ; sat
(get-value (s))                           ; ((s (set.union (set.union (set.singleton 4) (set.singleton 5)) (set.singleton 0))))
```

`set.choose` and `bag.choose` denote a member of a nonempty set or bag.

## Sequences

`Seq T` with `seq.empty`, `seq.unit`, `seq.++`, `seq.len`, `seq.nth`,
`seq.extract`, `seq.update`: decided by an exact finite-shape reduction
when the length is fixed by the assertions; `unknown` when it is not.

```smt2
(set-logic ALL)
(declare-const q (Seq Int))
(assert (= (seq.len q) 2))
(assert (= (seq.nth q 0) 7))
(check-sat)                               ; sat
```

See [`sequences.md`](sequences.md).

## Finite fields

`(_ FiniteField p)` and `(_ BinaryField k)` with `ff.add`, `ff.mul`,
`ff.neg`, `ff.bitsum`; decided by Gröbner-basis methods with certificates.
See [`finite-fields.md`](finite-fields.md).

```smt2
(set-logic QF_FF)
(declare-const x (_ FiniteField 7))
(assert (= (ff.mul x x) #f2m7))
(check-sat)                               ; sat
```

## Transcendentals

`exp`, `log`, `sin`, `cos`, `atan`, `sqrt` over `Real` in `QF_NRT`, by
δ-satisfiability: `unsat` exact, `delta-sat` a witness within δ, else
`unknown`. See [`transcendental.md`](transcendental.md).

## Quantifiers

Instantiation (MBQI and e-matching), not a decision procedure:
[`quantifiers.md`](quantifiers.md).

## Combining theories

Equality sharing in `TheoryManager`; a shared term's equality is routed to
every theory that owns it. Combining theories costs arrangement case
splits; a formula that shares few terms between theories combines cheaply.
