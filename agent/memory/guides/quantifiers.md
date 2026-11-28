> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `a0997bc6`
> (2026-11-28) with the `nixie` binary built with default features; a
> statement here may be stale by the time you read it – re-run the example.

# Quantifiers

Quantifiers are handled by instantiation inside the CDCL(T) loop, not by a
decision procedure; the obligations are in
[`spec/system/solver.md`](../../../spec/system/solver.md) §7. This page is
what to expect and how to write formulas that converge.

## 1. The two engines

```
check
 ├─ e-matching round   instantiate on triggers against the current E-graph
 │    new instances?  → lemmas → continue the search
 └─ MBQI round         look for a candidate model, evaluate each ∀ body on
                       relevant ground terms, add a falsifying instance
      counterexample? → lemma → continue
      none?           → the model satisfies the quantifiers → sat
      budget spent?   → unknown
```

- **E-matching** fires on triggers: `:pattern` annotations (not parseable
  from SMT-LIB today, see §4) and inferred triggers on uninterpreted
  function heads.
- **MBQI** (model-based quantifier instantiation) finds ground terms that
  falsify a quantifier in the current candidate model and adds them as
  lemmas; a model is published only once every universal quantifier has
  been certified in it.
- Neither is complete; exhaustion of the round budget
  (`(set-option :mbqi-max-rounds N)`, `Solver::set_mbqi_max_rounds`) is
  `unknown` with `:reason-unknown incomplete`.

## 2. What works

**A finite range in the body** gives the instantiation a finite domain:

```smt2
(set-logic LIA)
(assert (forall ((x Int)) (=> (and (>= x 0) (<= x 10)) (>= (+ x 1) 1))))
(check-sat)                               ; sat
```

**A ground instance to anchor on**: a quantifier whose body mentions a
function that also appears in a ground term gets instantiations from that
term:

```smt2
(set-logic UFLIA)
(declare-fun f (Int) Int)
(declare-const a Int)
(assert (forall ((x Int)) (= (f x) x)))
(assert (= (f a) 5))
(assert (> a 7))                          ; unsat: instantiating x := a gives a = 5
(check-sat)
```

**Existentials** are skolemized or expanded:

```smt2
(set-logic LIA)
(declare-const y Int)
(assert (exists ((x Int)) (and (> x 0) (= y (+ x 5)))))
(assert (< y 6))                          ; unsat: y >= 6
(check-sat)
```

**A trivially true alternation** is decided by MBQI:

```smt2
(set-logic LIA)
(assert (forall ((x Int)) (exists ((y Int)) (> y x))))
(check-sat)                               ; sat
```

## 3. What does not

- An unbounded universal with no ground anchor and no finite range: the
  instantiation has nothing to instantiate on and the check ends
  `unknown` or runs to its budget.
- A body that needs a lemma the instantiation cannot synthesize
  (induction): `∀ n. n ≥ 0 ⇒ fib(n) ≥ 0` is not established.
- Nested quantifiers with dependencies the engines do not skolemize
  faithfully: `unknown`.
- A budget of `0` rounds: `unknown` immediately – useful to see what the
  quantifier-free part alone decides.

## 4. Triggers

`:pattern` and `:no-pattern` annotations do not parse today (the bound
variable inside the pattern is reported as an unknown symbol), so the
engines run on inferred triggers only. When that is fixed, the standard
syntax applies:

```smt2
(assert (! (forall ((x Int)) (= (f x) x)) :pattern ((f x))))
```

Until then, shape the formula so inference finds a trigger: an uninterpreted
function head in the body, applied to the bound variable.

## 5. Recursive definitions

`define-fun-rec` and `define-funs-rec` are unfolded under fuel by the
recfun driver: the unfolding either saturates (a verdict), yields a model
with the defined functions evaluated (`sat`), or ends `unknown` in finite
time.

```smt2
(set-logic ALL)
(define-fun-rec fib ((n Int)) Int (ite (< n 2) n (+ (fib (- n 1)) (fib (- n 2)))))
(declare-const n Int)
(assert (= n 5))
(assert (= (fib n) 5))                    ; sat
(check-sat)
```

## 6. Writing quantifier-friendly formulas

1. Put a finite range on every quantified variable you can.
2. Mention the bound variable under a function head that also occurs in a
   ground term.
3. Keep the body quantifier-free and linear where possible; a nonlinear
   body under a quantifier is the slowest combination.
4. Prefer one quantifier over a nesting; skolemization of alternations is
   best-effort.
5. Check what the quantifier-free fragment alone decides
   (`:mbqi-max-rounds 0`) to see whether the quantifiers are the problem.
