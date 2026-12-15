# Two defects in the quantifier loop

> **Study** – dated 2026-12-15; issue #169, the first of the quantifier rows
> of the tracking issue: a quadratic candidate injection that the profile
> over-read, and a hint macro that suspended an axiom its own spelling
> refutes.  `main` at `965aa1b7` is the base.

## Question

Two findings filed from the quantified sample: `inject_extra_candidates`
was called per quantifier with a linear membership test per term, and 53 %
of a Barrett cell's cycles sat in `MBQIIntegration::run`; and an implication
whose antecedent is an equality was taken as a hint macro, after which
`match_round` matched nothing and the goal stayed `unknown` where its `or`
spelling was `unsat` in a round.

## Defect 1: the pool

`run()` clears the injected-candidate pool at the start of every round;
every quantifier then offers the whole pool again, and each term's
membership was a `Vec::contains`.  The pool now keeps a hash set beside its
order: `CandidatePool` admits each term once, in the order of first arrival,
and the membership test is constant-time.  The per-quantifier call stays: a
Skolem term minted mid-round is picked up by the next quantifier, as before,
so the pool's contents and order are what they were at every point.

**What it costs and what it saves.**  The search is untouched, and the
counters prove it: 90 quantified cells (42 Barrett, 25 sledgehammer, 20
Rodin, 3 others; 20 s, pinned to one P-core), every verdict identical and
every stats line identical on the 31 cells that finish; under a one-round
budget on the 25 Barrett cells with 300 or more quantifiers, 25 of 25 stats
lines identical.  Instructions, both arms pinned and interleaved:

| cells | budget | geomean cand / base |
|---|---|---:|
| the 31 that finish in 20 s | the cap | 0.9986 (0.981–1.002) |
| 25 Barrett, ≥ 300 quantifiers | 1 round | 1.0000 (0.997–1.001) |
| `gram_lang …1117586`, 8 rounds | 8 rounds | 0.989 |
| `bird_tree …1044942`, 8 rounds | 8 rounds | 0.9998 |

So the injection is worth between nothing and about one per cent, growing
with the rounds as the pool grows – not the 53 % the annotation read off
`run`'s self time.  `perf annotate` charged the inlined `contains` with the
samples of whatever else was inlined at that line; a share read off one line
is a place to look, not a cost to remove (the lesson of
`2026-12-15-oral-messages.md`, from the other side).  The change lands as a
simplification that is free where the pool is small and cheaper where it is
not.

## Defect 2: the hint

The model finder extracts a hint from an axiom `psi(v...) => h(v...)` and
completes `h` at each tuple by `psi`'s truth there; the hint registers its
axiom as a defining source, and the solver suspends a quantifier with a
defining source in E-matching, on the premise that the table plus its pins
cover every tuple.  For `len(v0) = enat(v1) => fin(v0)` the body mentions
`v1`, which the completion never binds: the body answered no tuple, the
table was empty, and the source was registered all the same.  Nothing
instantiated the axiom.

| spelling | base | fixed |
|---|---|---|
| `(=> (= (len v0) (enat v1)) (fin v0))` | `unknown`, 14 rounds, 132 theory propagations | `unsat`, 1 round, 2 |
| `(or (not (= (len v0) (enat v1))) (fin v0))` | `unsat`, 1 round, 2 | `unsat`, 1 round, 2 |

The extraction now requires every binder free in the body to be an argument
of the hinted function.  A body with its own quantifiers is unaffected (the
set family's `(forall ((?x Elem)) …) => subset(?s1 ?s2)` carries both its
binders), and a pinned unit in `nixie-solver/tests` holds the carrying shape
in both directions.

**A wider guard, withdrawn.**  The issue names a second condition – do not
suspend a quantifier whose hint table was declined.  A guard was built: a
body that answered none of the unpinned tuples it was asked about does not
register as a defining source.  No input reaching it could be constructed
once the free-binder shape is excluded at extraction: every attempt landed
elsewhere – a one-element universe (the completion merges two unconstrained
constants), an all-pinned table, five nested binders (a `unknown` of its
own on both arms) – so the guard would have landed unreachable and untested.
It is not in the tree.

**Verdicts.**  Every 8th file of `UF/20170428-Barrett` (371 files), both
arms, 10 s, 8 jobs: `unsat` 84 / `unknown` 287 against `unsat` 84 /
`unknown` 286 / `timeout` 1; the one cell (`coinductive_list …2624751`)
answered `unknown` at the deadline on the base and was killed by the outer
timeout before its own deadline print on the fixed binary, at load 90; under
a one-round budget its stats line is identical on the two arms.  None of the
371 gains a verdict: the shape is rare in that family, and the sample's
`unknown`s are the enumeration the e-matching issue (#166) is about.

## Tests

`nixie-solver/tests/quant_hint_two_spellings.rs`: the implication refuted
like its disjunction (fails without the fix: `unknown`), the same axiom with
a failing antecedent `sat`, a carrying hint still completing its predicate
both ways.  `counterexample_tests.rs`: the pool keeps first-arrival order
and admits each term once (passes on both arms: it pins the contract the new
structure must keep; the counters above are the evidence that it does).

## Gates

`just test`, `just verify`, `just test-doc`, `just parity` green at the
landing commit.

## Reproduction

```sh
cat > hint.smt2 <<'SMT'
(set-logic UF)
(declare-sort L 0)(declare-sort E 0)(declare-sort Nat 0)
(declare-fun len (L) E)(declare-fun enat (Nat) E)(declare-fun fin (L) Bool)
(declare-fun xs () L)(declare-fun k () Nat)
(assert (not (fin xs)))
(assert (= (len xs) (enat k)))
(assert (forall ((v0 L) (v1 Nat)) (=> (= (len v0) (enat v1)) (fin v0))))
(check-sat)
SMT
nixie --stats hint.smt2
f=smt-lib/non-incremental/UF/20170428-Barrett/cdt-cade2015/nada/distro/gram_lang/x2015_09_10_16_48_17_702_1117586.smt_in.smt2
for r in 2 4 8; do for b in <base> <fixed>; do
    taskset -c 5 perf stat -e cpu_core/instructions/u $b --mbqi-max-rounds $r "$f"; done; done
```
