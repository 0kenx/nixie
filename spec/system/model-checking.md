# Model checking: `nixie-spacer`

**Scope.** Property-directed reachability and bounded model checking for
constrained Horn clauses over Nixie's theories, through the solver as the
SMT oracle. The crate is a client of the orchestrator
([`architecture.md`](architecture.md) §4.6): it changes no solver contract.

## 1. Input

1. A **CHC system** (`ChcSystem`): predicates (`Predicate`, `PredicateApp`)
   over Nixie sorts, rules (`Rule`: head, body, constraints) parsed by
   `ChcParser` from the SMT-LIB Horn-clause format or the CHC-COMP format
   (`chccomp`), or built in Rust.
2. A **transition system** (`Bmc`, `BmcConfig`): an initial predicate, a
   next-state action, the invariant(s); BMC unrolls to a bound.
3. The SMT oracle is `nixie-solver` through `smt::SmtSolver`, with the
   theories of the underlying solver available to the clauses.

## 2. What the engine reports

1. `SpacerResult` is one of: **safe** – an inductive invariant that
   implies every assertion is disproved, i.e. no assertion is reachable
   (`SafetyProof`, a `ProofBuilder` script of the frames); **unsafe** – a
   counterexample (`Pob` chain, a satisfying assignment of the rules along
   a derivation of an assertion); **unknown** – the oracle answered
   `unknown` on a query, a budget was spent, or the system is outside the
   fragment the engine decides.
2. A reported invariant SHALL be inductive: `Init ⇒ F₀`, `Fᵢ ∧ Trans ⇒ F'ᵢ`
   (relative to the next frame), and it SHALL exclude every assertion. The
   engine checks these before reporting `safe`.
3. A reported counterexample SHALL be a finite derivation of an assertion
   from facts through the rules, with every constraint satisfied by the
   witness – checked by the oracle before it is reported.
4. An `unknown` from the oracle on any query is the engine's `unknown`;
   the engine never treats an undecided query as sat or unsat.

## 3. How it decides

1. **PDR/IC3** (`pdr::Spacer`): a sequence of frames (`FrameManager`) of
   clauses (`Lemma`) over the predicates, proof obligations (`Pob`) popped
   from a queue and either blocked by a frame or generalised
   (`Generalizer`: MIC – minimal inductive clauses – and CTG –
   counterexample-guided); a frame equal to its predecessor is the invariant.
2. **Generalization** is sound: a generalised clause is implied by the
   frame together with the transition relation, checked by the oracle;
   model-based projection (`MbpResult`) selects the literals.
3. **BMC** (`bmc`) unrolls the system to a bound and asks the oracle for a
   violation at each depth; K-induction extends it; the hybrid engine
   switches between BMC and PDR by configuration.
4. **Beyond the basics**: abduction, recursive rule analysis, nonlinear
   rule support, interpolation (`Interpolator`) between frames, and the
   invariant-synthesis helpers (`invariant`: Houdini-style inference and
   template-based synthesis). Each reports through the same result type and
   the same obligations.
5. **Determinism**: the engine is deterministic for a system, a
   configuration and a seed.

## 4. Reach

The library `nixie_spacer` and the meta-crate's `nixie::spacer` (feature
`spacer`), and the `nixie` binary: a script whose logic is `HORN` is
parsed by `ChcCompParser` and solved by `Spacer` ([`cli.md`](cli.md) §1.1,
issue #207). The CLI's interpolation mode ([`cli.md`](cli.md) §5) uses the
proof crate's interpolants, not this engine.

The corpus that measures it is CHC-COMP'26's LIA-Lin, LIA and LRA-Lin
tracks, fetched by `bench/chc/fetch.sh` at a pinned commit; the verdicts
the competition recorded are in `bench/chc/expected.tsv` and
`bench/chc/chc.py` runs and compares (`bench/chc/README.md`). The
baseline is Eldarica 2.3; its run and nixie's are recorded beside them.
