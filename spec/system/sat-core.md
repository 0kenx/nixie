# The SAT core: `nixie-sat`

**Scope.** The CDCL solver the orchestrator drives, its preprocessing and
in-processing, its DIMACS reader and writer, its proof tracers, and the
parallel drivers that run independent cores. The core knows clauses and
literals; it knows a term only through the goals its in-processing tactics
carry.

## 1. Contract

1. **CDCL.** The search is conflict-driven clause learning: two-watched
   literals for unit propagation, First-UIP conflict analysis with clause
   minimization, VSIDS-style decision activities with decay, phase saving,
   restarts, and a learned-clause database reduced under a quality measure
   (LBD, activity, size).
2. **Incremental.** `Solver` supports assumptions (`solve_with_assumptions`)
   and user-level `push`/`pop`; a solve under assumptions that returns
   `Unsat` yields the failed assumptions, and a clause added at a level is
   retracted with it.
3. **Verdicts.** `SolverResult` is `Sat`, `Unsat` or `Unknown`. `Unknown`
   follows from an interrupt, a limit or a budget; never from a heuristic's
   preference.
4. **Determinism.** Given the same clauses, the same configuration and the
   same seed, a run produces the same search trajectory: no wall-clock
   input, no address-dependent iteration order, no nondeterministic random
   source.
5. **Thread model.** The search core is single-threaded. A `Solver` owns
   all its state, so separate solvers run on separate threads; one solver
   is never used from two threads (`&mut self` on every mutating entry
   point). `set_interrupt` attaches a caller-owned flag; when another
   thread sets it, the current `solve*` returns `Unknown` and the instance
   stays usable. Clearing the flag between solves is the caller's duty.
6. **Streams and `unsafe`.** The crate writes to no stream (diagnostics are
   `tracing` events) and carries `#![deny(unsafe_code)]` at its root; the
   clause arena (`memory`) and the cursor, trail and session kernels that
   index it are the audited opt-outs, each block stating its invariant
   ([`engineering.md`](engineering.md) §3.6).

## 2. Configuration

1. `SolverConfig` is the typed configuration; `Solver::with_config` builds
   from it and `Solver::config` reads it back. `ConfigPreset` names the
   shipped configurations: `Default`, `Industrial`, `Random`,
   `Cryptographic`, `Hardware`, `Aggressive`, `Conservative`, `Glucose`,
   `MiniSat`, `CaDiCaL`; `ConfigPreset::config()` yields each one's
   `SolverConfig`.
2. **In-processing is off by default.** `enable_inprocessing` is `false` in
   every preset except `CaDiCaL`, which runs the effort-scheduled bundle.
   Turning it on by default requires a gating policy – which instances, by
   which measured feature – not a flip (ADR
   [0003](../ADRs/0003-inprocessing-off.md)).
3. A preset is a complete configuration: two solvers built from the same
   preset name and seed behave identically. An experiment switch that is
   not part of the typed configuration is an environment variable of the
   registry ([`configuration.md`](configuration.md) §4), never a hidden
   field.
4. The branching heuristics (VSIDS, LRB, CHB, VMTF), the restart policies
   (Luby, geometric, Glucose-style, reluctant doubling) and the database
   policies (tiered, LBD-based) are selectable through `SolverConfig`; the
   default of each is the `Default` preset's.

## 3. Preprocessing and in-processing

Every technique below is sound: it preserves satisfiability, and a model of
the simplified formula is extended to a model of the original (except where
the technique is applied under a stated precondition, in which case the
precondition is checked before the technique runs).

| Family | Techniques (modules of `nixie-sat`) | When |
|---|---|---|
| Preprocessing | bounded variable elimination (`eliminate`), subsumption (`subsumption`), covered-clause elimination (`cce`), equivalent-literal substitution (`els`), failed-literal probing (`probe`), gate detection and gate subsumption (`gate`, `gate_subsume`), asymmetric branching, hyper-binary resolution (`hyper_binary`), XOR reasoning (`xor`), extended resolution (`extended_resolution`), the embedded sub-solver sweeps (`sweep`), relation factoring (`relation_factor`) | before the search, under propagation budgets, and again in-processing when enabled |
| In-processing | vivification (`vivification`), distillation (`distillation`), the pre-search techniques above at effort-scheduled points (`vivify`, `eager_sub`, `otfs`, `tiered`, `stab` switches of the environment registry) | when `enable_inprocessing` is on |
| Local search | unit-propagation-looking walk (`walk`), as a rephase action and as a model finder on satisfiable tails | under its own budget |
| Structural | symmetry breaking and cube improvement (`tactics`), cube-and-conquer (`cube`, `parallel`) | through the tactic framework of `nixie-core` |

Rules:

1. An in-processing or preprocessing technique that cannot guarantee its
   postcondition on an instance (a budget spent, a precondition failing)
   SHALL leave the formula as it found it.
2. Clause strengthening and elimination SHALL keep the proof and the model
   reconstruction consistent: a deleted clause is deleted in the proof, an
   eliminated variable is reconstructed in the model.
3. A technique that the configuration does not enable SHALL compile out or
   cost no more than an `enabled` probe per call.
4. Under a tracer a technique keeps every obligation it keeps without one.
   A clause it adds is logged; a clause it rewrites in place is logged as
   the addition of its new form and the deletion of its old; a level-0 fact
   it establishes is logged as a unit; and a step it cannot justify is not
   taken – the variable is not eliminated, the literal is not dropped –
   never taken and left out of the proof.  An elimination that cannot
   justify one of a pivot's resolvents does not eliminate the pivot.
5. A run does not depend on the process.  No pass decides what it does in
   the iteration order of a randomly seeded container: with a tracer every
   derived clause enters the database in event order, so an order that
   differs from one run to the next makes the counters and the proof differ
   with it.
6. A model is published only after every clause an elimination retired is
   checked against it, in every build.  A reconstruction that does not
   complete is `unknown`, never a `sat` with a model that satisfies
   nothing; a debug build fails loudly on the same condition.

## 4. Proofs

1. With `Solver::enable_drat_proof` or `Solver::enable_lrat_proof` called
   before the first clause is added, `solve` streams a proof in text or
   binary: every derived clause with its RUP hint chain, every deletion by
   id, the empty clause on `Unsat`. Clause minimization extends the chain
   per minimized literal; level-0 propagations are flushed to explicit
   derived units so the chain invariant holds.
2. The proof tracers (`DratTracer`, `LratTracer`, their writers,
   `ProofTrimmer`) follow the tracer/dispatcher architecture; `nixie-proof`'s
   LRAT checker verifies the transcript
   ([`proof-and-certification.md`](proof-and-certification.md) §3).
3. A proof SHALL be produced only from the clauses the solver was given and
   derived: a clause added by preprocessing without a proof step is a
   defect.
4. A DRAT proof SHALL be accepted by a checker that replays it forward and
   honours its deletions: every line is RUP on the clauses the solver holds
   when it writes it.  The clause and unit ids are kept under either
   tracer, a clause's id being the record that its line was written.
5. A soundness pin under a tracer replays its proof with the checker of
   `nixie-sat`'s integration tests, and in a debug build the search asserts
   that every clause it propagates with or deletes is one the proof holds.

## 5. DIMACS

1. **One reader.** `DimacsCnf` (CNF) and `QDimacsCnf` (QDIMACS) in
   `nixie_sat::dimacs` are the workspace's DIMACS readers; the CLI's DIMACS
   commands, the SAT presets and the examples go through them
   (ADR [0013](../ADRs/0013-cli-features.md)).
2. `DimacsCnf::parse` runs the same scanner as the solver feed
   (`DimacsParser`) through a sink that is strict: a missing header, a
   clause count that disagrees with the header, and an unterminated last
   clause are errors. The solver feed itself is lenient where a SAT
   Competition benchmark is.
3. `DimacsWriter` writes a CNF in DIMACS; a CNF the reader accepts is one
   the writer reproduces.
4. A QDIMACS problem is posed to the SMT solver as a quantified Boolean
   formula with its prefix preserved (`nixie-cli`'s `qdimacs_to_smtlib2`);
   the verdict follows the verdict contract, and `sat` comes with an
   assignment of the variables.

## 6. Beyond one core

1. **Assumption-based cores.** `UnsatCore` extracts a subset of the
   assumptions that suffices; it is the SAT-side basis of the orchestrator's
   unsat cores.
2. **AllSAT.** `AllSatEnumerator` enumerates models under a configuration
   (projection, blocking, limits); each model is distinct and satisfies the
   formula.
3. **Backbone.** `BackboneDetector` computes the literals true in every
   model, exactly or up to a filter.
4. **Parallel.** `cube_solver` runs independent `Solver` instances
   share-nothing: cube-and-conquer with a cube generator, and a
   clause-exchange buffer between peers. The portfolio of configurations
   is the CLI's ([`cli.md`](cli.md) §3). The parallel drivers SHALL return the verdict of a single core that
   established it, and a `Sat` from one peer stops the others.
5. **MaxSAT inside the core.** `nixie_sat::maxsat::MaxSatSolver` is the
   CNF-level MaxSAT of the SAT crate; the shipped MaxSAT stack is
   `nixie-opt` ([`optimization.md`](optimization.md) §1), which builds on it.

## 7. Memory

1. Clauses live in a compact arena (`ClauseArena`) with a header and inline
   literals; binary implications have their own representation in the
   implication graph; the arena is compacted under memory pressure
   (`memory_opt`) without moving a clause a watcher still references.
2. The watched-literal scheme keeps two watchers per clause; a watcher is
   moved only when its literal is falsified, and a blocker literal short-
   circuits the common hit.
3. Every buffer that grows with the search (trail, watched lists, activity
   arrays) SHALL be reusable across solves; `reset` returns the solver to a
   fresh state without freeing what a later solve will need.
