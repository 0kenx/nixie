# Nixie Architecture

**Last Updated:** 2026-07-31 (v0.3.1)

## 1. Project Overview

### What is Nixie?

Nixie is a next-generation **Satisfiability Modulo Theories (SMT) solver** written entirely in pure Rust. It implements a modular CDCL(T) architecture that closely follows the design of Z3 while leveraging Rust's safety guarantees and modern features.

**Project Statistics** (measured via `tokei`/`cargo nextest` at the time of this update – see `README.md` for the always-current figures):
- 438,793 lines of production Rust code (547,739 total including comments/blank lines, 1,236 files)
- 9,668 tests passing, 8 skipped (`cargo nextest run --workspace --all-features`), plus 110 doc-tests
- 17 workspace crates (`cargo metadata`)
- Z3 parity is honestly measured per-logic, not a single percentage – 168/168 Correct, 0 Wrong, 0 Inconclusive, 0 Timeout, 0 Error on the extended 19-logic / 168-benchmark differential suite (`bench/z3_parity`) against a real z3 4.15.4 binary under the honest comparator (`Unknown` never counts as a match), with all 19 logic families at 100% of that suite. That is a statement about the differential parity suite, not a blanket "100% Z3 compatibility" claim; see `README.md`'s "Z3 Parity" section for the full breakdown before relying on any summary number

### Key Differentiators vs Z3

| Feature | Z3 | Nixie |
|---------|-----|------|
| **Language** | C++ | Pure Rust (no FFI, memory-safe) |
| **WASM Bundle** | ~20MB | Target <2MB |
| **Machine-Checkable Proofs** | Generic proofs | DRAT, Alethe, LFSC + **Coq/Lean/Isabelle exports** |
| **Spacer/PDR** | Yes | Yes (missing in CVC5, Yices, most Z3 clones) |
| **Parallelism** | Limited | Native multi-core (Rayon portfolio, work-stealing) |
| **Memory Safety** | Manual C++ | Guaranteed by Rust ownership system |
| **Craig Interpolation** | Yes | McMillan, Pudlak, Huang + theory support |

---

## 2. Crate Dependency Graph

```
                              +-----------+
                              |   nixie    |  (meta-crate: unified API)
                              +-----+-----+
                                    |
           +------------------------+-------------------------+
           |                        |                         |
           v                        v                         v
    +------------+           +------------+            +------------+
    | nixie-cli   |           | nixie-wasm  |            | nixie-opt   |
    | (CLI front)|           | (WASM bind)|            | (MaxSAT/OMT)
    +-----+------+           +-----+------+            +-----+------+
          |                        |                         |
          +------------------------+-------------------------+
                                   |
                            +------+------+
                            | nixie-solver |  (CDCL(T) orchestration)
                            +------+------+
                                   |
           +-----------------------+-----------------------+
           |                       |                       |
           v                       v                       v
    +-------------+        +---------------+       +--------------+
    | nixie-spacer |        | nixie-theories |       | nixie-proof   |
    | (PDR/CHC)   |        | (EUF,LRA,BV..)|       | (DRAT,Alethe)|
    +------+------+        +-------+-------+       +------+-------+
           |                       |                      |
           |           +-----------+-----------+          |
           |           |                       |          |
           |           v                       v          |
           |     +----------+          +-----------+      |
           |     | nixie-sat |          | nixie-nlsat|      |
           |     | (CDCL)   |          | (CAD/NRA) |      |
           |     +-----+----+          +-----+-----+      |
           |           |                     |            |
           |           +----------+----------+            |
           |                      |                       |
           +----------------------+-----------------------+
                                  |
                           +------+------+
                           | nixie-math   |  (polynomials, simplex, LP)
                           +------+------+
                                  |
                           +------+------+
                           | nixie-core   |  (AST, sorts, parser, tactics)
                           +-------------+
```

### Dependency Summary

| Crate | Depends On | Provides |
|-------|------------|----------|
| **nixie-core** | None (foundation) | AST, sorts, SMT-LIB2 parser, tactics, rewriters |
| **nixie-math** | num-rational, num-bigint | Polynomials, simplex, intervals, LP, Grobner bases |
| **nixie-sat** | nixie-core | CDCL SAT solver with VSIDS/LRB/VMTF/CHB |
| **nixie-theories** | nixie-core, nixie-sat | EUF, LRA, LIA, BV, Arrays, Strings, FP, Datatypes, Transcendentals (δ-sat) |
| **nixie-nlsat** | nixie-core, nixie-math | Non-linear arithmetic (CAD, NRA/NIA) |
| **nixie-proof** | nixie-core, (nixie-sat optional) | DRAT, Alethe, LFSC, Coq/Lean/Isabelle exports |
| **nixie-solver** | nixie-core, nixie-sat, nixie-theories | CDCL(T) orchestration, SMT-LIB2 execution |
| **nixie-spacer** | nixie-core, nixie-solver | PDR/IC3, CHC solving, BMC, invariant synthesis |
| **nixie-opt** | nixie-core, nixie-sat, nixie-solver | MaxSAT, OMT, Pareto optimization |
| **nixie-cli** | nixie-core, nixie-solver | Command-line interface, LSP server |
| **nixie-wasm** | nixie-core, nixie-solver | WebAssembly bindings for browsers |

---

## 3. Key Algorithms by Crate

### nixie-core (Foundation)

**Purpose:** Core data structures and utilities used by all other crates.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **AST** | Hash-consed terms, DAG traversal, pattern matching |
| **Sorts** | Parametric sorts, sort inference, recursive datatypes |
| **Parser** | Winnow-based SMT-LIB2 parser (define-fun, define-sort, datatypes) |
| **Tactics** | Simplify, propagate-values, ctx-simplify, bit-blast, ackermannize |
| **Congruence Closure** | Backtrackable union-find with explanation tracking |
| **E-graph** | Incremental merging, cost-based extraction |
| **Scripting** | Rhai-based custom tactics |

### nixie-math (Mathematical Foundations)

**Purpose:** Mathematical algorithms for arithmetic theories.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **Simplex** | Revised simplex with Bland/Dantzig/Steepest-edge pivoting, dual simplex |
| **Polynomials** | Multivariate polynomial arithmetic, GCD, factorization, Karatsuba multiplication |
| **Root Isolation** | Sturm sequences, bisection, Descartes' rule of signs |
| **Intervals** | Interval arithmetic, bound propagation, convex hull |
| **Grobner Bases** | Buchberger's algorithm, F4/F5 |
| **Real Closure** | Algebraic number arithmetic, root isolation |
| **Number Theory** | Miller-Rabin primality, Pollard rho, Chinese Remainder Theorem |
| **Linear Algebra** | QR/Cholesky decomposition, matrix inverse, gradient/Hessian |

### nixie-sat (CDCL SAT Solver)

**Purpose:** High-performance propositional SAT solving.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **Core CDCL** | Two-watched literals, First-UIP conflict analysis |
| **Branching** | VSIDS, LRB, VMTF, CHB, phase saving |
| **Restarts** | Luby, geometric, Glucose-style dynamic restarts |
| **Clause Management** | 3-tier system (Core/Mid/Local), LBD-based deletion |
| **Preprocessing** | Variable elimination, subsumption, BCE, BVE, failed literal probing, SAT sweeping (kitten) |
| **Inprocessing** | Vivification, distillation, clause strengthening, effort-scheduled SAT sweeping (equivalence/backbone via embedded sub-solver) |
| **Local Search** | WalkSAT, ProbSAT integration |
| **Parallelism** | Cube-and-conquer, portfolio with clause sharing |
| **ML Integration** | Online learning for branching/restart decisions |
| **Proof Generation** | DRAT/LRAT proof logging |

### nixie-theories (Theory Solvers)

**Purpose:** Modular theory solvers for SMT.

| Theory | Algorithm/Technique |
|--------|---------------------|
| **EUF** | Congruence closure, E-matching for quantifiers, MBQI |
| **LRA** | Simplex with strict inequalities (infinitesimals), Farkas lemmas |
| **LIA** | Branch-and-bound, Gomory/MIR/CG cuts, strong branching, feasibility pump |
| **Mixed (LIRA)** | One tableau, per-variable integrality from each term's sort (Z3's `theory_mi_arith`); the default for an unset/`ALL` logic |
| **Difference Logic** | Bellman-Ford graph-based algorithm |
| **UTVPI** | Doubled graph algorithm (Unit Two Variable Per Inequality) |
| **BitVectors** | Bit-blasting with AIGS, word-level propagators |
| **Arrays** | Read-over-write, extensionality, lazy axiom instantiation |
| **Strings** | Brzozowski derivatives, automata-based regex, word equations |
| **Floating-Point** | IEEE 754 with bit-blasting, rounding modes |
| **Datatypes** | ADT with constructors, testers, selectors |
| **Transcendentals** | dReal-style δ-satisfiability: dPLL over arithmetic atoms, per-assignment interval constraint propagation with rigorous outward-rounded enclosures (`exp`/`log`/`sin`/`cos`/`atan`/`sqrt`; `unsat` exact, `delta-sat` witness, else `unknown` – `docs/TRANS.md`) |
| **Pseudo-Boolean** | Cardinality constraints, PB-specific propagation |
| **Finite Graphs** | Reified directed reachability/acyclicity over fixed vertex universes; explained user-propagator integration (`docs/GRAPH.md`) |
| **Guarded FSMs** | MonoSAT-style NFA acceptance of constant words with symbolic transition guards, lowered to graph reachability (`docs/FSM.md`) |
| **CP Globals** | Finite-domain all-different/table/regular/circuit/cumulative; explained user-propagator integration (`docs/CP.md`) |
| **Exact Heaplets** | Dedicated Rust API for Boolean combinations of `emp`, integer points-to, and separating conjunction; QF_LIA reduction and independently validated concrete heaps (`docs/HEAP.md`) |
| **Generic sequences** | Native `Seq T`, exact finite-shape reduction and independent model validation; [fragment and interoperability](NATIVE_SEQUENCES.md) |
| **Theory Combination** | Equality sharing between the theories, written directly in `nixie-solver`'s `TheoryManager` (`nixie-solver/src/solver/theory_manager.rs`): the SAT core's equalities over shared terms are routed to each theory (`pending_equalities`, `processed_equalities`, `asserted_arith_eqs` and their trails), numeric equalities get the trichotomy case split, and the arrangement is decided at the final check. A parallel framework (`nixie-solver/src/combination/`: coordinator, advanced Nelson-Oppen, convexity, partition refinement, 10.8K lines) was never called by the solver and was removed in issue #60. |

### nixie-nlsat (Non-linear Arithmetic)

**Purpose:** Solving non-linear real/integer arithmetic.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **CAD** | Cylindrical Algebraic Decomposition (McCallum/Collins projection) |
| **Cell Decomposition** | Lifting phase, sample point selection |
| **Root Isolation** | Sturm sequences, interval bisection |
| **Variable Ordering** | Brown's heuristic, degree-based, activity-based (VSIDS-like) |
| **NIA** | Branch-and-bound for integers, Gomory/split cuts |
| **Parallel Projection** | Rayon-based parallel CAD projection |
| **Optimizations** | Polynomial evaluation cache, discriminant analysis, bound propagation |

### nixie-proof (Proof Generation)

**Purpose:** Machine-checkable proof production and verification.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **DRAT** | SAT proof format (text/binary), clause addition/deletion recording |
| **Alethe** | SMT proof format with standard rules |
| **LFSC** | Logical Framework with Side Conditions (CVC5 compatible) |
| **Theorem Provers** | Coq, Lean 3/4, Isabelle/HOL exports |
| **Proof Checking** | Internal verification, Carcara compatibility |
| **Craig Interpolation** | McMillan, Pudlak, Huang algorithms |
| **Proof Operations** | Trimming, compression, merging, slicing, normalization |
| **Proof Learning** | Pattern extraction, template identification, fingerprinting |

### nixie-solver (CDCL(T) Orchestration)

**Purpose:** Main SMT solving engine.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **CDCL(T)** | Lazy SMT with theory callbacks |
| **Encoding** | Tseitin transformation, polarity-aware |
| **Theory Integration** | Eager/lazy theory checking, propagation |
| **Preprocessing** | Unit propagation, pure literal detection, simplification |
| **Model Generation** | Model extraction, evaluation, minimization |
| **Unsat Core** | Core extraction, greedy minimization |
| **Optimization** | Lexicographic, Pareto, iterative optimization |
| **Context Management** | Push/pop, incremental solving |

### nixie-spacer (PDR/CHC Solving)

**Purpose:** Property Directed Reachability for software verification.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **PDR/IC3** | Frame sequence management, proof obligations, propagation |
| **CHC** | Constrained Horn Clause representation, rule parsing |
| **Generalization** | MIC (Minimal Inductive Clause), CTG (Counterexample-guided) |
| **Invariant Synthesis** | Houdini algorithm, template-based inference |
| **BMC** | Bounded model checking, K-induction |
| **Parallelism** | Portfolio solver, parallel frame solving, distributed PDR |
| **Theories** | LIA/LRA, Arrays, BitVectors support |

### nixie-opt (Optimization)

**Purpose:** MaxSAT and Optimization Modulo Theories.

| Component | Algorithm/Technique |
|-----------|---------------------|
| **MaxSAT** | Fu-Malik, OLL, MSU3, PMRES, RC2, MaxHS, IHS |
| **Weighted MaxSAT** | WMax (stratified), SortMax (sorting networks) |
| **Encodings** | Totalizer, sequential counter, pairwise, cardinality networks |
| **OMT** | Binary/linear/geometric search optimization |
| **Pareto** | Multi-objective, Pareto front enumeration |
| **LNS** | Large Neighborhood Search with restart strategies |
| **SLS** | Stochastic Local Search hybrid |
| **Preprocessing** | Soft clause preprocessing, BVE, hardening |
| **WCNF** | MaxSAT competition format parser |

### nixie-cli (Command-Line Interface)

**Purpose:** User-facing command-line solver.

| Feature | Description |
|---------|-------------|
| **Input Formats** | SMT-LIB2, DIMACS CNF, QDIMACS |
| **Output Formats** | SMT-LIB2, JSON, YAML |
| **Interactive** | REPL with syntax highlighting, tab completion |
| **Parallelism** | Portfolio solving, parallel file processing |
| **Analysis** | Query complexity analysis, auto-tuning |
| **Integration** | LSP server, CI/CD helpers, shell completions |
| **Diagnostics** | Proof checking, dependency analysis, tutorial mode |

### nixie-wasm (WebAssembly)

**Purpose:** Browser-based SMT solving.

| Feature | Description |
|---------|-------------|
| **API** | Full solver API (declare, assert, check-sat, get-model) |
| **Async** | True async with event loop yielding, cancellation |
| **Builders** | Formula builders (mkEq, mkAnd, mkOr, mkBvAdd, etc.) |
| **Optimization** | minimize, maximize, assertSoft (MaxSMT) |
| **Framework Wrappers** | React, Vue, Svelte, Deno |
| **TypeScript** | Full type declarations |

---

## 4. Data Flow

### Solving a Query (High-Level)

```
                          SMT-LIB2 Script
                                |
                                v
                    +------------------------+
                    |      nixie-core         |
                    |    (Parser + AST)      |
                    +------------------------+
                                |
                         Parsed Terms
                                |
                                v
                    +------------------------+
                    |     nixie-solver        |
                    |   (CDCL(T) Engine)     |
                    +------------------------+
                                |
            +-------------------+-------------------+
            |                   |                   |
            v                   v                   v
    +--------------+    +---------------+    +--------------+
    |   nixie-sat   |    | nixie-theories |    | nixie-proof   |
    | (SAT Core)   |    | (Theory Check)|    | (Proof Log)  |
    +--------------+    +---------------+    +--------------+
            |                   |
            v                   v
    +------------------------------------------+
    |              SAT/UNSAT/UNKNOWN           |
    |         (+ Model/Core/Proof)             |
    +------------------------------------------+
```

### Detailed Solve Flow

1. **Parsing** (nixie-core)
   - SMT-LIB2 script is tokenized and parsed
   - Terms are hash-consed for sharing
   - Sorts are inferred and validated

2. **Preprocessing** (nixie-solver, nixie-core)
   - Tactics applied (simplify, propagate-values)
   - Formula simplified and normalized
   - CNF-like structure prepared

3. **Encoding** (nixie-solver)
   - Boolean skeleton created via Tseitin encoding
   - Theory atoms assigned Boolean variables
   - Constraints registered with theories

4. **CDCL(T) Loop** (nixie-solver, nixie-sat)
   ```
   while not done:
       # SAT solver makes decisions
       propagate()              # Boolean Constraint Propagation

       if conflict:
           analyze_conflict()   # First-UIP, learn clause
           backtrack()
       else:
           theory_check()       # Check theories (nixie-theories)

           if theory_conflict:
               add_theory_lemma()
           elif all_assigned:
               return SAT with model
   ```

5. **Theory Checking** (nixie-theories)
   - Each theory checks its constraints
   - EUF: Congruence closure
   - LRA: Simplex feasibility
   - BV: Bit-blasting or word-level
   - Conflicts generate theory lemmas

6. **Result Production**
   - **SAT**: Model extracted from assignments
   - **UNSAT**: Core extracted, proof generated
   - **UNKNOWN**: Resource limits or incomplete theory

---

## 5. Extension Points

Each recipe below is a doc-test in the crate it names (`cargo test --doc
--workspace --all-features` runs them), so the signatures are the code's.

### Adding a New Theory

`nixie_theories::Theory` is the one trait in the workspace that describes a
theory solver (`nixie-theories/src/theory.rs`):

```rust
pub trait Theory: Send + Sync {
    fn id(&self) -> TheoryId;
    fn name(&self) -> &str;
    fn can_handle(&self, term: TermId) -> bool;
    fn assert_true(&mut self, term: TermId) -> Result<TheoryResult>;
    fn assert_false(&mut self, term: TermId) -> Result<TheoryResult>;
    fn check(&mut self) -> Result<TheoryResult>;
    fn push(&mut self);
    fn pop(&mut self);
    fn reset(&mut self);
    fn get_model(&self) -> Vec<(TermId, TermId)> { … }
}
```

`TheoryResult` is `Sat`, `Unsat(Vec<TermId>)` (the terms that refute the
assignment), `Propagate(Vec<(TermId, Vec<TermId>)>)` or `Unknown`. The ten
theory solvers of `nixie-theories` implement it (arithmetic, bit-vectors,
EUF, arrays, datatypes, floats, strings, sets, `nlsat`, quantifiers).

A theory that integrates through the trait alone is registered on the
solver, and nothing in `nixie-solver/src/solver/theory_manager.rs` changes
for it. `Solver::register_theory` makes it heard on every asserted term
(`assert_true`/`assert_false`, for the terms it `can_handle`), scoped with
the search (`push`/`pop`, and `reset` with `Solver::reset`), and checked at
every final check (`check`, after the built-in theories' own): an `Unsat`
becomes a conflict clause over the theory's terms through the path every
theory's does; an `Unknown` makes the answer `unknown`, never a `sat` the
theory did not give. The registry behind this is
`theory_manager/registry.rs`; `theory_manager/registry_tests.rs` pins each
of those behaviours.

```rust
use nixie_core::ast::{TermId, TermManager};
use nixie_solver::{Solver, SolverResult};
use nixie_theories::{Theory, TheoryCheckResult, TheoryId};

struct AtomBudget { max: usize, shown: Vec<TermId>, marks: Vec<usize> }

impl Theory for AtomBudget {
    fn id(&self) -> TheoryId { TheoryId::Bool }
    fn name(&self) -> &str { "atom-budget" }
    fn can_handle(&self, _term: TermId) -> bool { true }
    fn assert_true(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
        self.shown.push(term);
        Ok(TheoryCheckResult::Sat)
    }
    fn assert_false(&mut self, term: TermId) -> nixie_core::Result<TheoryCheckResult> {
        self.shown.push(term);
        Ok(TheoryCheckResult::Sat)
    }
    fn check(&mut self) -> nixie_core::Result<TheoryCheckResult> {
        Ok(if self.shown.len() > self.max {
            TheoryCheckResult::Unknown // never a `Sat` it cannot back
        } else {
            TheoryCheckResult::Sat
        })
    }
    fn push(&mut self) { self.marks.push(self.shown.len()); }
    fn pop(&mut self) {
        if let Some(mark) = self.marks.pop() { self.shown.truncate(mark); }
    }
    fn reset(&mut self) { self.shown.clear(); self.marks.clear(); }
}

let mut solver = Solver::new();
solver.register_theory(Box::new(AtomBudget { max: 0, shown: Vec::new(), marks: Vec::new() }));
let mut manager = TermManager::new();
let x = manager.mk_var("x", manager.sorts.int_sort);
solver.assert(manager.mk_gt(x, manager.mk_int(0)), &mut manager);
assert_eq!(solver.check(&mut manager), SolverResult::Unknown);
```

A theory that needs to *decide* its own sort – new `TermKind`s, a new sort,
axioms, model construction – is a larger matter and follows the pattern of
the existing ones: the sort and term kinds in `nixie-core` (`sort/`,
`ast/term.rs`, the SMT-LIB parser under `smtlib/`), the solver behind
`impl Theory` in `nixie-theories`, and its encoding into the SAT core and
final-check pass in `nixie-solver/src/solver/` (`encode.rs`, the
`check_*.rs` passes). The four theories `TheoryManager` is written against
– EUF, arithmetic, bit-vectors, difference logic – are reached through the
trait too (`TheoryRegistry`), by concrete type where the combination needs
it.

### Adding a New Tactic

A tactic implements `nixie_core::tactic::Tactic` (`nixie-core/src/tactic/core/mod.rs`):

```rust
pub trait Tactic: Send + Sync {
    fn name(&self) -> &str;
    fn apply(&self, goal: &Goal) -> Result<TacticResult>;
    fn description(&self) -> &str { "" }
}
```

`Goal` holds the assertions as `TermId`s; `TacticResult` is `Solved(SolveResult)`,
`SubGoals(Vec<Goal>)`, `NotApplicable` or `Failed(String)`. The combinators
`ThenTactic`, `OrElseTactic` and `RepeatTactic` compose tactics.

```rust
use nixie_core::ast::{TermId, TermManager};
use nixie_core::error::Result;
use nixie_core::tactic::{Goal, Tactic, TacticResult};

struct DropFalse;

impl Tactic for DropFalse {
    fn name(&self) -> &str { "drop-false" }
    fn apply(&self, goal: &Goal) -> Result<TacticResult> {
        if goal.assertions.is_empty() {
            return Ok(TacticResult::NotApplicable);
        }
        Ok(TacticResult::SubGoals(vec![Goal::new(goal.assertions.clone())]))
    }
}

let mut tm = TermManager::new();
let p: TermId = tm.mk_var("p", tm.sorts.bool_sort);
match DropFalse.apply(&Goal::new(vec![p])).expect("the tactic applies") {
    TacticResult::SubGoals(subgoals) => assert_eq!(subgoals[0].assertions, vec![p]),
    other => panic!("expected one sub-goal, got {other:?}"),
}
```

### Adding a New Proof Format

There is no `ProofFormatter` trait. A format is a variant of
`nixie_proof::ProofFormat` (`nixie-proof/src/format.rs`), which carries the
file extension and the display name, and the export is a free function per
format: `nixie_proof::export_to_coq`, `export_to_lean3`, `export_to_isabelle`.
A new format is a new variant and a new `export_to_*` function.

```rust
use nixie_proof::{Proof, ProofFormat, export_to_coq};

let proof = Proof::new();
let coq = export_to_coq(&proof);
assert_eq!(ProofFormat::Coq.extension(), "v");
assert!(coq.contains("Proof"));
```

## 6. Configuration and Tuning

### Solver Presets

| Preset | Use Case |
|--------|----------|
| `fast` | Quick results, minimal preprocessing |
| `balanced` | Default, good all-around performance |
| `thorough` | Hard problems, aggressive preprocessing |
| `minimal` | Debugging, minimal overhead |

### Key Parameters

| Parameter | Effect |
|-----------|--------|
| `restart_strategy` | Luby, geometric, Glucose-style |
| `branching_heuristic` | VSIDS, LRB, VMTF, CHB |
| `theory_mode` | Eager vs lazy theory checking |
| `clause_deletion` | LBD threshold, activity decay |
| `preprocessing` | Enable/disable BCE, BVE, etc. |

---

## 7. Performance Characteristics

### Complexity by Theory

| Theory | Complexity | Notes |
|--------|------------|-------|
| QF_UF | NP-complete | Congruence closure is O(n log n) |
| QF_LRA | Polynomial | Simplex is polynomial-time |
| QF_LIA | NP-complete | Branch-and-bound, cuts |
| QF_BV | NP-complete | Bit-blasting, word-level helps |
| QF_NRA | Doubly exponential | CAD is very expensive |
| QF_S | PSPACE-complete | Automata-based |

### Parallelization Points

- **Portfolio Solving**: Multiple solver configurations in parallel
- **Cube-and-Conquer**: Parallel search space partitioning
- **CAD Projection**: Parallel polynomial operations
- **File Processing**: Parallel benchmark execution
- **Clause Sharing**: Thread-safe clause exchange

---

## 8. Building and Testing

```bash
# Build all crates
cargo build --release

# Run all tests
cargo nextest run --all-features

# Build WASM
cd nixie-wasm && wasm-pack build --target web

# Run CLI
cargo run --release -p nixie-cli -- input.smt2
```

---

## 9. References

### Academic Papers

- **DPLL(T)**: Nieuwenhuis, Oliveras, Tinelli (2006)
- **CDCL**: Marques-Silva, Lynce, Malik (2009)
- **Simplex for SMT**: Dutertre, de Moura (2006)
- **E-matching**: de Moura, Bjorner (2007)
- **NLSAT/CAD**: Jovanovic, de Moura (2012)
- **PDR/IC3**: Bradley (2011), Hoder, Bjorner (2012)
- **Craig Interpolation**: McMillan (2003)

### Related Projects

- [Z3](https://github.com/Z3Prover/z3) - Microsoft Research
- [CVC5](https://github.com/cvc5/cvc5) - Stanford/Iowa
- [Yices](https://yices.csl.sri.com/) - SRI International
- [MiniSat](http://minisat.se/) - Chalmers

---

*This document is part of the Nixie project documentation.*
