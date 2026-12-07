# Optimization

**Scope.** Two stacks for two kinds of input: MaxSAT over CNF and WCNF
(`nixie-opt`), and optimization modulo theories over SMT formulas
(`nixie_solver::optimization`). They are not merged in either direction
(ADR [0011](../ADRs/0011-optimization-stack.md)): MaxSAT's algorithms want
clauses, and the SMT objectives are evaluated by the orchestrator's own
solver.

## 1. MaxSAT: `nixie-opt`

### 1.1 Input and output

1. The input is a CNF with hard clauses and soft clauses, each soft clause
   with a weight (`WcnfInstance`; the WCNF format `p wcnf <vars> <clauses>
   <top>`, where a weight of `top` or more makes a clause hard).
2. A run answers one of:
   - `unsat` – the hard clauses alone are unsatisfiable;
   - `optimal <cost>` – a model whose soft-weight sum is `<cost>`, with a
     proof that no smaller cost exists (lower bound met);
   - `sat <cost>` – a model of cost `<cost>` found without the proof that it
     is optimal (the budget ended first);
   - `unknown` – no model and no refutation within the budget.
   Every answer but `unsat` comes with the model (`v …` on the command line,
   `best_model` in the library).
3. `MaxSatResult` carries `lower_bound` and `upper_bound` at the end of a
   run: an `optimal` answer has them equal, a `sat` answer has them apart.

### 1.2 Algorithms

1. `MaxSatSolver` runs `MaxSatAlgorithm::Rc2` by default (issue #175):
   OLL on one incremental SAT solver – a selector per soft clause, cores
   from the solver's assumption interface, weight splitting, and a
   totalizer over each core's violations whose outputs become new soft
   constraints – with stratification, hardening, core trimming,
   deletion-based core minimization, core exhaustion, an initial model,
   at-most-one detection among the soft selectors (unit propagation
   from each selector, `nixie_sat::Solver::implied_literals`) and
   weight-aware core extraction (each core's totalizer waits for the next
   satisfiable call, `Rc2Options::wce`), each behind its own switch
   (`MaxSatConfig::stratified`, `core_minimization`, `Rc2Options`).
   Core-boosted linear search (`Rc2Options::lsu_after`: after a conflict
   budget, a solution-improving search bounds the exact reformulated
   objective with a generalized totalizer, issue #181) is implemented
   and off by default. The other names (`FuMalik`, `Oll`, `Msu3`, `WMax`,
   `Pmres`) select the implementations that preceded it; on a weighted
   instance each of them is the exact cardinality search, which copies
   each soft clause by its weight and refuses an instance past 200 000
   copies. The crate also ships the dedicated solvers
   `Rc2Solver`, `MaxHsSolver`, `IhsSolver`, `PmresSolver`,
   `SortMaxSolver` (sorting networks), `SlsSolver` (stochastic local
   search) and the `HybridSolver` that composes them; `nixie --maxsat`
   reaches none of them.
2. Every algorithm is sound in the same sense: a model it reports
   satisfies the hard clauses and the soft clauses it counts; the cost it
   reports is their exact sum; an `optimal` answer's lower bound was
   established by a core or a hitting set that is itself checked.
3. Cardinality encodings (`totalizer`, `cardinality_network`, the
   sequential counter) are equisatisfiable with the constraint they encode;
   a totalizer's poll counters must be consistent after every update.
4. Preprocessing (`preprocess`: soft-clause preprocessing, BVE, hardening)
   preserves the optimum: a transformation that removes a soft clause
   adjusts the cost of every model by a known constant.

### 1.3 Reach

`nixie --maxsat FILE.wcnf` (a `.wcnf` suffix selects the path on its own),
`nixie --optimize` with DIMACS or WCNF input, and the library
`nixie_opt::maxsat::MaxSatSolver`. `--timeout` is the run's deadline: a
model found before it is reported as `sat <cost>`. The parity suite has a
MaxSAT family that runs generated instances through the shipped path and
compares the optimum with Z3 on the SMT-LIB encoding of the same instance
([`tooling.md`](tooling.md) §3); `bench/maxsat` is the performance sample
(MaxSAT Evaluation 2021, complete track, run against the pinned baseline
and z3).

## 2. Optimization modulo theories: `Optimizer`

1. `nixie_solver::optimization::Optimizer` takes objectives
   (`Objective { kind, expr }`, `ObjectiveKind::Minimize` or `Maximize`)
   and soft assertions over the solver's assertion stack.
2. `optimize` returns `OptimizationResult`: the optimal value or values
   and a model that attains them, or `unknown` under a budget. With several
   objectives the mode is lexicographic (in the order given) or Pareto
   (`ParetoPoint`), and the Pareto front contains no dominated point.
3. Soundness: a reported optimum SHALL be witnessed by a model that
   satisfies every assertion and attains the value, and the solver SHALL
   have established that no better value is feasible; a search that is cut
   by a budget reports the best value found as such, not as optimal.
4. The optimizer never weakens an assertion: a soft assertion is a soft
   assertion in the result, with its truth value reported.
5. Reach: the Rust API, the REST server's `/optimize` endpoint
   ([`cli.md`](cli.md) §5) and the wasm `optimize` module
   ([`wasm.md`](wasm.md) §3). There are no SMT-LIB `minimize`/`maximize`
   commands ([`smtlib.md`](smtlib.md) §6).

## 3. Budgets

Both stacks are bounded by deterministic work counters (SAT calls, cores,
iterations) and by the wall clock when the caller sets one; exhaustion is
reported as `sat <cost>` or `unknown`, never as `optimal`.
