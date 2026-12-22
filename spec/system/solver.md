# The orchestrator: `nixie-solver`

**Scope.** The CDCL(T) engine: how a goal becomes clauses and theory
constraints, how the SAT core and the theories are driven together, how a
verdict, a model, a core or a proof is produced and how long it stays
valid. Also the `Context` that executes SMT-LIB on top of it, the logic
contract, certified mode's gate and optimization over SMT formulas.

## 1. Entry points

1. `Solver` is the library API: build (`new`, `with_config`; the
   `SolverConfig` builders `with_timeout`, `with_max_conflicts`,
   `with_max_decisions`, `with_proof`, `with_theory_mode`,
   `with_restart_strategy` configure it), declare the logic
   (`set_logic`), assert (`assert`, `assert_many`), check (`check`,
   `check_sat_only`, `check_with_assumptions`, `check_with_limits`), read
   the result (`model`, `get_proof`, `get_unsat_core`,
   `minimize_unsat_core`, `eval`, `validate`, `certification_failure`,
   `last_answer_was_delta_sat`), manage scopes (`push`, `pop`, `reset`),
   and extend (`register_theory`, `register_user_propagator`,
   `register_cp`, `register_graph`, `register_fsm`).
2. `Context` is the SMT-LIB API: declarations, the assertion stack,
   `execute_script`, options and infos, and the formatted responses
   ([`smtlib.md`](smtlib.md)).
3. A term belongs to one `TermManager`; a `Solver` is given the manager on
   every call that needs it. A `TermId` from another manager is not a term
   of this one and SHALL NOT be passed.
4. `SolverResult` is `Sat`, `Unsat`, `Unknown`. The verdict contract is
   [`overview.md`](overview.md) §3.

## 2. Logics and the logic contract

1. **Three concerns stay separate.** `DeclaredLogic` is what the header
   says (a name of the SMT-LIB 2.7 catalog, `ALL`, nothing, or an
   unsupported name); `Capabilities` are what the asserted formulas
   require, collected structurally from the parsed DAG; engine routing is
   derived from the capabilities and refined, never widened, by the
   declared logic.
2. **The registry is a table.** Each logic name maps to a `LogicSpec` –
   which theories (UF, arithmetic, bit-vectors, arrays, floating point,
   strings, datatypes, finite fields), which arithmetic fragment (real,
   integer, difference, nonlinear), whether quantifiers are permitted – and
   semantics are decoded from the entry, never from substrings of the name.
   An invented name that contains `NIA` installs nothing.
3. **A declared closed logic is a contract over the input language.** An
   asserted formula outside the declared logic's spec is rejected with an
   error that names the offending construct and the logic; an unsupported
   logic name is rejected likewise. `ALL`, or no logic, permits every
   theory and routes on capabilities alone.
4. **Routing.** A formula's capabilities select the engines: pure
   bit-vector goals may take the dedicated bit-vector path, goals with
   transcendental atoms take the dPLL∘ICP engine, field atoms the finite-
   field solver, sequences the finite-shape reduction, and everything else
   the general CDCL(T) combination. A selected engine that declines the
   goal hands it to the general path or answers `unknown`; it never
   answers from a weaker reading of the goal.
5. **Fragment discipline at the gate.** A closed logic that forbids a
   theory also forbids its atoms in `get-value` and `get-consequences`
   queries; the error is the same.

## 3. The check pipeline

```
 Solver::check
   ├─ 1. preprocess      tactics (simplify, propagate-values, solve-eqs, …) under SolverConfig::simplify
   ├─ 2. abstract        Boolean skeleton: Tseitin over theory atoms, depth-memoized
   ├─ 3. search          CDCL (nixie-sat) with theory propagation and final checks
   ├─ 4. final check     equality sharing, arrangement, per-theory checks, registered theories
   ├─ 5. post            model construction and validation | core | proof
   └─ 6. verdict         sat · unsat · unknown (· delta-sat), with the reason for unknown
```

1. **Preprocessing** is optional (`SolverConfig::simplify`) and
   equisatisfiable; the original assertions are kept for validation, cores
   and printing, so a model is checked against what the user wrote.
2. **The abstraction** gives each theory atom a SAT variable and encodes
   the Boolean structure with a Tseitin transformation that is
   depth-memoized: a sub-term shared along several paths is encoded once.
   Definitions are retractable through an undo journal, entry by entry, so
   repeated `push`/`pop`/`check` cycles do not re-encode a goal.
3. **The search** runs the SAT core and calls the theories when the
   Boolean assignment is complete (lazy mode, `TheoryMode::Lazy`) or as
   atoms are assigned (eager mode, `TheoryMode::Eager`); every theory
   conflict becomes a clause over the atoms, every theory propagation a
   clausal explanation.
4. **The final check** is §5.
5. **Post-processing** is §6 (models), §8 (cores), or
   [`proof-and-certification.md`](proof-and-certification.md) (proofs).
6. **A check ends in finite time on every budget** and says which budget
   ended it (`(get-info :reason-unknown)`, `certification_failure`).

## 4. Scopes and incremental solving

1. `push` opens a scope; `pop(n)` closes `n` scopes; `reset` returns to
   the initial state; `reset_assertions` keeps declarations. Everything
   that depends on the assertions of a scope is retracted with it: theory
   state, the Tseitin memo's entries, the verdict cache, registered
   theories' scopes (their `push`/`pop` are called), the user propagator's.
2. A check after a `pop` sees exactly the assertions of the remaining
   scopes and nothing learned from the popped ones that encodes them.
3. Repeating `check` on an untouched goal is an O(1) cache hit of the
   previous verdict; the cache is dropped by every assertion, scope and
   settings mutation.
4. `assert` after a `check` does not require a `push`; the previous
   verdict's model, core and proof stop being readable, by rule 1.
5. **A `Solver`'s functional state is its own.** Every map, flag and cache
   a verdict depends on lives on the `Solver` (or on a state object a
   check constructs from it), never on the thread or in a static: two
   solvers on one thread – a portfolio, a pool, a server's sessions, two
   solvers in one test – share nothing but the process's configuration
   (ADR [0025](../ADRs/0025-solver-state-is-the-solvers.md)). A cache keyed
   by a length is rebuilt on retraction, since a `pop` followed by
   assertions to the same length leaves a different table.

## 5. Theory combination

1. **`TheoryManager` is the one combiner.** It holds a `TheoryRegistry`:
   the built-ins it is written against (EUF, arithmetic, bit-vectors,
   difference logic) and every theory registered through the trait, each
   reachable as `&mut dyn Theory` (ADR [0006](../ADRs/0006-theory-seam.md)).
2. **Equality sharing.** When the SAT core or a theory makes two shared
   terms equal, the equality is routed to every theory that owns either
   term (`pending_equalities` → `processed_equalities` with a trail);
   shared-variable arrangements are decided at the final check by case
   splits over the equalities the theories have not yet seen. Numeric
   equalities get the trichotomy case split (`<`, `=`, `>`).
3. **The final-check passes** run in a fixed order: the built-in theories'
   own checks, then the goal-shape passes (array axiom instantiation,
   bit-vector dispatch, finite-field dispatch, transcendental dispatch,
   sequence reduction, set and bag model synthesis), then each registered
   theory's `check`. An `Unsat` from any pass is a conflict clause over the
   pass's terms through the path every theory's conflict takes; an
   `Unknown` from a registered theory makes the answer `unknown`.
4. **A theory that needs a new sort, new term kinds, axioms and model
   construction** follows the pattern of the built-in ones: sort and term
   kinds in `nixie-core`; the solver behind `impl Theory`, its ground
   scans, its ground axiom passes, its model synthesis and its whole-goal
   dispatcher in `nixie-theories` under the theory, written against the
   read views (`nixie_theories::goal::{Goal, FpGoal}`) and write channels
   (`nixie_theories::goal::{LemmaSink, ModelSink}`) or a theory-specific
   host view; its encoding and thin dispatch shims in `nixie-solver`. A
   registered theory contributes model values directly through
   `Theory::contribute_model` against `ModelSink`. The orchestrator
   implements every view and sink in one file, `solver::goal_view`, so a
   theory pass's reach into it is what that file names (ADR
   [0030](../ADRs/0030-theory-passes-live-with-their-theory.md)). The
   passes SHALL be reachable through the registry as the built-ins are.
5. **Resynchronization is a soundness backstop.** Where an incremental
   theory may have lost a fact (a rebuilt congruence closure, a replayed
   assignment trail), the manager MAY reset and replay the surviving
   assignments; a replay preserves the order of the original events.
6. **No second framework.** There is one combination code path; an
   alternative design is not wired in beside it without replacing it
   under the soundness suite.

## 6. Models

1. **Construction.** On `sat` the orchestrator assembles a model from the
   SAT assignment and the theories' values, completing unassigned
   constants with values of their sorts (model completion).
2. **Validation.** The model is evaluated against every original active
   assertion with an explicit-stack evaluator before it is published; a
   model under which an assertion does not evaluate to true is not
   published and the answer becomes `unknown`.
3. **Ownership.** The model, core and proof belong to the check that
   produced them; §4.1's mutations invalidate them, so a stale answer is
   never read back.
4. **Values.** Integers and rationals exact; algebraic reals as isolating
   intervals with a root index through the all-or-nothing algebraic-value
   channel of a cell decomposition; bit-vectors at their width; strings,
   sequences, sets and bags as native terms; uninterpreted functions as
   finite graphs or lambda clauses; arrays as stores on a default.
5. **`delta-sat`.** A transcendental witness is published as the exact
   rational point that was checked, and the verdict is printed
   `delta-sat` ([`theories.md`](theories.md) §12).
6. **Printing.** `(get-model)`, `(get-value …)` and `(get-assignment)` print
   in SMT-LIB syntax; a `RoundingMode` prints by its canonical name; a
   value of a sort the printer cannot render prints as an error, never as
   a placeholder.
7. **The pipeline is named once.** A model passes through five stages, each
   owned by one module: the **candidate** (`model_builder`: the values the
   theories provide through `ModelSink`), **completion**
   (`mbqi::model_completion`: the unassigned constants), **evaluation**
   (`model_eval`: a term under a candidate), **certification**
   (`certification`, behind its single entry point
   `Solver::check_model_with` over `CertStrategy::{IndependentExit,
   ExactValue, QuantifiedSymbolic, ArrayCompletion, UfConsistency}`,
   wrapping `array_completion_certify`, `mbqi::model_certify`,
   `uf_consistency`, `model_eval` and the theory plug-ins of
   `nixie_theories::checking`: the proof that the candidate satisfies every
   active assertion) and **publication** (`context::model_fmt`). A stage's
   name belongs to one module: a second builder or completion under that
   name is deleted, not kept, and the certification layers are the
   strategies of one checker under one contract – published only when every
   active assertion is decided true (ADR
   [0027](../ADRs/0027-the-model-pipeline-is-named-once.md)).

## 7. Quantifiers

1. **Two instantiation engines**, both inside the CDCL(T) loop: model-based
   quantifier instantiation (MBQI) finds a candidate model of the
   quantifier-free part, evaluates each universal quantifier's body on
   relevant ground terms and adds the falsifying instances as lemmas; and
   e-matching instantiates on `:pattern` triggers (and inferred triggers
   of uninterpreted heads) against the current E-graph.
2. **Ownership is honest.** A quantified formula is owned by an engine or
   by none; an engine that cannot discharge an instance reports it, and a
   check whose quantifiers no engine has settled answers `unknown` – a
   `sat` requires every universal quantifier to be certified true in the
   candidate model (finite-range expansion, Skolem-witness CEGAR or symbolic
   certification over the reals), not merely unrefuted.
3. **Budgets.** MBQI rounds are bounded (`SolverConfig`, `(set-option
   :mbqi-max-rounds N)`, `Solver::set_mbqi_max_rounds`); instantiation state
   is checkpointed and restored around a check, so a repeatedly checked
   goal does not stop instantiating; exhaustion is `unknown`.
4. **Finite ranges** of a quantified variable (a bounded integer, an
   enumeration) MAY be expanded; an infinite range is never.
5. **Skolemization** of an existential under universals is sound and
   produces a Skolem witness that the model reports when it can.
6. **Recursive definitions** (`define-fun-rec`) are unfolded under fuel by
   the recfun driver; its verdict contract is: saturation of the unfolding
   (a verdict), model recomputation (a `sat` with the defined functions
   evaluated), and `unknown` in finite time otherwise.

## 8. Unsat cores and assumptions

1. With `set_produce_unsat_cores(true)` (or `(set-option
   :produce-unsat-cores true)`) an `unsat` yields a core: the named
   assertions (`:named`) and the assumptions of `check_with_assumptions`
   that suffice. `minimize_unsat_core` reduces it; the minimized core is
   itself checked.
2. `(get-unsat-assumptions)` reports the failed subset of the assumptions
   of the most recent `check-sat-assuming` that answered `unsat`.
3. A core SHALL contain only assertions in force; a core that omits an
   assertion the refutation used is a defect, and so is one that includes
   an assertion whose removal keeps the goal unsat when minimization was
   requested.
4. Assumptions are scoped to one check: after it, the assertion stack is
   unchanged.

## 9. Resource limits

| Limit | API | Option | On exhaustion |
|---|---|---|---|
| wall clock | `with_timeout`, `SolverConfig::timeout_ms` | `:timeout` (ms) | `unknown` (`timeout`); a no-op on the frozen clock |
| conflicts | `with_max_conflicts` | `:max-conflicts` | `unknown` |
| decisions | `with_max_decisions` | `:max-decisions` | `unknown` |
| MBQI rounds | `set_mbqi_max_rounds` | `:mbqi-max-rounds` | `unknown` |
| embedded BV checks | `SolverConfig::max_bv_embedded_checks` | `:max-bv-embedded-checks` | the general path, or `unknown` |
| encode depth | `set_encode_depth_limit` | – | `unknown` |
| transcendental branches, propagations | `SolverConfig` | `:trans-max-branches`, `:trans-max-propagations` | `unknown` |
| interruption | `set_interrupt` on the SAT core | – | `unknown` |
| stack | `nixie_base::stack::StackBudget`; the one who creates a thread sets it, the CLI from `NIXIE_STACK_MB` (an eighth less) | – | `unknown` (`stack budget exhausted`), and the solver stays there until `reset`: a stand-in may sit in a cache |

A limit of `0` means no limit. Every exhaustion is reported through
`(get-info :reason-unknown)`.

A conflict budget ends the search when it is reached. A theory conflict the
budget does not allow is dropped and the search stops there
(`TheoryCallback::search_must_stop`); it does not decide on, conflict-free,
to an assignment the theory has already refuted. Until it did stop there,
`QF_IDL/vlsat3_c87` under `:max-conflicts 1` gave no answer in 900 s, and a
20,000-assertion prefix of it took 10,643 decisions and 27 s (issue #264);
the whole goal now answers `unknown` once its root is propagated.

## 10. Certified mode

`SolverConfig::certification_mode` selects `CertificationMode::Certified`,
under which the verdict contract's two positive answers are tightened:
[`proof-and-certification.md`](proof-and-certification.md) §4 states the
gate. `certification_failure` carries the reason the latest candidate was
declined.

## 11. Optimization over SMT formulas

`nixie_solver::optimization::Optimizer` decides objectives over the
current assertions – `Objective { kind: Minimize | Maximize, expr }` and
soft assertions (MaxSMT) – by a search over the objective's value with the
solver as the oracle. `OptimizationResult` carries the optimal value or the
Pareto front (`ParetoPoint`) and a model, or `unknown` under its budget.
It is a library API, reached from Rust, from the REST server's
`/optimize` and from the wasm `optimize` module; it is not an SMT-LIB
command ([`smtlib.md`](smtlib.md) §6). MaxSAT over CNF is not here; it is
[`optimization.md`](optimization.md) §1.

## 12. The `Context`

1. `Context::new` builds a solver and a term manager view; `declare_const`,
   `declare_fun`, `declare_sort`, `define_fun`, `assert`, `assert_named`,
   `push`, `pop`, `reset`, `reset_assertions`, `check_sat`,
   `get_assertions`, `get_assignment`, `get_proof`,
   `get_unsat_assumptions`, `get_statistics`, `get_info`, `set_option`,
   `get_option`, `set_proof_log_path`, `verify_proof_log` and
   `execute_script`, which parses a script and returns every response of
   [`smtlib.md`](smtlib.md) in order – the SMT-LIB surface.
2. **Options** are recorded even when they have no effect, so
   `(get-option …)` reflects what the user set; an option with an effect
   is listed in [`smtlib.md`](smtlib.md) §3, and an option that is recorded
   but not enforced is named there.
3. **`require_certified_mode`** is an embedding-level policy the input
   cannot weaken: `set-option` and `reset` do not turn it off. The CLI's
   `--certified-mode` uses it.
4. **`print-success`** emits `success` after every command that produces
   no other output when the option is set.
5. **Errors** are reported in SMT-LIB form (`(error "…")`) among the
   responses, and execution continues (`:error-behavior
   continued-execution`) unless the error leaves the context unusable.
