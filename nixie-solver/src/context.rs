//! Solver context

use crate::prelude::*;
use crate::solver::{Solver, SolverResult};
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::error::Result;
#[cfg(feature = "std")]
use nixie_core::smtlib::{Command, Parser};
use nixie_core::sort::SortId;
#[cfg(feature = "std")]
use std::path::{Path, PathBuf};

/// Model / value / sort output formatting for `(get-model)`, `(get-value ..)`,
/// and the function-interpretation extensions. Split into a child module so
/// this file stays under the 2000-line policy limit.
mod model_fmt;

/// Sort-expression string resolution (`parse_sort_name`) for the
/// declaration-shaped script commands. Split into a child module so this
/// file stays under the 2000-line policy limit.
mod sort_name;

/// Cardinality axioms for the reserved `RoundingMode` sort. Split into a
/// child module so this file stays under the 2000-line policy limit.
mod rounding_mode;

/// `define-fun-rec` / `define-funs-rec`: registry plus the fuel-bounded
/// unfolding driver that discharges the definitional axiom. Split into a
/// child module so this file stays under the 2000-line policy limit.
mod recfun;

/// Regression tests for the closing restore check of `(get-consequences ..)`.
/// Split into a child module so this file stays under the 2000-line policy
/// limit.
#[cfg(test)]
mod consequences_tests;

/// Raw function interpretation: a list of `(arg_strings, value_string)` entries
/// together with an `else_value` string and the function arity.
///
/// Used as the return type of [`Context::get_func_interp_raw`] to avoid pulling
/// `nixie_core::model` types into the public API of this file.
pub(crate) type RawFuncInterp = (Vec<(Vec<String>, String)>, String, usize);

/// A declared constant
#[derive(Debug, Clone)]
struct DeclaredConst {
    /// The term ID for this constant
    term: TermId,
    /// The sort of this constant
    sort: SortId,
    /// The name of this constant
    name: String,
}

#[derive(Debug, Clone)]
enum FunctionKind {
    Uninterpreted,
    Recursive,
    #[cfg(feature = "std")]
    Definition {
        params: Vec<TermId>,
        body: TermId,
    },
    #[cfg(feature = "std")]
    Constructor,
    #[cfg(feature = "std")]
    Selector(SortId),
}

impl DeclaredFun {
    fn interpreted(&self) -> bool {
        !matches!(self.kind, FunctionKind::Uninterpreted)
    }
}

/// A declared function
#[derive(Debug, Clone)]
struct DeclaredFun {
    /// Constructor, selector, or defined macro rather than an uninterpreted function.
    kind: FunctionKind,
    /// The function name
    name: String,
    /// Argument sorts
    arg_sorts: Vec<SortId>,
    /// Return sort
    ret_sort: SortId,
}

/// One FSM declaration command, in script order; replayed into an
/// `FsmModel` at (re)registration (see `Context::ensure_fsm_registered`).
#[derive(Debug, Clone)]
enum FsmDecl {
    /// `(declare-fsm name states alphabet)`.
    Declare {
        name: String,
        states: u64,
        alphabet: u64,
    },
    /// `(fsm.initial name state)`.
    Initial { name: String, state: u64 },
    /// `(fsm.accepting name state)`.
    Accepting { name: String, state: u64 },
    /// `(fsm.transition name from to label guard)`; `label` `None` is
    /// epsilon.
    Transition {
        name: String,
        from: u64,
        to: u64,
        label: Option<u64>,
        guard: TermId,
    },
    /// `(fsm.accepts name word result)`.
    Accepts {
        name: String,
        word: Vec<u64>,
        result: String,
    },
}

/// Solver context for managing the solving process
///
/// The `Context` provides a high-level API for SMT solving, similar to
/// the SMT-LIB2 standard. It manages declarations, assertions, and solver state.
///
/// # Examples
///
/// ## Basic Usage
///
/// ```
/// use nixie_solver::Context;
///
/// let mut ctx = Context::new();
/// let _ = ctx.set_logic("QF_UF");
///
/// // Declare boolean constants
/// let p = ctx.declare_const("p", ctx.terms.sorts.bool_sort);
/// let q = ctx.declare_const("q", ctx.terms.sorts.bool_sort);
///
/// // Assert p AND q
/// let formula = ctx.terms.mk_and(vec![p, q]);
/// ctx.assert(formula);
///
/// // Check satisfiability
/// ctx.check_sat();
/// ```
///
/// ## SMT-LIB2 Script Execution
///
/// ```
/// use nixie_solver::Context;
///
/// let mut ctx = Context::new();
///
/// let script = r#"
/// (set-logic QF_LIA)
/// (declare-const x Int)
/// (assert (>= x 0))
/// (assert (<= x 10))
/// (check-sat)
/// "#;
///
/// let _ = ctx.execute_script(script);
/// ```
#[derive(Debug)]
pub struct Context {
    /// Term manager
    pub terms: TermManager,
    /// Solver instance, on the heap: `Solver` is some 32 KiB of fields,
    /// and a `Context` built by value carried it – and its construction's
    /// temporaries – on the caller's stack (about 192 KiB at the peak,
    /// which no 128 KiB thread survives; the sort-name tests are that
    /// thread). The context itself is a few KiB now.
    solver: Box<Solver>,
    /// Current logic
    logic: Option<String>,
    /// Whether `set-logic` was already issued (SMT-LIB permits it once;
    /// a second call is a command error, and silently replacing live
    /// engine configuration – the old behavior – is the hazard).
    logic_was_set: bool,
    /// A logic-contract violation found by the last `check_sat` (body
    /// requires capabilities the declared header forbids); surfaced as a
    /// command error by `execute_script`.
    pending_contract_error: Option<String>,
    /// Assertions
    assertions: Vec<TermId>,
    /// Assertion stack for push/pop
    assertion_stack: Vec<usize>,
    /// Declared constants
    declared_consts: Vec<DeclaredConst>,
    /// Declared constants stack for push/pop
    const_stack: Vec<(usize, usize)>,
    /// Mapping from constant names to indices (for efficient removal)
    const_name_to_index: crate::prelude::HashMap<String, usize>,
    /// Nullary `define-fun` aliases `(named constant, defining body)`.  The
    /// parser inlines every in-script use of the name as the body, so these
    /// add no constraint; they exist so `(get-model)` lists the name with
    /// its defined value (resolved under the current model at each `sat`
    /// verdict – see [`Self::resolve_define_fun_aliases`]).
    define_fun_aliases: Vec<(TermId, TermId)>,
    /// Body values of [`Self::define_fun_aliases`] under the model of the
    /// most recent `sat` verdict (`TermId`s of closed constants; cleared on
    /// every check).  Entries exist only where the evaluation reduced to a
    /// constant – an unevaluable body keeps the default listing.
    alias_model_values: crate::prelude::FxHashMap<TermId, TermId>,
    /// Declared functions
    declared_funs: Vec<DeclaredFun>,
    published: model_fmt::PublishedModel,
    /// Bumped by every command that can change what `(get-model)` prints
    /// for a declared constant or which constants are declared: the
    /// publication that settles a check, `declare-const`, a `pop` that
    /// removes constants, `reset`, and `set-option`.  `(get-value)`'s scalar
    /// readings key their per-publication cache on it
    /// (`model_fmt::get_value::ScalarRows`).
    model_epoch: u64,
    /// `(get-model)`'s rows of the current publication, and the declaration
    /// index, kept from one `(get-value)` to the next while the publication
    /// lasts.
    scalar_rows: model_fmt::ScalarRows,
    /// The printed reading of the goal, kept from check to check: which
    /// declared constant printed what and read back as what, and which
    /// assertion read how under it, so that a check re-reads what changed
    /// since the last one and not the whole context (issue #72; the rules
    /// are in `context::model_fmt::reading`).
    reading: model_fmt::Reading,
    /// Sort names rendered so far, by sort, with the datatype generation
    /// they were rendered at: a sort's name is fixed by its kind, and every
    /// row of a model spelled it again (18 % of an incremental script's
    /// run was the two visited sets that walk builds).
    sort_names: core::cell::RefCell<(u32, crate::prelude::HashMap<SortId, String>)>,
    /// How many declarations the script has made in all – constants,
    /// functions, sorts and datatypes.  Only grows: a pop withdraws
    /// declarations, and that is a change too.  A reading of the goal
    /// depends on which free variables are declared constants, so the
    /// reading is reused only at the same count.
    declarations_ever: u64,
    /// Declared Booleans some assertion's conjunct-level `(= b φ)` could
    /// define: a superset of the definitions `DefinedBools` reads, noted
    /// as assertions arrive.  A Boolean outside it prints from the model
    /// alone (or the sort default).
    maybe_defined: crate::prelude::FxHashSet<TermId>,
    /// The bound variables of the assertions in scope and the declared
    /// constants, with the declarations and the assertions scanned so far:
    /// `mint_fresh_values` asked for them at every `sat` by walking every
    /// assertion again.
    bound_scan: core::cell::RefCell<model_fmt::BoundScan>,
    /// Declared functions stack for push/pop
    fun_stack: Vec<usize>,
    /// Mapping from function names to indices
    fun_name_to_index: crate::prelude::HashMap<String, usize>,
    /// Last check-sat result
    last_result: Option<SolverResult>,
    /// Recursive definitions in scope (`define-fun-rec` /
    /// `define-funs-rec`) plus the driver's scratch-scope bookkeeping.
    recfun: recfun::RecFunState,
    /// The assumption terms passed to the most recent `check-sat-assuming`
    /// (empty for a plain `check-sat`).  Retained so `get-unsat-assumptions`
    /// can report an unsatisfiable subset after an `unsat` verdict.
    last_assumptions: Vec<TermId>,
    /// Options
    options: crate::prelude::HashMap<String, String>,
    /// An embedding-level requirement that SMT-LIB input cannot turn off.
    certified_mode_required: bool,
    /// Sorts declared via `(declare-sort name arity)`, keyed by name.
    ///
    /// The `SortId` itself lives in `self.terms.sorts` (interned lazily,
    /// on first reference, exactly like the SMT-LIB parser does); this
    /// map exists purely for script-level introspection of which names
    /// were declared and with what arity.
    declared_sorts: crate::prelude::HashMap<String, u32>,
    /// Optional path for binary proof logging.
    ///
    /// When set, `check_sat` creates a `ProofLogger` at this path, records
    /// proof steps derived from the solver result, and flushes/closes the log
    /// before returning.
    #[cfg(feature = "std")]
    proof_log_path: Option<PathBuf>,
    /// FSM declarations (`declare-fsm`/`fsm.*` commands), in script order;
    /// the accumulated model is (re)built and registered lazily at the
    /// first solving/asserting command (`agent/memory/guides/fsm-constraints.md`). Retained across
    /// `reset-assertions` (declarations survive; the registration itself
    /// is dropped by `Solver::reset` and rebuilt on demand), cleared by
    /// `reset`.
    fsm_decls: Vec<FsmDecl>,
    /// `declare-fsm` names -> `(states, alphabet)` for eager validation of
    /// `fsm.*` references at execution (the registration rebuild
    /// re-validates everything; this fails malformed commands fast).
    fsm_names: crate::prelude::HashMap<String, (u64, u64)>,
    /// Names already consumed by `fsm.accepts` results.
    fsm_result_names: crate::prelude::HashSet<String>,
    /// Whether the FSM model built from `fsm_decls` is currently
    /// registered with the solver.
    fsm_registered: bool,
    /// Declaration count already covered by registrations. Later
    /// `fsm.accepts` commands (declarations that arrived after the first
    /// registration fired) register an *additional* propagator at the
    /// next solving/asserting point; mutating an already-registered
    /// automaton declaration instead errors loudly.
    fsm_decls_done: usize,
}

/// Map an `FsmError` to a command error.
fn fsm_error(e: nixie_theories::fsm::FsmError) -> nixie_core::error::NixieError {
    nixie_core::error::NixieError::Unsupported(format!("fsm: {}", e.0))
}

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

impl Context {
    /// Create a context with the overrides from [`crate::SolverConfig::from_env`].
    #[must_use]
    pub fn new() -> Self {
        Self::with_config(crate::SolverConfig::from_env())
    }

    /// Build the term manager and solver from one typed configuration.
    ///
    /// This applies construction-time switches without consulting the process
    /// environment. Use [`crate::SolverConfig::default`] for the typed defaults.
    #[must_use]
    pub fn with_config(config: crate::SolverConfig) -> Self {
        Self {
            terms: TermManager::new().with_knobs(config.core_knobs),
            solver: Box::new(Solver::with_config(config)),
            logic: None,
            logic_was_set: false,
            pending_contract_error: None,
            assertions: Vec::new(),
            recfun: recfun::RecFunState::default(),
            assertion_stack: Vec::new(),
            declared_consts: Vec::new(),
            const_stack: Vec::new(),
            const_name_to_index: crate::prelude::HashMap::new(),
            define_fun_aliases: Vec::new(),
            alias_model_values: crate::prelude::FxHashMap::default(),
            declared_funs: Vec::new(),
            model_epoch: 0,
            scalar_rows: model_fmt::ScalarRows::default(),
            published: model_fmt::PublishedModel::default(),
            reading: model_fmt::Reading::default(),
            sort_names: core::cell::RefCell::new((0, crate::prelude::HashMap::new())),
            declarations_ever: 0,
            maybe_defined: crate::prelude::FxHashSet::default(),
            bound_scan: core::cell::RefCell::new(model_fmt::BoundScan::default()),
            fun_stack: Vec::new(),
            fun_name_to_index: crate::prelude::HashMap::new(),
            last_result: None,
            last_assumptions: Vec::new(),
            options: crate::prelude::HashMap::new(),
            certified_mode_required: false,
            declared_sorts: crate::prelude::HashMap::new(),
            fsm_decls: Vec::new(),
            fsm_names: crate::prelude::HashMap::new(),
            fsm_result_names: crate::prelude::HashSet::new(),
            fsm_registered: false,
            fsm_decls_done: 0,
            #[cfg(feature = "std")]
            proof_log_path: None,
        }
    }

    /// Configure a path for binary proof logging.
    ///
    /// When a path is configured, every subsequent call to `check_sat` opens a
    /// [`nixie_proof::logging::ProofLogger`] at that path, writes a structural
    /// summary of the proof, and flushes/closes the log before returning.
    /// Pass `None` to disable proof logging.
    #[cfg(feature = "std")]
    pub fn set_proof_log_path(&mut self, path: Option<PathBuf>) {
        self.proof_log_path = path;
    }

    /// Return the currently configured proof log path, if any.
    #[cfg(feature = "std")]
    #[must_use]
    pub fn proof_log_path(&self) -> Option<&Path> {
        self.proof_log_path.as_deref()
    }

    /// Verify a binary proof log produced by a previous `check_sat` call with
    /// proof logging enabled.
    ///
    /// Delegates to [`nixie_proof::replay::ProofReplayer::replay_from_file`].
    ///
    /// # Errors
    ///
    /// Returns `Err` only for hard I/O or binary-format failures; logical
    /// invalidity is encoded as `Ok(VerificationResult::Invalid(_))`.
    #[cfg(feature = "std")]
    pub fn verify_proof_log(
        path: &Path,
    ) -> std::result::Result<nixie_proof::replay::VerificationResult, nixie_proof::replay::ProofError>
    {
        nixie_proof::replay::ProofReplayer::replay_from_file(path)
    }

    /// Declare a constant
    pub fn declare_const(&mut self, name: &str, sort: SortId) -> TermId {
        self.declarations_ever += 1;
        let term = self.terms.mk_var(name, sort);
        // A declared `RoundingMode` constant gets its closure axiom (one of
        // the five modes) immediately: this is the one position the parser
        // accepts the sort in, exactly because the axiom needs a single
        // symbol to attach to.
        if self.is_rounding_mode_sort(sort) {
            self.assert_rounding_mode_closure(term);
        }
        let index = self.declared_consts.len();
        self.declared_consts.push(DeclaredConst {
            term,
            sort,
            name: name.to_string(),
        });
        self.model_epoch += 1;
        self.const_name_to_index.insert(name.to_string(), index);
        // Seed the constant as an MBQI ground-instantiation candidate.  This is
        // the call site [`crate::solver::Solver::register_declared_const`]
        // documents ("must be called from the context layer whenever a
        // `declare-const` command is processed"): without it, a trigger-free
        // quantifier has no in-scope constant to instantiate with.
        self.solver.register_declared_const(term, sort);
        self.refresh_declared_model();
        term
    }

    /// Declare a function
    ///
    /// Registers a function signature in the context. For nullary functions (constants),
    /// use `declare_const` instead.
    pub fn declare_fun(&mut self, name: &str, arg_sorts: Vec<SortId>, ret_sort: SortId) {
        self.register_function_signature(name, arg_sorts, ret_sort, FunctionKind::Uninterpreted);
    }

    fn declare_interpreted_fun(&mut self, name: &str, args: Vec<SortId>, result: SortId) {
        self.register_function_signature(name, args, result, FunctionKind::Recursive);
    }

    fn register_function_signature(
        &mut self,
        name: &str,
        arg_sorts: Vec<SortId>,
        ret_sort: SortId,
        kind: FunctionKind,
    ) {
        self.declarations_ever += 1;
        let index = self.declared_funs.len();
        self.declared_funs.push(DeclaredFun {
            kind,
            name: name.to_string(),
            arg_sorts,
            ret_sort,
        });
        self.fun_name_to_index.insert(name.to_string(), index);
        self.refresh_declared_model();
    }

    fn refresh_declared_model(&mut self) {
        if self.last_result == Some(SolverResult::Sat) {
            // Declarations extend a model, but may capture a printed witness
            // name or enlarge a chosen finite domain. Rebuild and certify the
            // same assertions before exposing the extended interpretation.
            let result = self.settle_published_model(SolverResult::Sat);
            self.last_result = Some(result);
        }
    }

    /// Register the free symbols of a DAG imported by the Z3 facade.
    #[cfg(feature = "std")]
    pub(crate) fn register_imported_symbols(&mut self, root: TermId) -> Result<()> {
        let mut variables = self.terms.free_vars_including_patterns(root);
        variables.sort_unstable();
        for var in variables {
            let node = self
                .terms
                .get(var)
                .ok_or(nixie_core::error::NixieError::InvalidTermId(var.raw()))?;
            let TermKind::Var(name) = node.kind else {
                return Err(nixie_core::error::NixieError::Unsupported(
                    "non-variable in imported free-variable set".into(),
                ));
            };
            let sort = node.sort;
            let name = self.terms.resolve_str(name).to_string();
            if let Some(&index) = self.const_name_to_index.get(&name) {
                if self.declared_consts[index].sort != sort {
                    return Err(nixie_core::error::NixieError::Unsupported(format!(
                        "conflicting imported constant {name}"
                    )));
                }
            } else {
                self.declare_const(&name, sort);
            }
        }
        let mut stack = vec![root];
        let mut visited = crate::prelude::FxHashSet::default();
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            let node = self
                .terms
                .get(term)
                .ok_or(nixie_core::error::NixieError::InvalidTermId(term.raw()))?;
            let children = nixie_core::ast::traversal::get_children(&node.kind);
            if let TermKind::Apply { func, args } = &node.kind {
                let name = self.terms.resolve_str(*func).to_string();
                let result = node.sort;
                let sorts = args
                    .iter()
                    .map(|arg| {
                        self.terms
                            .get(*arg)
                            .map(|t| t.sort)
                            .ok_or(nixie_core::error::NixieError::InvalidTermId(arg.raw()))
                    })
                    .collect::<Result<Vec<_>>>()?;
                if let Some(signature) = self.get_fun_signature(&name) {
                    if signature != (sorts, result) {
                        return Err(nixie_core::error::NixieError::Unsupported(format!(
                            "conflicting imported function {name}"
                        )));
                    }
                } else {
                    self.declare_fun(&name, sorts, result);
                }
            }
            stack.extend(children);
        }
        Ok(())
    }

    /// Get function signature if it exists
    pub fn get_fun_signature(&self, name: &str) -> Option<(Vec<SortId>, SortId)> {
        self.fun_name_to_index.get(name).and_then(|&idx| {
            self.declared_funs
                .get(idx)
                .map(|f| (f.arg_sorts.clone(), f.ret_sort))
        })
    }

    /// Iterate over the names of all currently declared uninterpreted functions.
    pub fn declared_function_names(&self) -> impl Iterator<Item = &str> {
        self.declared_funs.iter().map(|d| d.name.as_str())
    }

    /// Iterate over `(name, arity)` for every sort declared via
    /// `(declare-sort name arity)` (through [`Context::execute_script`]).
    pub fn declared_sort_names(&self) -> impl Iterator<Item = (&str, u32)> {
        self.declared_sorts.iter().map(|(k, &v)| (k.as_str(), v))
    }

    /// Set the logic
    ///
    /// SMT-LIB 2.6 Fig. 4.1 puts `set-logic` in `start` mode and leaves the
    /// solver in `assert` mode, so it can never legally follow a `check-sat`.
    /// It is accepted here anyway (leniently, like most solvers), but it must
    /// still invalidate the cached verdict: [`crate::solver::Solver::set_logic`]
    /// swaps the arithmetic engine and can install NLSAT, which would leave any
    /// cached model describing a solver configuration that no longer exists.
    pub fn set_logic(&mut self, logic: &str) -> Result<()> {
        if self.logic_was_set {
            return Err(nixie_core::error::NixieError::Unsupported(format!(
                "set-logic: a logic was already set ({:?}); SMT-LIB permits exactly one set-logic per session",
                self.logic.as_deref().unwrap_or("?")
            )));
        }
        // Unknown logic names are rejected BEFORE any solver state moves:
        // the old behavior configured engines from substring matches on
        // the name, so an invented name could partially install a backend
        // (or suppress one) while still being accepted.
        //
        // A `HO_`-prefixed name (CVC5's higher-order spelling – the only
        // surface under which `cvc5` accepts function symbols as operator
        // arguments, e.g. `(bag.map f b)`) resolves as its base logic:
        // nixie has no function sorts, so the prefix carries no extra
        // restrictions to honor, and rejecting it fenced off
        // differential scripts both tools could otherwise share.
        let base_logic = logic.strip_prefix("HO_").unwrap_or(logic);
        if crate::solver::logic_contract::lookup(base_logic).is_err() {
            return Err(nixie_core::error::NixieError::Unsupported(format!(
                "set-logic: unknown logic '{logic}'"
            )));
        }
        self.logic_was_set = true;
        self.logic = Some(base_logic.to_string());
        self.solver.set_logic(base_logic);
        self.invalidate_last_check();
        Ok(())
    }

    /// Get the current logic
    #[must_use]
    pub fn logic(&self) -> Option<&str> {
        self.logic.as_deref()
    }

    /// Drop the cached `check-sat` verdict and its assumption context.
    ///
    /// SMT-LIB 2.6 §4.1.1 (solver modes, Fig. 4.1): `assert`, `push`, `pop`,
    /// `reset-assertions` and `reset` all take the solver back to `assert`
    /// mode, and `get-model`, `get-value`, `get-assignment`, `get-unsat-core`,
    /// `get-proof` and `get-unsat-assumptions` are available only in `sat` /
    /// `unsat` mode.  Every one of those queries is gated on `last_result`, so
    /// clearing it *is* that mode transition: they answer with the standard
    /// "not available" error instead of reporting a model, core or proof that
    /// belongs to a superseded assertion stack.
    pub(crate) fn invalidate_last_check(&mut self) {
        self.published = model_fmt::PublishedModel::default();
        self.last_result = None;
        self.last_assumptions.clear();
    }

    /// Add an assertion
    pub fn assert(&mut self, term: TermId) {
        self.assertions.push(term);
        self.note_bool_definitions(term);
        self.solver.assert(term, &mut self.terms);
        self.invalidate_last_check();
    }

    /// Forget the bound variables scanned so far: the assertions in scope
    /// changed other than by growing, so the next reader scans them all.
    fn rescan_bound_variables(&mut self) {
        *self.bound_scan.get_mut() = model_fmt::BoundScan::default();
    }

    /// Note every Boolean an assertion's conjunct-level `(= b φ)` defines
    /// (the shapes `Context::collect_bool_definitions` reads): what
    /// `mint_fresh_values` and the kept reading need to know a constant
    /// does NOT print from the model alone.
    fn note_bool_definitions(&mut self, term: TermId) {
        let bool_sort = self.terms.sorts.bool_sort;
        let mut stack: Vec<TermId> = vec![term];
        let mut seen: crate::prelude::FxHashSet<TermId> = crate::prelude::FxHashSet::default();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let Some(node) = self.terms.get(id) else {
                continue;
            };
            match &node.kind {
                TermKind::And(xs) => stack.extend(xs.iter().copied()),
                TermKind::Eq(a, c) => {
                    let is_var = |t: TermId| {
                        self.terms.get(t).is_some_and(|m| {
                            m.sort == bool_sort && matches!(m.kind, TermKind::Var(_))
                        })
                    };
                    let is_bool =
                        |t: TermId| self.terms.get(t).is_some_and(|m| m.sort == bool_sort);
                    if is_var(*a) && is_bool(*c) {
                        self.maybe_defined.insert(*a);
                    } else if is_var(*c) && is_bool(*a) {
                        self.maybe_defined.insert(*c);
                    }
                }
                _ => {}
            }
        }
    }

    /// Add a named assertion (from `(assert (! phi :named name))`).
    ///
    /// The name is threaded into the solver's named-assertion tracking so that,
    /// with `:produce-unsat-cores` enabled, `(get-unsat-core)` can report the
    /// user labels of the assertions that participate in an `unsat` refutation.
    /// The name is recorded unconditionally at assert time, so enabling
    /// `:produce-unsat-cores` mid-session still yields a labelled core.
    pub fn assert_named(&mut self, term: TermId, name: &str) {
        self.assertions.push(term);
        self.note_bool_definitions(term);
        self.solver.assert_named(term, name, &mut self.terms);
        self.invalidate_last_check();
    }

    /// Check satisfiability
    /// One solver check, with the gates that belong to *every* check-sat.
    ///
    /// Factored out of [`Context::check_sat`] so the recursive-definition
    /// driver (`context::recfun`) runs each of its fuel rounds through
    /// exactly these gates.  A driver that called `solver.check` directly
    /// would silently lose them for any script using `define-fun-rec`.
    /// (Split introduced by the upstream recfun port.)
    pub(super) fn check_sat_core(&mut self) -> SolverResult {
        // The five rounding modes must be pairwise distinct for any solve
        // that mentions one; see `context::rounding_mode` for why this is
        // asserted here rather than once at declaration time.
        if self.terms.rounding_mode_used() {
            self.assert_rounding_mode_distinctness();
        }
        // Logic-contract validation (Priority 0): a KNOWN header is a
        // contract; a body that requires capabilities outside it is a
        // command error, not an `Unknown`.  Missing/`ALL` headers route
        // structurally and are never validated against a spec.  The check
        // runs over the assertions as written (pre-purification) and is
        // skipped when the structural walk itself cannot classify a term
        // (unknown kinds) – refusing to guess is the documented behavior.
        if let Some(name) = self.logic.as_deref()
            && let Ok(Some(spec)) = crate::solver::logic_contract::lookup(name)
        {
            let mut all_caps: Option<crate::solver::logic_contract::Capabilities> =
                Some(crate::solver::logic_contract::Capabilities::default());
            for &a in &self.assertions {
                match crate::solver::logic_contract::Capabilities::collect(a, &self.terms) {
                    Some(c) => {
                        if let Some(acc) = all_caps.as_mut() {
                            acc.union_with(&c);
                        }
                    }
                    None => {
                        all_caps = None;
                        break;
                    }
                }
            }
            if let Some(caps) = all_caps
                && let Some(violation) = crate::solver::logic_contract::validate(spec, &caps)
            {
                // Record for `execute_script` to report as a command error
                // (check-sat in script context prints it); direct API
                // callers still get an honest Unknown from this return.
                self.pending_contract_error = Some(format!(
                    "asserted formula violates the declared logic {name}: {violation}"
                ));
                self.last_result = Some(SolverResult::Unknown);
                return SolverResult::Unknown;
            }
        }
        let mut result = self.solver.check(&mut self.terms);

        // Array soundness honesty gate: the syntactic array checks and the EUF
        // congruence core do not implement full array extensionality.  If a
        // positive equality between two store terms survived to a `Sat` verdict
        // without being refuted as a conflict, the assignment is not certified –
        // the core may have merged the two store terms into one class without
        // enforcing element-wise agreement of their bases.  Answer `Unknown`
        // rather than a possibly-spurious `Sat` (never a silent wrong result).
        if result == SolverResult::Sat
            && self.solver.goal().array_atoms_need_theory(&self.terms)
            && !self.solver.arrays.array_axioms_saturated
            && !self.solver.model_already_certified()
        {
            if tracing::enabled!(target: "nixie_solver::mbqi", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::mbqi", "[qround] Sat downgraded: array atoms need theory");
            }
            result = SolverResult::Unknown;
        }

        result
    }

    /// Build and register the FSM model accumulated from `declare-fsm` /
    /// `fsm.*` commands, if any remain unregistered. Registration follows
    /// the propagator lifecycle: assertion scope zero, before the first
    /// check; afterwards the registration is permanent until the solver
    /// resets (`reset` / `reset-assertions` both drop it, and the latter
    /// keeps the declarations for an automatic rebuild here). The method
    /// is idempotent and a no-op without declarations. Errors (unknown
    /// automaton references, malformed declarations, registration at a
    /// non-zero scope) are command errors, never silent drops.
    pub(crate) fn ensure_fsm_registered(&mut self) -> Result<()> {
        if self.fsm_decls.is_empty() {
            return Ok(());
        }
        if self.fsm_registered && self.fsm_decls.len() > self.fsm_decls_done {
            // Declarations arrived since the last registration. New
            // acceptance queries are incrementally registrable; any
            // *mutation* of an already-registered automaton is a loud
            // error (its product graphs are live and cannot be retro-
            // fitted).
            for decl in &self.fsm_decls[self.fsm_decls_done..] {
                if !matches!(decl, FsmDecl::Accepts { .. }) {
                    return Err(nixie_core::error::NixieError::Unsupported(
                        "fsm declarations are frozen once solving begins: automata must be fully declared before the first check".to_string(),
                    ));
                }
            }
        } else if self.fsm_registered {
            return Ok(());
        }
        use nixie_theories::fsm::{AutomatonHandle, FsmModel, Label};
        let mut model = FsmModel::new(&self.terms);
        let mut handles: crate::prelude::HashMap<String, AutomatonHandle> =
            crate::prelude::HashMap::new();
        let usize_of = |v: u64, what: &str| -> Result<u64> {
            u32::try_from(v)
                .map_err(|_| {
                    nixie_core::error::NixieError::Unsupported(format!("fsm {what} exceeds u32"))
                })
                .map(|v| v as u64)
        };
        for (decl_index, decl) in self.fsm_decls.clone().into_iter().enumerate() {
            // Already-registered declarations replay only to rebuild the
            // automaton context for the new epoch's queries.
            let already = decl_index < self.fsm_decls_done;
            let r: Result<()> = (|| {
                if already && !matches!(decl, FsmDecl::Accepts { .. }) {
                    // Structural declarations always replay (they define
                    // the context); only their Accepts side effects are
                    // skipped below.
                }
                match decl {
                    FsmDecl::Declare {
                        name,
                        states,
                        alphabet,
                    } => {
                        let _ = usize_of(states, "state count")?;
                        let _ = usize_of(alphabet, "alphabet size")?;
                        let handle = model
                            .new_automaton(states as usize, alphabet as usize)
                            .map_err(fsm_error)?;
                        if handles.contains_key(&name) {
                            return Err(nixie_core::error::NixieError::Unsupported(format!(
                                "declare-fsm: automaton '{name}' declared twice"
                            )));
                        }
                        handles.insert(name, handle);
                    }
                    FsmDecl::Initial { name, state } => {
                        let &a = handles.get(&name).ok_or_else(|| {
                            nixie_core::error::NixieError::Unsupported(format!(
                                "fsm.initial: unknown automaton '{name}'"
                            ))
                        })?;
                        let _ = usize_of(state, "state index")?;
                        model.set_initial(a, state as usize).map_err(fsm_error)?;
                    }
                    FsmDecl::Accepting { name, state } => {
                        let &a = handles.get(&name).ok_or_else(|| {
                            nixie_core::error::NixieError::Unsupported(format!(
                                "fsm.accepting: unknown automaton '{name}'"
                            ))
                        })?;
                        let _ = usize_of(state, "state index")?;
                        model.add_accepting(a, state as usize).map_err(fsm_error)?;
                    }
                    FsmDecl::Transition {
                        name,
                        from,
                        to,
                        label,
                        guard,
                    } => {
                        let &a = handles.get(&name).ok_or_else(|| {
                            nixie_core::error::NixieError::Unsupported(format!(
                                "fsm.transition: unknown automaton '{name}'"
                            ))
                        })?;
                        let _ = usize_of(from, "state index")?;
                        let _ = usize_of(to, "state index")?;
                        let label = match label {
                            None => Label::Epsilon,
                            Some(l) => {
                                let _ = usize_of(l, "symbol index")?;
                                Label::Symbol(l as u32)
                            }
                        };
                        model
                            .add_transition(
                                a,
                                from as usize,
                                to as usize,
                                label,
                                guard,
                                &mut self.terms,
                            )
                            .map_err(fsm_error)?;
                    }
                    FsmDecl::Accepts { name, word, result } => {
                        if already {
                            return Ok(());
                        }
                        let &a = handles.get(&name).ok_or_else(|| {
                            nixie_core::error::NixieError::Unsupported(format!(
                                "fsm.accepts: unknown automaton '{name}'"
                            ))
                        })?;
                        let mut word_u32 = Vec::with_capacity(word.len());
                        for &s in &word {
                            let _ = usize_of(s, "word symbol")?;
                            word_u32.push(s as u32);
                        }
                        model
                            .accepts_named(a, &word_u32, &result, &mut self.terms)
                            .map_err(fsm_error)?;
                    }
                }
                Ok(())
            })();
            r?;
        }
        self.solver
            .register_fsm(model, &mut self.terms)
            .map_err(fsm_error)?;
        self.fsm_decls_done = self.fsm_decls.len();
        self.fsm_registered = true;
        Ok(())
    }

    /// Check satisfiability.
    ///
    /// With recursive definitions in scope the plain check would solve a
    /// strictly weaker problem (every `f(x)` unconstrained), so the
    /// fuel-bounded unfolding driver takes over.
    pub fn check_sat(&mut self) -> SolverResult {
        // FSM declarations must be live before solving; a registration
        // failure cannot be silent (unconstrained acceptance constants
        // would admit false `sat`) – surface it as an honest Unknown.
        if let Err(e) = self.ensure_fsm_registered() {
            self.pending_contract_error = Some(format!("{e}"));
            return SolverResult::Unknown;
        }
        let result = if self.recfun.is_empty() {
            self.check_sat_core()
        } else {
            self.check_sat_recfun()
        };
        // The stack budget was spent below: whatever the search answered
        // was computed over stand-ins, so it is not a verdict.  Answer
        // `unknown`, withhold every symbol and let `(get-info
        // :reason-unknown)` say why (`Solver::check`).
        if self.solver.stack_budget_exhausted() {
            self.last_assumptions.clear();
            return self.withhold_for_stack_budget();
        }

        // Resolve nullary define-fun aliases under the fresh model so the
        // `sat` verdict's `(get-model)` lists each name at its defined
        // value (see `Self::define_fun_aliases`).
        self.resolve_define_fun_aliases(result);

        // A plain check-sat clears any assumption context from a prior
        // check-sat-assuming, so a following get-unsat-assumptions does not
        // report stale assumptions.
        self.last_assumptions.clear();
        self.last_result = Some(result);
        let result = self.settle_published_model(result);

        // Write a binary proof log if a path is configured (std-only).
        #[cfg(feature = "std")]
        if let Some(ref path) = self.proof_log_path.clone() {
            if let Err(e) = self.write_proof_log(path, result) {
                // Non-fatal: warn but do not abort the solve.
                #[cfg(feature = "std")]
                tracing::warn!("proof log write failed for {:?}: {}", path, e);
                let _ = e;
            }
        }

        result
    }

    /// Evaluate every nullary `define-fun` body under the model of a fresh
    /// `sat` verdict, recording closed values for `get-model` listing
    /// ([`Self::define_fun_aliases`]).  Non-`sat` verdicts clear the table
    /// (their models are stale); a body the evaluator cannot reduce to a
    /// constant is left out, so the listing falls back to the ordinary
    /// completion arms instead of echoing the body.
    fn resolve_define_fun_aliases(&mut self, result: SolverResult) {
        self.alias_model_values.clear();
        if result != SolverResult::Sat || self.define_fun_aliases.is_empty() {
            return;
        }
        // Owned model: `Model::eval` takes `&mut TermManager` (see
        // `format_get_value` for the same borrow dance).
        let Some(model) = self.solver.model().cloned() else {
            // An empty assertion stack solves `sat` without building a
            // model; bodies then evaluate under the sort-default completion
            // (`Model::new`), which `Model::eval` applies to free constants.
            if self.assertions.is_empty() {
                let empty = crate::solver::Model::new();
                self.eval_alias_bodies(&empty);
            }
            return;
        };
        self.eval_alias_bodies(&model);
    }

    fn eval_alias_bodies(&mut self, model: &crate::solver::Model) {
        let aliases = core::mem::take(&mut self.define_fun_aliases);
        for (name, body) in &aliases {
            // Substitute the model's assignments for the body's free
            // variables, then fold (`Model::eval` has no bit-vector operator
            // arms, so compound BV bodies would echo unreduced through it –
            // the same reason `get-value` substitutes first).  A body whose
            // variables are not all pinned stays open and is skipped.
            let mut vars = nixie_core::ast::traversal::collect_free_vars(*body, &self.terms);
            let map: crate::prelude::FxHashMap<TermId, TermId> = vars
                .drain()
                .filter_map(|v| model.get(v).map(|val| (v, val)))
                .collect();
            let substituted = if map.is_empty() {
                *body
            } else {
                self.terms.substitute(*body, &map)
            };
            let simplified = self.terms.simplify(substituted);
            // Keep only real values: a constant body (whose evaluation is
            // itself) is a perfectly good value, while a body still
            // mentioning free variables is neither a value nor honest to
            // echo – the listing then falls back to the ordinary completion
            // arms.
            if self.is_closed_constant(simplified) {
                self.alias_model_values.insert(*name, simplified);
            }
        }
        self.define_fun_aliases = aliases;
    }

    /// Whether `term` is a constant leaf (no free variables) – the only
    /// shape admissible as a `get-model` value.
    fn is_closed_constant(&self, term: TermId) -> bool {
        nixie_core::ast::traversal::collect_free_vars(term, &self.terms).is_empty()
    }

    /// Serialise a proof log entry for the given result.
    ///
    /// For `Unsat`, resolution proof steps are emitted when available;
    /// for `Sat` and `Unknown`, a single axiom node is written so the log is
    /// never empty and can be cleanly replayed.
    #[cfg(feature = "std")]
    fn write_proof_log(
        &self,
        path: &Path,
        result: SolverResult,
    ) -> std::result::Result<(), nixie_proof::logging::LoggingError> {
        use nixie_proof::logging::ProofLogger;
        use nixie_proof::proof::{ProofNodeId, ProofStep};
        use smallvec::SmallVec;

        let mut logger = ProofLogger::create(path)?;

        match result {
            SolverResult::Unsat => {
                if let Some(proof) = self.solver.get_proof() {
                    let mut counter: u32 = 0;
                    for step in proof.steps() {
                        let entry = match step {
                            crate::solver::ProofStep::Input { index, .. } => ProofStep::Axiom {
                                conclusion: format!("input-clause-{}", index),
                            },
                            crate::solver::ProofStep::Resolution {
                                index,
                                left,
                                right,
                                pivot,
                                ..
                            } => {
                                let mut premises: SmallVec<[ProofNodeId; 4]> = SmallVec::new();
                                premises.push(ProofNodeId(*left));
                                premises.push(ProofNodeId(*right));
                                let mut args: SmallVec<[String; 2]> = SmallVec::new();
                                args.push(format!("{:?}", pivot));
                                ProofStep::Inference {
                                    rule: "resolution".to_string(),
                                    premises,
                                    conclusion: format!("resolution-{}", index),
                                    args,
                                }
                            }
                            crate::solver::ProofStep::TheoryLemma { index, theory, .. } => {
                                ProofStep::Axiom {
                                    conclusion: format!("theory-lemma-{}-{}", theory, index),
                                }
                            }
                        };
                        logger.log_step(ProofNodeId(counter), &entry)?;
                        counter += 1;
                    }
                    if counter == 0 {
                        // Proof object present but empty – emit minimal witness.
                        logger.log_step(
                            ProofNodeId(0),
                            &ProofStep::Axiom {
                                conclusion: "unsat".to_string(),
                            },
                        )?;
                    }
                } else {
                    logger.log_step(
                        ProofNodeId(0),
                        &ProofStep::Axiom {
                            conclusion: "unsat".to_string(),
                        },
                    )?;
                }
            }
            SolverResult::Sat => {
                logger.log_step(
                    ProofNodeId(0),
                    &ProofStep::Axiom {
                        conclusion: "sat".to_string(),
                    },
                )?;
            }
            SolverResult::Unknown => {
                logger.log_step(
                    ProofNodeId(0),
                    &ProofStep::Axiom {
                        conclusion: "unknown".to_string(),
                    },
                )?;
            }
        }

        logger.flush()?;
        logger.close()
    }

    /// Evaluate a `term` in the current model.
    ///
    /// Returns `None` if no model is available (i.e. the last `check_sat` did
    /// not return `Sat`).  Otherwise, calls `Model::eval` which traverses the
    /// term structure, substituting variables with their model values, and
    /// returns the simplified/concrete `TermId`.
    ///
    /// The returned `TermId` belongs to `self.terms` – the same `TermManager`
    /// owned by this `Context`.
    pub fn eval_in_model(&mut self, term: TermId) -> Option<TermId> {
        if self.last_result != Some(SolverResult::Sat) {
            return None;
        }
        // Purification rewrites e.g. `(f 3)` -> `(f v)` (plus `v = 3`) at encode
        // time, so the model holds `f(v)`, not `f(3)`. Resolve the queried term
        // through the arg->proxy map first; if that yields a concrete value use
        // it, otherwise evaluate the original (a non-proxied term) (pr30:
        // purification_preserves_get_value_on_original_application).
        let proxies = self.solver.quant.numarg_proxies.clone();
        let model = self.solver.model()?;
        if !proxies.is_empty() {
            let proxied = self.terms.substitute(term, &proxies);
            if proxied != term {
                let v = model.eval(proxied, &mut self.terms);
                if v != proxied {
                    return Some(v);
                }
            }
        }
        Some(model.eval(term, &mut self.terms))
    }

    /// Push a context level
    pub fn push(&mut self) {
        self.assertion_stack.push(self.assertions.len());
        self.const_stack
            .push((self.declared_consts.len(), self.define_fun_aliases.len()));
        self.fun_stack.push(self.declared_funs.len());
        self.recfun.push_scope();
        self.solver.push();
        self.invalidate_last_check();
    }

    /// Pop a context level with incremental declaration removal
    pub fn pop(&mut self) {
        self.invalidate_last_check();
        self.declarations_ever += 1;
        self.rescan_bound_variables();
        self.discharge_recfun_scope();
        self.recfun.pop_scope();
        if let Some(len) = self.assertion_stack.pop() {
            self.assertions.truncate(len);
            if let Some((const_len, aliases)) = self.const_stack.pop() {
                self.define_fun_aliases.truncate(aliases);
                // Remove constants from the name-to-index mapping
                while self.declared_consts.len() > const_len {
                    if let Some(decl) = self.declared_consts.pop() {
                        self.const_name_to_index.remove(&decl.name);
                    }
                    self.model_epoch += 1;
                }
            }
            if let Some(fun_len) = self.fun_stack.pop() {
                // Remove functions from the name-to-index mapping
                while self.declared_funs.len() > fun_len {
                    if let Some(decl) = self.declared_funs.pop() {
                        self.fun_name_to_index.remove(&decl.name);
                    }
                }
            }
            self.solver.pop();
        }
    }

    /// Reset the context
    pub fn reset(&mut self) {
        self.recfun.clear_all();
        self.solver.reset();
        let mut config = self.solver.config().clone();
        config.certification_mode = if self.certified_mode_required {
            crate::solver::CertificationMode::Certified
        } else {
            crate::solver::CertificationMode::Uncertified
        };
        self.solver.set_config(config);
        self.assertions.clear();
        self.assertion_stack.clear();
        self.declared_sorts.clear();
        self.declared_consts.clear();
        self.model_epoch += 1;
        self.const_stack.clear();
        self.const_name_to_index.clear();
        self.define_fun_aliases.clear();
        self.alias_model_values.clear();
        self.declared_funs.clear();
        self.fun_stack.clear();
        self.fun_name_to_index.clear();
        self.logic = None;
        self.logic_was_set = false;
        self.options.clear();
        if self.certified_mode_required {
            self.options
                .insert("certified-mode".to_string(), "true".to_string());
        }
        self.fsm_decls.clear();
        self.fsm_names.clear();
        self.fsm_result_names.clear();
        self.fsm_registered = false;
        self.fsm_decls_done = 0;
        self.declarations_ever += 1;
        self.maybe_defined.clear();
        self.rescan_bound_variables();
        self.reading = model_fmt::Reading::default();
        self.sort_names.borrow_mut().1.clear();
        self.invalidate_last_check();
    }

    /// Reset assertions (keep declarations and options)
    ///
    /// SMT-LIB 2.6 §4.2.5: `reset-assertions` empties the assertion stack but –
    /// unlike `reset` – keeps the current logic, all declarations/definitions
    /// and every option.  [`crate::solver::Solver::reset`] is a *total* reset,
    /// so anything the context still owns has to be re-established on the fresh
    /// solver afterwards, otherwise the solver silently loses configuration the
    /// script never retracted:
    ///
    /// - the **logic**, which selects the arithmetic engine (`QF_NRA`/`QF_NIA`
    ///   install NLSAT, `QF_LRA` an LRA simplex, …).  Without this a `QF_NRA`
    ///   problem that answered `sat` before the reset answered `unknown` after.
    /// - the **options**, replayed through [`Context::set_option`] so wired keys
    ///   (`:random-seed`, `:timeout`, `:produce-proofs`, …) survive; the SAT
    ///   engine's PRNG in particular is re-seeded to its default by a reset.
    /// - the **declared constants** as MBQI ground-instantiation candidates, so
    ///   trigger-free quantifiers keep the in-scope constants they had before.
    pub fn reset_assertions(&mut self) {
        self.recfun.retract_to_base();
        self.solver.reset();
        // The fresh solver has no propagator registrations; the retained
        // FSM declarations re-register lazily at the next solving command.
        self.fsm_registered = false;
        self.fsm_decls_done = 0;
        self.assertions.clear();
        self.assertion_stack.clear();
        // Declarations survive at the base level. Retire the old scope marks.
        self.const_stack.clear();
        self.fun_stack.clear();
        self.declarations_ever += 1;
        self.rescan_bound_variables();
        self.invalidate_last_check();

        if let Some(logic) = self.logic.clone() {
            self.solver.set_logic(&logic);
        }
        for (key, value) in self
            .options
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect::<Vec<_>>()
        {
            self.set_option(&key, &value);
        }
        for decl in &self.declared_consts {
            self.solver.register_declared_const(decl.term, decl.sort);
        }
    }

    /// Get all current assertions
    #[must_use]
    pub fn get_assertions(&self) -> &[TermId] {
        &self.assertions
    }

    /// Format assertions as SMT-LIB2
    #[cfg(feature = "std")]
    pub fn format_assertions(&self) -> String {
        if self.assertions.is_empty() {
            return "()".to_string();
        }
        let printer = nixie_core::smtlib::Printer::new(&self.terms);
        let mut parts = Vec::new();
        for &term in &self.assertions {
            parts.push(printer.print_term(term));
        }
        format!("({})", parts.join("\n "))
    }

    /// Set an option.
    ///
    /// Recognised keys are wired into the underlying [`crate::SolverConfig`] and take
    /// effect on the next `check_sat`.  All keys (recognised or not) are recorded
    /// so that `(get-option ...)` reflects the last value set.  A leading `:` is
    /// stripped so both `:timeout` and `timeout` resolve identically.
    ///
    /// Wired keys (each consumed by the solve loop, so setting them actually
    /// changes behaviour):
    ///
    /// - `produce-proofs` (`true`/`false`) – enable proof generation.
    /// - `certified-mode` (`true`/`false`) – require an independently checked
    ///   model or LRAT-backed refutation before returning `sat`/`unsat`.
    /// - `produce-unsat-cores` (`true`/`false`) – enable unsat-core tracking.
    /// - `timeout` (milliseconds) – wall-clock budget for the search; `0`
    ///   disables it.  Maps to [`crate::SolverConfig::timeout_ms`], enforced between
    ///   MBQI rounds and inside the theory callbacks.
    /// - `max-conflicts` / `max-decisions` (non-negative integer) – resource
    ///   limits per query; `0` means unlimited.
    /// - `max-bv-embedded-checks` limits embedded BV checks per query; `0`
    ///   uses the fixed 250,000 cap, and nonzero values may only lower it.
    /// - `theory-mode` (`eager`/`lazy`) – theory propagation eagerness.
    /// - `simplify` (`true`/`false`) – pre-solve simplification of asserted
    ///   formulas.
    /// - `random-seed` / `random_seed` (non-negative integer) – seed for the SAT
    ///   engine's phase-randomization PRNG.  It is threaded straight into the SAT
    ///   solver via [`crate::solver::Solver::set_random_seed`], so it perturbs the
    ///   decision order (and hence which model a satisfiable problem yields)
    ///   without ever changing the sat/unsat verdict.  A seed of `0` reproduces
    ///   the default behaviour.
    ///
    /// Keys such as `restarts`, `branching`, and memory limits are *recorded but
    /// not enforced*: the corresponding levers are fixed at solver construction
    /// time (or have no wiring in this crate yet), so honouring them would require
    /// an `nixie-solver` core change.  They are intentionally left as no-ops rather
    /// than silently pretending to take effect.
    pub fn set_option(&mut self, key: &str, value: &str) {
        self.model_epoch += 1;
        let key = key.trim_start_matches(':');
        let effective_value =
            if matches!(key, "certified-mode" | "certified_mode") && self.certified_mode_required {
                "true"
            } else {
                value
            };
        self.options
            .insert(key.to_string(), effective_value.to_string());

        // Handle special options that affect the solver.
        match key {
            "certified-mode" | "certified_mode" => {
                let mut config = self.solver.config().clone();
                config.certification_mode = if effective_value == "true" {
                    crate::solver::CertificationMode::Certified
                } else {
                    crate::solver::CertificationMode::Uncertified
                };
                self.solver.set_config(config);
            }
            "produce-proofs" => {
                let mut config = self.solver.config().clone();
                config.proof = value == "true";
                self.solver.set_config(config);
            }
            "produce-unsat-cores" => {
                self.solver.set_produce_unsat_cores(value == "true");
            }
            "timeout" => {
                if let Ok(ms) = value.trim().parse::<u64>() {
                    let mut config = self.solver.config().clone();
                    config.timeout_ms = ms;
                    self.solver.set_config(config);
                }
            }
            "max-conflicts" | "max_conflicts" => {
                if let Ok(n) = value.trim().parse::<u64>() {
                    let mut config = self.solver.config().clone();
                    config.max_conflicts = n;
                    self.solver.set_config(config);
                }
            }
            "max-bv-embedded-checks" | "max_bv_embedded_checks" => {
                if let Ok(n) = value.trim().parse::<u64>() {
                    let mut config = self.solver.config().clone();
                    config.max_bv_embedded_checks = n;
                    self.solver.set_config(config);
                }
            }
            "mbqi-max-rounds" | "mbqi_max_rounds" => {
                if let Ok(n) = value.trim().parse::<usize>() {
                    self.solver.set_mbqi_max_rounds(n);
                }
            }
            "max-decisions" | "max_decisions" => {
                if let Ok(n) = value.trim().parse::<u64>() {
                    let mut config = self.solver.config().clone();
                    config.max_decisions = n;
                    self.solver.set_config(config);
                }
            }
            "theory-mode" | "theory_mode" => {
                let mode = match value.trim().to_ascii_lowercase().as_str() {
                    "lazy" => Some(crate::solver::TheoryMode::Lazy),
                    "eager" => Some(crate::solver::TheoryMode::Eager),
                    _ => None,
                };
                if let Some(mode) = mode {
                    let mut config = self.solver.config().clone();
                    config.theory_mode = mode;
                    self.solver.set_config(config);
                }
            }
            "simplify" => {
                let mut config = self.solver.config().clone();
                config.simplify = value == "true";
                self.solver.set_config(config);
            }
            "delta" => {
                // The transcendental theory's delta (dReal-compatible).
                if let Ok(d) = value.trim().parse::<f64>()
                    && d.is_finite()
                    && d >= 0.0
                {
                    let mut config = self.solver.config().clone();
                    config.trans_delta_nanos = (d.clamp(0.0, 1.0e6) * 1e9).round() as i64;
                    self.solver.set_config(config);
                }
            }
            "trans-max-branches" | "trans_max_branches" => {
                // The transcendental theory's branch-node budget: trading
                // time for decisions (exhaustion is an honest `unknown`).
                if let Ok(n) = value.trim().parse::<u64>() {
                    let mut config = self.solver.config().clone();
                    config.trans_max_branches = n;
                    self.solver.set_config(config);
                }
            }
            "trans-max-propagations" | "trans_max_propagations" => {
                if let Ok(n) = value.trim().parse::<u64>() {
                    let mut config = self.solver.config().clone();
                    config.trans_max_propagations = n;
                    self.solver.set_config(config);
                }
            }
            "random-seed" | "random_seed" => {
                // Thread the seed into the SAT engine's phase-randomization PRNG.
                // Only enforce a well-formed non-negative integer; a malformed
                // value is still recorded (above) so `(get-option ...)` reflects
                // exactly what the user set, but it does not silently corrupt the
                // RNG state.
                if let Ok(seed) = value.trim().parse::<u64>() {
                    self.solver.set_random_seed(seed);
                }
            }
            _ => {}
        }
    }

    /// Require certified mode for this context until it is dropped.
    ///
    /// Unlike the SMT-LIB option, this embedding-level policy cannot be
    /// disabled by `(set-option :certified-mode false)` or `(reset)`. It is
    /// used by the CLI flag so an input script cannot weaken a guarantee the
    /// caller selected outside that script.
    pub fn require_certified_mode(&mut self) {
        self.certified_mode_required = true;
        self.set_option("certified-mode", "true");
    }

    /// Get an option
    #[must_use]
    pub fn get_option(&self, key: &str) -> Option<&str> {
        self.options.get(key).map(String::as_str)
    }

    /// Whether SMT-LIB `:print-success` mode is currently enabled.
    ///
    /// When on, `execute_script` emits a `success` acknowledgement after every
    /// command that succeeds without producing its own response (per SMT-LIB
    /// 2.6).  Defaults to off until `(set-option :print-success true)` is seen.
    fn print_success_enabled(&self) -> bool {
        self.get_option("print-success") == Some("true")
    }

    /// Format an option value
    fn format_option(&self, key: &str) -> String {
        match self.get_option(key) {
            Some(val) => val.to_string(),
            None => {
                // Return default values for well-known options
                match key {
                    "produce-models" => "false".to_string(),
                    "produce-unsat-cores" => "false".to_string(),
                    "produce-proofs" => "false".to_string(),
                    "certified-mode" => "false".to_string(),
                    "produce-assignments" => "false".to_string(),
                    // print-success is honored by `execute_script` (a `success`
                    // line is emitted after each silently-succeeding command
                    // once enabled), but defaults to off – matching common
                    // solver behavior – so that scripts that never opt in keep
                    // their existing terse output.  Once `(set-option
                    // :print-success true)` is issued, the `Some(val)` branch
                    // above reports the real `true`.
                    "print-success" => "false".to_string(),
                    "delta" => "0.001".to_string(),
                    "trans-max-branches" => "100000".to_string(),
                    "trans-max-propagations" => "8000000".to_string(),
                    _ => "unsupported".to_string(),
                }
            }
        }
    }

    /// Answer a `(get-info <keyword>)` request.
    ///
    /// The SMT-LIB lexer strips the leading `:` from an info flag, so a request
    /// for `:all-statistics` arrives here as `all-statistics`; we normalize by
    /// stripping any leading colon so both spellings resolve identically
    /// (previously the handler compared against `":all-statistics"` and could
    /// never match, making *every* `get-info` an error).  The mandatory
    /// standard flags (`:name`, `:version`, `:authors`, `:error-behavior`,
    /// `:reason-unknown`) are answered per SMT-LIB 2.6; `:all-statistics`
    /// returns the solver statistics.
    pub fn get_info(&self, keyword: &str) -> String {
        let key = keyword.trim_start_matches(':');
        match key {
            "all-statistics" => self.get_statistics(),
            "name" => "(:name \"nixie\")".to_string(),
            "version" => format!("(:version \"{}\")", env!("CARGO_PKG_VERSION")),
            "authors" => "(:authors \"COOLJAPAN OU (Team Kitasan)\")".to_string(),
            "error-behavior" => "(:error-behavior continued-execution)".to_string(),
            "reason-unknown" => self.reason_unknown_info(),
            _ => format!(
                "(error {})",
                nixie_core::smtlib::format_string_literal(&format!(
                    "unsupported info keyword: :{}",
                    key
                ))
            ),
        }
    }

    /// Answer a `(get-assignment)` request.
    ///
    /// Per SMT-LIB, `get-assignment` reports the truth values that the current
    /// model assigns to Boolean-sorted terms.  This implementation returns a
    /// `(name value)` pair for every declared Boolean constant that the model
    /// assigns (`true`/`false`), which covers the labelled propositional
    /// variables users query in practice.  It returns `()` when the last check
    /// did not produce a model (not `sat`, or no model available).
    ///
    /// Boolean constants that never entered a constraint – and therefore carry no
    /// forced value – are reported as `false`, matching the default-completion
    /// convention used by [`Context::get_model`].
    pub fn get_assignment(&self) -> String {
        if self.last_result != Some(SolverResult::Sat) {
            return "()".to_string();
        }
        let Some(model) = self.solver.model() else {
            return "()".to_string();
        };
        let bool_sort = self.terms.sorts.bool_sort;
        let mut parts = Vec::new();
        for decl in &self.declared_consts {
            if decl.sort != bool_sort {
                continue;
            }
            let value = match model.get(decl.term).and_then(|v| self.terms.get(v)) {
                Some(t) if matches!(t.kind, TermKind::True) => "true",
                Some(t) if matches!(t.kind, TermKind::False) => "false",
                // No forced value: complete to `false` (see doc comment).
                _ => "false",
            };
            parts.push(format!("({} {})", decl.name, value));
        }
        format!("({})", parts.join(" "))
    }

    /// Answer a `(get-unsat-assumptions)` request.
    ///
    /// After a `check-sat-assuming` that returned `unsat`, this returns a subset
    /// of the supplied assumptions whose conjunction with the current assertions
    /// is unsatisfiable.  The reported set is the full assumption list – a valid,
    /// though not necessarily minimal, unsatisfiable set (a superset of a minimal
    /// core is still unsatisfiable).  Returns an error S-expression when the last
    /// result was not `unsat`, and `()` when the last check used no assumptions.
    #[cfg(feature = "std")]
    #[must_use]
    pub fn get_unsat_assumptions(&self) -> String {
        if self.last_result != Some(SolverResult::Unsat) {
            return "(error \"unsat assumptions are only available after an unsat check-sat-assuming\")"
                .to_string();
        }
        if self.last_assumptions.is_empty() {
            return "()".to_string();
        }
        let printer = nixie_core::smtlib::Printer::new(&self.terms);
        let parts: Vec<String> = self
            .last_assumptions
            .iter()
            .map(|&t| printer.print_term(t))
            .collect();
        format!("({})", parts.join(" "))
    }

    /// Get proof (if proof generation is enabled and result is unsat)
    pub fn get_proof(&self) -> String {
        if self.last_result != Some(SolverResult::Unsat) {
            return "(error \"Proof is only available after unsat result\")".to_string();
        }

        match self.solver.get_proof() {
            Some(proof) => proof.format(),
            None => {
                "(error \"Proof generation not enabled. Set :produce-proofs to true\")".to_string()
            }
        }
    }

    /// Get solver statistics
    /// Returns statistics about the last solving run
    pub fn get_statistics(&self) -> String {
        let stats = self.solver.get_statistics();
        format!(
            "(:decisions {} :conflicts {} :propagations {} :restarts {} :learned-clauses {} :theory-propagations {} :theory-conflicts {} :bv-embedded-checks {} :bv-embedded-conflicts {} :array-refinement-rounds {} :array-lemma-instances {})",
            stats.decisions,
            stats.conflicts,
            stats.propagations,
            stats.restarts,
            stats.learned_clauses,
            stats.theory_propagations,
            stats.theory_conflicts,
            stats.bv_embedded_checks,
            self.solver.bv_conflicts_spent(),
            stats.array_refinement_rounds,
            stats.array_lemma_instances
        )
    }

    /// Return the raw solver statistics (crate-internal use only).
    #[must_use]
    pub(crate) fn raw_statistics(&self) -> &crate::solver::Statistics {
        self.solver.get_statistics()
    }

    /// Borrow the embedded solver so a crate-internal test can inspect state
    /// that has no place in the public API – currently the SAT clause count,
    /// which `crate::solver::scope_rebase_tests` watches across MBQI rounds.
    ///
    /// Test-only on purpose: exposing the solver publicly would make every
    /// internal field part of the compatibility surface.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn solver(&self) -> &crate::solver::Solver {
        &self.solver
    }

    /// Mutably borrow the embedded solver, for the same crate-internal tests as
    /// [`Context::solver`].
    ///
    /// This exists so a regression pin can reach
    /// [`crate::solver::Solver::forget_cached_verdict`] and force a `check` to
    /// run a real search: the repeated-`check` pins for task #28 have to observe
    /// what the search machinery does on the second and twelfth run, which is
    /// exactly what the verdict cache above it is there to avoid.
    #[cfg(test)]
    pub(crate) fn solver_mut(&mut self) -> &mut crate::solver::Solver {
        &mut self.solver
    }

    /// Return the current solver configuration.
    ///
    /// Callers that build diverse configurations (e.g. an external portfolio
    /// driver) can clone this, mutate the fields they want to vary, and hand it
    /// back via [`Context::set_solver_config`].
    #[must_use]
    pub fn solver_config(&self) -> &crate::solver::SolverConfig {
        self.solver.config()
    }

    /// Why certified mode declined the most recent candidate verdict.
    #[must_use]
    pub fn certification_failure(&self) -> Option<&str> {
        self.solver.certification_failure()
    }

    /// Replace the entire solver configuration.
    ///
    /// Fields consumed during the solve loop – `timeout_ms`, `max_conflicts`,
    /// `max_decisions`, `theory_mode`, and `simplify` – take effect on the next
    /// `check_sat`.  The SAT search-schedule fields (`restart_strategy`,
    /// `enable_inprocessing`, `inprocessing_interval`) are propagated into the
    /// live SAT engine and therefore also take effect on the next `check_sat`;
    /// every other SAT-side field is construction-only. Use [`Self::with_config`]
    /// to configure those fields, the term manager and the theory solvers.
    pub fn set_solver_config(&mut self, config: crate::solver::SolverConfig) {
        self.solver.set_config(config);
    }

    /// Set the wall-clock timeout in milliseconds (`0` disables it).
    pub fn set_timeout_ms(&mut self, timeout_ms: u64) {
        let mut config = self.solver.config().clone();
        config.timeout_ms = timeout_ms;
        self.solver.set_config(config);
    }

    /// Hand the searches a cooperative interrupt flag; the flag is the
    /// caller's, and another thread may raise it at any moment.
    ///
    /// A raised flag ends the running `check-sat` with `unknown` wherever the
    /// wall-clock limit is read – the main search's loop, the theory
    /// callbacks and the embedded bit-vector solves – and a check that starts
    /// with it raised answers `unknown` at once. It can only ever turn a
    /// verdict into `unknown`. Lowering it is the caller's business and needs
    /// no announcement: the `unknown` a raised flag produced is not kept as
    /// the goal's verdict, so a later `(check-sat)` searches for real.
    /// [`Context::clear_interrupt`] takes the flag back.
    pub fn set_interrupt(&mut self, flag: Arc<core::sync::atomic::AtomicBool>) {
        self.solver.set_interrupt(flag);
    }

    /// Take the interrupt flag back ([`Context::set_interrupt`]).
    pub fn clear_interrupt(&mut self) {
        self.solver.clear_interrupt();
    }

    /// Attach a poll hook to the main search (`None` detaches it).
    ///
    /// The CDCL loop calls the hook with its counters and decision level, at
    /// most once per 256 polls. A hook that returns `true` ends the search
    /// with `unknown`, and one that waits holds the search still – which is
    /// how a live progress display and a pause are built without a second
    /// thread inside the solver. The loop is the only caller: a preprocessing
    /// pass, a theory callback and an embedded solve run to their own end
    /// first, so a pause asked for in one of them takes effect when the loop
    /// next polls.
    pub fn set_search_poll(&mut self, poll: Option<nixie_sat::SearchPoll>) {
        self.solver.set_search_poll(poll);
    }

    /// Set the maximum number of conflicts before answering `unknown`
    /// (`0` = unlimited).
    pub fn set_max_conflicts(&mut self, max_conflicts: u64) {
        let mut config = self.solver.config().clone();
        config.max_conflicts = max_conflicts;
        self.solver.set_config(config);
    }

    /// Set the maximum number of decisions before answering `unknown`
    /// (`0` = unlimited).
    pub fn set_max_decisions(&mut self, max_decisions: u64) {
        let mut config = self.solver.config().clone();
        config.max_decisions = max_decisions;
        self.solver.set_config(config);
    }

    /// Select the theory propagation eagerness.
    pub fn set_theory_mode(&mut self, mode: crate::solver::TheoryMode) {
        let mut config = self.solver.config().clone();
        config.theory_mode = mode;
        self.solver.set_config(config);
    }

    /// Check satisfiability under temporary assumptions (crate-internal use only).
    pub(crate) fn check_with_assumptions_raw(
        &mut self,
        assumptions: &[nixie_core::ast::TermId],
    ) -> crate::solver::SolverResult {
        // With recursive definitions in scope this would solve a strictly
        // weaker problem, exactly as a plain `check_sat` would; the driver
        // takes over and threads the assumptions through its rounds.
        if !self.recfun.is_empty() {
            return self.check_sat_recfun_with(assumptions);
        }
        self.solver
            .check_with_assumptions(assumptions, &mut self.terms)
    }

    /// Assumption check with the same publication gates as the script command.
    pub(crate) fn check_assumptions_published(&mut self, assumptions: &[TermId]) -> SolverResult {
        self.invalidate_last_check();
        if self.ensure_fsm_registered().is_err() {
            return SolverResult::Unknown;
        }
        let mut result = self.check_with_assumptions_raw(assumptions);
        if result == SolverResult::Sat
            && self.solver.goal().array_atoms_need_theory(&self.terms)
            && !self.solver.arrays.array_axioms_saturated
            && !self.solver.model_already_certified()
        {
            result = SolverResult::Unknown;
        }
        self.resolve_define_fun_aliases(result);
        self.last_assumptions = assumptions.to_vec();
        self.last_result = Some(result);
        self.settle_published_model(result)
    }

    /// Return the unsat core from the last check (crate-internal use only).
    #[must_use]
    pub(crate) fn get_unsat_core_raw(&self) -> Option<&crate::solver::UnsatCore> {
        if self.last_result != Some(SolverResult::Unsat) {
            return None;
        }
        self.solver.get_unsat_core()
    }

    /// Compute the unit consequences of the current assertions together with
    /// `assumptions`, restricted to literals over `variables` (the SMT-LIB /
    /// Z3 `(get-consequences (A..) (V..))` query).
    ///
    /// Model-guided algorithm (mirrors Z3's `solver::get_consequences`):
    ///
    ///   1. Check satisfiability of the assertions under `assumptions`.  If it
    ///      is `unsat`/`unknown`, report exactly that – there is no model to
    ///      seed candidate consequences from.
    ///   2. Otherwise read each queried variable's polarity from the model
    ///      (the candidate consequences).  Every polarity is extracted **up
    ///      front**, because each certification check in step 3 rebuilds and
    ///      overwrites the solver's model.
    ///   3. Certify each candidate literal `lit` by checking whether
    ///      `A ∧ ¬lit` is unsatisfiable; if so `A ⊨ lit`, so `lit` is a genuine
    ///      consequence.
    ///
    /// Returns the output lines: a status (`sat`, or `unknown` when the
    /// closing restore check could not reproduce the model – see
    /// [`consequences_restore_state`]) followed by the Z3-shaped
    /// `((=> (and A) lit) ...)` implication list, or a single
    /// `unsat`/`unknown`/error line.
    #[cfg(feature = "std")]
    fn get_consequences(&mut self, assumptions: &[TermId], variables: &[TermId]) -> Vec<String> {
        let bool_sort = self.terms.sorts.bool_sort;
        // Every assumption and queried variable must be Boolean-sorted.
        let all_bool = assumptions
            .iter()
            .chain(variables.iter())
            .all(|&t| self.terms.get(t).map(|term| term.sort) == Some(bool_sort));
        if !all_bool {
            return vec!["(error \"get-consequences expects Boolean terms\")".to_string()];
        }

        // Base satisfiability under the assumptions.
        match self.check_with_assumptions_raw(assumptions) {
            SolverResult::Unsat => return vec!["unsat".to_string()],
            SolverResult::Unknown => return vec!["unknown".to_string()],
            SolverResult::Sat => {}
        }

        // PHASE 1: extract each variable's model polarity BEFORE any further
        // check (each certification check below overwrites the model).
        let mut candidates: Vec<(TermId, bool)> = Vec::new();
        for &v in variables {
            // Re-fetch the model each iteration; the immutable borrow ends
            // within the statement so `self.terms` can be borrowed mutably by
            // `eval` (disjoint fields – the same pattern as `eval_in_model`).
            let value = match self.solver.model() {
                Some(m) => m.eval(v, &mut self.terms),
                None => continue,
            };
            match self.terms.get(value).map(|t| &t.kind) {
                Some(TermKind::True) => candidates.push((v, true)),
                Some(TermKind::False) => candidates.push((v, false)),
                // Not pinned to a Boolean constant in the model: not a forced
                // consequence, so skip it.
                _ => {}
            }
        }

        // PHASE 2: certify each candidate literal by refuting its negation
        // under the assumptions.
        let mut implied: Vec<TermId> = Vec::new();
        for (v, pol) in candidates {
            let lit = if pol { v } else { self.terms.mk_not(v) };
            let neg = self.terms.mk_not(lit);
            let mut asm2 = assumptions.to_vec();
            asm2.push(neg);
            if self.check_with_assumptions_raw(&asm2) == SolverResult::Unsat {
                implied.push(lit);
            }
        }

        // Restore a consistent `sat` state so a following get-model/get-value
        // reads a model built under exactly `assumptions` (the last
        // certification check left the solver in an arbitrary state).
        //
        // The restore check can fail to reproduce the opening `sat`: a
        // wall-clock timeout or conflict budget consumed by the certification
        // checks above can leave it `unknown`.  Its verdict used to be
        // discarded (`let _ = ...`) and `last_result` forced to `Sat`, which
        // put the context in `sat` mode with no model behind it – a following
        // `(get-model)` then served a stale or absent interpretation while the
        // session claimed `sat`.  Report the restore verdict honestly instead.
        let restore = self.check_with_assumptions_raw(assumptions);
        self.last_result = Some(restore);
        self.last_assumptions = assumptions.to_vec();
        let restore = self.settle_published_model(restore);
        let (status, cached) = consequences_restore_state(restore);
        match cached {
            Some(result) => {
                self.last_result = Some(result);
                self.last_assumptions = assumptions.to_vec();
            }
            None => self.invalidate_last_check(),
        }

        // Build the Z3-shaped implication list.  The antecedent is `(and A)`
        // rendered directly – NOT via `mk_implies`, which simplifies away the
        // antecedent for an empty/singleton assumption set.
        let ante = self.terms.mk_and(assumptions.iter().copied());
        let printer = nixie_core::smtlib::Printer::new(&self.terms);
        let ante_str = printer.print_term(ante);
        let impls: Vec<String> = implied
            .iter()
            .map(|&lit| format!("(=> {} {})", ante_str, printer.print_term(lit)))
            .collect();

        // The implication list survives a degraded `status`: every literal in
        // it was certified by its own `unsat` refutation above, independently
        // of whether the closing restore check reproduced the model.
        vec![status.to_string(), format!("({})", impls.join(" "))]
    }

    /// Parse a new fragment against the live scope. Keeping the parser itself
    /// would also keep temporary binders from a command that failed to parse.
    #[cfg(feature = "std")]
    fn script_parser<'a>(&'a mut self, text: &'a str) -> Parser<'a> {
        let constants = self
            .declared_consts
            .iter()
            .map(|d| (d.name.clone(), d.sort));
        let mut parser = Parser::with_context(text, &mut self.terms, constants);
        for &(term, body) in &self.define_fun_aliases {
            parser.seed_constant_definition(term, body);
        }
        for f in &self.declared_funs {
            match &f.kind {
                FunctionKind::Uninterpreted | FunctionKind::Recursive => {
                    parser.seed_function(f.name.clone(), f.arg_sorts.clone(), f.ret_sort)
                }
                FunctionKind::Definition { params, body } => {
                    parser.seed_definition(f.name.clone(), params.clone(), *body)
                }
                FunctionKind::Constructor => {
                    parser.seed_datatype_constructor(f.name.clone(), f.ret_sort);
                }
                FunctionKind::Selector(dt) => {
                    parser.seed_datatype_selector(f.name.clone(), *dt, f.ret_sort)
                }
            }
        }
        parser
    }

    #[cfg(feature = "std")]
    fn require_fresh_symbol(&self, name: &str) -> Result<()> {
        if self.const_name_to_index.contains_key(name) || self.fun_name_to_index.contains_key(name)
        {
            return Err(nixie_core::error::NixieError::Unsupported(format!(
                "symbol already declared: {name}"
            )));
        }
        Ok(())
    }

    /// Load the final assertion stack for an optimizer and parse one objective
    /// against its live declarations. Ordinary checks and model requests in the
    /// input do not run a second, unrelated search.
    ///
    /// # Errors
    /// Reject malformed input and commands whose constraints cannot be
    /// represented by the optimizer's hard assertions.
    #[cfg(feature = "std")]
    pub fn prepare_optimization(&mut self, script: &str, objective: &str) -> Result<TermId> {
        use nixie_core::error::NixieError;
        let mut commands = self.script_parser(script).parse_commands()?;
        commands.retain(|cmd| !matches!(cmd, Command::CheckSat | Command::GetModel));
        for cmd in &commands {
            match cmd {
                Command::SetLogic(_)
                | Command::SetOption(..)
                | Command::SetInfo(..)
                | Command::DeclareConst(..)
                | Command::DeclareFun(..)
                | Command::DeclareSort(..)
                | Command::DeclareDatatype { .. }
                | Command::DefineSort(..)
                | Command::DefineFun(..)
                | Command::Assert(_)
                | Command::AssertNamed(..)
                | Command::Push(_)
                | Command::Pop(_)
                | Command::Reset
                | Command::ResetAssertions
                | Command::Exit => {}
                _ => {
                    return Err(NixieError::Unsupported(format!(
                        "command in optimization input: {cmd:?}"
                    )));
                }
            }
        }
        self.execute_commands(commands)?;
        let term = self.script_parser(objective).parse_complete_term()?;
        let sort = self
            .terms
            .get(term)
            .ok_or(NixieError::InvalidTermId(term.0))?
            .sort;
        if sort != self.terms.sorts.int_sort && sort != self.terms.sorts.real_sort {
            return Err(NixieError::Unsupported(
                "expected an Int or Real objective".to_string(),
            ));
        }
        Ok(term)
    }

    /// Project an optimizer's witness onto declared constants, including
    /// nullary definitions that the parser expanded in the objective.
    pub fn optimizer_bindings(&mut self, model: &crate::Model) -> Vec<(String, TermId)> {
        let mut values = Vec::new();
        let aliases: FxHashMap<_, _> = self.define_fun_aliases.iter().copied().collect();
        for decl in &self.declared_consts {
            if let Some(&body) = aliases.get(&decl.term) {
                let value = model.eval(body, &mut self.terms);
                if self.is_closed_constant(value) {
                    values.push((decl.name.clone(), value));
                }
            } else if let Some(value) = model.get(decl.term) {
                values.push((decl.name.clone(), value));
            }
        }
        values
    }

    /// Execute an SMT-LIB2 script
    ///
    /// # Errors
    ///
    /// Returns an error when the script fails to parse, or when a
    /// declaration-shaped command (`declare-const`, `declare-fun`,
    /// `declare-sort`, `define-sort`, `define-fun`) carries a malformed or
    /// unsupported sort expression.  The latter used to resolve silently to
    /// `Bool`, mis-sorting the declared symbol and corrupting every
    /// model/value answer that mentioned it.
    /// `std`-only: the loop answers `get-consequences` through `std`-gated
    /// machinery. Without `std`, parse with `nixie_core::smtlib::parse_script`
    /// and drive the context through its typed methods ([`Self::assert`],
    /// [`Self::check_sat`], ...).
    #[cfg(feature = "std")]
    pub fn execute_script(&mut self, script: &str) -> Result<Vec<String>> {
        let commands = self.script_parser(script).parse_commands()?;
        self.execute_commands(commands)
    }

    #[cfg(feature = "std")]
    fn execute_commands(&mut self, commands: Vec<Command>) -> Result<Vec<String>> {
        let mut output = Vec::new();

        for cmd in commands {
            // A command that produces its own SMT-LIB response must not
            // additionally emit the `:print-success` acknowledgement.  Compute
            // this before `cmd` is consumed by the match below (the `matches!`
            // patterns bind nothing, so `cmd` is not moved).
            let emits_own_response = matches!(
                cmd,
                Command::CheckSat
                    | Command::CheckSatAssuming(_)
                    | Command::GetConsequences(_, _)
                    | Command::GetModel
                    | Command::GetAssertions
                    | Command::GetAssignment
                    | Command::GetProof
                    | Command::GetOption(_)
                    | Command::GetUnsatCore
                    | Command::GetUnsatAssumptions
                    | Command::GetValue { .. }
                    | Command::GetInfo(_)
                    | Command::Echo(_)
                    | Command::Simplify(_)
            );
            let output_len_before = output.len();
            match cmd {
                Command::Unsupported(name) => {
                    // SMT-LIB's observability contract (z3's exact
                    // behavior): an unrecognized command is *answered*,
                    // not silently swallowed – a script whose only
                    // `(check-sat)` sat inside a stray form used to
                    // execute nothing and exit 0 with no output at all.
                    output.push(format!("unsupported (command {name})"));
                }
                Command::SetLogic(logic) => {
                    self.set_logic(&logic)?;
                }
                Command::DeclareConst(name, sort_name) => {
                    self.require_fresh_symbol(&name)?;
                    let sort = self.parse_sort_name(&sort_name)?;
                    self.declare_const(&name, sort);
                }
                Command::DeclareFun(name, arg_sorts, ret_sort) => {
                    self.require_fresh_symbol(&name)?;
                    // Treat nullary functions as constants
                    if arg_sorts.is_empty() {
                        let sort = self.parse_sort_name(&ret_sort)?;
                        self.declare_const(&name, sort);
                    } else {
                        // Parse argument sorts and return sort
                        let parsed_arg_sorts: Vec<SortId> = arg_sorts
                            .iter()
                            .map(|s| self.parse_sort_name(s))
                            .collect::<Result<_>>()?;
                        let parsed_ret_sort = self.parse_sort_name(&ret_sort)?;
                        self.declare_fun(&name, parsed_arg_sorts, parsed_ret_sort);
                    }
                }
                Command::DeclareFsm { .. }
                | Command::FsmInitial { .. }
                | Command::FsmAccepting { .. }
                | Command::FsmTransition { .. }
                | Command::FsmAccepts { .. } => {
                    // Eager validation: references must name a declared
                    // automaton with in-range indices, and acceptance
                    // result names must be fresh. (The registration rebuild
                    // re-validates independently – defense in depth.)
                    if let Command::DeclareFsm {
                        name,
                        states,
                        alphabet,
                    } = &cmd
                    {
                        if self.fsm_names.contains_key(name) {
                            return Err(nixie_core::error::NixieError::Unsupported(format!(
                                "declare-fsm: automaton '{name}' declared twice"
                            )));
                        }
                        self.fsm_names.insert(name.clone(), (*states, *alphabet));
                    }
                    let (states, alphabet) = match &cmd {
                        Command::DeclareFsm { .. } => (0, 0),
                        Command::FsmInitial { name, .. }
                        | Command::FsmAccepting { name, .. }
                        | Command::FsmTransition { name, .. }
                        | Command::FsmAccepts { name, .. } => match self.fsm_names.get(name) {
                            Some(&shape) => shape,
                            None => {
                                return Err(nixie_core::error::NixieError::Unsupported(format!(
                                    "fsm command: unknown automaton '{name}'"
                                )));
                            }
                        },
                        _ => (0, 0),
                    };
                    let check_state = |what: &str, name: &str, state: u64, states: u64| {
                        if state >= states {
                            Err(nixie_core::error::NixieError::Unsupported(format!(
                                "{what}: state {state} out of range (automaton '{name}' has {states} states)"
                            )))
                        } else {
                            Ok(())
                        }
                    };
                    match &cmd {
                        Command::FsmInitial { name, state } => {
                            check_state("fsm.initial", name, *state, states)?;
                        }
                        Command::FsmAccepting { name, state } => {
                            check_state("fsm.accepting", name, *state, states)?;
                        }
                        Command::FsmTransition {
                            name,
                            from,
                            to,
                            label,
                            ..
                        } => {
                            check_state("fsm.transition", name, *from, states)?;
                            check_state("fsm.transition", name, *to, states)?;
                            if let Some(l) = label
                                && *l >= alphabet
                            {
                                return Err(nixie_core::error::NixieError::Unsupported(format!(
                                    "fsm.transition: symbol {l} out of range (automaton '{name}' alphabet {alphabet})"
                                )));
                            }
                        }
                        Command::FsmAccepts { name, word, result } => {
                            for &s in word {
                                if s >= alphabet {
                                    return Err(nixie_core::error::NixieError::Unsupported(
                                        format!(
                                            "fsm.accepts: word symbol {s} out of range (automaton '{name}' alphabet {alphabet})"
                                        ),
                                    ));
                                }
                            }
                            if !self.fsm_result_names.insert(result.clone()) {
                                return Err(nixie_core::error::NixieError::Unsupported(format!(
                                    "fsm.accepts: result constant '{result}' already used by this script"
                                )));
                            }
                        }
                        _ => {}
                    }
                    // Record the declaration; the accumulated model is
                    // registered lazily before the first solving/asserting
                    // command (see `ensure_fsm_registered`). `fsm.accepts`
                    // additionally declares its result constant so the
                    // script's terms can reference it (the parser has
                    // already registered the name for term building).
                    if let Command::FsmAccepts { ref result, .. } = cmd {
                        self.declare_const(result, self.terms.sorts.bool_sort);
                    }
                    self.fsm_decls.push(match cmd {
                        Command::DeclareFsm {
                            name,
                            states,
                            alphabet,
                        } => FsmDecl::Declare {
                            name,
                            states,
                            alphabet,
                        },
                        Command::FsmInitial { name, state } => FsmDecl::Initial { name, state },
                        Command::FsmAccepting { name, state } => FsmDecl::Accepting { name, state },
                        Command::FsmTransition {
                            name,
                            from,
                            to,
                            label,
                            guard,
                        } => FsmDecl::Transition {
                            name,
                            from,
                            to,
                            label,
                            guard,
                        },
                        Command::FsmAccepts { name, word, result } => {
                            FsmDecl::Accepts { name, word, result }
                        }
                        _ => unreachable!("guarded by the outer match"),
                    });
                    self.invalidate_last_check();
                }
                Command::Assert(term) => {
                    self.ensure_fsm_registered()?;
                    self.assert(term);
                }
                Command::AssertNamed(term, name) => {
                    self.ensure_fsm_registered()?;
                    // Register the assertion under its `:named` label so that,
                    // with `:produce-unsat-cores` enabled, `(get-unsat-core)`
                    // reports the user label when this assertion participates
                    // in an `unsat` refutation.
                    self.assert_named(term, &name);
                }
                Command::CheckSat => {
                    self.ensure_fsm_registered()?;
                    let result = self.check_sat();
                    // A logic-contract violation is a command error, not an
                    // honest `unknown`: the script's body never belonged to
                    // the declared fragment.
                    if let Some(err) = self.pending_contract_error.take() {
                        return Err(nixie_core::error::NixieError::Unsupported(err));
                    }
                    output.push(match result {
                        SolverResult::Sat => {
                            // A delta-ICP witness is reported as dReal
                            // does: `delta-sat`, never a plain `sat`.
                            if self.solver.last_answer_was_delta_sat() {
                                "delta-sat".to_string()
                            } else {
                                "sat".to_string()
                            }
                        }
                        SolverResult::Unsat => "unsat".to_string(),
                        SolverResult::Unknown => "unknown".to_string(),
                    });
                }
                Command::Push(n) => {
                    // Registration must happen while the assertion scope is
                    // still zero; a script that declares FSMs and then pushes
                    // registers here, before the scope rises.
                    self.ensure_fsm_registered()?;
                    for _ in 0..n {
                        self.push();
                    }
                }
                Command::Pop(n) => {
                    for _ in 0..n {
                        self.pop();
                    }
                }
                Command::Reset => {
                    self.reset();
                }
                Command::ResetAssertions => {
                    self.reset_assertions();
                }
                Command::Exit => {
                    // Per SMT-LIB, a successful `exit` is acknowledged before
                    // the interpreter terminates.
                    if self.print_success_enabled() {
                        output.push("success".to_string());
                    }
                    break;
                }
                Command::Echo(msg) => {
                    output.push(msg);
                }
                Command::GetModel => {
                    output.push(self.format_model());
                }
                Command::GetAssertions => {
                    output.push(self.format_assertions());
                }
                Command::GetAssignment => {
                    output.push(self.get_assignment());
                }
                Command::GetProof => {
                    output.push(self.get_proof());
                }
                Command::GetOption(key) => {
                    output.push(self.format_option(&key));
                }
                Command::SetOption(key, value) => {
                    self.set_option(&key, &value);
                    // An option can move anything the reading reads (the
                    // encoder's depth limit among them).
                    self.reading = model_fmt::Reading::default();
                }
                Command::CheckSatAssuming(assumptions) => {
                    self.ensure_fsm_registered()?;
                    // Check under temporary assumptions WITHOUT push/assert/pop.
                    // A pop() would discard the model / unsat core built by the
                    // check, leaving `last_result == Sat` but no state for a
                    // following `(get-value ...)` / `(get-model)` to read.
                    // `check_with_assumptions` keeps the solver state produced by
                    // the assumption-guarded solve, so post-check queries observe
                    // the correct model.
                    self.last_assumptions = assumptions.clone();
                    let mut result = self.check_with_assumptions_raw(&assumptions);
                    // Same array soundness honesty gate as `check_sat`.
                    if result == SolverResult::Sat
                        && self.solver.goal().array_atoms_need_theory(&self.terms)
                        && !self.solver.arrays.array_axioms_saturated
                        && !self.solver.model_already_certified()
                    {
                        result = SolverResult::Unknown;
                    }
                    // Same alias resolution as `check_sat` (assumption-guarded
                    // models serve `get-model` identically).
                    self.resolve_define_fun_aliases(result);
                    self.last_result = Some(result);
                    let result = self.settle_published_model(result);
                    output.push(match result {
                        SolverResult::Sat => {
                            // A delta-ICP witness is reported as dReal
                            // does: `delta-sat`, never a plain `sat`.
                            if self.solver.last_answer_was_delta_sat() {
                                "delta-sat".to_string()
                            } else {
                                "sat".to_string()
                            }
                        }
                        SolverResult::Unsat => "unsat".to_string(),
                        SolverResult::Unknown => "unknown".to_string(),
                    });
                }
                Command::GetConsequences(assumptions, variables) => {
                    self.ensure_fsm_registered()?;
                    let out = self.get_consequences(&assumptions, &variables);
                    output.extend(out);
                }
                Command::Simplify(term) => {
                    // Simplify and output the term.  The output is
                    // LET-SHARED: a simplified result can carry DAG sharing
                    // whose tree unfolding is exponentially larger (the
                    // nec-smt let-chain residual unfolds to ~10^16 nodes –
                    // printing it unshared never finishes;
                    // `2026-09-19-smt-perf-gap-attribution.md`'s printer
                    // addendum).  `share_for_printing` lifts the
                    // multiply-referenced compound subtrees into `let`
                    // bindings (z3's printing convention); the body and the
                    // binding terms are then linear in the DAG and the
                    // stock printer suffices.
                    let bottom_up = self.terms.simplify(term);
                    let simplified = self.terms.ctx_simplify(bottom_up);
                    let (bindings, body) = self.terms.share_for_printing(simplified);
                    let printer = nixie_core::smtlib::Printer::new(&self.terms);
                    // Assemble the let-shared spelling LINEARLY: the
                    // bindings' openings, then the body, then one closer
                    // per binding.  (The previous per-binding
                    // `text = format!("(let … {text})")` rebuild copied
                    // the whole accumulated text once per binding –
                    // O(L²) on the 10k+-binding residuals.)
                    let mut text = String::new();
                    for (name, rhs) in bindings.iter().rev() {
                        let rhs_text = printer.print_term(*rhs);
                        text.push_str("(let ((");
                        text.push_str(name);
                        text.push(' ');
                        text.push_str(&rhs_text);
                        text.push_str(")) ");
                    }
                    text.push_str(&printer.print_term(body));
                    for _ in bindings.iter() {
                        text.push(')');
                    }
                    output.push(text);
                }
                Command::GetUnsatCore => {
                    // SMT-LIB 2.6 §4.1.1: an unsat core exists only in `unsat`
                    // mode.  Without this gate a core computed before a `pop` /
                    // `assert` was reported against the *current* assertion
                    // list, whose indices no longer match – `minimize_unsat_core`
                    // indexes `Solver::assertions` by the stale core indices and
                    // panicked outright on a `(push)(assert)(check-sat)(pop)
                    // (get-unsat-core)` script.
                    //
                    // Minimize the conservative core (greedy deletion-based) so
                    // the reported set contains only assertions actually needed
                    // for the refutation, not every named assertion.  Fall back
                    // to the raw core when minimization is unavailable
                    // (unsat-core production disabled).
                    let core = if self.last_result == Some(SolverResult::Unsat) {
                        self.solver
                            .minimize_unsat_core(&mut self.terms)
                            .or_else(|| self.solver.get_unsat_core().cloned())
                    } else {
                        None
                    };
                    match core {
                        Some(core) if !core.names.is_empty() => {
                            output.push(format!("({})", core.names.join(" ")));
                        }
                        Some(_) => output.push("()".to_string()),
                        None => {
                            output.push("(error \"No unsat core available\")".to_string());
                        }
                    }
                }
                Command::GetUnsatAssumptions => {
                    // Report the failed assumptions from the most recent
                    // `check-sat-assuming` that returned `unsat`.  The printer
                    // used by `get_unsat_assumptions` is `std`-only, so under
                    // `no_std` we answer with an honest error S-expression
                    // rather than silently emitting nothing.
                    #[cfg(feature = "std")]
                    {
                        output.push(self.get_unsat_assumptions());
                    }
                    #[cfg(not(feature = "std"))]
                    {
                        output.push(
                            "(error \"get-unsat-assumptions requires the std feature\")"
                                .to_string(),
                        );
                    }
                }
                Command::GetValue { terms, keys } => {
                    output.push(self.format_get_value(&terms, &keys));
                }
                Command::GetInfo(keyword) => {
                    output.push(self.get_info(&keyword));
                }
                Command::SetInfo(_, _) => {
                    // Purely descriptive metadata (`:source`, `:license`,
                    // ...); it has no effect on declarations or solving.
                }
                Command::DeclareSort(name, arity) => {
                    self.declarations_ever += 1;
                    if arity == 0 {
                        // Eagerly materialize the sort so `declared_sort_names`
                        // reflects it immediately, matching what the parser
                        // already did (lazily, on first reference) internally.
                        self.parse_sort_name(&name)?;
                    }
                    // Arity > 0 parametric sorts are recorded for
                    // introspection; applying them with type arguments is
                    // not yet supported anywhere in this crate, matching
                    // the parser's own documented limitation.
                    self.declared_sorts.insert(name, arity);
                }
                Command::DefineSort(name, params, sort_expr) => {
                    if params.is_empty() {
                        let resolved = self.parse_sort_name(&sort_expr)?;
                        self.terms.sorts.define_alias(&name, resolved);
                    }
                    // Parametric aliases (non-empty `params`) are not
                    // resolved: the SMT-LIB parser itself only substitutes
                    // 0-arity `define-sort` aliases in-script (see
                    // `nixie_core`'s `Parser::parse_sort_name`), so there is
                    // no sound target to register here either.
                }
                Command::DefineFunsRec(decls) => {
                    // `define-fun-rec` / `define-funs-rec`: register the
                    // definitions; the fuel-bounded unfolding driver in
                    // `context::recfun` discharges the definitional axiom
                    // `forall x. f(x) = body` at the next `check-sat`.
                    for decl in &decls {
                        self.require_fresh_symbol(&decl.name)?;
                    }
                    self.define_funs_rec(decls)?;
                }
                Command::DefineFun(name, params, ret_sort, body) => {
                    self.require_fresh_symbol(&name)?;
                    let sort = self.parse_sort_name(&ret_sort)?;
                    if params.is_empty() {
                        // The parser already inlined every in-script
                        // reference to `name` directly as `body` (see
                        // `nixie_core`'s `define-fun` handling), so the
                        // definition adds no constraint – z3 treats nullary
                        // `define-fun` as a pure macro.  The historical
                        // implementation asserted `(= name body)` here so the
                        // name would appear in `get-model`; on macro-heavy
                        // inputs (the `goto_symex`/Sydr files declare tens
                        // of thousands of nullary definitions, each body
                        // referencing earlier bodies) that ran the full
                        // per-assert preprocessing+blasting pipeline over
                        // every chained body – quadratic ingestion – and
                        // left the unified core carrying tens of thousands
                        // of definitional clauses the search never needed.
                        // Instead: declare the constant (so introspection
                        // and `get-model` still list it), record the alias
                        // for model resolution, and keep the solver-side
                        // unit-eq alias (define-fun bodies fold to their
                        // named representative) without asserting anything.
                        let const_term = self.declare_const(&name, sort);
                        self.solver
                            .note_define_fun_alias(const_term, body, &mut self.terms);
                        self.define_fun_aliases.push((const_term, body));
                    } else {
                        // Keep the expansion for future fragments and bag operators.
                        // Hash-consing recovers the parser's parameter terms.
                        let arg_sorts: Vec<SortId> = params
                            .iter()
                            .map(|(_, sort_name)| self.parse_sort_name(sort_name))
                            .collect::<Result<_>>()?;
                        let param_vars: Vec<_> = params
                            .iter()
                            .zip(&arg_sorts)
                            .map(|((name, _), &sort)| self.terms.mk_var(name, sort))
                            .collect();
                        self.register_function_signature(
                            &name,
                            arg_sorts,
                            sort,
                            FunctionKind::Definition {
                                params: param_vars.clone(),
                                body,
                            },
                        );
                        let spur = self.terms.intern_str(&name);
                        self.solver.sets.bag_fun_defs.insert(
                            spur,
                            nixie_theories::bag::BagFunDef {
                                params: param_vars,
                                body,
                            },
                        );
                    }
                }
                Command::DeclareDatatype { name, .. } => {
                    self.declarations_ever += 1;
                    // The parser already fully registered each datatype's
                    // sort and constructor/selector definitions directly on
                    // `self.terms.sorts` -- including selector sorts
                    // resolved through the full sort grammar -- so in-script
                    // constructor application (e.g. `(cons 1 nil)`) already
                    // works without help from here. What's missing is
                    // exposing constructors/selectors as callable functions
                    // in this Context's own function registry, the way Z3
                    // implicitly declares them, so introspection sees them.
                    //
                    // `name` is a comma-joined list of every datatype this
                    // command declared (see the parser's `DeclareDatatype`
                    // doc comment, covering both multi- and mutually
                    // recursive `declare-datatypes` forms); look each one's
                    // authoritative definition up directly on the sort
                    // manager rather than re-deriving it from the weaker,
                    // string-typed `constructors` field.
                    for dt_name in name.split(',') {
                        let dt_name = dt_name.trim();
                        if dt_name.is_empty() {
                            continue;
                        }
                        let dt_sort = self.terms.sorts.mk_datatype_sort(dt_name);
                        let Some(ctors) = self
                            .terms
                            .sorts
                            .get_datatype(dt_name)
                            .map(|def| def.constructors.clone())
                        else {
                            continue;
                        };
                        for ctor in &ctors {
                            let ctor_name = self.terms.sorts.resolve_spur(ctor.name).to_string();
                            let selector_sorts: Vec<SortId> =
                                ctor.selectors.iter().map(|&(_, sort)| sort).collect();
                            self.register_function_signature(
                                &ctor_name,
                                selector_sorts,
                                dt_sort,
                                FunctionKind::Constructor,
                            );
                            for &(sel_spur, sel_sort) in &ctor.selectors {
                                let sel_name = self.terms.sorts.resolve_spur(sel_spur).to_string();
                                self.register_function_signature(
                                    &sel_name,
                                    vec![dt_sort],
                                    sel_sort,
                                    FunctionKind::Selector(dt_sort),
                                );
                            }
                        }
                    }
                }
            }

            // Emit the `:print-success` acknowledgement for a command that
            // succeeded *silently* – no response of its own and no error it
            // pushed (a pushed error is left as the command's response).  `exit`
            // handles its own acknowledgement before breaking out of the loop.
            if self.print_success_enabled()
                && !emits_own_response
                && output.len() == output_len_before
            {
                output.push("success".to_string());
            }
        }

        Ok(output)
    }

    /// Conflicts spent by embedded bit-vector searches in the last query.
    #[must_use]
    pub fn bv_conflicts_spent(&self) -> u64 {
        self.solver.bv_conflicts_spent()
    }

    /// Get solver statistics
    #[must_use]
    pub fn stats(&self) -> nixie_sat::SolverStats {
        self.solver.stats()
    }

    /// The solver's own statistics (the combination pass's counters).
    #[must_use]
    pub fn solver_statistics(&self) -> &crate::solver::Statistics {
        self.solver.solver_statistics()
    }

    /// The incremental bookkeeping across checks with the SAT core's
    /// root-propagation count (the `--stats` line's `incr` field).
    #[must_use]
    pub fn incremental_stats(&self) -> (crate::solver::IncrementalStats, u64) {
        self.solver.incremental_stats()
    }

    /// MBQI rounds consumed so far (for the `STATS` line).
    #[must_use]
    pub fn mbqi_rounds(&self) -> usize {
        self.solver.mbqi_rounds()
    }

    /// Absorb final counters from an out-of-band SAT solve.
    ///
    /// The CLI's DIMACS fast path solves a dedicated `nixie_sat::Solver`
    /// without driving this context; without absorption its per-file
    /// statistics stay zero, which silently starved every cost gate that
    /// reads `--stats` (the perf landing gate; see
    /// `bench/perf_gate/run_gate.sh`).
    pub fn absorb_sat_stats(&mut self, s: &nixie_sat::SolverStats) {
        self.solver.absorb_sat_stats(s);
    }
}

/// Decide what `(get-consequences ...)` reports, and what verdict the context
/// may keep cached, from the verdict of its closing *restore* check.
///
/// After certifying the consequences (each by its own `unsat` refutation), the
/// query re-checks the original assumptions so that a following `(get-model)` /
/// `(get-value)` reads a model built under exactly those assumptions.  That
/// re-check is a full solve and can therefore fail to reproduce the opening
/// `sat`, e.g. when the certification checks have exhausted the wall-clock
/// budget or the conflict limit.
///
/// Returns the status line to emit, and the verdict to cache in
/// `Context::last_result` (`None` = cache nothing, i.e. leave `assert` mode, so
/// the model queries answer "not available" instead of serving whatever the
/// last certification check happened to leave behind).
///
/// * `Sat` – the model is back; stay in `sat` mode and report `sat`.
/// * `Unknown` – no certified model; report `unknown`, cache nothing.
/// * `Unsat` – contradicts the opening `sat` of the same assumption set, so
///   the two checks disagree and neither may be published as a verdict.  That
///   is precisely `unknown`, and nothing is cached.
#[cfg(feature = "std")]
fn consequences_restore_state(restore: SolverResult) -> (&'static str, Option<SolverResult>) {
    match restore {
        SolverResult::Sat => ("sat", Some(SolverResult::Sat)),
        SolverResult::Unsat | SolverResult::Unknown => ("unknown", None),
    }
}

#[cfg(test)]
mod tests;
