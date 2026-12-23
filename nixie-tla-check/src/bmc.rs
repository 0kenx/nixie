//! Bounded model checking of a TLA+ specification.
//!
//! The first point at which the front end answers a question a user would
//! actually ask: *does this invariant hold for the first k steps?*
//!
//! # What the answer means
//!
//! [`Outcome::NoViolationWithin`] says **no counterexample of that length
//! exists**. It does *not* say the invariant holds. Bounded model checking is
//! a bug finder, and a k-step search that finds nothing is silent about step
//! k+1. Saying otherwise would be the model-checking equivalent of a wrong
//! `unsat`, so the name says the bound out loud and there is no `Safe`
//! variant to reach for by accident. Proving an invariant needs O2's CHC
//! lowering to `nixie-spacer`, which is a separate milestone.
//!
//! # How the unrolling works
//!
//! A state variable becomes a family of SMT variables, one per step, and `'`
//! raises the step – so `Next` encoded at step `i` relates `i` to `i + 1`
//! without any rewriting of the term. The check at depth `j` is then
//!
//! ```text
//! Init@0  /\  Next@0  /\ ... /\  Next@(j-1)  /\  ~Inv@j
//! ```
//!
//! and a `Sat` answer *is* the counterexample trace.
//!
//! An action that does not mention `x'` leaves `x@(i+1)` unconstrained. That
//! is not an omission: a TLA+ action which says nothing about a variable does
//! permit it to take any value, and encoding it as unchanged would silently
//! discard behaviours and could turn a real counterexample into a false
//! "no violation".

use std::rc::Rc;

use nixie_core::{TermId, TermManager};
use nixie_solver::{Solver, SolverResult};
use nixie_tla::types::Inference;
use nixie_tla::{Kera, KeraRef, Lowerer, Name};
use nixie_tla_syntax::{ConfigValue, LoadedSpec, Module, TlcConfig, UnitKind};

use crate::encode::{EncodeError, Encoder, SetEncoding};
use crate::settings::SolverSettings;
use crate::sorts::sort_of;
use crate::trace::{State, Trace};

/// The result of one **simulation** pass (issue #28): sampled behaviours,
/// not an exhaustive search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SimOutcome {
    /// Every sampled run reached the full length (or dead-ended) without an
    /// invariant breaking. **Not** a claim that no error exists – only that
    /// none appeared in the runs taken; the caller's message must say so.
    NoErrorInSampledRuns {
        /// How many runs were sampled.
        runs: usize,
        /// How many of them dead-ended before the full length.
        dead_ends: usize,
    },
    /// An invariant broke in a sampled run. The trace is behind
    /// [`Bmc::counterexample_itf`], independently replayed exactly as a
    /// `check` counterexample is.
    Violation {
        /// Which run, counting from 1.
        run: usize,
        /// The number of `Next` steps taken before the violating state.
        step: u32,
    },
    /// The sampler could not proceed honestly: an undecided query whose
    /// answer would have been the verdict.
    Unknown(String),
}

/// What a bounded check found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// No counterexample exists with this many steps **or fewer**.
    ///
    /// Deliberately not called "safe": longer traces were not examined.
    NoViolationWithin(u32),
    /// The invariant fails, reachable in this many steps.
    Violation {
        /// The number of `Next` steps taken before the violating state.
        step: u32,
    },
    /// A reachable state exists, at this many steps, that **no transition
    /// leaves**: a deadlock.
    ///
    /// Apalache's `check` looks for deadlocks by default, and its exit code
    /// for one is the same 12 a counterexample gets – the distinction is in
    /// the outcome line, not the code. The no-successor half is a *proof*
    /// (the `Next` query at this step came back `Unsat` over every state
    /// that has one), never a guess: an undecided query makes the whole
    /// verdict [`Outcome::Unknown`].
    Deadlock {
        /// The number of `Next` steps taken before the stuck state.
        step: u32,
    },
    /// No behaviour of the full `--length` exists.
    ///
    /// With deadlock checking off and no violation found, the honest report
    /// is not "no error" but "nothing ran that far": every behaviour stopped
    /// short, which is either a deadlock nobody asked about or a bound past
    /// the specification's lifetime. Apalache's own outcome and exit code
    /// (0) – the message carries the distinction.
    ExecutionsTooShort,
    /// The property holds of **every** behaviour of the specification – an
    /// unbounded result (issue #48), established by [`Bmc::prove`] through
    /// an explicit state graph: every reachable state enumerated, and no
    /// fair cycle among them violating the property. Deliberately not
    /// [`Outcome::NoViolationWithin`]: that is a bound, this is the answer
    /// the bound was reaching for – and it rests on what the module's docs
    /// say (a finite state space exhausted, every frame contained), which is
    /// why it carries the count.
    Proved {
        /// How many reachable states the proof exhausted.
        states: usize,
    },
    /// The property holds of **every** behaviour of the specification – an
    /// unbounded result (issue #29, step 6), established by
    /// [`Bmc::prove_progress`] through a ranking function: each condition
    /// of the progress rule for `[](p => <> q)` under the stated fairness
    /// was proved by `nixie-spacer`, for the linear function named. No
    /// state space is enumerated, so the model's need not be finite; what
    /// the proof rests on is the fairness assumption named and every
    /// `Safe` the engine answered.
    ProvedByRanking {
        /// The ranking function, as the reader sees it.
        function: String,
        /// The fairness assumption(s) the proof used.
        fairness: String,
    },
    /// The search could not be completed.
    ///
    /// Carries what stopped it. Never reported as either of the above: an
    /// undecided query is not a proof and not a bug.
    Unknown(String),
    /// The specification's own assumptions are contradictory: it has **no
    /// behaviours at all**.
    ///
    /// TLC and Apalache report a violated assumption and stop, and so does
    /// this – reporting `NoViolationWithin` instead would be technically true
    /// (no counterexample exists) and practically a lie (it reads as "the
    /// invariant holds", when in fact there is nothing to check). Distinguished
    /// from [`Outcome::Unknown`], which is about what the search could not
    /// decide; this is decided, and what it decided is that the question is
    /// empty.
    AssumptionsUnsatisfiable,
}

/// `NIXIE_TLA_TIMES=1`: the time of each phase of a check, on stderr –
/// which phase a slow check spends its time in, which is what issue #45
/// asked of a depth-0 check.
///
/// The CPU time of the process comes first, every thread's counted, so a
/// phase run on eight threads reads as up to eight times its wall time –
/// and as the same on a loaded machine as on an idle one. The wall time
/// follows, and moves with the machine's load: a pointer for a profile.
/// Then the memory the process holds at the lap, which says which phase
/// holds it. Where the process's CPU time or memory cannot be read (not
/// Linux), the wall time stands alone.
pub(crate) struct Times(Option<Clocks>);

/// A reading of the clocks and the memory.
struct Clocks {
    cpu: Option<std::time::Duration>,
    wall: nixie_time::Instant,
}

/// The CPU time the process has used, every thread's, and the memory it
/// holds: Linux's `/proc`, where a tick is a hundredth of a second and the
/// resident size is in kilobytes; `None` elsewhere.
#[allow(clippy::type_complexity)]
#[allow(clippy::needless_return)] // the Linux block is a statement, the other the tail
fn process_clocks() -> Option<(std::time::Duration, u64)> {
    #[cfg(target_os = "linux")]
    {
        let stat = std::fs::read_to_string("/proc/self/stat").ok()?;
        // The second field, the command's name, may hold spaces and
        // parentheses: everything after its closing one is whitespace-
        // separated, the third field first.
        let rest = &stat[stat.rfind(')')? + 2..];
        let mut fields = rest.split_whitespace().skip(11);
        let user: u64 = fields.next()?.parse().ok()?;
        let system: u64 = fields.next()?.parse().ok()?;
        // The resident size, in kilobytes, as the memory limit reads it.
        let resident = crate::explicit::memory::resident()? / 1024;
        return Some((
            std::time::Duration::from_millis((user + system) * 10),
            resident,
        ));
    }
    #[cfg(not(target_os = "linux"))]
    None
}

impl Times {
    pub(crate) fn start() -> Self {
        Self(
            std::env::var_os("NIXIE_TLA_TIMES")
                .is_some()
                .then(|| Clocks {
                    cpu: process_clocks().map(|c| c.0),
                    wall: nixie_time::Instant::now(),
                }),
        )
    }

    /// Print the time since the last lap, and the memory held; restart the
    /// clocks.
    pub(crate) fn lap(&mut self, what: &str) {
        if let Some(t) = &mut self.0 {
            let now = process_clocks();
            let taken = match (t.cpu, now.as_ref().map(|c| c.0)) {
                (Some(a), Some(b)) => format!("{} cpu, ", b.saturating_sub(a).as_secs_f32()),
                _ => String::new(),
            };
            let held = match now {
                Some((_, kb)) if kb >= 1024 => format!(", {} MB held", kb / 1024),
                _ => String::new(),
            };
            eprintln!(
                "[nixie-tla time] {what}: {taken}{:?}{held}",
                t.wall.elapsed()
            );
            t.cpu = now.map(|c| c.0);
            t.wall = nixie_time::Instant::now();
        }
    }
}

/// The result of one step's deadlock question.
#[derive(Debug, Clone, PartialEq, Eq)]
enum DeadlockSearch {
    /// No reachable state at this step is stuck.
    None,
    /// A reachable state at this step has no successor.
    Found(u32),
    /// The question could not be answered.
    Unknown(String),
}

/// Why a specification could not be checked at all.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum SetupError {
    /// A named definition is not in the module.
    #[error("the module has no zero-argument definition named `{0}`")]
    NoSuchDefinition(String),
    /// The definition could not be lowered to the kernel.
    #[error("`{name}` could not be lowered: {why}")]
    Lower {
        /// The definition.
        name: String,
        /// The lowering diagnostic.
        why: String,
    },
    /// Type inference failed.
    #[error("the specification does not type check: {0}")]
    Types(String),
    /// A frame's containment obligation failed (or could not be decided)
    /// under `--paranoid`: some member of the variable may lie outside the
    /// candidate universe the analysis derived, so instantiating a bounded
    /// quantifier over the universe could have skipped it. Fail closed –
    /// the check is refused, never answered on a possibly-missing member
    /// (issue #20, step 6).
    #[error(
        "the frame for `{var}` at step {step} may be missing members (containment {result}); refusing"
    )]
    FrameEscaped {
        /// The variable whose universe may be incomplete.
        var: String,
        /// The step the probe could not discharge.
        step: u32,
        /// What the probe said.
        result: &'static str,
    },
    /// A name's type has no SMT sort yet.
    #[error("`{name}` is {ty}, which has no SMT sort yet")]
    NoSort {
        /// The name.
        name: String,
        /// Its inferred type.
        ty: String,
    },
    /// A formula is at the wrong TLA+ level to play the role asked of it.
    ///
    /// An invariant must be a **state** predicate. An action used as one –
    /// `Inv == UNCHANGED x` is the shape that found this – is not a
    /// counterexample waiting to be found, it is a malformed specification,
    /// and reporting a `Violation` for it would answer a question nobody
    /// asked. `UnchangedAsInv1663.tla` in Apalache's test suite is exactly
    /// that, and is why this variant exists.
    #[error("`{name}` is {found}, but {role} must be {wanted}")]
    Level {
        /// The definition.
        name: String,
        /// What it is being used as.
        role: &'static str,
        /// The level it has.
        found: String,
        /// The level the role allows.
        wanted: String,
    },
    /// A constant-level assumption **evaluates to FALSE**.
    ///
    /// A specification whose assumptions are contradictory has no behaviours,
    /// and checking one anyway reports counterexamples for a specification
    /// that does not exist. TLC and Apalache report the violated assumption
    /// and stop; so does this. The evaluation runs on the *substituted*
    /// constants – after `.cfg` and `--cinit` pinning – because those are the
    /// constants the check is actually about.
    #[error("assumption violated: `{name}` is FALSE")]
    AssumptionViolated {
        /// Which assumption, by its definition or `ASSUME` position.
        name: String,
    },
    /// A `.cfg` replacement could not be applied.
    ///
    /// Reported rather than skipped. `Ballot <- MCBallot` is usually the only
    /// thing making a specification finite, so proceeding without it checks a
    /// different – and often unencodable – specification.
    #[error("the configuration's `{name} <- {with}` could not be applied: {why}")]
    Replacement {
        /// The name being replaced.
        name: String,
        /// The replacement.
        with: String,
        /// Why not.
        why: String,
    },
    /// A formula could not be encoded.
    #[error("`{name}` could not be encoded: {why}")]
    Encode {
        /// Which formula.
        name: String,
        /// The encoding diagnostic.
        why: String,
    },
    /// The memory a run was limited to (`nixie_tla_check::explicit`'s
    /// `--max-memory`) is reached while the specification is prepared: a
    /// limit this side of what the lowered terms hold is `Unknown`, not a
    /// defect of the specification.
    #[error("the memory limit of {limit} is reached {when}: the process holds {held}")]
    Memory {
        /// The limit, as a message writes it.
        limit: String,
        /// What the process held, as a message writes it.
        held: String,
        /// Where in the preparation.
        when: String,
    },
}

/// Which definitions play which role in a check.
///
/// A struct rather than four positional `&str`s: `init` and `next` have the
/// same type, and swapping them produces a check that runs happily and answers
/// a different question. Naming them at the call site makes that mistake
/// visible.
#[derive(Debug, Clone, Copy)]
pub struct Roles<'r> {
    /// The initial-state predicate.
    pub init: &'r str,
    /// The next-state action.
    pub next: &'r str,
    /// The invariants to check, conjunctively: the counterexample condition is
    /// the disjunction of their negations, which is `--inv=A,B`'s meaning in
    /// Apalache. A slice, because a single name is the common case and a list
    /// is the contract.
    pub inv: &'r [&'r str],
    /// Extra zero-argument definitions to assume, on top of the module's
    /// `ASSUME`s.
    ///
    /// Apalache's `ConstInit` convention lives here: a specification whose
    /// constants are pinned by `--cinit=ConstInit` puts no `ASSUME` in the
    /// module, so a checker reading only `ASSUME` sees completely arbitrary
    /// constants and reports counterexamples the specification does not have.
    /// `Bug1023.tla` in Apalache's own test suite is exactly that shape.
    pub constraints: &'r [&'r str],
}

/// The modules a check reads its names in.
///
/// A struct for the same reason [`Roles`] is one: two `&Module`s of the same
/// type swap silently, and the swap would check a different specification
/// while every diagnostic still named the right one.
#[derive(Debug, Clone, Copy)]
pub struct Scope<'a> {
    /// The root module. The invariants, the constraints, a `--view`, and
    /// every name reached through an unnamed instance resolve here – which
    /// is where TLC reads a configuration file's names.
    pub root: &'a Module,
    /// The module a `SPECIFICATION` formula was defined in (issue #46): its
    /// `Init` and `Next` mean what they mean *there*. The root itself when
    /// the configuration says `INIT`/`NEXT`.
    pub home: &'a Module,
}

/// The roles of a check as a `SPECIFICATION` names them: each the name of a
/// definition or a formula the specification writes inline, and each read
/// in the module its conjunct was written in.
#[derive(Debug, Clone)]
pub struct SpecRoles<'r> {
    /// The initial predicate's conjuncts, conjoined – usually one name.
    pub init: Vec<nixie_tla_syntax::RoleSource<'r>>,
    /// The next-state action: `Next`, or whatever stands inside the
    /// `[][…]_vars` brackets.
    pub next: nixie_tla_syntax::RoleSource<'r>,
    /// The invariants, as [`Roles::inv`].
    pub inv: &'r [&'r str],
    /// Extra definitions to assume, as [`Roles::constraints`].
    pub constraints: &'r [&'r str],
    /// The subscript of the `[][Next]_vars` conjunct a `SPECIFICATION`
    /// writes, as written (issue #51): the state function a stuttering step
    /// leaves unchanged. Read by a liveness check only, in the module the
    /// conjunct was written in. `None` under `INIT`/`NEXT`, where TLC reads
    /// the specification as `Init /\ [][Next]_<every variable>`.
    pub subscript: Option<nixie_tla_syntax::RoleSource<'r>>,
}

impl<'r> SpecRoles<'r> {
    /// Both roles by name, read in `home`'s scope: what an `INIT`/`NEXT`
    /// configuration says. No subscript: a stuttering step leaves every
    /// state variable unchanged.
    #[must_use]
    pub fn named(init: &'r str, next: &'r str, home: &'r Module, roles: Roles<'r>) -> Self {
        Self {
            init: vec![nixie_tla_syntax::RoleSource::Name {
                name: init.to_string(),
                home,
                through: Vec::new(),
            }],
            next: nixie_tla_syntax::RoleSource::Name {
                name: next.to_string(),
                home,
                through: Vec::new(),
            },
            inv: roles.inv,
            constraints: roles.constraints,
            subscript: None,
        }
    }
}

/// What the `--inv` names are: ordinary invariants, or a temporal property
/// to encode as a lasso.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum InvKind {
    /// `--inv`: a state or action invariant.
    State,
    /// `--temporal`: exactly one name, a temporal-level formula.
    Temporal,
}

/// A specification prepared for checking.
pub struct Bmc {
    /// The module's `ASSUME`s, which constrain the `CONSTANT`s.
    assumptions: Vec<KeraRef>,
    init: KeraRef,
    next: KeraRef,
    /// The invariants, in the order named, with the names they were named by.
    invs: Vec<(String, KeraRef)>,
    encoder: Encoder,
    /// Assumptions that could not be lowered or typed, counted at prepare
    /// time. Encode-time drops are added per check, into
    /// [`Bmc::dropped_assumptions`], which is why the split exists: a check
    /// that re-encodes must not double-count.
    dropped_setup: usize,
    /// Assumptions that could not be lowered, typed or encoded – the split's
    /// published half.
    dropped_assumptions: usize,
    /// `CONSTRAINT`: a state predicate asserted in every state.
    state_constraints: Vec<KeraRef>,
    /// `ACTION_CONSTRAINT`: a predicate asserted over every step.
    action_constraints: Vec<KeraRef>,
    /// Parts of the configuration that were read and not acted on.
    unapplied_config: Vec<String>,
    /// A deterministic per-query budget, in conflicts.
    conflict_limit: Option<u64>,
    /// How every solver of this checker is built (`--sat-relevancy=N`).
    solver_settings: SolverSettings,
    /// The counterexample behind the last reported [`Outcome::Violation`].
    ///
    /// Kept beside the verdict rather than inside it: a verdict is compared
    /// and tallied, a trace is read.
    counterexample: Option<Trace>,
    /// Whether that counterexample was confirmed independently.
    verification: Option<Verification>,
    /// Whether the search also looks for **deadlocks** – reachable states no
    /// transition leaves. Apalache's default (`checkDeadlocks = true`).
    check_deadlocks: bool,
    /// The step behind the last reported [`Outcome::Deadlock`].
    deadlock_step: Option<u32>,
    /// Set when the deadlock search found **no initial state at all**: `Init`
    /// is unsatisfiable. Apalache reports that as a deadlock too (its state 0
    /// has no successor because it has no state), and so does this, with the
    /// reason said out loud.
    empty_init: bool,
    /// What the last unbounded proof's product build did (issue #119).
    product_stats: Option<ProductStats>,
    /// What its lasso search did (issue #112).
    search_stats: Option<SearchStats>,
    /// Whether the proof also runs the restriction search the pruning
    /// replaces and compares the lassos (`set_fair_cross_check`).
    fair_cross_check: bool,
    /// The names of the **action** invariants – formulas constraining a step
    /// pair `(s_j, s_{j+1})`, checked over pairs rather than single states.
    action_invariant_names: Vec<String>,
    /// The trace invariants, by name: the parameter each binds to the
    /// trace so far (`Bmc::trace_history`).
    trace_params: std::collections::HashMap<String, Name>,
    /// The state variables, in the record's field order.
    state_vars: Vec<String>,
    /// Clauses ruling out counterexamples already reported.
    ///
    /// Asserted on every subsequent query, which is how a *second*
    /// counterexample is found. They only ever narrow the search, so they can
    /// hide a behaviour and never invent one.
    blocked: Vec<TermId>,
    /// The `--view` body: what makes two counterexamples *the same* one.
    ///
    /// When set, a reported trace is blocked **under the view** – the view's
    /// value at each step is ruled out, not the whole state – so
    /// `--max-error=N` returns traces that differ where the author looks.
    /// Apalache's `ViewFinder`/`--view` semantics, and like Apalache's the
    /// view must be a **state-level** definition.
    view: Option<KeraRef>,
    /// The completed sampled runs' traces, when `simulate` was asked to keep
    /// them (`--output-traces`): `(run, trace)`, run counting from 1.
    sampled: Vec<(usize, Trace)>,
    /// Whether the frame analysis has run and its universes were handed to
    /// the encoder. Once per `Bmc`, at prepare time (the elements need the
    /// node-sort collection, which also runs there).
    frames_done: bool,
    /// The lasso encoding, when the check is a temporal one (issue #29):
    /// the trace's `loop` field is read off `__InLoop` from it.
    lasso: Option<crate::temporal::Lasso>,
    /// Whether the lasso's loop may stutter (issue #51): said in the
    /// answers, so a bound established without stuttering steps is not read
    /// as one about TLA+'s behaviours.
    stuttering: crate::temporal::Stuttering,
    /// `--paranoid` (issue #20, step 6): probe every frame's containment
    /// obligation `Init /\ Trans_{<k} /\ ~(v@k \subseteq U_k)` at every
    /// step, and fail closed on `Sat` or `Unknown`. Off by default – the
    /// fixpoint argument already guarantees containment, and the probe
    /// roughly doubles the query count.
    paranoid: bool,
    /// Which of the named invariants the last counterexample broke, by name.
    ///
    /// A list, because `--inv=A,B` asks about several at once and a caller
    /// acts on the one that broke. Decided by the *evaluator* over the decoded
    /// last state, not by the solver: which disjunct the search happened to
    /// satisfy first is not an answer, it is an accident of encoding order.
    violated_invariants: Vec<String>,
    /// The fairness assumptions the lasso search makes (issue #47), when it
    /// is a temporal pass under a `SPECIFICATION` that states them: one
    /// instance per `WF`/`SF` node, per instantiated candidate.
    fairness: Vec<crate::fairness::Instance>,
    /// Clauses ruling out lassoes found **unfair** on their concrete cycle
    /// (issue #47), each with the depth it was built for: a clause speaks
    /// about positions of that depth's unrolling, and a deeper lasso whose
    /// cycle runs on past them is not covered by it – so a clause is
    /// asserted at its own depth only.
    lasso_blocks: Vec<(u32, TermId)>,
    /// The symbolic set names a positive existential may be skolemized
    /// over, as the prepare pass derived them: the concrete `ENABLED`
    /// queries (issue #47) skolemize to the same witnesses.
    skolem_syms: Vec<String>,
    /// The assumptions as encoded for the check in progress: a concrete
    /// `ENABLED` query asserts them too, since the constants they pin are
    /// the ones the candidate lasso's states were built on.
    assumed: Vec<TermId>,
    /// k-induction over the state invariants (issue #156): the `k` at which
    /// the last check's inductive step held, when it did. The invariant then
    /// holds of every reachable state, and the sweep stopped at `k` instead
    /// of unrolling to the bound.
    induction: Option<u32>,
    /// The inductive step came back undecided once in this check: a larger
    /// `k` is a harder query, so no more are asked and the sweep goes on.
    induction_gave_up: bool,
    /// The largest `k` the inductive step is asked for. A test seam.
    induction_k_max: u32,
    /// The specification reduced to the cone of its state invariants
    /// (issue #157): what the invariant sweep searches, where a variable
    /// the invariants cannot observe is left out of `Init` and `Next`.
    /// `None` when there is nothing to leave out, or when the sweep has to
    /// be the specification's whole – a lasso, an action or trace invariant.
    sliced: Option<nixie_tla::slice::Slice>,
    /// What `prepare` told the encoder about the specification: what a twin
    /// of the encoder is built from (issue #157).
    declarations: Declarations,
    /// The seed of the walk the deadlock pass tries first (issue #157): the
    /// order it tries `Next`'s disjuncts in, step by step. The same module,
    /// options and seed give the same walk.
    seed: u64,
    /// The behaviour of the full length the last check's deadlock pass
    /// walked, when it walked one: every state on it but the last has a
    /// successor, which is why no step before the bound was scanned.
    walked: Option<Trace>,
}

/// The conflict budget of one step of the deadlock pass's walk, when the
/// run sets no budget of its own: a step that cannot be settled in it is
/// left to the queries that follow, and the walk costs at most one such
/// step more than they do.
const WALK_STEP_BUDGET: u64 = 20_000;

/// The share of the run's own conflict budget one step of the walk gets:
/// a walk that dead-ends or cannot say is abandoned at that step, and the
/// whole walk then costs a sixteenth of what the query it spares would.
const WALK_BUDGET_SHARE: u64 = 16;

/// What the encoder is told about a specification at prepare time: every
/// free name with its type and whether it is a state variable, every node
/// whose sort inference alone knows, and the frames.
struct Declarations {
    names: Vec<(String, bool, nixie_tla::Type)>,
    nodes: Vec<(KeraRef, nixie_tla::Type)>,
    frames: crate::frames::Frames,
}

/// The largest `k` the inductive step is asked for before the sweep gives up
/// on induction and unrolls to the bound as before. An invariant that is
/// k-inductive for a small `k` is almost always 1- or 2-inductive; past
/// this the step queries cost more than they save.
const INDUCTION_K_MAX: u32 = 10;

/// The conflict budget of one inductive step query: a fraction of the
/// sweep's, so that a specification whose invariant is not inductive pays
/// a bounded price for the attempt (the base queries keep their own budget).
const INDUCTION_STEP_BUDGET: u64 = 20_000;

/// The conflict budget of the 1-induction asked before or beside an
/// explicit search ([`Bmc::induction_step_of`]). Measured on the public
/// corpus: every proof the solver found took at most 2,592 conflicts
/// (`SpanningTree` with 6 nodes), and the queries that never end are not
/// the ones that conflict – they are the ones whose every conflict is slow,
/// which the clock below bounds. A fifth of the sweep's budget keeps every
/// proof seen and gives up the rest sooner.
const INDUCTION_PREPASS_BUDGET: u64 = 4_000;

/// The time budget of one query of that 1-induction, beside its conflict
/// budget. Every proof seen finished in under three seconds on a loaded
/// machine; the query is an optimization of a search that is already long,
/// and past this the search is better served by going on.
const INDUCTION_PREPASS_TIME: core::time::Duration = core::time::Duration::from_secs(5);

/// The time budget of one inductive step query, beside its conflict budget.
/// Conflicts bound a search that conflicts; a query whose conflicts are few
/// and each a long theory propagation – a set cardinality over every state
/// of an arbitrary path, the theory's rows complete where they were once
/// declined – stayed in one step for minutes on a specification whose base
/// case the sweep decided in seconds (issue #203). The step is an attempt:
/// running out is `Undecided`, and the sweep unrolls to the bound as before.
const INDUCTION_STEP_TIME: core::time::Duration = core::time::Duration::from_secs(10);

/// What the 1-induction of the state invariants, asked on its own
/// ([`Bmc::induction_step_of`]), says.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Induction {
    /// Both queries are `Unsat`: the invariants hold of every reachable
    /// state, whatever a search would find.
    Holds,
    /// A query found a state: the invariants are not 1-inductive. Not a
    /// counterexample to anything – which invariant fails, and where, is
    /// the search's to say.
    Refuted,
    /// The budget ended or the solver declined: not a proof.
    Undecided,
    /// The induction is not asked of this specification, and why.
    Declined(String),
}

/// What the inductive step query answered, with the conflicts the solver
/// had counted when it answered: the query's deterministic cost.
enum InductionStep {
    /// `Unsat`: no simple path of `k` steps satisfies the invariant
    /// throughout and violates it at the end.
    Holds(u64),
    /// A path does: the invariant is not k-inductive.
    Refuted(u64),
    /// The budget ended, or the solver declined: not a proof, and not a
    /// refutation.
    Undecided(u64),
}

/// What one query of the 1-induction ([`Bmc::induction_step_of`]) said.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Query {
    /// The solver's answer.
    pub answer: Answer,
    /// The conflicts the solver had counted when it answered.
    pub conflicts: u64,
}

/// A solver's answer to a query asking whether a claim can fail.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Answer {
    /// It cannot: `Unsat`.
    Unsat,
    /// A state where it does: `Sat`.
    Sat,
    /// The budget ended, or the solver declined.
    Unknown,
}

/// What the 1-induction of some invariants said ([`Bmc::induction_step_of`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Asked {
    /// The verdict.
    pub answer: Induction,
    /// The inductive step, when it was asked.
    pub step: Option<Query>,
}

/// What became of the sweep over the slice (issue #157).
enum Sliced {
    /// The specification confirmed a counterexample, or the read-back could
    /// not: the outcome, as the sweep over the specification would report it.
    Answered(Outcome),
    /// No counterexample within the depth: the specification's own answer
    /// for its invariants.
    Clean,
    /// A candidate the specification did not confirm, or a query over the
    /// slice that came back undecided: the slice is not this
    /// specification's to search.
    Doubt,
}

/// What the twin's sweep came back with.
enum OnTheTwin {
    Candidate {
        /// The depth of the candidate.
        step: u32,
        /// The cone's values in its model: `(name, step, value)`.
        pins: Vec<(String, u32, nixie_tla::Value)>,
    },
    Clean,
    Doubt,
}

/// What became of the attempt to confirm a counterexample independently.
///
/// The solver says the encoded formula is satisfiable. This says whether the
/// states behind that answer could be read back and shown, by
/// `nixie-tla`'s evaluator, to be a behaviour that really breaks the
/// invariant – a completely separate implementation of TLA+, the one
/// `bench/tla_eval` checks against TLC.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verification {
    /// The trace was read back and replays: `Init` holds in the first state,
    /// `Next` between each pair, the configuration's constraints throughout,
    /// and the invariant is `FALSE` at the end.
    Replayed,
    /// The model could not be read back as TLA+ values, naming the shape.
    ///
    /// Not evidence against the verdict: it says the *reader* fell short.
    NotDecoded(String),
    /// The trace was read back and does not replay, naming what disagreed.
    ///
    /// This is the interesting one. It means the evaluator and the encoding
    /// disagree about the states the solver produced, and every such report is
    /// worth chasing to the bottom before it is explained away.
    NotReplayed(String),
}

impl Bmc {
    /// Prepare `Init`, `Next` and `Inv` from one module.
    ///
    /// `constraints` names extra zero-argument definitions to assume, on top
    /// of the module's `ASSUME`s. Apalache's `ConstInit` convention lives here:
    /// a specification whose constants are pinned by `--cinit=ConstInit` puts
    /// no `ASSUME` in the module, so a checker that reads only `ASSUME` sees
    /// completely arbitrary constants and reports counterexamples the
    /// specification does not have. `Bug1023.tla` in Apalache's own test suite
    /// is exactly that shape, and it is what this parameter exists for.
    ///
    /// # Errors
    ///
    /// Returns the first stage that could not be completed, naming it. A
    /// specification that cannot be prepared is never checked with a guessed
    /// substitute.
    pub fn prepare<'a>(
        spec: &'a LoadedSpec,
        module: &'a Module,
        init: &str,
        next: &str,
        inv: &str,
        constraints: &[&str],
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        Self::prepare_with_config(
            spec,
            module,
            Roles {
                init,
                next,
                inv: std::slice::from_ref(&inv),
                constraints,
            },
            &TlcConfig::default(),
            tm,
        )
    }

    /// Prepare a specification for a **temporal** property (issue #29):
    /// the liveness-to-safety lasso encoding.
    ///
    /// `temporal` names a temporal-level definition (`[]P`, `<>P`, `F ~>
    /// G` desugared). The specification's `Init`/`Next` are rewritten with
    /// the lasso variables (`__InLoop`, `__saved_<v>`) and the property's
    /// tableau, and the checked invariant becomes `__LoopOK => __<prop>_init`
    /// – an ordinary state predicate of the rewritten specification, which
    /// the rest of the pipeline (inference, frames, encoding, replay) handles
    /// unchanged. A counterexample is a **lasso**: a finite trace whose last
    /// state equals its loop-entry state, and the trace's `loop` field names
    /// the entry.
    ///
    /// "No counterexample within k" means no lasso of k steps or fewer
    /// violates the property – not that the property holds.
    ///
    /// `stuttering` says whether the lasso's loop may stutter (issue #51;
    /// [`crate::temporal::Stuttering`]). Under `INIT`/`NEXT` a stuttering
    /// step leaves **every** state variable unchanged, which is how TLC
    /// reads the two-name form.
    ///
    /// # Errors
    ///
    /// As [`Bmc::prepare_with_config`], plus [`SetupError::Lower`] when the
    /// property uses a construct the lasso encoding has no tableau rule for
    /// (`WF_`/`SF_`, `\AA`/`\EE`, `-+->`, `\cdot`, action-level leaves):
    /// declined by name, never dropped.
    pub fn prepare_temporal<'a>(
        spec: &'a LoadedSpec,
        module: &'a Module,
        init: &str,
        next: &str,
        temporal: &str,
        config: &TlcConfig,
        stuttering: crate::temporal::Stuttering,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        Self::prepare_temporal_in(
            spec,
            Scope {
                root: module,
                home: module,
            },
            init,
            next,
            temporal,
            config,
            stuttering,
            tm,
        )
    }

    /// [`Self::prepare_temporal`] with `init` and `next` read in
    /// `scope.home` – see [`Self::prepare_with_config_in`].
    ///
    /// # Errors
    ///
    /// As [`Self::prepare_temporal`].
    pub fn prepare_temporal_in<'a>(
        spec: &'a LoadedSpec,
        scope: Scope<'a>,
        init: &str,
        next: &str,
        temporal: &str,
        config: &TlcConfig,
        stuttering: crate::temporal::Stuttering,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        Self::prepare_with_config_kind(
            spec,
            scope.root,
            SpecRoles::named(
                init,
                next,
                scope.home,
                Roles {
                    init,
                    next,
                    inv: std::slice::from_ref(&temporal),
                    constraints: &[],
                },
            ),
            config,
            InvKind::Temporal,
            &[],
            stuttering,
            tm,
        )
    }

    /// Prepare a specification with its TLC configuration applied.
    ///
    /// The `.cfg` is where a specification's parameters actually live. Without
    /// it a `CONSTANT N` is an arbitrary integer, `1..N` has no enumerable
    /// member list, and the checker is asking a strictly harder question than
    /// the author did. Three parts of the file are acted on here:
    ///
    /// * `CONSTANT x = e` becomes an **assumption** `x = e`, which is also
    ///   what gives `x` its type. A **model value** becomes a string literal
    ///   with a reserved prefix: model values are uninterpreted constants,
    ///   distinct from one another and from everything else, and distinct
    ///   string literals are already exactly that in the solver.
    /// * `CONSTANT x <- Def` rebinds `x` to `Def` in the lowerer, which is
    ///   what TLC does and what makes an infinite specification finite.
    /// * `CONSTRAINT C` becomes a predicate asserted in **every** state of the
    ///   unrolling, and `ACTION_CONSTRAINT A` one asserted over every step.
    ///
    /// What is read and not acted on is listed by
    /// [`Bmc::unapplied_config`] rather than being absorbed silently.
    ///
    /// # Errors
    ///
    /// As [`Bmc::prepare`], plus [`SetupError::Replacement`] when a `<-` names
    /// a definition the module does not have or one of a different arity.
    pub fn prepare_with_config<'a>(
        spec: &'a LoadedSpec,
        module: &'a Module,
        roles: Roles<'_>,
        config: &TlcConfig,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        Self::prepare_with_config_in(
            spec,
            Scope {
                root: module,
                home: module,
            },
            roles,
            config,
            tm,
        )
    }

    /// [`Self::prepare_with_config`] with `init` and `next` read in
    /// `scope.home` rather than `scope.root` (issue #46).
    ///
    /// A TLC configuration's `SPECIFICATION Spec` names a formula, and the
    /// formula names the two roles. Both mean what they mean **where the
    /// formula is defined**: a model file that `EXTENDS` the specification
    /// and redefines `Init` does not change what `Spec` says, and resolving
    /// `Init` at the model file would check the model's `Init` against the
    /// specification's `Next`. `home` is that defining module; the
    /// invariants, the constraints and every other name come from `module`
    /// as before, which is also where TLC reads them.
    ///
    /// # Errors
    ///
    /// As [`Self::prepare_with_config`].
    pub fn prepare_with_config_in<'a>(
        spec: &'a LoadedSpec,
        scope: Scope<'a>,
        roles: Roles<'_>,
        config: &TlcConfig,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        Self::prepare_spec(
            spec,
            scope.root,
            SpecRoles::named(roles.init, roles.next, scope.home, roles),
            config,
            tm,
        )
    }

    /// [`Self::prepare_temporal_in`] with the roles as a `SPECIFICATION`
    /// formula names them (issue #46), the temporal property `temporal`,
    /// and the fairness conjuncts the formula also states – **assumed**
    /// (issue #47): a lasso is a counterexample only when it satisfies
    /// every one of them: each candidate lasso is examined on its concrete
    /// cycle at check time, and an unfair one is ruled out.
    ///
    /// `stuttering` (issue #51): with [`crate::temporal::Stuttering::Allowed`]
    /// a stuttering step leaves `roles.subscript` unchanged – the `v` of
    /// the formula's `[][Next]_v`, read where the formula was written – or
    /// every state variable when the roles name no subscript.
    ///
    /// # Errors
    ///
    /// As [`Self::prepare_temporal`], plus [`SetupError::Lower`] when a
    /// fairness clause cannot be assumed faithfully: quantified over a set
    /// with no statically known members, a primed subscript, a construct the
    /// lowering refuses; and when the `[][Next]_v` subscript cannot be
    /// lowered, or is not a state function. Declined by name, never dropped.
    pub fn prepare_temporal_spec<'a>(
        spec: &'a LoadedSpec,
        root: &'a Module,
        roles: SpecRoles<'a>,
        temporal: &str,
        fairness: &[nixie_tla_syntax::FairnessClause<'_>],
        config: &TlcConfig,
        stuttering: crate::temporal::Stuttering,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        Self::prepare_with_config_kind(
            spec,
            root,
            SpecRoles {
                init: roles.init,
                next: roles.next,
                inv: std::slice::from_ref(&temporal),
                constraints: &[],
                subscript: roles.subscript,
            },
            config,
            InvKind::Temporal,
            fairness,
            stuttering,
            tm,
        )
    }

    /// A check whose roles are named by a `SPECIFICATION` formula (issue
    /// #46): each a definition's name or a formula written inline, read in
    /// the module its conjunct was written in.
    ///
    /// # Errors
    ///
    /// As [`Self::prepare_with_config`].
    pub fn prepare_spec<'a>(
        spec: &'a LoadedSpec,
        root: &'a Module,
        roles: SpecRoles<'a>,
        config: &TlcConfig,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        Self::prepare_with_config_kind(
            spec,
            root,
            roles,
            config,
            InvKind::State,
            &[],
            crate::temporal::Stuttering::Allowed,
            tm,
        )
    }

    /// [`Self::prepare_with_config`] with the `--inv` names' kind given by
    /// the caller: a state/action invariant (the default) or a temporal
    /// property (the lasso encoding, issue #29) – and, for the latter, the
    /// fairness the `SPECIFICATION` states (issue #47), which no other kind
    /// of check assumes, and whether its loop may stutter (issue #51).
    /// [`Self::prepare_lowered`], and again with record fields read through a
    /// bound name unrolled when the specification does not type without it
    /// ([`Lowerer::with_field_unrolling`]). A specification that types as
    /// written is lowered exactly as before; one that still does not type
    /// reports its first error.
    fn prepare_with_config_kind<'a>(
        spec: &'a LoadedSpec,
        module: &'a Module,
        roles: SpecRoles<'a>,
        config: &TlcConfig,
        inv_kind: InvKind,
        fairness: &[nixie_tla_syntax::FairnessClause<'_>],
        stuttering: crate::temporal::Stuttering,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        let first = Self::prepare_lowered(
            spec,
            module,
            roles.clone(),
            config,
            inv_kind,
            fairness,
            stuttering,
            false,
            tm,
        );
        let Err(SetupError::Types(_)) = &first else {
            return first;
        };
        match Self::prepare_lowered(
            spec, module, roles, config, inv_kind, fairness, stuttering, true, tm,
        ) {
            Err(SetupError::Types(_)) => first,
            unrolled => unrolled,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_lowered<'a>(
        spec: &'a LoadedSpec,
        module: &'a Module,
        roles: SpecRoles<'a>,
        config: &TlcConfig,
        inv_kind: InvKind,
        fairness: &[nixie_tla_syntax::FairnessClause<'_>],
        stuttering: crate::temporal::Stuttering,
        unroll_fields: bool,
        tm: &mut TermManager,
    ) -> core::result::Result<Self, SetupError> {
        let SpecRoles {
            init,
            next,
            inv: _,
            constraints,
            subscript,
        } = roles;
        // What the two roles are called in a diagnostic: `Init` and `Next`
        // when they are the definitions of those names, otherwise what the
        // formula says.
        let init_label = init
            .iter()
            .map(nixie_tla_syntax::RoleSource::describe)
            .collect::<Vec<_>>()
            .join(" /\\ ");
        let next_label = next.describe();
        // ONE lowerer for all three formulas. Binder renaming uses a counter
        // held by the `Lowerer`, so separate lowerings would each start from
        // zero and could give two unrelated binders – one in `Init`, one in
        // `Next` – the same name. Inference keys its environment by name, so
        // that would silently force two independent variables to one type.
        let mut low = Lowerer::new();
        if unroll_fields {
            low = low.with_field_unrolling();
        }
        low.add_spec(spec);
        let mut dropped = 0usize;
        let mut unapplied: Vec<String> = Vec::new();

        // Replacements first: every later stage – levels, lowering, inference
        // – must see the replaced definitions, because that is the
        // specification the author configured.
        for (name, r) in &config.replacements {
            match &r.module {
                // `x <- [M]d` replaces inside an instantiated module, which
                // needs `INSTANCE` substitution the lowering does not do.
                // Recorded, never quietly treated as the unqualified form:
                // the two are different specifications.
                Some(m) => unapplied.push(format!("{name} <- [{m}]{} (INSTANCE)", r.to)),
                None => {
                    low.replace_definition(name, &r.to)
                        .map_err(|e| SetupError::Replacement {
                            name: name.clone(),
                            with: r.to.clone(),
                            why: e.to_string(),
                        })?
                }
            }
        }
        // `CONSTANT x = e` is a **substitution**, not an assumption. TLC's
        // own words are "replace the constant with the constant expression",
        // and the difference is load-bearing: an assumption `N = 3` reaches
        // the solver, but the encoder needs the value earlier than that –
        // `1..N` has no candidate list until `N` is literally `3`. Pinning it
        // as an equation and hoping the encoder catches up was the first
        // attempt, and it leaves the headline case exactly as blocked as it
        // was.
        for (name, value) in &config.assignments {
            match config_value_to_kera(value) {
                Some(v) => low.bind_constant(name, v),
                None => unapplied.push(format!("{name} = … (uninterpreted)")),
            }
        }
        // A `ConstInit` pins the constants too, and it is a **substitution**
        // for exactly the same reason a `.cfg` assignment is. Apalache's
        // convention is `--cinit=CInit` with
        //
        //     CInit == replicas = {"n1", "n2", "n3"}
        //
        // and asserting that leaves `[replicas -> S]` as unencodable as it was
        // – the encoder needs the members before the solver runs, not after.
        // Every top-level conjunct of the shape `name = expr`, where `name` is
        // a `CONSTANT` the module declares, is bound instead. The definition
        // is still asserted afterwards, where it becomes trivially true and
        // costs nothing.
        //
        // Lowered in a **throwaway** `Lowerer`, so that nothing this reads
        // lands in the real one's definition cache before the binding exists:
        // a body cached with the constant still free would be reused with it
        // still free.
        let declared: std::collections::HashSet<&str> = constant_names(module);
        for name in constraints {
            let mut probe = Lowerer::new();
            probe.add_spec(spec);
            let Ok(body) = probe.lower_named(module, name) else {
                continue;
            };
            for (c, value) in ground_bindings(&body, &declared) {
                low.bind_constant(&c, value);
            }
        }
        for (name, module_name, to) in config.module_qualified_assignments() {
            unapplied.push(format!("{name} = [{module_name}]{to} (uninterpreted)"));
        }
        for opt in config.unused_options() {
            unapplied.push(opt.to_string());
        }
        // An `INSTANCE` target that never resolved is a defect in the
        // specification, reported by name with the instance's span – not a
        // silent drop that surfaces much later as a name error at some use.
        if let Some((name, _, why)) = low.instance_problems().first() {
            return Err(SetupError::Lower {
                name: format!("INSTANCE {name}"),
                why: format!("the instantiated module `{name}` {why}"),
            });
        }
        // Level-check before anything else. TLA+ gives `Init` and `Inv` a
        // maximum level, and a formula above it is malformed rather than
        // false. The check is deliberately one-sided: `trusted_level_of`
        // returns `None` when a level depends on a name it could not resolve,
        // and an unproven level is not grounds for rejection.
        //
        // Checked as a **spec**, following `EXTENDS`, and a role's level is
        // read from the report of the module that **defines** it: a role may
        // live in a module the root extends (the model-file shape), and a
        // module's report lists only its own definitions. The distinction is
        // load-bearing, not tidiness. An action invariant whose level came
        // back untrusted was classified a state invariant, and a
        // state-invariant query asserts no transition into the step it tests
        // – so the free next state satisfied the negated action, and the
        // replay gate (which refuses to confirm it) turned every such check
        // into `Unknown`: a correct specification the checker could never
        // answer for.
        let reports = nixie_tla_syntax::check_spec(spec);
        // The same reports, for the temporal walk's reading of a property's
        // members through an instance (`Runs == I!Runs`).
        low = low.with_levels(&reports);
        let levels = reports
            .iter()
            .find(|(n, _)| n == &spec.root)
            .map(|(_, r)| r.clone())
            .unwrap_or_default();
        let level_of = |name: &str| role_level(spec, module, &reports, name);
        let require =
            |name: &str, role: &'static str, max: nixie_tla_syntax::Level| match level_of(name) {
                Some(l) if l > max => Err(SetupError::Level {
                    name: name.to_string(),
                    role,
                    found: format!("a {l:?}-level formula"),
                    wanted: format!("a {max:?}-level formula"),
                }),
                _ => Ok(()),
            };
        // Action level is allowed for `Init`: a prime in it is read in the
        // initial state (below, as Apalache's `InitPrimed` pass reads it),
        // and an action-level formula is one with a prime in it.
        // A role read through an instance is no name of the root's; its
        // conjunct was classified where it was written.
        for role in &init {
            if let nixie_tla_syntax::RoleSource::Name { name, through, .. } = role
                && through.is_empty()
            {
                require(
                    name,
                    "an initial predicate",
                    nixie_tla_syntax::Level::Action,
                )?;
            }
        }
        if let nixie_tla_syntax::RoleSource::Name { name, through, .. } = &next
            && through.is_empty()
        {
            require(name, "a next-state action", nixie_tla_syntax::Level::Action)?;
        }
        // The invariant levels split three ways, and only the temporal one
        // is refused: an action-level invariant is a legitimate thing to ask
        // (Apalache's `ActionInv.tla`), checked over step pairs; a temporal
        // one is a lasso question – answered only when asked for as such
        // (`--temporal`, issue #29), never silently by treating it as a
        // state invariant.
        for inv in roles.inv {
            let kind = invariant_kind(level_of(inv));
            match (inv_kind, kind) {
                // `--temporal=P`: the property is encoded as a lasso
                // (issue #29), whatever its level – a state predicate
                // `P` is a property of the initial state, as Apalache
                // notes and accepts.
                (InvKind::Temporal, _) => {}
                // `--inv=P` where `P` is temporal: exit 255, by name. A
                // temporal property is a lasso question, and checking it
                // as a state invariant would answer a different question.
                (InvKind::State, InvariantKind::Temporal) => {
                    return Err(SetupError::Level {
                        name: (*inv).to_string(),
                        role: "an invariant",
                        found: "a temporal formula".to_string(),
                        wanted: "a state or action formula".to_string(),
                    });
                }
                (InvKind::State, _) => {}
            }
        }

        let mut lasso_box: Option<crate::temporal::Lasso> = None;
        let mut trace_params: std::collections::HashMap<String, Name> = Default::default();
        // The stuttering step (issue #51): `UNCHANGED v` for the formula's
        // `[Next]_v` subscript, read where the formula was written; under
        // `INIT`/`NEXT`, where TLC reads the two names as
        // `Init /\ [][Next]_<every variable>`, over every state variable of
        // every module the specification loads. Lowered once, before the
        // skolemizing pass and the frames re-write `Next`: it names state
        // variables and constants only.
        let unchanged = if stuttering == crate::temporal::Stuttering::Allowed {
            Some(stutter_step(subscript.as_ref(), spec, module, &mut low)?)
        } else {
            None
        };
        // The fairness the `SPECIFICATION` states, lowered to the instances
        // the lasso assumes (issue #47) – here, on the specification's own
        // lowerer, so a `.cfg`'s substitutions reach the clauses' names, and
        // before the lasso is built on them. Only a liveness check assumes
        // fairness; for invariants it changes nothing (see
        // `nixie_tla_syntax::behavior`).
        let fairness_instances: Vec<crate::fairness::Instance> = if inv_kind == InvKind::Temporal
            && !fairness.is_empty()
        {
            crate::fairness::lower(fairness, &mut low, module).map_err(|why| SetupError::Lower {
                name: "the specification's fairness".to_string(),
                why,
            })?
        } else {
            Vec::new()
        };
        // Each role is read in the module its conjunct was written in; see
        // [`Self::prepare_with_config_in`]. An initial predicate written
        // inline must still be a state predicate.
        let mut init_parts = Vec::with_capacity(init.len());
        for role in &init {
            let t = lower_role(&mut low, spec, module, role)?;
            // A prime in `Init` names the initial state: `n' = 0` is `n =
            // 0` there. (`Slicer5.tla`'s `Init` has two, and Apalache's
            // oracle reports its violation at state 1, which is this
            // reading – with `n'` read at the next state instead, its `B`
            // would be disabled for one step and the violation moved to
            // state 2.) Said out loud, once per role.
            if mentions_prime(&t) {
                eprintln!(
                    "note: the initial predicate {} uses primes; a primed variable in `Init` \
                     is read in the initial state, as Apalache reads it",
                    role.describe()
                );
            }
            init_parts.push(nixie_tla::lower::strip_primes(&t));
        }
        let init_k = match init_parts.len() {
            1 => init_parts.pop().unwrap_or_else(|| Kera::Bool(true).rc()),
            _ => Kera::And(init_parts).rc(),
        };
        let next_k = lower_role(&mut low, spec, module, &next)?;
        let mut invs = Vec::with_capacity(roles.inv.len());
        for inv in roles.inv {
            if inv_kind == InvKind::Temporal {
                // The lasso encoding (issue #29): the property's temporal
                // structure comes back from the lowerer as a `Temporal`
                // tree – every state-level leaf lowered by the ordinary
                // machinery – and `temporal::encode` rewrites `Init`/`Next`
                // with `__InLoop`, the frozen copies and the tableau, and
                // yields the state invariant a violating lasso falsifies.
                // The rest of this function sees an ordinary specification.
                // In the module that defines the property, with that
                // module's own level report: the state-level leaves resolve
                // there, and `Spec == Init /\ [][Next]_vars` in an extended
                // module is checked against the levels of that module.
                let def = visible_zero_arg(spec, module, inv).map_err(|why| SetupError::Lower {
                    name: (*inv).to_string(),
                    why: why.message(),
                })?;
                let home = reports
                    .iter()
                    .find(|(n, _)| n == &def.module.name.name)
                    .map(|(_, r)| r)
                    .unwrap_or(&levels);
                let tree = low
                    .lower_temporal(def.module, def.body, home)
                    .map_err(|e| SetupError::Lower {
                        name: (*inv).to_string(),
                        why: e.to_string(),
                    })?;
                let lasso = crate::temporal::encode(
                    Rc::clone(&init_k),
                    Rc::clone(&next_k),
                    &tree,
                    &all_state_variables(spec),
                    &fairness_instances,
                    unchanged.clone(),
                );
                invs.push(((*inv).to_string(), Rc::clone(&lasso.invariant)));
                lasso_box = Some(lasso);
            } else if let Some(def) = nixie_tla_syntax::visible_definition(spec, module, inv)
                .filter(|d| d.params.len() == 1)
            {
                // A **trace invariant** (Apalache's third kind): an operator
                // of one parameter, a constant-level predicate of the trace
                // so far. Apalache binds the parameter to
                // `<<[v |-> s_0.v, …], [v |-> s_1.v, …], …>>` at every state
                // it checks. The body is kept with its parameter free, and
                // the check binds it at each step to the states so far as a
                // structural tuple of records (`Bmc::trace_history`): a read
                // `hist[1].In` is then the very term of `In` at step 1, with
                // the candidates and frames that term already has.
                let name = (*inv).to_string();
                let level = role_level(spec, module, &reports, &name);
                if level != Some(nixie_tla_syntax::Level::Constant) {
                    return Err(SetupError::Level {
                        name: name.clone(),
                        role: "a trace invariant",
                        found: level
                            .map(|l| format!("{l}"))
                            .unwrap_or_else(|| "an unresolved level".into()),
                        wanted: "a constant-level formula over its one parameter".into(),
                    });
                }
                let body = low
                    .lower_named_in(def.module, def.module, &name)
                    .map_err(|e| SetupError::Lower {
                        name: name.clone(),
                        why: e.to_string(),
                    })?;
                trace_params.insert(name.clone(), Name::from(def.params[0].name.name.clone()));
                invs.push((name, body));
            } else {
                invs.push((
                    (*inv).to_string(),
                    lower_one(&mut low, spec, module, module, inv)?,
                ));
            }
        }
        // The rewritten `Init`/`Next` replace the originals from here on;
        // inference, frames, encoding and replay all run on the lasso
        // specification. `__LoopOK` is a term, not a unit, so nothing else
        // in the module changes.
        let mut lasso_kept = lasso_box.clone();
        let (init_k, next_k) = match lasso_box.take() {
            Some(l) => (l.init, l.next),
            None => (init_k, next_k),
        };

        // Positive existentials over the standard infinite sets – and, per
        // issue #20 step 4, over **symbolic set names the frame analysis
        // could not derive a universe for** – are skolemized before anything
        // else sees them (`\E no \in Nat : …` is the idiom
        // `HandshakeWithTypes` and the message-passing corpus use;
        // `\E d \in Data : …` with an unpinned `Data` is the corpus's
        // remaining `no candidate list` class). The rewrite is
        // polarity-tracked – see the pass – and runs on every role formula
        // plus the constraint definitions, so a skolem in `Init` and one in
        // `Next` over the same set are still distinct witnesses.
        //
        // The coarse frames pass here runs over **all** state variables:
        // the element walk declines non-set assignments harmlessly, and
        // the precise set-typed subject list needs the inference that runs
        // after this. A variable this pass frames keeps its enumeration;
        // one it cannot is a skolem subject below, and the precise frames
        // pass after inference re-derives on the skolemized terms, with
        // the inferred sorts.
        let state_now = all_state_variables(spec);
        let coarse = crate::frames::analyze(&crate::frames::Input {
            init: &init_k,
            next: &next_k,
            set_vars: state_now,
            fun_vars: Vec::new(),
            range_vars: Vec::new(),
            max_candidates: crate::encode::DEFAULT_MAX_CANDIDATES,
        });
        let framed_now = coarse.universe.keys().cloned().collect::<Vec<_>>();
        let skolem_syms: Vec<String> = quantifier_domain_names(&[&init_k, &next_k])
            .into_iter()
            .filter(|n| {
                !framed_now.iter().any(|f| f == n)
                    && !matches!(n.as_str(), "Nat" | "Int" | "STRING" | "BOOLEAN")
            })
            .collect();
        let syms = nixie_tla::lower::Syms::from_names(skolem_syms.iter().cloned());
        let init_k = nixie_tla::lower::skolemize_with_syms_at(&init_k, true, &syms);
        let next_k = nixie_tla::lower::skolemize_with_syms_at(&next_k, true, &syms);
        let invs: Vec<(String, KeraRef)> = invs
            .into_iter()
            .map(|(n, t)| {
                // The invariant enters the query negated, so its polarity
                // is inverted from the start – see the pass's doc.
                (
                    n,
                    nixie_tla::lower::skolemize_with_syms_at(&t, false, &syms),
                )
            })
            .collect();
        // The skolemized plain forms, for an explicit proof (issue #48): the
        // rewritten `Init`/`Next` carry each as its first conjunct, and
        // that is the term to enumerate a state graph with – the same
        // witnesses the lasso's own terms name.
        if let Some(l) = lasso_kept.as_mut() {
            if let Kera::And(xs) = init_k.as_ref()
                && let Some(first) = xs.first()
            {
                l.plain_init = Rc::clone(first);
            }
            if let Kera::And(xs) = next_k.as_ref()
                && let Some(first) = xs.first()
            {
                l.transition = Rc::clone(first);
            }
        }
        // The binder-uniqueness invariant, asserted on every lowered root: a
        // shared binder makes two independent variables read as one – in
        // inference, in substitution, and in the encoder's `bound` map – and
        // the wrong answer it produces would look like anything except its
        // cause. (An `EmptyBag` with a fixed binder name was the first
        // instance; this check is so there is not a second.)
        for (name, root) in std::iter::once((init_label.as_str(), &init_k))
            .chain(std::iter::once((next_label.as_str(), &next_k)))
            .chain(invs.iter().map(|(n, t)| (n.as_str(), t)))
        {
            if let Err(why) = nixie_tla::lower::binder_uniqueness(root) {
                return Err(SetupError::Lower {
                    name: name.to_string(),
                    why,
                });
            }
        }

        // `ASSUME` is not decoration: a TLA+ specification is only claimed to
        // hold under its assumptions, and they are usually the only thing
        // pinning down a `CONSTANT`. Dropping them leaves every constant
        // completely arbitrary, which turns "this invariant holds for the
        // intended parameters" into "this invariant holds for *every* value
        // of N" – a strictly harder claim that fails on specifications that
        // are perfectly correct. The resulting `Violation` would be a real
        // model of the encoded formula and a false alarm about the spec.
        let mut assumptions: Vec<(String, KeraRef)> = Vec::new();
        for name in constraints {
            let body = lower_one(&mut low, spec, module, module, name)?;
            assumptions.push((name.to_string(), body));
        }
        // `CONSTRAINT C` bounds the state space TLC explores. Asserting it in
        // every state is the bounded-model-checking reading, and it is the
        // *strengthening* direction – a search that ignores it explores states
        // the author excluded and can report a counterexample outside the
        // intended model.
        let mut state_constraints = Vec::new();
        for name in &config.state_constraints {
            let t = lower_one(&mut low, spec, module, module, name)?;
            state_constraints.push(nixie_tla::lower::skolemize_infinite_existentials(&t));
        }
        let mut action_constraints = Vec::new();
        for name in &config.action_constraints {
            let t = lower_one(&mut low, spec, module, module, name)?;
            action_constraints.push(nixie_tla::lower::skolemize_infinite_existentials(&t));
        }
        for (i, unit) in module.units.iter().enumerate() {
            if let UnitKind::Assume { body, .. } = &unit.kind {
                // An assumption that will not lower is skipped rather than
                // fatal – but it is skipped *loudly*, by weakening nothing:
                // see `dropped_assumptions`.
                match low.lower(body) {
                    Ok(k) => assumptions.push((format!("ASSUME #{i}"), k)),
                    Err(_) => dropped += 1,
                }
            }
        }

        let mut assertable: Vec<KeraRef> = Vec::new();
        for (label, a) in &assumptions {
            match nixie_tla::Evaluator::new().eval(a) {
                Ok(nixie_tla::Value::Bool(true)) => {}
                Ok(nixie_tla::Value::Bool(false)) => {
                    return Err(SetupError::AssumptionViolated {
                        name: label.clone(),
                    });
                }
                Ok(_) | Err(_) => assertable.push(Rc::clone(a)),
            }
        }

        // One inference over all three, so a state variable has one type
        // across the whole specification rather than three unrelated ones.
        let mut inf = Inference::new();
        // `@type:` annotations seed it first: they are the author's claim
        // about a name's shape, and everything derived later is *checked
        // against* them – a conflict is the type error it is (exit 120),
        // never a silent override. Only names the roles' formulas could
        // reach matter, but seeding every annotation of the loaded modules
        // is harmless (unification is lazy about unused names) and catches
        // contradictory annotations the way Apalache does.
        let mut uninterpreted: std::collections::HashMap<String, nixie_tla::types::TyId> =
            std::collections::HashMap::new();
        // Operator signatures are **checked**, not seeded: an application
        // has no kernel node to constrain (the body is inlined), so the
        // check is the operator's own body against the signature – the
        // parameters assumed at their annotated types, the result unified.
        // A signature that names no operator, or one of the wrong arity,
        // is a defect in the specification and is reported as such.
        // The third element: the signature belongs to a `LET` definition,
        // whose body may read the enclosing operator's parameters – a check
        // that has to know what is and is not in its context.
        let mut signatures: Vec<(
            &nixie_tla_syntax::module::Annotation,
            nixie_tla::annotations::ParsedSignature,
            bool,
        )> = Vec::new();
        // The alias table resolves an uppercase name and a `$name` reference
        // against the spec's `@typeAlias: NAME = ...` definitions (issue
        // #17): `@type: Set($message)`, `@type: $transfer => TX`. One table
        // for every annotation, aliases included – a signature's parameters
        // are interned as they are parsed, so theirs are resolved up front.
        // An alias that does not parse is the type error it is in Apalache
        // (`Parser error in type alias`): dropped silently, every `$name`
        // that names it would read as an opaque type constant and the
        // annotation would constrain nothing.
        let mut aliases: Vec<(String, nixie_tla::annotations::ParsedType)> = Vec::new();
        for (k, text) in &spec.type_aliases {
            let parsed = nixie_tla::annotations::parse_type1(text).map_err(|e| {
                SetupError::Types(format!("the @typeAlias `{k} = {text}` does not parse: {e}"))
            })?;
            aliases.push((k.clone(), parsed));
        }
        for ann in &spec.annotations {
            let parsed = match nixie_tla::annotations::parse_type1(&ann.text) {
                Ok(p) => p,
                Err(nixie_tla::annotations::AnnotationError::Unsupported { what }) => {
                    // An operator signature, or another construct this
                    // checker has no type for. A signature is parsed and
                    // checked below; anything else unsupported is an error:
                    // silently ignoring an annotation the author wrote is
                    // the silent-gap pattern.
                    if what.contains("signature") {
                        let sig = nixie_tla::annotations::parse_signature1(&ann.text)
                            .map_err(|e| {
                                SetupError::Types(format!(
                                    "the @type: annotation on `{}` does not parse: {e}",
                                    ann.name
                                ))
                            })?
                            .ok_or_else(|| {
                                SetupError::Types(format!(
                                    "the @type: annotation on `{}` was read as {what} but does \
                                 not parse as one",
                                    ann.name
                                ))
                            })?;
                        let sig = nixie_tla::annotations::resolve_signature_aliases(sig, &aliases)
                            .map_err(|e| {
                                SetupError::Types(format!(
                                    "the @type: annotation on `{}` does not resolve its aliases: {e}",
                                    ann.name
                                ))
                            })?;
                        signatures.push((ann, sig, false));
                        continue;
                    }
                    return Err(SetupError::Types(format!(
                        "the @type: annotation on `{}` uses {what}, which this checker has no \
                         type for yet",
                        ann.name
                    )));
                }
                Err(e) => {
                    return Err(SetupError::Types(format!(
                        "the @type: annotation on `{}` does not parse: {e}",
                        ann.name
                    )));
                }
            };
            // A `LET` definition is inlined where it is used, so its name
            // is not a name inference sees: seeded by name, the annotation
            // can only collide with another `LET` definition of the same
            // name elsewhere – `TestBags.tla` annotates `EB == EmptyBag`
            // `Int -> Int` in one test and `Str -> Int` in another, and the
            // second refused the specification. Checked against its own
            // body instead, as a signature with no parameters. Offsets are
            // per file: only the root module's annotations are read here.
            if ann.module == spec.root
                && nixie_tla_syntax::module::is_let_scoped(module, ann.decl_offset)
            {
                let sig = nixie_tla::annotations::ParsedSignature {
                    params: Vec::new(),
                    result: nixie_tla::annotations::resolve_aliases(&parsed.0, &aliases, 0)
                        .map_err(|e| {
                            SetupError::Types(format!(
                                "the @type: annotation on `{}` does not resolve its aliases: {e}",
                                ann.name
                            ))
                        })?,
                };
                signatures.push((ann, sig, true));
                continue;
            }
            if let Err(e) = nixie_tla::annotations::assume_with_aliases(
                &mut inf,
                &ann.name,
                &parsed.0,
                &aliases,
                &mut uninterpreted,
            ) {
                return Err(SetupError::Types(format!(
                    "the @type: annotation on `{}` conflicts: {e}",
                    ann.name
                )));
            }
        }
        // Check each operator signature against its operator's body, in a
        // throwaway lowerer and inference so nothing this reads lands in
        // the real caches (the same discipline the `.cfg` probe uses).
        for (ann, sig, let_scoped) in &signatures {
            // The anchor the attach pass chose is the *definition* this
            // signature belongs to – a module-level operator or a `LET`
            // definition inside a body, whichever the comment precedes.
            // Offsets are per file: the signature is read in the module
            // that wrote it. In the root module's text, that offset is some
            // other operator's – `TestSequencesExt.tla` reported
            // `SequencesExt.tla`'s `Reverse(__s)` as "takes 1 parameter but
            // the operator takes 0", the zero-ary definition at that offset
            // of its own text.
            let owner = if ann.module == spec.root {
                module
            } else {
                spec.modules
                    .iter()
                    .find(|(name, _)| *name == ann.module)
                    .map(|(_, m)| m)
                    .unwrap_or(module)
            };
            let Some((params, body)) =
                nixie_tla_syntax::module::operator_at(owner, ann.decl_offset)
            else {
                // The annotated operator is not one this module defines –
                // an `INSTANCE` member substituted by `WITH`, annotated in
                // the module it came from. This checker cannot see that
                // body, so the signature is neither checked nor failed:
                // said out loud, the same way an uncheckable construct is
                // named everywhere else.
                eprintln!(
                    "note: the operator-signature annotation on `{}` is on an operator not \
                     defined in this module; it is not checked",
                    ann.name
                );
                continue;
            };
            let name = &ann.name;
            if params.len() != sig.params.len() {
                return Err(SetupError::Types(format!(
                    "the operator-signature annotation on `{name}` takes {} parameter(s) but \
                     the operator takes {}",
                    sig.params.len(),
                    params.len()
                )));
            }
            let mut probe = Lowerer::new();
            probe.add_spec(spec);
            let Ok(body_k) = probe.lower(body) else {
                // The body that does not lower fails loudly in its own
                // right when the roles reach it; a signature cannot add a
                // verdict here, and declining the check is not that.
                continue;
            };
            let mut check = nixie_tla::types::Inference::new();
            let mut vars: std::collections::HashMap<String, nixie_tla::types::TyId> =
                std::collections::HashMap::new();
            // `TyId`s are local to one inference's arena, so the
            // uninterpreted-name table is per check: an id minted by the
            // previous operator's check would denote an unrelated type
            // here, and the mismatch it produced looked like the
            // annotation's fault. (Cross-spec identity of uninterpreted
            // names is the main inference's business, not this probe's.)
            let mut check_uninterpreted: std::collections::HashMap<String, nixie_tla::types::TyId> =
                std::collections::HashMap::new();
            for (p, ty) in params.iter().zip(sig.params.iter()) {
                let tid = nixie_tla::annotations::intern_for_check(
                    &mut check,
                    ty,
                    &mut vars,
                    &mut check_uninterpreted,
                )
                .map_err(|e| {
                    SetupError::Types(format!(
                        "the operator-signature annotation on `{name}` does not check: {e}"
                    ))
                })?;
                check.assume(&p.name.name, tid).map_err(|e| {
                    SetupError::Types(format!(
                        "the operator-signature annotation on `{name}` does not check: {e}"
                    ))
                })?;
            }
            let got = match check.infer(&body_k) {
                Ok(t) => t,
                // Out of context, not wrong. A `LET` definition's body may
                // read the *enclosing* operator's parameters, whose shapes
                // only that operator's own signature – or its uses – settle:
                // `s == <<p[1] + d[1], p[2] + d[2]>>` in `move(p, d)`
                // (`SlidingPuzzlesTyped.tla`), checked with `p` and `d`
                // untyped, is ambiguous. The annotation is not in error, and
                // the check is skipped, said out loud – the main inference
                // types the body in context where the operator is used.
                Err(nixie_tla::TypeError::Ambiguous { .. }) if *let_scoped => {
                    eprintln!(
                        "note: the @type: annotation on `{name}` (a `LET` definition) is not \
                         checked: its body's shape depends on the enclosing operator's \
                         parameters"
                    );
                    continue;
                }
                Err(e) => {
                    return Err(SetupError::Types(format!(
                        "the operator-signature annotation on `{name}` does not check against \
                         its body: {e}"
                    )));
                }
            };
            let want = nixie_tla::annotations::intern_for_check(
                &mut check,
                &sig.result,
                &mut vars,
                &mut check_uninterpreted,
            )
            .map_err(|e| {
                SetupError::Types(format!(
                    "the operator-signature annotation on `{name}` does not check: {e}"
                ))
            })?;
            check.unify(got, want).map_err(|e| {
                SetupError::Types(format!(
                    "the operator-signature annotation on `{name}` does not match its body: {e}"
                ))
            })?;
        }

        // A fully ground assumption is **evaluated**, not asserted: it has
        // only one value, and asking the solver what that value is would be
        // asking a question already answered. One that is FALSE means the
        // specification has no behaviours at all – TLC and Apalache report
        // that and stop, and so does this, by name. One that is TRUE needs
        // no constraint at all. An assumption the evaluator cannot decide
        // (usually because it still mentions a symbolic `CONSTANT`) falls
        // through to be asserted for the solver to reason about.
        //
        // The evaluation is on the lowered term, which is to say the
        // **substituted** constants: a `.cfg` pinning `N = 3` has already
        // replaced `N` by the time it reaches here, so `ASSUME N \in
        // Nat \ {0}` is checked as `3 \in Nat \ {0}`, not with `N` free.

        for t in [&init_k, &next_k]
            .into_iter()
            .chain(invs.iter().map(|(_, t)| t))
            .chain(state_constraints.iter())
            .chain(action_constraints.iter())
        {
            inf.infer(t).map_err(|e| {
                SetupError::Types(match inf.where_() {
                    Some(at) => format!("{e}, near `{at}`"),
                    None => e.to_string(),
                })
            })?;
        }
        // `Init`, `Next` and the invariant must be **Boolean**. TLA+'s level
        // rules above do not catch this: `Inv == (100 - 10) + 5` is a
        // perfectly good constant-level expression and a perfectly useless
        // invariant. Negating a non-Boolean and finding the result satisfiable
        // would report a `Violation` for a specification that never stated a
        // property at all – answering a question nobody asked, which is the
        // same failure `SetupError::Level` exists to prevent.
        //
        // `intent`'s compiler emits exactly this shape when a `.intent` file
        // gives an invariant an arithmetic body, which is how the check came
        // to be written: the trace replay caught the invariant evaluating to
        // `95`, and refusing it up front is where that belongs.
        for (name, term) in std::iter::once((init_label.as_str(), &init_k))
            .chain(std::iter::once((next_label.as_str(), &next_k)))
            .chain(invs.iter().map(|(n, t)| (n.as_str(), t)))
        {
            let Some(id) = inf.node_ty(term) else {
                continue;
            };
            let Ok(ty) = inf.to_type(id) else {
                continue;
            };
            if ty != nixie_tla::Type::Bool {
                return Err(SetupError::Level {
                    name: name.to_string(),
                    role: "a formula",
                    found: format!("a {ty}"),
                    wanted: "a BOOLEAN".to_string(),
                });
            }
        }
        let state_vars = all_state_variables(spec);
        // A trace invariant's parameter is a sequence of records over the
        // state variables, as Apalache's `assertTraceInvType` requires; the
        // body's own reading of it may leave the record open (`hist[1].In`
        // names one field), so the known fields are what is checked.
        for (name, param) in &trace_params {
            // The annotation is the authority, as `traceInv.typeTag` is in
            // Apalache; the inferred type stands in for an unannotated one.
            let annotated = signatures
                .iter()
                .find(|(ann, _, _)| ann.name == *name)
                .and_then(|(_, sig, _)| sig.params.first().cloned());
            let id = inf
                .free_names()
                .find(|(n, _)| *n == param.as_str())
                .map(|(_, id)| id);
            let typed = match annotated {
                Some(ty) => Some(ty),
                None => id.and_then(|id| inf.to_type(id).ok()),
            };
            let is_trace = matches!(
                typed,
                Some(nixie_tla::Type::Seq(inner))
                    if matches!(&*inner, nixie_tla::Type::Rec { fields, .. } if fields.keys().all(|f| state_vars.iter().any(|v| v == f)))
            );
            if !is_trace {
                return Err(SetupError::Types(format!(
                    "expected the trace invariant `{name}` to be a predicate of a sequence of \
                     records over the names of state variables"
                )));
            }
        }
        // Names reachable from the specification proper. These *must* get a
        // sort: a checker that quietly skipped one would be checking a
        // different specification. Names that only an assumption mentions are
        // not in this set, and are allowed to go unsorted – see below.
        let required: std::collections::HashSet<String> =
            inf.free_names().map(|(n, _)| n.to_string()).collect();
        // Assumptions are typed in the same environment, so a constant they
        // mention gets one type across the whole specification. An assumption
        // that does not type check is dropped rather than failing the setup:
        // it is extra information, and losing it can only make the search
        // report more, never less.
        let mut typed_assumptions = Vec::new();
        for a in assertable {
            if inf.infer(&a).is_ok() {
                typed_assumptions.push(a);
            } else {
                dropped += 1;
            }
        }

        // The lasso's auxiliary variables (issue #29) are **state**
        // variables of the rewritten specification: `__InLoop` changes when
        // the loop is entered, the `__saved_` copies at entry, the tableau
        // node variables at every step. Declared rigid (as a `CONSTANT`
        // would be) they would be one value for the whole trace, the loop
        // would never close, and every temporal property would "hold".
        let mut state = state_vars.clone();
        if let Some(l) = &lasso_kept {
            state.extend(l.aux_variables.iter().cloned());
        }

        // Native sets, not the arena. A set-valued **state variable** has no
        // statically knowable candidate list – `s@1` holds whatever the
        // transition relation puts there – so the arena cannot represent one
        // at all. The solver's finite-set sort can, which is the whole reason
        // the theory was built.
        let mut encoder = Encoder::new().with_set_encoding(SetEncoding::Native);
        let mut set_vars: Vec<String> = Vec::new();
        let mut fun_vars: Vec<String> = Vec::new();
        // A function whose values are sets: the subject of a **range**
        // universe (`mis.tla`'s `msgs: A -> Set(MESSAGE)`).
        let mut range_vars: Vec<String> = Vec::new();
        let mut names: Vec<(String, nixie_tla::TyId)> = inf
            .free_names()
            .map(|(n, id)| (n.to_string(), id))
            .collect();
        // Sorted, because `free_names` comes off a `HashMap` and its order
        // varies from process to process. Declaration order decides the order
        // sorts and SMT variables are interned, so an unsorted walk makes
        // every `SortId` and `TermId` in the problem depend on the run – and a
        // corpus measurement that is not reproducible is not a measurement.
        names.sort();
        // A trace invariant's parameter is no name to declare: it is bound,
        // per step, to the trace so far, a value with its own sort.
        names.retain(|(n, _)| !trace_params.values().any(|p| p.as_str() == n.as_str()));
        // What the encoder is told about the specification, kept beside it:
        // a twin of the encoder for another term manager is built from this
        // (issue #157) – a sort is a manager's own, so the twin re-derives
        // each one from its type.
        let mut declared_names: Vec<(String, bool, nixie_tla::Type)> = Vec::new();
        for (name, id) in names {
            let ty = inf
                .to_type(id)
                .map_err(|e| SetupError::Types(e.to_string()))?;
            let sort = match sort_of(&ty, tm) {
                Ok(s) => s,
                // A constant that only an assumption mentions may go
                // undeclared: the assumption that needs it then fails to
                // encode and is dropped and counted, which weakens the search
                // rather than aborting it. A name the specification itself
                // uses gets no such latitude.
                Err(_) if !required.contains(&name) => continue,
                Err(_) => {
                    return Err(SetupError::NoSort {
                        name: name.clone(),
                        ty: ty.to_string(),
                    });
                }
            };
            if state.iter().any(|v| v == &name) {
                encoder.declare_state(name.clone(), sort);
                declared_names.push((name.clone(), true, ty.clone()));
                // A set-sorted state variable is a frame subject (issue #20):
                // the candidate-universe derivation runs before the first
                // query and hands the encoder what it needs to instantiate a
                // bounded quantifier over the variable.
                match tm.sorts.get(sort).map(|s| s.kind.clone()) {
                    // A set-sorted state variable is a set-frame subject
                    // (issue #20): the candidate-universe derivation runs
                    // before the first query and hands the encoder what it
                    // needs to instantiate a bounded quantifier over the
                    // variable.
                    Some(nixie_core::SortKind::Set(_)) => set_vars.push(name.clone()),
                    // An array-sorted state variable is a **function-frame**
                    // subject (issue #20, step 5): its `DOMAIN` gets a
                    // candidate key universe, so a bounded quantifier or a
                    // function constructor over `DOMAIN b` instantiates
                    // instead of declining.
                    Some(nixie_core::SortKind::Array { range, .. }) => {
                        fun_vars.push(name.clone());
                        if matches!(
                            tm.sorts.get(range).map(|r| r.kind.clone()),
                            Some(nixie_core::SortKind::Set(_))
                        ) {
                            range_vars.push(name);
                        }
                    }
                    _ => {}
                }
            } else {
                encoder.declare(name.clone(), sort);
                declared_names.push((name, false, ty.clone()));
            }
        }

        // Hand the encoder the sort of every node whose term cannot sort
        // itself. `{}` is the case that matters: an empty set literal has no
        // element to take an element sort from, and an empty set at the wrong
        // element sort is a different value – so it is supplied, not guessed.
        // The frame analysis (issue #20) runs **here**, before the node-sort
        // collection: a universe's elements are kernel terms the roles never
        // mention by pointer – an instantiated `Variant` constructor is a
        // new `Rc` – so their nodes must join the collection as roots, or
        // the first member encoding poisons the frame for want of a sort.
        // On the skolemized roles, like the coarse pass's choice of skolem
        // subjects: a witness the pass minted for an existential over an
        // **unframed** set is a concrete (symbolic) member where it is
        // added – `sent' = sent \cup {c}` grows `sent` by exactly `c` –
        // and the analysis poisons a variable whose own assignment it
        // cannot read (`S \in P` for an unpinned set), so a witness is
        // never mistaken for a member the analysis should have named
        // (Rand.tla; see `frames::offer`).
        let frames = crate::frames::analyze(&crate::frames::Input {
            init: &init_k,
            next: &next_k,
            set_vars: set_vars.clone(),
            fun_vars: fun_vars.clone(),
            range_vars: range_vars.clone(),
            max_candidates: crate::encode::DEFAULT_MAX_CANDIDATES,
        });
        let mut nodes: Vec<KeraRef> = Vec::new();
        for root in [&init_k, &next_k]
            .into_iter()
            .chain(invs.iter().map(|(_, t)| t))
            .chain(typed_assumptions.iter())
            .chain(state_constraints.iter())
            .chain(action_constraints.iter())
        {
            collect_unsortable(root, &mut nodes);
        }
        for universe in frames
            .universe
            .values()
            .chain(frames.fun_universe.values())
            .chain(frames.range_universe.values())
        {
            for elem in universe {
                // Inferred **and** collected: an element is a fresh `Rc` the
                // roles never mention, so without this its `Variant` node
                // has neither an inferred type nor a declared sort, and the
                // first member encoding poisons the frame.
                let _ = inf.infer(elem);
                collect_unsortable(elem, &mut nodes);
            }
        }
        let declared_frames = frames.clone();
        encoder.set_frames(frames);
        let mut declared_nodes: Vec<(KeraRef, nixie_tla::Type)> = Vec::new();
        for node in nodes {
            if let Some(id) = inf.node_ty(&node)
                && let Ok(ty) = inf.to_type(id)
                && let Ok(sort) = sort_of(&ty, tm)
            {
                encoder.declare_node_sort(&node, sort);
                declared_nodes.push((node, ty));
            }
        }

        // The **action** invariants, by level when the defining module's
        // report establishes it, and otherwise by the lowered term: an
        // invariant whose kernel form contains `'` constrains a step pair
        // whatever a level report could not say about it.
        let action_invariant_names: Vec<String> = roles
            .inv
            .iter()
            .filter(|inv| {
                let lowered = invs.iter().find(|(n, _)| n == *inv).map(|(_, t)| t);
                match invariant_kind(level_of(inv)) {
                    InvariantKind::Action => true,
                    InvariantKind::State if lowered.is_some_and(mentions_prime) => true,
                    InvariantKind::State | InvariantKind::Temporal => false,
                }
            })
            .map(|inv| (*inv).to_string())
            .collect();

        // The cone of the state invariants (issue #157): a variable none of
        // them reads, and nothing in their cone reads in `Init` or `Next`,
        // cannot change their verdict. The sweep searches the slice and
        // confirms a candidate against the specification
        // ([`Bmc::confirm_on_the_specification`]); the deadlock search, the
        // length question and every replay read the specification.
        let sliced =
            if lasso_kept.is_none() && action_invariant_names.is_empty() && trace_params.is_empty()
            {
                let props: Vec<KeraRef> = invs.iter().map(|(_, t)| Rc::clone(t)).collect();
                nixie_tla::slice::slice(&init_k, &next_k, &props, &state)
            } else {
                None
            };

        Ok(Self {
            frames_done: true,
            lasso: lasso_kept,
            stuttering,
            paranoid: false,
            assumptions: typed_assumptions,
            dropped_setup: dropped,
            dropped_assumptions: dropped,
            init: init_k,
            next: next_k,
            invs,
            encoder,
            state_constraints,
            action_constraints,
            unapplied_config: unapplied,
            conflict_limit: None,
            solver_settings: SolverSettings::default(),
            counterexample: None,
            view: None,
            sampled: Vec::new(),
            verification: None,
            check_deadlocks: true,
            deadlock_step: None,
            empty_init: false,
            product_stats: None,
            search_stats: None,
            fair_cross_check: false,
            action_invariant_names,
            trace_params,
            state_vars,
            blocked: Vec::new(),
            violated_invariants: Vec::new(),
            fairness: fairness_instances,
            lasso_blocks: Vec::new(),
            skolem_syms,
            assumed: Vec::new(),
            induction: None,
            induction_gave_up: false,
            induction_k_max: INDUCTION_K_MAX,
            sliced,
            seed: 0,
            walked: None,
            declarations: Declarations {
                names: declared_names,
                nodes: declared_nodes,
                frames: declared_frames,
            },
        })
    }

    /// The behaviour of the full length the last check's deadlock pass
    /// walked (issue #157), when it did: `depth` steps, replayed by the
    /// evaluator, every state but the last with a successor.
    #[must_use]
    pub fn deadlock_witness(&self) -> Option<&Trace> {
        self.walked.as_ref()
    }

    /// Seed the deadlock pass's walk (issue #157): which of `Next`'s
    /// disjuncts it tries first at each step. The default is `0`; the same
    /// seed gives the same walk.
    pub fn set_seed(&mut self, seed: u64) {
        self.seed = seed;
    }

    /// The slice the invariant sweep searches, when there is one.
    #[must_use]
    pub fn slice(&self) -> Option<&nixie_tla::slice::Slice> {
        self.sliced.as_ref()
    }

    /// Search for a counterexample of at most `depth` steps.
    ///
    /// # Errors
    ///
    /// Returns a [`SetupError::Encode`] if a formula has no encoding. An
    /// encoding failure is *not* folded into [`Outcome::Unknown`], because
    /// "the solver could not decide" and "we never asked it" are different
    /// facts and only one of them is about the specification.
    pub fn check(
        &mut self,
        depth: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<Outcome, SetupError> {
        let (assumed, unsatisfiable) = self.assumed(tm)?;
        if let Some(outcome) = unsatisfiable {
            return Ok(outcome);
        }
        // The slice (issue #157): the specification reduced to the cone of
        // its state invariants, searched first. Every behaviour of the
        // specification, read on the cone, is a behaviour of the slice, so
        // a sweep of the slice that finds nothing is the specification's
        // own answer for the invariants. A candidate, or any doubt, hands
        // the depth back: the candidate is put to the specification, and
        // the doubt is resolved by the sweep over the specification itself.
        if let Some(slice) = self
            .slice_for_check()
            .then(|| self.sliced.clone())
            .flatten()
        {
            let mut twin_tm = TermManager::new();
            match self.check_on_the_slice(depth, &slice, &mut twin_tm, tm)? {
                Sliced::Answered(outcome) => return Ok(outcome),
                // The slice is not this specification's to search.
                Sliced::Doubt => self.sliced = None,
                Sliced::Clean => {
                    // The post-passes. The specification's own unrolling is
                    // not built here: the walk that runs first needs none of
                    // it (on sixteen counters at forty steps its 14 ms came
                    // before the walk's first step), and the questions that
                    // remain after a failed walk build it themselves.
                    return self.after_the_sweep(depth, None, &assumed, tm);
                }
            }
        }
        self.check_whole(depth, tm)
    }

    /// What is asked after a clean invariant sweep (issue #157: the sweep
    /// over the slice and the sweep over the specification both end here).
    ///
    /// `unrolled` is the **specification's own** – `Init`, its transitions
    /// through `depth`, and a solver with them asserted, which is what the
    /// deadlock queries and the length question read – or `None`, when the
    /// sweep did not build it: the walk that runs first needs none of it,
    /// and it is built only when a question remains after the walk.
    fn after_the_sweep(
        &mut self,
        depth: u32,
        unrolled: Option<(TermId, Vec<TermId>, Solver)>,
        assumed: &[TermId],
        tm: &mut TermManager,
    ) -> core::result::Result<Outcome, SetupError> {
        let mut times = Times::start();
        times.lap("invariant sweep done");
        // ======== a behaviour of the full length, walked (issue #157) ========
        //
        // Before any query over the whole unrolling, the checker walks the
        // specification one state at a time: from the state it stands in –
        // its values, and the constants of its first model, pinned – it asks
        // for a successor, and steps into one. `depth` steps make a
        // behaviour of the full length, and every state on it but the last
        // has a successor: under the all-states reading below, no step
        // before the bound is a deadlock. The walk holds itself to the
        // evaluator (`behaviour_holds`) before it is believed, which is more
        // than the full query below ever was: that one is trusted on its
        // `Sat`.
        //
        // Each query is small – one state pinned, one transition – where the
        // full query asks the solver to find a whole path at once (sixteen
        // counters at forty steps: 5 375 conflicts to find one, and a
        // specification of a hundred variables is worse). A walk that
        // dead-ends, or cannot settle a step within its budget, is
        // abandoned: a dead end on one path says nothing about the others,
        // so the questions then are the queries below, exactly as before.
        self.walked = if self.check_deadlocks && depth > 0 {
            self.walk(depth, tm)
        } else {
            None
        };
        if let Some(t) = &self.walked {
            times.lap(&format!(
                "deadlock pass: a behaviour of {} step(s), walked and replayed; no scan",
                t.states.len() - 1
            ));
            // Nothing remains to ask: the invariant sweep was clean through
            // the bound, and no step before it is a deadlock.
            return Ok(Outcome::NoViolationWithin(depth));
        }
        let (init, transitions, mut solver) = match unrolled {
            Some(unrolled) => unrolled,
            None => {
                times.lap("the walk found nothing: the specification's unrolling");
                let (solver, transitions) = self.unrolled(depth, assumed, tm)?;
                let init =
                    self.encoder
                        .encode_at(&self.init, 0, tm)
                        .map_err(|e| SetupError::Encode {
                            name: "Init".to_string(),
                            why: e.to_string(),
                        })?;
                (init, transitions, solver)
            }
        };
        if self.check_deadlocks {
            // Its own incremental solver, built step by step: the probe at
            // step `j` must see exactly the prefix through `j` transitions,
            // and the invariant sweep's solver has already asserted them
            // all. Asserting the same hash-consed terms again is cheap; the
            // learning this pass loses is the price of never letting a
            // probe perturb an invariant query's trajectory (see the note
            // above – that perturbation was measurable, not theoretical).
            let mut dl_solver = self.new_solver();
            if let Some(limit) = self.conflict_limit {
                dl_solver.set_conflict_limit(limit);
            }

            for a in assumed {
                dl_solver.assert(*a, tm);
            }
            dl_solver.assert(init, tm);
            // One conjunction, as the invariant sweep asserts them: the
            // preprocessing runs after each assertion, and a `^` chain's
            // 17 equations asserted one at a time left the successor query
            // running for minutes where the batched form answers in
            // milliseconds.
            let dl_sides = self.encoder.side_constraints().to_vec();
            if !dl_sides.is_empty() {
                dl_solver.assert(tm.mk_and(dl_sides), tm);
            }
            for c in &self.state_constraints {
                // The constraints hold in every state; the pass reaches
                // every state the prefix defines.
                for step in 0..depth {
                    if let Ok(t) = self.encoder.encode_at(c, step, tm) {
                        dl_solver.assert(t, tm);
                    }
                }
            }
            // ======== one query before the scan (issue #156) ========
            //
            // A behaviour of the full length leaves a successor at every
            // step before its last, and the all-states reading below calls a
            // step a deadlock only when *no* state at it has one: so if the
            // prefix through `depth` transitions is satisfiable, no step
            // before `depth` is a deadlock, and the per-step scan – one
            // growing query per step, the whole cost of a long bound once
            // the invariant sweep is inductive – is skipped. Only when no
            // behaviour runs that far, or the solver cannot say, does the
            // scan locate the first step nothing continues from.
            let scan = if depth > 0 {
                for j in 0..depth {
                    dl_solver.assert(transitions[j as usize], tm);
                }
                times.lap("deadlock pass: the full-length query");
                dl_solver.check(tm) != SolverResult::Sat
            } else {
                true
            };
            if !scan {
                times.lap("deadlock pass done (no scan)");
            } else {
                // The scan, on a solver that sees exactly the prefix through
                // each step's transitions: built as the full-length query's
                // was, transition by transition.
                let mut dl_solver = self.new_solver();
                if let Some(limit) = self.conflict_limit {
                    dl_solver.set_conflict_limit(limit);
                }
                for a in assumed {
                    dl_solver.assert(*a, tm);
                }
                dl_solver.assert(init, tm);
                let dl_sides = self.encoder.side_constraints().to_vec();
                if !dl_sides.is_empty() {
                    dl_solver.assert(tm.mk_and(dl_sides), tm);
                }
                for c in &self.state_constraints {
                    for step in 0..depth {
                        if let Ok(t) = self.encoder.encode_at(c, step, tm) {
                            dl_solver.assert(t, tm);
                        }
                    }
                }
                for j in 0..depth {
                    if j > 0 {
                        dl_solver.assert(transitions[(j - 1) as usize], tm);
                    }
                    match self.find_deadlock(&mut dl_solver, j, tm) {
                        DeadlockSearch::None => {}
                        DeadlockSearch::Found(step) => {
                            self.deadlock_step = Some(step);
                            return Ok(Outcome::Deadlock { step });
                        }
                        DeadlockSearch::Unknown(why) => return Ok(Outcome::Unknown(why)),
                    }
                }
            }
        }
        times.lap("deadlock pass done");

        // With deadlock checking off, "no violation" is only the whole answer
        // when behaviours of the full length exist: a specification whose
        // every behaviour stops short is not error-free, it is *short*, and
        // saying "no error" would misread a bound past the specification's
        // lifetime. Apalache's outcome name and exit code (0) are used as
        // they are; the message carries the distinction.
        if !self.check_deadlocks && self.lasso.is_none() {
            solver.push();
            let answer = solver.check(tm);
            solver.pop();
            match answer {
                // The prefix through `depth` transitions is satisfiable:
                // some behaviour ran the full length.
                SolverResult::Sat => {}
                SolverResult::Unsat => return Ok(Outcome::ExecutionsTooShort),
                SolverResult::Unknown => {
                    return Ok(Outcome::Unknown(
                        "the solver could not decide whether any behaviour \\
                         reaches the full length"
                            .into(),
                    ));
                }
            }
        }
        Ok(Outcome::NoViolationWithin(depth))
    }

    /// The sweep over the specification itself: every depth's query in its
    /// own incrementally learned context, and the post-passes after it.
    fn check_whole(
        &mut self,
        depth: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<Outcome, SetupError> {
        let named = |name: &str, e: &EncodeError| SetupError::Encode {
            name: name.to_string(),
            why: e.to_string(),
        };

        // Frames were computed and installed at prepare time (the elements
        // need the node-sort collection, which also runs there).
        let _ = self.frames_done;

        // Encoded once, on the specification's own terms: the terms are
        // hash-consed, so re-encoding the same step yields the same
        // `TermId` and the solver sees one formula.
        let (assumed, unsatisfiable) = self.assumed(tm)?;
        if let Some(outcome) = unsatisfiable {
            return Ok(outcome);
        }
        self.induction = None;
        self.induction_gave_up = false;

        let mut times = Times::start();
        let init = self
            .encoder
            .encode_at(&self.init, 0, tm)
            .map_err(|e| named("Init", &e))?;
        times.lap("encode Init");
        // One extra transition when there are action invariants: they are
        // checked over the pair `(s_j, s_{j+1})`, so the last one needs
        // `Next@depth`, which the state-invariant queries never assert.
        let unroll_to = if self.action_invariant_names.is_empty() {
            depth
        } else {
            depth.saturating_add(1)
        };
        let mut transitions = Vec::new();
        for i in 0..unroll_to {
            let t = self
                .encoder
                .encode_at(&self.next, i, tm)
                .map_err(|e| named("Next", &e))?;
            transitions.push(t);
        }
        times.lap(&format!("encode Next x{unroll_to}"));

        // **One solver for the whole unrolling.** `Init` and `Trans_k`
        // persist; each depth's `~Inv_j` is asserted under `push`/`pop`, so
        // the query is exactly the formula the fresh-solver path asked – but
        // everything the search *learned* at depth j serves depth j+1, which
        // the fresh path threw away. That is Apalache's incremental context
        // (`IncrementalExecutionContext`) and it is what the corpus's
        // "solver undecided" bucket was paying for: nine-plus specifications
        // re-derived the same reachability at every depth and exhausted the
        // budget on the second pass.
        //
        // What sits **inside** the push is only the negated invariant (and
        // the blocked-trace clauses): everything outside – assumptions,
        // `Init`, the transitions, the `.cfg` constraints, the definitional
        // side constraints – is a fact about the specification, not about
        // the query, and stays asserted for every later depth.
        let mut solver = self.new_solver();
        // A **deterministic** budget per query, not a wall-clock timeout.
        // Some specifications now reach the solver with hundreds of set
        // and datatype terms and do not finish in any useful time; a
        // corpus harness that hangs is not a measurement. A clock would
        // bound it too, and would make the verdict depend on machine load
        // – the corpus numbers stopped being reproducible the moment they
        // did. Conflicts are counted by the solver itself, so the same
        // input gives the same answer on any machine, and running out
        // reports `Unknown` like any other undecided query.
        if let Some(limit) = self.conflict_limit {
            solver.set_conflict_limit(limit);
        }
        for a in &assumed {
            solver.assert(*a, tm);
        }
        solver.assert(init, tm);
        // How many of the encoder's definitional side constraints have been
        // asserted already: encoding step j can introduce new ones (a
        // recursive function reached at that step), and facts are asserted
        // once, outside the push.
        // In **one** conjunction: the set reduction re-runs over the
        // assertions after each one, and a spec with a hundred definitional
        // sides (`@fun_dom` names, recursive functions) paid a hundred
        // reductions before the first query – `MC_LamportMutexTyped.tla`
        // minted 50 000 axioms per pass and ran out of memory on the
        // passes alone.
        let mut side_sent = 0usize;
        {
            let sides = self.encoder.side_constraints().to_vec();
            if !sides.is_empty() {
                solver.assert(tm.mk_and(sides), tm);
                side_sent = self.encoder.side_constraints().len();
            }
        }

        for j in 0..=depth {
            if j > 0 {
                solver.assert(transitions[(j - 1) as usize], tm);
            }
            // A `CONSTRAINT` holds in every state of the trace, including the
            // one being tested, and an `ACTION_CONSTRAINT` over every step
            // taken. Both *narrow* the search to the model the author
            // configured. A constraint with no encoding is refused rather than
            // dropped: unlike an `ASSUME`, dropping one here would widen the
            // search past the configured model, which is the direction that
            // manufactures counterexamples – and it would do so invisibly,
            // because nothing else records that the model was bounded.
            for c in &self.state_constraints {
                let step = j;
                let t = self
                    .encoder
                    .encode_at(c, step, tm)
                    .map_err(|e| named("CONSTRAINT", &e))?;
                solver.assert(t, tm);
            }
            for c in &self.action_constraints {
                let step = j.saturating_sub(1);
                let t = self
                    .encoder
                    .encode_at(c, step, tm)
                    .map_err(|e| named("ACTION_CONSTRAINT", &e))?;
                solver.assert(t, tm);
            }
            // New definitional facts since the last depth.
            let sides = self.encoder.side_constraints().to_vec();
            if side_sent < sides.len() {
                solver.assert(tm.mk_and(sides[side_sent..].to_vec()), tm);
                side_sent = sides.len();
            }
            times.lap(&format!("step {j}: transitions, constraints"));

            // `--inv=A,B` is conjunctive over the invariants, so the
            // counterexample condition is the disjunction of their negations.
            // One query, not one per invariant: the shortest counterexample
            // against *any* of them is what a bounded search must find first,
            // and which one it broke is read back afterwards, from the trace.
            // The state-invariant query. Action-level names are NOT part of
            // it: their `j+1` half would be unconstrained here (the step's
            // transition is not asserted for this query), and a free `s_{j+1}`
            // satisfies any negated action invariant – a counterexample the
            // specification cannot produce. They get their own query below,
            // with the transition asserted.
            let state_invs: Vec<(String, KeraRef)> = self
                .invs
                .iter()
                .filter(|(n, _)| !self.action_invariant_names.contains(n))
                .map(|(n, t)| (n.clone(), Rc::clone(t)))
                .collect();
            let mut negated = Vec::with_capacity(state_invs.len());
            for (name, inv) in &state_invs {
                let t = self
                    .encode_invariant_at(name, inv, j, tm)
                    .map_err(|e| named(name, &e))?;
                negated.push(tm.mk_not(t));
            }
            // Encoding this depth's invariant can itself introduce facts –
            // a `CHOOSE x : x \\notin S` mints its non-membership here –
            // so drain again, before the query is asked rather than at the
            // next depth: one depth late is a different formula.
            let sides = self.encoder.side_constraints().to_vec();
            if side_sent < sides.len() {
                solver.assert(tm.mk_and(sides[side_sent..].to_vec()), tm);
                side_sent = sides.len();
            }
            times.lap(&format!("step {j}: encode invariants"));
            // The frame containment obligation (issue #20, step 6), behind
            // `--paranoid`: with the transition into this step asserted,
            // ask whether any member of a framed variable can lie outside
            // the universe the analysis derived. The fixpoint argument says
            // no; this asks the solver to agree, and fails closed when it
            // will not – a `\A x \in v` instantiated over a universe that
            // misses a member would skip it, which is the unsound
            // direction.
            if self.paranoid {
                self.probe_frames(&mut solver, j, tm)?;
            }

            if !negated.is_empty() {
                // One depth's search, as a loop when the pass assumes
                // fairness (issue #47): a candidate lasso whose concrete
                // cycle breaks an assumption is ruled out and the same query
                // is asked again, until a fair one is found or none remains.
                let mut examined = 0usize;
                let violated = if negated.len() == 1 {
                    negated[0]
                } else {
                    tm.mk_or(negated)
                };
                'candidate: loop {
                    solver.push();
                    solver.assert(violated, tm);
                    for c in &self.blocked {
                        solver.assert(*c, tm);
                    }
                    // The unfair lassoes ruled out at **this** depth (a clause
                    // speaks about this depth's positions only).
                    for (d, b) in &self.lasso_blocks {
                        if *d == j {
                            solver.assert(*b, tm);
                        }
                    }
                    // `NIXIE_TLA_DUMP_QUERY=<dir>`: every depth's query as a
                    // standalone SMT-LIB file – the assertions, with their free
                    // variables declared – so a surprising answer can be replayed
                    // in the `nixie` CLI and attached to a solver report.
                    // Written *before* the check: a query that does not come
                    // back is the one most worth having.
                    if let Ok(dir) = std::env::var("NIXIE_TLA_DUMP_QUERY") {
                        let mut roots = assumed.clone();
                        roots.push(init);
                        for i in 0..j {
                            roots.push(transitions[i as usize]);
                        }
                        for c in self.encoder.side_constraints().to_vec() {
                            roots.push(c);
                        }
                        roots.push(violated);
                        dump_query(&format!("{dir}/d{depth}_j{j}.smt2"), &roots, tm);
                    }
                    let answer = solver.check(tm);
                    times.lap(&format!("step {j}: invariant query -> {answer:?}"));
                    if answer != SolverResult::Sat {
                        // Pop before any early return: an abandoned scope would leak
                        // its assertions into the *next* `check` call on this `Bmc`
                        // (the `--max-error` loop reuses it), answering a different
                        // question than the one asked.
                        solver.pop();
                    }
                    match answer {
                        SolverResult::Sat => {
                            // A `Sat` answer is a counterexample **candidate**. It is
                            // only a counterexample once it has been read back as
                            // TLA+ values and replayed by `nixie-tla`'s evaluator –
                            // the independent implementation of TLA+ that
                            // `bench/tla_eval` checks against TLC. Until both succeed
                            // the honest verdict is [`Outcome::Unknown`], never
                            // [`Outcome::Violation`]: exit 12 is what users and tools
                            // act on, and an undecodable or non-replaying trace is
                            // not evidence of a violation. It is evidence that the
                            // pipeline disagrees with itself somewhere – lowering,
                            // encoding or the solver – and every such disagreement
                            // stays visible in [`Bmc::verification`] so it gets
                            // chased rather than explained away.
                            //
                            // The model is read before the pop; the trace extraction
                            // walks it, and a popped scope's model is not one to
                            // read.
                            let (trace, verdict) = match solver.model() {
                                None => (
                                    None,
                                    Verification::NotDecoded(
                                        "the solver produced no model".to_string(),
                                    ),
                                ),
                                Some(model) => match self.extract(model, j, tm) {
                                    Err(why) => (None, Verification::NotDecoded(why)),
                                    Ok(t) => match self.replay(&t) {
                                        Err(why) => (Some(t), Verification::NotReplayed(why)),
                                        Ok(()) => (Some(t), Verification::Replayed),
                                    },
                                },
                            };
                            solver.pop();
                            // Fairness (issue #47): a lasso is a behaviour of the
                            // specification only if it satisfies every assumption
                            // stated. Each is examined on the concrete cycle:
                            // `taken` by the evaluator on every cycle step, and
                            // `ENABLED` by the solver on every cycle state. An
                            // unfair lasso is ruled out and the search resumes at
                            // this depth; one that cannot be examined is `Unknown`,
                            // never reported and never dismissed.
                            if let Some(t) = &trace
                                && !self.fairness.is_empty()
                            {
                                examined += 1;
                                match self.fairness_of(t, j, tm) {
                                    Ok(crate::fairness::Verdict::Satisfied) => {}
                                    Ok(crate::fairness::Verdict::Violated { by, why }) => {
                                        if std::env::var_os("NIXIE_TLA_DEBUG_FAIRNESS").is_some() {
                                            eprintln!(
                                                "[fairness] candidate {examined} at depth {j} is unfair: {why}"
                                            );
                                        }
                                        match self.block_unfair_lasso(t, j, &by, tm) {
                                            Ok(()) => continue 'candidate,
                                            Err(could_not) => {
                                                return Ok(Outcome::Unknown(format!(
                                                    "a lasso violating the property is unfair ({why}) \
                                                 and could not be ruled out, so the search cannot go \
                                                 on: {could_not}"
                                                )));
                                            }
                                        }
                                    }
                                    Err(why) => return Ok(Outcome::Unknown(why)),
                                }
                            }
                            self.counterexample = trace;
                            self.verification = Some(verdict.clone());
                            // A search that ran with dropped assumptions is a search
                            // over a **superset** of the intended states. A `Sat`
                            // there may be an artefact of exactly the widening, so it
                            // is `Unknown` and says why – the count is what a caller
                            // needs in order to decide whether to trust it.
                            if self.dropped_assumptions > 0 {
                                return Ok(Outcome::Unknown(format!(
                                    "a counterexample was found, but {} assumption(s) \
                             could not be encoded, so the search ran over more \
                             states than the specification allows and the trace \
                             may be an artefact",
                                    self.dropped_assumptions
                                )));
                            }
                            return match &verdict {
                                Verification::Replayed => Ok(Outcome::Violation { step: j }),
                                Verification::NotDecoded(why) => Ok(Outcome::Unknown(format!(
                                    "a counterexample was found but could not be read \
                             back as TLA+ values: {why}"
                                ))),
                                Verification::NotReplayed(why) => Ok(Outcome::Unknown(format!(
                                    "a counterexample was read back but does not replay \
                             – the encoding and the evaluator disagree: {why}{}",
                                    if self.encoder.has_unknown_powers() {
                                        "; note: a `^` with a symbolic exponent is exact up to \
                                         16 here and an unknown constant beyond, which the \
                                         replay evaluates truly – a violation resting on such \
                                         a power is undecided"
                                    } else {
                                        ""
                                    }
                                ))),
                            };
                        }
                        SolverResult::Unsat => {}
                        SolverResult::Unknown => {
                            return Ok(Outcome::Unknown(format!(
                                "the solver could not decide the {j}-step query"
                            )));
                        }
                    }
                    // `Sat` returned above; `Unsat` is this depth's answer, and
                    // the next depth is asked.
                    break 'candidate;
                } // 'candidate
            } // state-invariant query

            // ======== the inductive step, at this depth (issue #156) ========
            //
            // The base case of k-induction is the sweep itself: every state
            // up to here satisfies the invariants. The step asks whether `k`
            // transitions out of **any** state that satisfies them end in
            // one that does not, over pairwise distinct states. `Unsat`
            // with the base case is a proof for every reachable state: a
            // shortest counterexample path is simple, and if it is longer
            // than `k`, its last `k + 1` states are such a path (Sheeran,
            // Singh, Stålmarck, FMCAD 2000). A refuted or undecided step
            // costs one query and the sweep goes on; a proof ends the
            // sweep here, with the bound's remaining transitions asserted
            // for the length question below.
            if self.induction_eligible()
                && j >= 1
                && j <= self.induction_k_max
                && !self.induction_gave_up
            {
                match self.induction_step(j, &transitions, tm)? {
                    InductionStep::Holds(_) => {
                        times.lap(&format!("step {j}: inductive step holds"));
                        self.induction = Some(j);
                        for later in (j + 1)..=depth {
                            solver.assert(transitions[(later - 1) as usize], tm);
                            self.assert_state_constraints_at(&mut solver, later, tm)?;
                        }
                        let sides = self.encoder.side_constraints().to_vec();
                        if side_sent < sides.len() {
                            solver.assert(tm.mk_and(sides[side_sent..].to_vec()), tm);
                        }
                        break;
                    }
                    InductionStep::Refuted(_) => {
                        times.lap(&format!("step {j}: inductive step refuted"))
                    }
                    InductionStep::Undecided(_) => {
                        times.lap(&format!("step {j}: inductive step undecided"));
                        self.induction_gave_up = true;
                    }
                }
            }

            // ======== the action-invariant query, at this step ========
            //
            // Over the executed pair `(s_j, s_{j+1})`: the transition is
            // asserted, so the invariant's primed half reads a state that
            // really follows – no free `s_{j+1}` can satisfy its negation.
            if !self.action_invariant_names.is_empty() {
                // The step's own transition, asserted persistently for the
                // rest of the unrolling (it is a fact about step j+1's
                // reachability, not about this query).
                if j < transitions.len() as u32 {
                    solver.assert(transitions[j as usize], tm);
                }
                let action_invs: Vec<&(String, KeraRef)> = self
                    .invs
                    .iter()
                    .filter(|(n, _)| self.action_invariant_names.contains(n))
                    .collect();
                let mut negated = Vec::with_capacity(action_invs.len());
                for (name, inv) in &action_invs {
                    let t = self
                        .encoder
                        .encode_at(inv, j, tm)
                        .map_err(|e| named(name, &e))?;
                    negated.push(tm.mk_not(t));
                }
                let violated = if negated.len() == 1 {
                    negated[0]
                } else {
                    tm.mk_or(negated)
                };
                solver.push();
                solver.assert(violated, tm);
                for c in &self.blocked {
                    solver.assert(*c, tm);
                }
                let answer = solver.check(tm);
                if answer != SolverResult::Sat {
                    solver.pop();
                }
                match answer {
                    SolverResult::Sat => {
                        // The same read-back-and-replay gate as a state
                        // violation: the trace has `j + 2` states, and the
                        // action invariants replay over its last pair.
                        let (trace, verdict) = match solver.model() {
                            None => (
                                None,
                                Verification::NotDecoded(
                                    "the solver produced no model".to_string(),
                                ),
                            ),
                            Some(model) => match self.extract(model, j.saturating_add(1), tm) {
                                Err(why) => (None, Verification::NotDecoded(why)),
                                Ok(t) => match self.replay(&t) {
                                    Err(why) => (Some(t), Verification::NotReplayed(why)),
                                    Ok(()) => (Some(t), Verification::Replayed),
                                },
                            },
                        };
                        solver.pop();
                        self.counterexample = trace;
                        self.verification = Some(verdict.clone());
                        if self.dropped_assumptions > 0 {
                            return Ok(Outcome::Unknown(format!(
                                "a counterexample was found, but {} assumption(s) \
                                 could not be encoded, so the search ran over more \
                                 states than the specification allows and the trace \
                                 may be an artefact",
                                self.dropped_assumptions
                            )));
                        }
                        return match &verdict {
                            Verification::Replayed => Ok(Outcome::Violation {
                                step: j.saturating_add(1),
                            }),
                            Verification::NotDecoded(why) => Ok(Outcome::Unknown(format!(
                                "a counterexample was found but could not be read \
                                 back as TLA+ values: {why}"
                            ))),
                            Verification::NotReplayed(why) => Ok(Outcome::Unknown(format!(
                                "a counterexample was read back but does not replay \
                                 – the encoding and the evaluator disagree: {why}"
                            ))),
                        };
                    }
                    SolverResult::Unsat => {}
                    SolverResult::Unknown => {
                        return Ok(Outcome::Unknown(format!(
                            "the solver could not decide the {j}-step action-invariant query"
                        )));
                    }
                }
            }
        }

        // ======== the deadlock question, as a post-pass ========
        //
        // Asked per step, but **after** the whole invariant sweep. Apalache
        // interleaves the two per step (their `SeqModelChecker`), and the
        // difference in *reporting order* is documented here deliberately:
        // running the deadlock probes between the invariant queries perturbs
        // the CDCL trajectory (clauses learned in a probe scope are popped,
        // but the activity state legitimately persists), and on exactly the
        // expensive specifications that trajectory decides whether the
        // model-refutation loop converges at all – the PlusCal two-array
        // corpus pin answered `Unknown` at depth 8 with interleaving and
        // checks clean without. Verdict identity for the invariants is the
        // acceptance criterion, so the deadlock queries run against an
        // unmodified invariant trajectory, at the cost of a violation at
        // depth 5 outranking a deadlock at depth 2 in the report. The scan
        // itself still runs at every step `j < depth`: the bound's last
        // state has no encoded successor, and "no transition leaves the last
        // state of the unrolling" is a statement about the *bound*, not the
        // specification.
        self.after_the_sweep(depth, Some((init, transitions, solver)), &assumed, tm)
    }

    /// The module's assumptions encoded once, on the specification's own
    /// terms: the terms every check of the run asserts, and
    /// [`Outcome::AssumptionsUnsatisfiable`] when the assumptions alone have
    /// no model.
    ///
    /// # Errors
    ///
    /// Never: an assumption with no encoding is dropped and counted
    /// ([`Bmc::dropped_assumptions`]), which weakens the search.
    fn assumed(
        &mut self,
        tm: &mut TermManager,
    ) -> core::result::Result<(Vec<TermId>, Option<Outcome>), SetupError> {
        let mut assumed = Vec::new();
        let mut dropped_now = self.dropped_setup;
        for a in &self.assumptions {
            match self.encoder.encode_at(a, 0, tm) {
                Ok(t) => assumed.push(t),
                // An assumption with no encoding is dropped, not approximated.
                // Dropping one only *weakens* what is assumed, so the search
                // explores a superset of the intended states: it can produce a
                // spurious counterexample, never hide a real one – which is
                // why a later `Sat` under drops is reported `Unknown`.
                Err(e) => {
                    if std::env::var_os("NIXIE_TLA_DEBUG_DROPS").is_some() {
                        eprintln!("[dropped assumption] {e}");
                    }
                    dropped_now += 1;
                }
            }
        }
        // Recomputed from `dropped_setup` every call, so a caller that checks
        // repeatedly (the `--max-error` loop) does not count one dropped
        // assumption per query.
        self.dropped_assumptions = dropped_now;
        // For the concrete `ENABLED` queries a fairness check makes (issue
        // #47): the same constants, asserted afresh.
        self.assumed = assumed.clone();

        let mut unsatisfiable = None;
        // The assumptions on their own decide whether the specification has
        // any behaviours. A contradictory assumption set makes every deeper
        // query `Unsat` – indistinguishable from a passing specification –
        // so it is answered here, once, by name. `Sat` and `Unknown` both
        // fall through: an assumption set the solver cannot decide is not
        // evidence of emptiness.
        if !assumed.is_empty() {
            let mut probe = self.new_solver();
            if let Some(limit) = self.conflict_limit {
                probe.set_conflict_limit(limit);
            }
            for a in &assumed {
                probe.assert(*a, tm);
            }
            for c in self.encoder.side_constraints().to_vec() {
                probe.assert(c, tm);
            }
            if probe.check(tm) == SolverResult::Unsat {
                unsatisfiable = Some(Outcome::AssumptionsUnsatisfiable);
            }
        }

        Ok((assumed, unsatisfiable))
    }

    /// The sweep over the slice (issue #157).
    ///
    /// The slice is encoded by a **twin** of the encoder into a **twin**
    /// term manager: nothing the twin creates reaches the specification's
    /// own terms, whose order a later search reads (`mis.tla`'s two-step
    /// inductive query took 234 s on terms the slice's encoding had
    /// shifted, 18 s on the specification's own). A `Sat` of the twin is a
    /// candidate: its cone's values are read from the twin's model and put
    /// to the specification, on the specification's own terms, as pinned
    /// equations beside the depth's question. `Sat` there is a
    /// counterexample of the specification, read back as any other; nothing
    /// else is – and neither is an undecided query over the slice.
    fn check_on_the_slice(
        &mut self,
        depth: u32,
        slice: &nixie_tla::slice::Slice,
        twin_tm: &mut TermManager,
        tm: &mut TermManager,
    ) -> core::result::Result<Sliced, SetupError> {
        self.induction = None;
        self.induction_gave_up = false;
        let mut times = Times::start();
        let main_assumed = self.assumed.clone();
        let mut parked = Some({
            let mut twin = self.twin_encoder(twin_tm);
            core::mem::swap(&mut self.encoder, &mut twin);
            twin
        });
        let swept = self.sweep_the_twin(depth, slice, twin_tm, &mut times);
        // The specification's encoder and its own assumption terms come
        // back, whatever became of the sweep.
        self.park_back(&mut parked);
        self.assumed = main_assumed;
        let (j, pins) = match swept? {
            OnTheTwin::Candidate { step, pins } => (step, pins),
            OnTheTwin::Clean => return Ok(Sliced::Clean),
            OnTheTwin::Doubt => return Ok(Sliced::Doubt),
        };
        let assumed = self.assumed.clone();
        let (mut full, _) = self.unrolled(j, &assumed, tm)?;
        // The cone's values, as equations on the specification's own terms.
        let mut eqs = Vec::with_capacity(pins.len());
        for (name, at, value) in &pins {
            if let Some(t) = self.encoder.var_at(name, *at)
                && let Some(sort) = tm.get(t).map(|x| x.sort)
                && let Some(lit) = crate::trace::encode_value(value, sort, tm)
            {
                eqs.push(tm.mk_eq(t, lit));
            }
        }
        // The depth's question, on the specification's own terms.
        let mut negated = Vec::with_capacity(self.invs.len());
        let state_invs: Vec<(String, KeraRef)> = self
            .invs
            .iter()
            .filter(|(n, _)| !self.action_invariant_names.contains(n))
            .cloned()
            .collect();
        for (name, inv) in &state_invs {
            let t = self
                .encode_invariant_at(name, inv, j, tm)
                .map_err(|e| SetupError::Encode {
                    name: name.clone(),
                    why: e.to_string(),
                })?;
            negated.push(tm.mk_not(t));
        }
        let violated = if negated.len() == 1 {
            negated[0]
        } else {
            tm.mk_or(negated)
        };
        let sides = self.encoder.side_constraints().to_vec();
        if !sides.is_empty() {
            full.assert(tm.mk_and(sides), tm);
        }
        full.push();
        for p in &eqs {
            full.assert(*p, tm);
        }
        full.assert(violated, tm);
        for c in &self.blocked {
            full.assert(*c, tm);
        }
        let answer = full.check(tm);
        if answer != SolverResult::Sat {
            full.pop();
            return Ok(Sliced::Doubt);
        }
        let (trace, verdict) = self.read_back(full.model(), j, tm);
        full.pop();
        self.counterexample = trace;
        self.verification = Some(verdict.clone());
        Ok(Sliced::Answered(self.outcome_of(&verdict, j)?))
    }

    /// The invariant sweep, on the twin's terms.
    fn sweep_the_twin(
        &mut self,
        depth: u32,
        slice: &nixie_tla::slice::Slice,
        tm: &mut TermManager,
        times: &mut Times,
    ) -> core::result::Result<OnTheTwin, SetupError> {
        let named = |name: &str, e: &EncodeError| SetupError::Encode {
            name: name.to_string(),
            why: e.to_string(),
        };
        // The assumptions, on the twin's terms: the inductive step asserts
        // `self.assumed`, which must speak the twin's language while it runs.
        let mut assumed = Vec::new();
        for a in &self.assumptions {
            if let Ok(t) = self.encoder.encode_at(a, 0, tm) {
                assumed.push(t);
            }
        }
        self.assumed = assumed.clone();
        let init = self
            .encoder
            .encode_at(&slice.init, 0, tm)
            .map_err(|e| named("Init", &e))?;
        times.lap("encode Init (the slice)");
        let mut transitions: Vec<TermId> = Vec::new();
        for i in 0..depth {
            let t = self
                .encoder
                .encode_at(&slice.next, i, tm)
                .map_err(|e| named("Next", &e))?;
            transitions.push(t);
        }
        times.lap(&format!("encode Next x{depth} (the slice)"));

        let mut solver = self.new_solver();
        if let Some(limit) = self.conflict_limit {
            solver.set_conflict_limit(limit);
        }
        for a in &assumed {
            solver.assert(*a, tm);
        }
        solver.assert(init, tm);
        let mut side_sent = 0usize;
        let sides = self.encoder.side_constraints().to_vec();
        if !sides.is_empty() {
            solver.assert(tm.mk_and(sides), tm);
            side_sent = self.encoder.side_constraints().len();
        }
        for j in 0..=depth {
            if j > 0 {
                solver.assert(transitions[(j - 1) as usize], tm);
            }
            for c in &self.state_constraints {
                let t = self
                    .encoder
                    .encode_at(c, j, tm)
                    .map_err(|e| named("CONSTRAINT", &e))?;
                solver.assert(t, tm);
            }
            for c in &self.action_constraints {
                let t = self
                    .encoder
                    .encode_at(c, j.saturating_sub(1), tm)
                    .map_err(|e| named("ACTION_CONSTRAINT", &e))?;
                solver.assert(t, tm);
            }
            let sides = self.encoder.side_constraints().to_vec();
            if side_sent < sides.len() {
                solver.assert(tm.mk_and(sides[side_sent..].to_vec()), tm);
                side_sent = sides.len();
            }
            times.lap(&format!("step {j}: transitions, constraints (the slice)"));
            let mut negated = Vec::with_capacity(self.invs.len());
            let state_invs: Vec<(String, KeraRef)> = self
                .invs
                .iter()
                .filter(|(n, _)| !self.action_invariant_names.contains(n))
                .cloned()
                .collect();
            for (name, inv) in &state_invs {
                let t = self
                    .encode_invariant_at(name, inv, j, tm)
                    .map_err(|e| named(name, &e))?;
                negated.push(tm.mk_not(t));
            }
            let sides = self.encoder.side_constraints().to_vec();
            if side_sent < sides.len() {
                solver.assert(tm.mk_and(sides[side_sent..].to_vec()), tm);
                side_sent = sides.len();
            }
            times.lap(&format!("step {j}: encode invariants (the slice)"));
            let violated = if negated.len() == 1 {
                negated[0]
            } else {
                tm.mk_or(negated)
            };
            solver.push();
            solver.assert(violated, tm);
            if let Ok(dir) = std::env::var("NIXIE_TLA_DUMP_QUERY") {
                let mut roots = assumed.clone();
                roots.push(init);
                for i in 0..j {
                    roots.push(transitions[i as usize]);
                }
                roots.extend(self.encoder.side_constraints().to_vec());
                roots.push(violated);
                dump_query(&format!("{dir}/slice_d{depth}_j{j}.smt2"), &roots, tm);
            }
            let answer = solver.check(tm);
            times.lap(&format!(
                "step {j}: invariant query -> {answer:?} (the slice)"
            ));
            if answer != SolverResult::Sat {
                solver.pop();
            }
            match answer {
                // A candidate: the cone's values, read before the pop.
                SolverResult::Sat => {
                    let pins = solver
                        .model()
                        .map(|model| self.slice_values(model, slice, j, tm))
                        .unwrap_or_default();
                    solver.pop();
                    return Ok(OnTheTwin::Candidate { step: j, pins });
                }
                SolverResult::Unsat => {}
                // Not the specification's indecision: the caller decides.
                SolverResult::Unknown => return Ok(OnTheTwin::Doubt),
            }
            // The inductive step, on the slice's own terms: a proof over
            // the slice is a proof for the specification (see
            // `induction_step`).
            if self.induction_eligible()
                && j >= 1
                && j <= self.induction_k_max
                && !self.induction_gave_up
            {
                match self.induction_step(j, &transitions, tm)? {
                    InductionStep::Holds(_) => {
                        times.lap(&format!("step {j}: inductive step holds (the slice)"));
                        self.induction = Some(j);
                        break;
                    }
                    InductionStep::Refuted(_) => {
                        times.lap(&format!("step {j}: inductive step refuted (the slice)"))
                    }
                    InductionStep::Undecided(_) => {
                        times.lap(&format!("step {j}: inductive step undecided (the slice)"));
                        self.induction_gave_up = true;
                    }
                }
            }
        }
        Ok(OnTheTwin::Clean)
    }

    /// The cone's state variables and their values in a model of the slice:
    /// `(name, step, value)` for every one the query gave a value.
    fn slice_values(
        &mut self,
        model: &nixie_solver::Model,
        slice: &nixie_tla::slice::Slice,
        j: u32,
        tm: &mut TermManager,
    ) -> Vec<(String, u32, nixie_tla::Value)> {
        let mut pins = Vec::new();
        for name in &slice.kept {
            if !self.encoder.is_state(name) {
                continue;
            }
            for step in 0..=j {
                let Some(t) = self.encoder.var_at(name, step) else {
                    continue;
                };
                let d = self.encoder.domain_at(name, step);
                if let Ok(value) = crate::trace::decode(t, d, model, tm) {
                    pins.push((name.clone(), step, value));
                }
            }
        }
        pins
    }

    /// A candidate's model, read back as a trace and replayed.
    fn read_back(
        &mut self,
        model: Option<&nixie_solver::Model>,
        j: u32,
        tm: &mut TermManager,
    ) -> (Option<Trace>, Verification) {
        match model {
            None => (
                None,
                Verification::NotDecoded("the solver produced no model".to_string()),
            ),
            Some(model) => match self.extract(model, j, tm) {
                Err(why) => (None, Verification::NotDecoded(why)),
                Ok(t) => match self.replay(&t) {
                    Err(why) => (Some(t), Verification::NotReplayed(why)),
                    Ok(()) => (Some(t), Verification::Replayed),
                },
            },
        }
    }

    /// The verdict of a read-back candidate, by what the replay said.
    fn outcome_of(
        &self,
        verdict: &Verification,
        j: u32,
    ) -> core::result::Result<Outcome, SetupError> {
        if self.dropped_assumptions > 0 {
            return Ok(Outcome::Unknown(format!(
                "a counterexample was found, but {} assumption(s) could not be encoded, \
                 so the search ran over more states than the specification allows and the \
                 trace may be an artefact",
                self.dropped_assumptions
            )));
        }
        Ok(match verdict {
            Verification::Replayed => Outcome::Violation { step: j },
            Verification::NotDecoded(why) => Outcome::Unknown(format!(
                "a counterexample was found but could not be read back as TLA+ values: {why}"
            )),
            Verification::NotReplayed(why) => Outcome::Unknown(format!(
                "a counterexample was read back but does not replay – the encoding and \
                 the evaluator disagree: {why}{}",
                if self.encoder.has_unknown_powers() {
                    "; note: a `^` with a symbolic exponent is exact up to 16 here and an \
                     unknown constant beyond, which the replay evaluates truly – a violation \
                     resting on such a power is undecided"
                } else {
                    ""
                }
            )),
        })
    }

    /// An encoder with the specification's declarations, for another term
    /// manager (issue #157): the slice is encoded into a manager of its own,
    /// so that no term it creates shifts the order of the specification's
    /// own – an order the solver's search reads.
    fn twin_encoder(&self, tm: &mut TermManager) -> crate::encode::Encoder {
        let mut encoder =
            crate::encode::Encoder::new().with_set_encoding(crate::encode::SetEncoding::Native);
        for (name, is_state, ty) in &self.declarations.names {
            let Ok(sort) = sort_of(ty, tm) else {
                continue;
            };
            if *is_state {
                encoder.declare_state(name.clone(), sort);
            } else {
                encoder.declare(name.clone(), sort);
            }
        }
        encoder.set_frames(self.declarations.frames.clone());
        for (node, ty) in &self.declarations.nodes {
            if let Ok(sort) = sort_of(ty, tm) {
                encoder.declare_node_sort(node, sort);
            }
        }
        encoder
    }

    /// Put the specification's encoder back, and let the slice's twin go.
    fn park_back(&mut self, parked: &mut Option<crate::encode::Encoder>) {
        if let Some(mut main) = parked.take() {
            core::mem::swap(&mut self.encoder, &mut main);
        }
    }

    /// Whether the invariant sweep may search the slice in this check:
    /// plain state invariants only, on a first query (a `--max-error`
    /// search rules traces out with clauses over the unrolling's positions,
    /// and a trace is read from the specification), and no frame probe (the
    /// probe asks about variables the slice does not carry).
    fn slice_for_check(&self) -> bool {
        self.sliced.is_some()
            && self.action_invariant_names.is_empty()
            && self.trace_params.is_empty()
            && self.lasso.is_none()
            && self.blocked.is_empty()
            && !self.paranoid
    }

    /// A solver with everything the specification says about its first
    /// `through` transitions asserted at the base scope: the assumptions,
    /// `Init`, the transitions, the `.cfg` constraints at every state of the
    /// prefix and the encoder's definitional facts. With the transitions'
    /// terms, for the caller to assert the later ones.
    fn unrolled(
        &mut self,
        through: u32,
        assumed: &[TermId],
        tm: &mut TermManager,
    ) -> core::result::Result<(Solver, Vec<TermId>), SetupError> {
        let named = |name: &str, e: &EncodeError| SetupError::Encode {
            name: name.to_string(),
            why: e.to_string(),
        };
        let mut solver = self.new_solver();
        if let Some(limit) = self.conflict_limit {
            solver.set_conflict_limit(limit);
        }
        for a in assumed {
            solver.assert(*a, tm);
        }
        let sent = self.encoder.side_constraints().len();
        let init = self
            .encoder
            .encode_at(&self.init, 0, tm)
            .map_err(|e| named("Init", &e))?;
        solver.assert(init, tm);
        let mut transitions = Vec::with_capacity(through as usize);
        for i in 0..through {
            let t = self
                .encoder
                .encode_at(&self.next, i, tm)
                .map_err(|e| named("Next", &e))?;
            solver.assert(t, tm);
            transitions.push(t);
        }
        // The constraints of every state of the prefix, as the sweep asserts
        // them step by step: a `CONSTRAINT` in `0..=through`, an
        // `ACTION_CONSTRAINT` over each step.
        for c in self.state_constraints.clone() {
            for step in 0..=through {
                let t = self
                    .encoder
                    .encode_at(&c, step, tm)
                    .map_err(|e| named("CONSTRAINT", &e))?;
                solver.assert(t, tm);
            }
        }
        for c in self.action_constraints.clone() {
            for step in 0..through {
                let t = self
                    .encoder
                    .encode_at(&c, step, tm)
                    .map_err(|e| named("ACTION_CONSTRAINT", &e))?;
                solver.assert(t, tm);
            }
        }
        // What the encodes above defined, in one conjunction.
        let sides = self.encoder.side_constraints().to_vec();
        if sides.len() > sent {
            solver.assert(tm.mk_and(sides[sent..].to_vec()), tm);
        }
        Ok((solver, transitions))
    }

    /// Whether the last deadlock search found no initial state.
    #[must_use]
    pub fn init_is_empty(&self) -> bool {
        self.empty_init
    }

    /// Turn the frame containment probes on (`--paranoid`).
    pub fn set_paranoid(&mut self, on: bool) {
        self.paranoid = on;
    }

    /// The `k` at which the last check's inductive step held (issue #156):
    /// the state invariants hold of every reachable state, and no counterexample
    /// of any length exists. `None` when the sweep unrolled to the bound
    /// without a proof – the usual case, and the only one before.
    #[must_use]
    pub fn induction_proof(&self) -> Option<u32> {
        self.induction
    }

    /// The largest `k` the inductive step is asked for (a test seam).
    pub fn set_induction_k_max(&mut self, k: u32) {
        self.induction_k_max = k;
    }

    /// Whether the inductive step may be asked: plain state invariants only
    /// (an action invariant is a property of a step pair, a trace invariant
    /// of the history, and a lasso of a loop – none has a k-induction
    /// argument here), a first query (a `--max-error` search rules traces
    /// out with clauses about the unrolling's own positions, which the step
    /// query's states share), and no dropped assumption (the step would be
    /// asked over more constants than the specification allows, which is
    /// sound for a proof and nothing the honesty of a run wants to lean on).
    fn induction_eligible(&self) -> bool {
        self.action_invariant_names.is_empty()
            && self.trace_params.is_empty()
            && self.lasso.is_none()
            && self.blocked.is_empty()
            && self.dropped_assumptions == 0
            && !self.invs.is_empty()
            && !self.state_vars.is_empty()
    }

    /// The inductive step of `invs` alone, at `k = 1`, under the smaller
    /// budget of an induction asked beside an explicit search
    /// (4,000 conflicts and five seconds): one
    /// transition out of any state that satisfies the invariants and the
    /// constraints, ending in a violation. The base case is not asked: a
    /// search that has checked the initial states itself has it.
    ///
    /// # Errors
    ///
    /// A `Next`, a constraint or an invariant that does not encode.
    pub fn induction_step_of(
        &mut self,
        invs: &[(String, KeraRef)],
        tm: &mut TermManager,
    ) -> core::result::Result<Asked, SetupError> {
        let declined = |why: String| Asked {
            answer: Induction::Declined(why),
            step: None,
        };
        if let Some(why) = self.induction_unelective() {
            return Ok(declined(why));
        }
        let (_, unsatisfiable) = self.assumed(tm)?;
        if unsatisfiable.is_some() {
            return Ok(declined(
                "the assumptions on their own are inconsistent, so nothing is proved of a \
                 state"
                    .to_string(),
            ));
        }
        if self.dropped_assumptions != 0 {
            return Ok(declined(format!(
                "{} assumption(s) could not be encoded",
                self.dropped_assumptions
            )));
        }
        let kept = std::mem::replace(&mut self.invs, invs.to_vec());
        let out = self.ask_induction(tm);
        self.invs = kept;
        out
    }

    /// Why the inductive step is not asked of this specification, when it
    /// is not.
    fn induction_unelective(&self) -> Option<String> {
        if !self.action_invariant_names.is_empty() {
            return Some(
                "an action invariant is checked, and the step is asked for state invariants \
                 alone"
                    .to_string(),
            );
        }
        if !self.trace_params.is_empty() {
            return Some("a trace invariant is checked".to_string());
        }
        if self.lasso.is_some() {
            return Some("a temporal property is encoded as a lasso".to_string());
        }
        if !self.blocked.is_empty() {
            return Some("traces are blocked by a `--max-error` search".to_string());
        }
        if self.dropped_assumptions != 0 {
            return Some(format!(
                "{} assumption(s) could not be encoded",
                self.dropped_assumptions
            ));
        }
        if self.invs.is_empty() || self.state_vars.is_empty() {
            return Some("there is no state invariant to ask of".to_string());
        }
        None
    }

    /// The inductive step of `self.invs` at `k = 1`, under the budget of an
    /// induction asked beside an explicit search.
    fn ask_induction(&mut self, tm: &mut TermManager) -> core::result::Result<Asked, SetupError> {
        let named = |name: &str, e: &EncodeError| SetupError::Encode {
            name: name.to_string(),
            why: e.to_string(),
        };
        let transition = self
            .encoder
            .encode_at(&self.next, 0, tm)
            .map_err(|e| named("Next", &e))?;
        let (step, answer) = match self.induction_step_budgeted(1, &[transition], tm, true)? {
            InductionStep::Holds(c) => (
                Query {
                    answer: Answer::Unsat,
                    conflicts: c,
                },
                Induction::Holds,
            ),
            InductionStep::Refuted(c) => (
                Query {
                    answer: Answer::Sat,
                    conflicts: c,
                },
                Induction::Refuted,
            ),
            InductionStep::Undecided(c) => (
                Query {
                    answer: Answer::Unknown,
                    conflicts: c,
                },
                Induction::Undecided,
            ),
        };
        Ok(Asked {
            answer,
            step: Some(step),
        })
    }

    /// The state invariants as they were lowered for the solver, by name.
    #[must_use]
    pub fn invariants(&self) -> &[(String, KeraRef)] {
        &self.invs
    }

    /// The `CONSTRAINT`s of state `step`, on `solver`.
    fn assert_state_constraints_at(
        &mut self,
        solver: &mut Solver,
        step: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<(), SetupError> {
        for c in &self.state_constraints.clone() {
            let t = self
                .encoder
                .encode_at(c, step, tm)
                .map_err(|e| SetupError::Encode {
                    name: "CONSTRAINT".to_string(),
                    why: e.to_string(),
                })?;
            solver.assert(t, tm);
        }
        Ok(())
    }

    /// The inductive step of k-induction with simple paths: `k` transitions
    /// out of an arbitrary state, every one of the first `k` states
    /// satisfying the invariants and the constraints, the states pairwise
    /// distinct, and the last violating them. The terms are the sweep's own
    /// (`x@i` for each state), the solver a fresh one: no `Init`, nothing
    /// of the reachability the sweep has established. Under the step budget
    /// ([`INDUCTION_STEP_BUDGET`], [`INDUCTION_STEP_TIME`]), so an undecided
    /// answer is cheap.
    #[allow(clippy::too_many_arguments)]
    fn induction_step(
        &mut self,
        k: u32,
        transitions: &[TermId],
        tm: &mut TermManager,
    ) -> core::result::Result<InductionStep, SetupError> {
        self.induction_step_budgeted(k, transitions, tm, false)
    }

    /// [`Self::induction_step`] under the sweep's budget, or the smaller one
    /// of an induction asked beside a search.
    fn induction_step_budgeted(
        &mut self,
        k: u32,
        transitions: &[TermId],
        tm: &mut TermManager,
        beside_search: bool,
    ) -> core::result::Result<InductionStep, SetupError> {
        let named = |name: &str, e: &EncodeError| SetupError::Encode {
            name: name.to_string(),
            why: e.to_string(),
        };
        let mut solver = self.new_solver();
        solver.set_conflict_limit(self.step_budget(beside_search));
        solver.set_timeout(self.step_time(beside_search));
        // Every assertion, kept for a dump (`NIXIE_TLA_DUMP_QUERY`).
        let mut roots = self.assumed.clone();
        for a in &roots {
            solver.assert(*a, tm);
        }
        for i in 0..=k {
            if i < k {
                let t = transitions[i as usize];
                solver.assert(t, tm);
                roots.push(t);
            }
            for c in self.state_constraints.clone() {
                let t = self
                    .encoder
                    .encode_at(&c, i, tm)
                    .map_err(|e| named("CONSTRAINT", &e))?;
                solver.assert(t, tm);
                roots.push(t);
            }
            for c in self.action_constraints.clone() {
                let t = self
                    .encoder
                    .encode_at(&c, i, tm)
                    .map_err(|e| named("ACTION_CONSTRAINT", &e))?;
                solver.assert(t, tm);
                roots.push(t);
            }
        }
        // The invariants through the first `k` states, and their violation
        // at the last: the same terms the sweep's query negates.
        for i in 0..k {
            for (name, inv) in self.invs.clone() {
                let t = self
                    .encode_invariant_at(&name, &inv, i, tm)
                    .map_err(|e| named(&name, &e))?;
                solver.assert(t, tm);
                roots.push(t);
            }
        }
        let mut negated = Vec::with_capacity(self.invs.len());
        for (name, inv) in self.invs.clone() {
            let t = self
                .encode_invariant_at(&name, &inv, k, tm)
                .map_err(|e| named(&name, &e))?;
            negated.push(tm.mk_not(t));
        }
        let violated = if negated.len() == 1 {
            negated[0]
        } else {
            tm.mk_or(negated)
        };
        solver.assert(violated, tm);
        roots.push(violated);
        // The simple-path constraint: two states on the path differ in some
        // state variable. A variable the terms never mention at a step has
        // no term there and nothing to compare.
        for i in 0..k {
            for later in (i + 1)..=k {
                let mut differ = Vec::with_capacity(self.state_vars.len());
                for v in &self.state_vars {
                    if let (Some(a), Some(b)) =
                        (self.encoder.var_at(v, i), self.encoder.var_at(v, later))
                        && a != b
                    {
                        let same = tm.mk_eq(a, b);
                        differ.push(tm.mk_not(same));
                    }
                }
                if !differ.is_empty() {
                    let apart = tm.mk_or(differ);
                    solver.assert(apart, tm);
                    roots.push(apart);
                }
            }
        }
        // What the encodes above defined, after them.
        let sides = self.encoder.side_constraints().to_vec();
        if !sides.is_empty() {
            let all = tm.mk_and(sides);
            solver.assert(all, tm);
            roots.push(all);
        }
        if let Ok(dir) = std::env::var("NIXIE_TLA_DUMP_QUERY") {
            dump_query(&format!("{dir}/ind_k{k}.smt2"), &roots, tm);
        }
        let (answer, conflicts) = self.check_counting(&mut solver, tm);
        Ok(match answer {
            SolverResult::Unsat => InductionStep::Holds(conflicts),
            SolverResult::Sat => InductionStep::Refuted(conflicts),
            SolverResult::Unknown => InductionStep::Undecided(conflicts),
        })
    }

    /// The inductive step's budget in conflicts: the sweep's own, or the
    /// smaller one of the induction asked beside an explicit search.
    fn step_budget(&self, beside_search: bool) -> u64 {
        let full = if beside_search {
            INDUCTION_PREPASS_BUDGET
        } else {
            INDUCTION_STEP_BUDGET
        };
        self.conflict_limit.map_or(full, |limit| limit.min(full))
    }

    /// The time budget that goes with [`Self::step_budget`].
    fn step_time(&self, beside_search: bool) -> core::time::Duration {
        if beside_search {
            INDUCTION_PREPASS_TIME
        } else {
            INDUCTION_STEP_TIME
        }
    }

    /// `solver.check`, with the conflicts the solver had counted when it
    /// answered.
    fn check_counting(&mut self, solver: &mut Solver, tm: &mut TermManager) -> (SolverResult, u64) {
        let answer = solver.check(tm);
        let conflicts = solver.stats().conflicts;
        (answer, conflicts)
    }

    /// The one frame containment probe for step `j` (issue #20, step 6):
    /// for every framed variable, `~(v@j \subseteq U_j)` must be `Unsat`
    /// under everything asserted so far. `Sat` (a member could escape the
    /// universe) or `Unknown` (cannot tell) fails closed.
    ///
    /// The obligations are **built first, then asked**: building a universe
    /// term goes through `&mut self.encoder` (the step save/restore), so it
    /// happens in one pass, and the solver probes – `push`/`assert`/`check`/
    /// `pop`, which borrow nothing but the solver – happen in a second.
    fn probe_frames(
        &mut self,
        solver: &mut Solver,
        j: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<(), SetupError> {
        let (set_names, fun_names) = self.encoder.framed_names();
        let names: Vec<(String, bool)> = set_names
            .into_iter()
            .map(|n| (n, false))
            .chain(fun_names.into_iter().map(|n| (n, true)))
            .collect();
        let mut obligations: Vec<(String, nixie_core::TermId, nixie_core::TermId)> = Vec::new();
        for (name, fun) in names {
            let holder = if fun {
                self.encoder.domain_at(&name, j)
            } else {
                self.encoder.var_at(&name, j)
            };
            let u = holder.and_then(|_| self.encoder.universe_set_at(&name, j, fun, tm));
            match (holder, u) {
                (Some(holder), Some(u)) => obligations.push((name, holder, u)),
                (name_opt, _) => {
                    return Err(SetupError::FrameEscaped {
                        var: name_opt.map_or_else(|| name.clone(), |_| name.clone()),
                        step: j,
                        result: "could not be stated",
                    });
                }
            }
        }
        for (name, holder, u) in obligations {
            let subset = tm.mk_set_subset(holder, u);
            let escape = tm.mk_not(subset);
            solver.push();
            solver.assert(escape, tm);
            let answer = solver.check(tm);
            solver.pop();
            if answer != SolverResult::Unsat {
                return Err(SetupError::FrameEscaped {
                    var: name,
                    step: j,
                    result: if answer == SolverResult::Sat {
                        "is falsified"
                    } else {
                        "is undecided"
                    },
                });
            }
        }
        Ok(())
    }

    /// Whether the search looks for deadlocks; see [`Outcome::Deadlock`].
    ///
    /// Apalache's default is on; `--no-deadlock` (and the `.cfg`'s
    /// `CHECK_DEADLOCK FALSE`) turn it off.
    pub fn set_check_deadlocks(&mut self, on: bool) {
        self.check_deadlocks = on;
    }

    /// Set the `--view` body for counterexample diversity.
    pub fn set_view(&mut self, body: KeraRef) {
        self.view = Some(body);
    }

    /// The completed sampled runs' traces, in run order; empty unless
    /// `simulate` ran with `keep_traces`.
    #[must_use]
    pub fn sampled_traces(&self) -> &[(usize, Trace)] {
        &self.sampled
    }

    /// The step of the last reported [`Outcome::Deadlock`].
    #[must_use]
    pub fn deadlock_step(&self) -> Option<u32> {
        self.deadlock_step
    }

    /// The roots the deadlock search asserts at its base scope for the
    /// prefix through `j` transitions: the assumptions, `Init`, the
    /// encoder's side constraints, the state constraints at every step of
    /// the prefix, and the transitions `0..j` – what a dumped successor
    /// query is replayed with.
    fn prefix_roots(
        &mut self,
        j: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<Vec<nixie_core::TermId>, crate::encode::EncodeError> {
        let mut roots = self.assumed.clone();
        roots.push(self.encoder.encode_at(&self.init, 0, tm)?);
        roots.extend(self.encoder.side_constraints().to_vec());
        for c in &self.state_constraints.clone() {
            for step in 0..j {
                if let Ok(t) = self.encoder.encode_at(c, step, tm) {
                    roots.push(t);
                }
            }
        }
        for i in 0..j {
            roots.push(self.encoder.encode_at(&self.next, i, tm)?);
        }
        Ok(roots)
    }

    /// The step-j deadlock question, against the persistent solver.
    ///
    /// Assumes the prefix through `j` transitions is already asserted at
    /// the base scope. Two queries, and both of them cheap:
    ///
    /// 1. `prefix_j /\ Next@j` – if **sat**, some reachable state at this
    ///    step has a successor, and the answer is *not a deadlock*;
    /// 2. if **unsat**, `prefix_j` alone – if still sat, a reachable state
    ///    exists and *none* of them has a successor: a deadlock, and the
    ///    no-successor half is a proof.
    ///
    /// This is the *all-states* reading, and it is a deliberate granularity
    /// choice, not an oversight: the some-state reading ("one reachable
    /// state is stuck while others continue") needs the state-blocking
    /// loop, which costs one `Sat` query with a model readback per
    /// successor-having state – hundreds of rounds on exactly the
    /// specifications that are already expensive. Apalache's symbolic mode
    /// has the same limitation, documented as their issue 712 ("may miss a
    /// deadlock"), and `Deadlock712.tla` is the corpus pin for it. A
    /// partial deadlock that this reading misses cannot become a *false*
    /// verdict: it only leaves the search reporting `NoViolationWithin`,
    /// the same under-approximation Apalache ships.
    fn find_deadlock(
        &mut self,
        solver: &mut Solver,
        j: u32,
        tm: &mut TermManager,
    ) -> DeadlockSearch {
        // `Next` at step j, hash-consed with the unrolling's own term.
        let next_j = match self.encoder.encode_at(&self.next, j, tm) {
            Ok(t) => t,
            Err(_) => {
                return DeadlockSearch::Unknown(
                    "the deadlock query could not encode the next-state action".into(),
                );
            }
        };
        solver.push();
        solver.assert(next_j, tm);
        // `NIXIE_TLA_DUMP_QUERY=<dir>`: the successor query too, under a
        // name of its own – an undecided deadlock search is replayed in the
        // CLI the same way an invariant query is.
        if let Ok(dir) = std::env::var("NIXIE_TLA_DUMP_QUERY")
            && let Ok(prefix) = self.prefix_roots(j, tm)
        {
            let mut roots = prefix;
            roots.push(next_j);
            dump_query(&format!("{dir}/dl_j{j}.smt2"), &roots, tm);
        }
        let with_successor = solver.check(tm);
        solver.pop();
        match with_successor {
            SolverResult::Sat => DeadlockSearch::None,
            SolverResult::Unsat => {
                // Nothing at this step moves. Does anything at this step
                // *exist*? Only then is it a deadlock.
                solver.push();
                let reachable = solver.check(tm);
                solver.pop();
                match reachable {
                    SolverResult::Sat => DeadlockSearch::Found(j),
                    // Nothing exists at step 0 at all: `Init` is
                    // unsatisfiable. Apalache reports a deadlock here
                    // ("State 0: deadlock"), and a reader of its outcome
                    // learns the one thing worth knowing: the specification
                    // has no initial state.
                    SolverResult::Unsat if j == 0 => {
                        self.empty_init = true;
                        DeadlockSearch::Found(0)
                    }
                    SolverResult::Unsat => DeadlockSearch::None,
                    SolverResult::Unknown => DeadlockSearch::Unknown(format!(
                        "the solver could not decide whether a reachable state remains at step {j}"
                    )),
                }
            }
            SolverResult::Unknown => DeadlockSearch::Unknown(format!(
                "the solver could not decide the {j}-step successor query"
            )),
        }
    }

    /// The counterexample behind the last [`Outcome::Violation`].
    ///
    /// Present when the model could be read back, whether or not it replayed;
    /// [`Bmc::verification`] says which.
    #[must_use]
    pub fn counterexample(&self) -> Option<&Trace> {
        self.counterexample.as_ref()
    }

    /// Rule out the last counterexample, so the next check finds a different
    /// one.
    ///
    /// This is what `--max-error=N` needs: a bounded query has one shortest
    /// counterexample, and asking again without saying "not that one" returns
    /// it again forever.
    ///
    /// Returns `false` when the trace could not be expressed as a constraint
    /// at all, which is a signal to **stop** rather than loop: asking again
    /// would hand back the same states.
    ///
    /// # What a partial block means
    ///
    /// A state may contain values with no term form – a set or a function,
    /// whose value lives in the query's membership and `select` terms rather
    /// than in anything [`crate::trace::encode_value`] can rebuild. Those
    /// conjuncts are left out, which makes the clause *stronger* and rules out
    /// more than the one trace. That is a loss of completeness and not of
    /// soundness: every counterexample still reported is still a real model of
    /// the encoded formula, and is still replayed before it is reported. The
    /// alternative – dropping the block and asking again – returns the same
    /// trace and never terminates.
    /// Sample behaviours: `runs` random walks of at most `depth` steps
    /// (issue #28).
    ///
    /// This is Apalache's `simulate` semantics, not an exhaustive search: at
    /// each step the transition's top-level disjuncts are tried in a
    /// **seeded** random order and the first *enabled* one is taken
    /// (enabled = the prefix plus that disjunct is satisfiable), the
    /// invariants are checked in the state reached, and a run that finds no
    /// enabled disjunct dead-ends. A run is a sampler: `NoErrorInSampledRuns`
    /// is a statement about the runs taken, never a proof, and a violation
    /// found is decoded and **replayed** before it is reported – a sampled
    /// trace that does not replay is [`SimOutcome::Unknown`], not a
    /// counterexample.
    ///
    /// The PRNG is SplitMix64, seeded from `seed`: the same seed gives
    /// byte-identical behaviour, which the determinism test pins. No clock,
    /// no OS entropy – anything else makes the sampler unreproducible.
    ///
    /// # Errors
    ///
    /// [`SetupError::Encode`] when a role formula cannot be encoded at some
    /// step.
    pub fn simulate(
        &mut self,
        runs: usize,
        depth: u32,
        seed: u64,
        keep_traces: bool,
        tm: &mut TermManager,
    ) -> core::result::Result<SimOutcome, SetupError> {
        let named = |name: &str, e: &EncodeError| SetupError::Encode {
            name: name.to_string(),
            why: e.to_string(),
        };
        // The disjuncts of `Next`, and every one's term at every step, built
        // up front so a run only ever asserts.
        let disjuncts = disjuncts_of(&self.next);
        let mut at_step: Vec<Vec<TermId>> = Vec::with_capacity(depth as usize);
        for k in 0..depth {
            let mut row = Vec::with_capacity(disjuncts.len());
            for d in &disjuncts {
                let t = self
                    .encoder
                    .encode_at(d, k, tm)
                    .map_err(|e| named("Next", &e))?;
                row.push(t);
            }
            at_step.push(row);
        }
        let mut assumed = Vec::new();
        for a in &self.assumptions {
            if let Ok(t) = self.encoder.encode_at(a, 0, tm) {
                assumed.push(t);
            }
        }
        let init = self
            .encoder
            .encode_at(&self.init, 0, tm)
            .map_err(|e| named("Init", &e))?;
        let mut inv_terms: Vec<(String, TermId, u32)> = Vec::new();
        let invs: Vec<(String, KeraRef)> = self.invs.to_vec();
        for j in 0..=depth {
            for (name, inv) in &invs {
                if self.action_invariant_names.contains(name) {
                    continue;
                }
                let t = self
                    .encode_invariant_at(name, inv, j, tm)
                    .map_err(|e| named(name, &e))?;
                inv_terms.push((name.clone(), t, j));
            }
        }

        let mut solver = self.new_solver();
        if let Some(limit) = self.conflict_limit {
            solver.set_conflict_limit(limit);
        }
        for a in &assumed {
            solver.assert(*a, tm);
        }
        solver.assert(init, tm);
        for c in self.encoder.side_constraints().to_vec() {
            solver.assert(c, tm);
        }
        let mut rng = seed;
        let mut step = splitmix64(&mut rng);
        let _ = &mut step;
        let mut dead_ends = 0usize;
        for run in 1..=runs {
            solver.push();
            let mut outcome: Option<SimOutcome> = None;
            for k in 0..depth {
                // A seeded shuffle of the disjunct order for this (run,
                // step): Fisher-Yates over the indices, drawing from the
                // one SplitMix64 stream so the whole pass is one
                // deterministic function of the seed.
                let n = disjuncts.len();
                let mut order: Vec<usize> = (0..n).collect();
                for i in (1..n).rev() {
                    let j = (next_rand(&mut rng) % (i as u64 + 1)) as usize;
                    order.swap(i, j);
                }
                let mut chosen: Option<TermId> = None;
                for &ix in &order {
                    solver.push();
                    solver.assert(at_step[k as usize][ix], tm);
                    let enabled = solver.check(tm);
                    match enabled {
                        SolverResult::Sat => {
                            solver.pop();
                            chosen = Some(at_step[k as usize][ix]);
                            break;
                        }
                        SolverResult::Unsat => {
                            solver.pop();
                        }
                        SolverResult::Unknown => {
                            solver.pop();
                            // An undecided disjunct is neither enabled nor
                            // disabled; skipping it samples around it, and
                            // if the run then finds another enabled
                            // disjunct that is a walk the sampler took.
                            continue;
                        }
                    }
                }
                let Some(d) = chosen else {
                    // No disjunct enabled: the sampled path ends here.
                    dead_ends += 1;
                    break;
                };
                solver.assert(d, tm);
                // The state invariants of the state just reached.
                let mut violated: Vec<TermId> = Vec::new();
                for (_, t, jj) in &inv_terms {
                    if *jj == k + 1 {
                        violated.push(tm.mk_not(*t));
                    }
                }
                if !violated.is_empty() {
                    let query = if violated.len() == 1 {
                        violated[0]
                    } else {
                        tm.mk_or(violated)
                    };
                    solver.push();
                    solver.assert(query, tm);
                    let answer = solver.check(tm);
                    if answer == SolverResult::Sat {
                        let (trace, verdict) = match solver.model() {
                            None => (
                                None,
                                Verification::NotDecoded(
                                    "the solver produced no model".to_string(),
                                ),
                            ),
                            Some(model) => match self.extract(model, k + 1, tm) {
                                Err(why) => (None, Verification::NotDecoded(why)),
                                Ok(t) => match self.replay(&t) {
                                    Err(why) => (Some(t), Verification::NotReplayed(why)),
                                    Ok(()) => (Some(t), Verification::Replayed),
                                },
                            },
                        };
                        solver.pop();
                        self.counterexample = trace;
                        self.verification = Some(verdict.clone());
                        outcome = Some(match &verdict {
                            Verification::Replayed => SimOutcome::Violation { run, step: k + 1 },
                            Verification::NotDecoded(why) => SimOutcome::Unknown(format!(
                                "a sampled counterexample was found but could not be read \
                                 back as TLA+ values: {why}"
                            )),
                            Verification::NotReplayed(why) => SimOutcome::Unknown(format!(
                                "a sampled counterexample was read back but does not replay \
                                 – the encoding and the evaluator disagree: {why}"
                            )),
                        });
                        break;
                    }
                    solver.pop();
                    if answer == SolverResult::Unknown {
                        outcome = Some(SimOutcome::Unknown(format!(
                            "the solver could not decide the invariant at step {} of run {run}",
                            k + 1
                        )));
                        break;
                    }
                }
            }
            if keep_traces && outcome.is_none() {
                // The run's path is satisfiable by construction (every step
                // was taken from a `Sat`), so this check is a formality that
                // hands back the model to read the trace from.
                // The run's path is satisfiable by construction (every step
                // was taken from a `Sat`), so this check hands back the
                // model the trace is read from. A trace that cannot be read
                // is simply not kept – `--output-traces` is reporting, not
                // a claim, and a half-invented trace would be worse than a
                // missing file.
                if solver.check(tm) == SolverResult::Sat
                    && let Some(model) = solver.model()
                    && let Ok(t) = self.extract(model, depth, tm)
                {
                    self.sampled.push((run, t));
                }
            }
            solver.pop();
            if let Some(o) = outcome {
                return Ok(o);
            }
        }
        Ok(SimOutcome::NoErrorInSampledRuns { runs, dead_ends })
    }

    /// Block a reported trace **under the view**: at each step, rule out the
    /// view's *value* rather than the whole state.
    ///
    /// The value is computed by the evaluator over the decoded state – the
    /// semantic truth the trace carries – and ruled out against the view's
    /// own term at that step, so the next query must differ somewhere the
    /// author looks. A step whose view value has no term form (a set- or
    /// function-valued view) falls back to the full-state block, which is
    /// *stronger* and therefore safe: it can only rule out more behaviours,
    /// never admit one.
    fn block_under_view(&mut self, trace: &Trace, tm: &mut TermManager) -> bool {
        let Some(view) = self.view.clone() else {
            return false;
        };
        let mut conj: Vec<TermId> = Vec::new();
        for (step, state) in trace.states.iter().enumerate() {
            let Ok(step) = u32::try_from(step) else {
                return false;
            };
            // A decoded state *is* a map of evaluator values: binding the
            // names is all the environment needs.
            let env: nixie_tla::Env = state.clone();
            let Ok(observed) = nixie_tla::Evaluator::new().eval_state(&view, &env) else {
                return false;
            };
            let Ok(term) = self.encoder.encode_at(&view, step, tm) else {
                return false;
            };
            let Some(sort) = tm.get(term).map(|d| d.sort) else {
                return false;
            };
            let Some(lit) = crate::trace::encode_value(&observed, sort, tm) else {
                // A view value with no term form at this step: the whole
                // state is ruled out instead (stronger, still sound).
                return false;
            };
            conj.push(tm.mk_eq(term, lit));
        }
        if conj.is_empty() {
            return false;
        }
        let same = tm.mk_and(conj);
        let clause = tm.mk_not(same);
        self.blocked.push(clause);
        true
    }

    /// Rule out the last reported counterexample, so the next query returns
    /// a **different** one: under the view's value at each step when a view
    /// is set, and otherwise the whole state (see the private view fields
    /// and their blocking helpers).
    ///
    /// Returns `false` when the trace could not be expressed as a
    /// constraint at all – the signal to stop rather than loop forever.
    pub fn block_counterexample(&mut self, tm: &mut TermManager) -> bool {
        let Some(trace) = self.counterexample.clone() else {
            return false;
        };
        if self.view.is_some() && self.block_under_view(&trace, tm) {
            return true;
        }
        let mut conj: Vec<TermId> = Vec::new();
        for (step, state) in trace.states.iter().enumerate() {
            let Ok(step) = u32::try_from(step) else {
                return false;
            };
            for (name, value) in state {
                let Some(t) = self.encoder.var_at(name.as_str(), step) else {
                    continue;
                };
                let Some(sort) = tm.get(t).map(|d| d.sort) else {
                    continue;
                };
                if let Some(v) = crate::trace::encode_value(value, sort, tm) {
                    let eq = tm.mk_eq(t, v);
                    conj.push(eq);
                }
            }
        }
        if conj.is_empty() {
            return false;
        }
        let same = tm.mk_and(conj);
        let clause = tm.mk_not(same);
        self.blocked.push(clause);
        true
    }

    /// The fairness assumptions this check makes, when it is a lasso search
    /// under a `SPECIFICATION` that states them (issue #47): one instance
    /// per `WF`/`SF` node, per instantiated candidate of a quantified clause.
    #[must_use]
    pub fn fairness(&self) -> &[crate::fairness::Instance] {
        &self.fairness
    }

    /// The cycle of a candidate lasso, as its states in order: from the
    /// first state in which `__InLoop` holds to the last state of the trace,
    /// whose successor is the first again (issue #29's loop field). The
    /// closing step is `last -> first`, evaluated on the two states.
    ///
    /// `None` when the trace does not identify a loop.
    fn cycle_of<'t>(&self, trace: &'t Trace) -> Option<&'t [State]> {
        let l = loop_start(trace)?;
        trace.states.get(l..).filter(|c| !c.is_empty())
    }

    /// Examine a candidate lasso's fairness on its concrete cycle (issue
    /// #47): `taken` by the evaluator on every cycle step, including the
    /// closing one, and `ENABLED` by the solver on each cycle state, the
    /// state pinned into the action as literals.
    ///
    /// # Errors
    ///
    /// The first instance, step or state that cannot be decided – the
    /// caller's `Unknown`, never a verdict.
    fn fairness_of(
        &mut self,
        trace: &Trace,
        depth: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<crate::fairness::Verdict, String> {
        let Some(cycle) = self.cycle_of(trace) else {
            return Err(
                "the candidate lasso does not identify its loop (`__InLoop`), so its fairness \
                 cannot be examined"
                    .into(),
            );
        };
        let query = crate::fairness::EnabledQuery {
            syms: nixie_tla::lower::Syms::from_names(self.skolem_syms.iter().cloned()),
            assumed: &self.assumed,
            limit: self.conflict_limit,
            settings: self.solver_settings,
            depth,
        };
        let fairness = self.fairness.clone();
        let encoder = &mut self.encoder;
        crate::fairness::examine(&fairness, cycle, |i, state| {
            crate::fairness::enabled(encoder, &fairness[i].action, state, &query, tm)
        })
    }

    /// Rule out the lassoes an unfair candidate gives evidence about (issue
    /// #47): per violated instance, every lasso of **this depth** whose
    /// cycle stays within the states just found to enable the action (`WF`,
    /// where all of them did) or contains one of them (`SF`), and that
    /// takes none of its steps. Sound because enabling was established
    /// concretely on each of those states; general because the prefix, the
    /// order of the cycle, and stuttering steps inside it change neither.
    ///
    /// The precondition is stated in full – every state variable at every
    /// position the loop may occupy – so a lasso the clause excludes is one
    /// it has evidence about; a variable or a value it cannot express fails
    /// the block rather than weakening it.
    ///
    /// # Errors
    ///
    /// Why the clause could not be built. The caller answers `Unknown`:
    /// asking again would return the same lasso.
    fn block_unfair_lasso(
        &mut self,
        trace: &Trace,
        depth: u32,
        by: &[(usize, Vec<usize>)],
        tm: &mut TermManager,
    ) -> core::result::Result<(), String> {
        let err =
            |what: &str| -> String { format!("the unfair lasso could not be ruled out: {what}") };
        let Some(k) = trace.states.len().checked_sub(1) else {
            return Err(err("it has no states"));
        };
        let Ok(k) = u32::try_from(k) else {
            return Err(err("it is longer than the step limit"));
        };
        // The specification's own variables: the lasso's bookkeeping and
        // this module's are not the state a cycle is made of.
        let spec_vars: Vec<String> = self
            .encoder
            .state_names()
            .filter(|n| {
                !(n.starts_with(crate::temporal::SAVED)
                    || n.starts_with(crate::temporal::TEMPORAL)
                    || n.starts_with(crate::temporal::IN_LOOP)
                    || n.starts_with(crate::fairness::AUX_PREFIX))
            })
            .map(str::to_string)
            .collect();
        let cycle = self
            .cycle_of(trace)
            .ok_or_else(|| err("it does not identify its loop"))?;
        // Each cycle state, as literals, with the sort its variables have.
        let mut as_lits: Vec<std::collections::HashMap<Name, KeraRef>> =
            Vec::with_capacity(cycle.len());
        for st in cycle {
            as_lits.push(crate::fairness::literals_of(st, &mut self.encoder, tm)?);
        }
        let in_loop = |encoder: &mut Encoder, p: u32, tm: &mut TermManager| -> Option<TermId> {
            encoder
                .encode_at(
                    &Kera::Var(nixie_tla::Name::from(crate::temporal::IN_LOOP)).rc(),
                    p,
                    tm,
                )
                .ok()
        };
        // `v@p = sigma`, for every specification variable.
        let state_is = |encoder: &mut Encoder,
                        p: u32,
                        sigma: &std::collections::HashMap<Name, KeraRef>,
                        tm: &mut TermManager|
         -> Option<TermId> {
            let mut same: Vec<TermId> = Vec::with_capacity(spec_vars.len());
            for name in &spec_vars {
                let lit = sigma.get(&Name::from(name.clone()))?;
                // The variable at `p`, created if the unrolling never
                // mentioned it there: an unmentioned variable is free at
                // that position, and the clause must still speak about it
                // to be evidence about the cycle.
                let var = encoder
                    .encode_at(&Kera::Var(Name::from(name.clone())).rc(), p, tm)
                    .ok()?;
                let value = encoder.encode_at(lit, p, tm).ok()?;
                same.push(tm.mk_eq(var, value));
            }
            Some(tm.mk_and(same))
        };
        for (i, enabling) in by {
            let kind = self
                .fairness
                .get(*i)
                .map_or(crate::fairness::Kind::Weak, |inst| inst.kind);
            let mut conj: Vec<TermId> = Vec::new();
            // The evidence, by kind: `WF` was violated because **every**
            // cycle state enabled the action, so a cycle within the enabling
            // states is unfair; `SF` because **some** did, so a cycle that
            // contains one of them is.
            match kind {
                crate::fairness::Kind::Weak => {
                    for p in 1..=k {
                        let Some(here) = in_loop(&mut self.encoder, p, tm) else {
                            return Err(err("`__InLoop` does not encode at a loop position"));
                        };
                        let mut within: Vec<TermId> = Vec::with_capacity(enabling.len());
                        for &e in enabling {
                            let Some(sigma) = as_lits.get(e) else {
                                return Err(err("a loop state of the evidence is missing"));
                            };
                            let Some(same) = state_is(&mut self.encoder, p, sigma, tm) else {
                                return Err(err(&format!(
                                    "the state variable(s) of a loop state do not encode at \
                                     position {p}"
                                )));
                            };
                            within.push(same);
                        }
                        let any_of = tm.mk_or(within);
                        conj.push(tm.mk_implies(here, any_of));
                    }
                }
                crate::fairness::Kind::Strong => {
                    let mut hits: Vec<TermId> = Vec::with_capacity(enabling.len() * k as usize);
                    for &e in enabling {
                        let Some(sigma) = as_lits.get(e) else {
                            return Err(err("a loop state of the evidence is missing"));
                        };
                        for p in 1..=k {
                            let Some(here) = in_loop(&mut self.encoder, p, tm) else {
                                return Err(err("`__InLoop` does not encode at a loop position"));
                            };
                            let Some(same) = state_is(&mut self.encoder, p, sigma, tm) else {
                                return Err(err(&format!(
                                    "the state variable(s) of a loop state do not encode at \
                                     position {p}"
                                )));
                            };
                            let both = tm.mk_and([here, same]);
                            hits.push(both);
                        }
                    }
                    let any_of = tm.mk_or(hits);
                    conj.push(any_of);
                }
            }
            let Some(close) = in_loop(&mut self.encoder, k, tm) else {
                return Err(err("`__InLoop` does not encode at the closing state"));
            };
            conj.push(close);
            // No step of the loop took this instance's action.
            let taken = Kera::Var(nixie_tla::Name::from(format!(
                "{}taken_{i}",
                crate::fairness::AUX_PREFIX
            )))
            .rc();
            let Ok(taken) = self.encoder.encode_at(&taken, k, tm) else {
                return Err(err("the fairness accumulator does not encode"));
            };
            conj.push(tm.mk_not(taken));
            let all = tm.mk_and(conj);
            let clause = tm.mk_not(all);
            self.lasso_blocks.push((depth, clause));
        }
        Ok(())
    }

    /// The last counterexample as an **ITF** trace object (Apalache's
    /// ADR-015 JSON counterexample format).
    ///
    /// This is the form downstream tools read: `itf-rs`, the VSCode trace
    /// viewer, and `tla-connect`'s model-based testing, which collects
    /// `*.itf.json` from a checker and replays each trace against a `Driver`.
    ///
    /// `source` names the specification, for the trace's `#meta`.
    ///
    /// The `VARIABLE`s become ITF `vars` and the `CONSTANT`s become `params`,
    /// which is the distinction ADR-015 draws and the one the encoder already
    /// keeps: a variable has an SMT term per step, a constant has one for the
    /// whole unrolling.
    #[must_use]
    pub fn counterexample_itf(&self, source: &str) -> Option<serde_json::Value> {
        let trace = self.counterexample.as_ref()?;
        Some(self.render_itf(trace, source))
    }

    /// Render one trace as an ITF document – the shared body of a
    /// counterexample and a sampled run's `example<k>.itf.json`.
    #[must_use]
    pub fn trace_itf(&self, trace: &Trace, source: &str) -> Option<serde_json::Value> {
        Some(self.render_itf(trace, source))
    }

    fn render_itf(&self, trace: &Trace, source: &str) -> serde_json::Value {
        // The lasso's bookkeeping (issue #29) is not the specification's:
        // the frozen copies and the tableau node variables are how the
        // encoding works, and a reader of the trace wants the spec's own
        // variables – plus `__InLoop`, which is how the `loop` field is
        // read. Hidden from the ITF, as Apalache hides its own.
        // The spec's variables plus `__InLoop`, which the `loop` field is
        // read off (the lasso's other bookkeeping hidden, as Apalache hides
        // its own); a skolem witness is read back per state like a variable.
        let mut vars: Vec<String> = self
            .encoder
            .state_names()
            .filter(|n| {
                !(n.starts_with(crate::temporal::SAVED)
                    || n.starts_with(crate::temporal::TEMPORAL)
                    || n.starts_with(crate::fairness::AUX_PREFIX))
            })
            .map(std::string::ToString::to_string)
            .collect();
        // A skolem witness is the encoding's own name for "some member at
        // this step", read back per state like a variable; it is not a
        // parameter of the specification and stays out of the trace's
        // header.
        let mut params: Vec<String> = self
            .encoder
            .declared_names()
            .filter(|n| !self.encoder.state_names().any(|s| s == *n))
            .filter(|n| !nixie_tla::lower::is_skolem_witness(n))
            .map(std::string::ToString::to_string)
            .collect();
        // Sorted so two runs over the same specification produce the same
        // file, byte for byte. A trace that shuffles its own field order is
        // useless to diff and useless to check in.
        vars.sort();
        params.sort();
        crate::itf::to_itf(
            trace,
            &vars,
            &params,
            &crate::itf::Meta {
                description: "Generated by Nixie".to_string(),
                source: source.to_string(),
                violated: self.violated_invariants.clone(),
                loop_start: self.lasso.as_ref().and_then(|_| loop_start(trace)),
            },
        )
    }

    /// The index of the state a lasso counterexample loops back to, read
    /// off `__InLoop` in the last extracted trace (issue #29). `None` for
    /// an ordinary check, or when no counterexample has been extracted.
    #[must_use]
    pub fn loop_start(&self) -> Option<usize> {
        self.counterexample.as_ref().and_then(loop_start)
    }

    /// Whether the lasso's loop may stutter (issue #51).
    #[must_use]
    pub fn stuttering(&self) -> crate::temporal::Stuttering {
        self.stuttering
    }

    /// How many steps of the last lasso counterexample's loop leave every
    /// specification variable unchanged – a stuttering step, closing step
    /// included (issue #51). `None` without a lasso counterexample.
    ///
    /// A loop that stutters is a behaviour of `Init /\ [][Next]_v` that
    /// stays in one state forever, which a liveness property without a
    /// fairness assumption is usually violated by; saying so is what turns
    /// such a counterexample from a surprise into the usual answer.
    #[must_use]
    pub fn loop_stutters(&self) -> Option<usize> {
        let trace = self.counterexample.as_ref()?;
        let cycle = self.cycle_of(trace)?;
        let same = |a: &State, b: &State| {
            self.spec_variables()
                .into_iter()
                .all(|n| a.get(&nixie_tla::Name::from(&n)) == b.get(&nixie_tla::Name::from(&n)))
        };
        let mut n = 0usize;
        for pair in cycle.windows(2) {
            if same(&pair[0], &pair[1]) {
                n += 1;
            }
        }
        if let (Some(first), Some(last)) = (cycle.first(), cycle.last())
            && same(first, last)
        {
            n += 1;
        }
        Some(n)
    }

    /// The specification's own state variables, for reading a step of a
    /// decoded trace: not a skolem witness (which names "some member at
    /// this step", not part of the state), not the lasso's bookkeeping, not
    /// this module's own.
    fn spec_variables(&self) -> Vec<String> {
        self.encoder
            .state_names()
            .filter(|n| !self.is_bookkeeping(n))
            .map(str::to_string)
            .collect()
    }

    fn is_bookkeeping(&self, name: &str) -> bool {
        nixie_tla::lower::is_skolem_witness(name)
            || name.starts_with(crate::temporal::SAVED)
            || name.starts_with(crate::temporal::TEMPORAL)
            || name.starts_with(crate::temporal::IN_LOOP)
            || name.starts_with(crate::fairness::AUX_PREFIX)
    }

    /// Run the strong-fairness cross-check on every later proof (issue
    /// #112): the restriction search over every temporal assignment, as
    /// before the pruning, and its lasso compared with the one found – a
    /// disagreement is `Unknown` by name.  For harnesses; a proof never
    /// rests on it, and the sixteen-instance bound applies to it alone.
    pub fn set_fair_cross_check(&mut self, on: bool) {
        self.fair_cross_check = on;
    }

    /// What the last unbounded proof's lasso search did: its component
    /// computations, the states the pruning removed, the restrictions
    /// examined and those it skipped; `None` before a proof ran.
    #[must_use]
    pub fn search_stats(&self) -> Option<SearchStats> {
        self.search_stats
    }

    /// What the last unbounded proof's product build did: its edges, rows
    /// and distinct rows, the leaf evaluations and the tree walks; `None`
    /// before a proof ran.
    #[must_use]
    pub fn product_stats(&self) -> Option<ProductStats> {
        self.product_stats
    }

    /// Whether the last counterexample was confirmed independently.
    #[must_use]
    pub fn verification(&self) -> Option<&Verification> {
        self.verification.as_ref()
    }

    /// Which named invariants the last counterexample broke.
    ///
    /// Empty until a replayed counterexample exists. A caller printing a
    /// report or writing `#meta` puts these names on it: with several
    /// invariants, "exit 12" without the name is half an answer.
    #[must_use]
    pub fn violated_invariants(&self) -> &[String] {
        &self.violated_invariants
    }

    /// Read the model back as a trace.
    fn extract(
        &mut self,
        model: &nixie_solver::Model,
        steps: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<Trace, String> {
        let names: Vec<String> = self
            .encoder
            .declared_names()
            .map(std::string::ToString::to_string)
            .collect();
        let mut states = Vec::with_capacity(steps as usize + 1);
        for step in 0..=steps {
            let mut st = State::default();
            for n in &names {
                // A name the encoding never needed has no term and no value.
                // That is not a hole in the trace: nothing in `Init`, `Next`
                // or the invariant mentioned it, so the replay cannot ask for
                // it either – and if it does, the replay fails loudly rather
                // than reading a value that was never constrained.
                let Some(t) = self.encoder.var_at(n, step) else {
                    continue;
                };
                let d = self.encoder.domain_at(n, step);
                let v = match crate::trace::decode(t, d, model, tm) {
                    Ok(v) => v,
                    // A skolem witness gets one variable per step, and not
                    // every step's is part of the query that was answered:
                    // the last state's belongs to the transition **out of**
                    // it, which the trace does not include, and an
                    // invariant's witness at an earlier step belongs to
                    // that step's own query, long retracted. The model
                    // leaves such a variable undecided – a set-valued one
                    // has no default to read (issue #185) – and there is
                    // nothing to read: the state goes without it, and a
                    // replay that does need the value fails by name instead
                    // of passing. For a `VARIABLE` an undecided value is the
                    // honest refusal it always was.
                    Err(_) if nixie_tla::lower::is_skolem_witness(n) => {
                        continue;
                    }
                    Err(e) => return Err(format!("`{n}` in state {step}: {e}")),
                };
                st.insert(nixie_tla::Name::from(n), v);
            }
            states.push(st);
        }
        Ok(Trace { states })
    }

    /// One state of a walk: every declared name the walk's query gave a
    /// term at `step`, read from its model. `None` when one cannot be read:
    /// the walk is abandoned rather than stepped on with a state half known.
    fn read_state(
        &mut self,
        model: &nixie_solver::Model,
        step: u32,
        tm: &mut TermManager,
    ) -> Option<State> {
        let names: Vec<String> = self
            .encoder
            .declared_names()
            .map(std::string::ToString::to_string)
            .collect();
        let mut st = State::default();
        for n in &names {
            let Some(t) = self.encoder.var_at(n, step) else {
                continue;
            };
            let d = self.encoder.domain_at(n, step);
            let v = crate::trace::decode(t, d, model, tm).ok()?;
            st.insert(nixie_tla::Name::from(n), v);
        }
        Some(st)
    }

    /// The equation `name@step = value` on the specification's own term, for
    /// a walk standing in that state. `None` when the value has no term
    /// form: the walk is abandoned, never continued from an unpinned state.
    fn pin(
        &mut self,
        name: &str,
        step: u32,
        value: &nixie_tla::Value,
        tm: &mut TermManager,
    ) -> Option<TermId> {
        let t = self.encoder.var_at(name, step)?;
        let sort = tm.get(t).map(|x| x.sort)?;
        let lit = crate::trace::encode_value(value, sort, tm)?;
        Some(tm.mk_eq(t, lit))
    }

    /// Walk the specification for `depth` steps: a behaviour of the full
    /// length, or `None` (issue #157).
    ///
    /// Step 0 asks for an initial state. Every later step pins the state the
    /// walk stands in and the constants of its first model – a behaviour is
    /// one choice of them throughout – and asks for a successor: a disjunct
    /// of `Next` drawn by the seed, and when it is not enabled from here,
    /// the whole action. A state's values are read from the model of the
    /// query that produced them. The result is a behaviour only if the
    /// evaluator says so (`behaviour_holds`); a trace that does not replay
    /// is not one.
    fn walk(&mut self, depth: u32, tm: &mut TermManager) -> Option<Trace> {
        let disjuncts = disjuncts_of(&self.next);
        let step_budget = Some(match self.conflict_limit {
            Some(limit) => (limit / WALK_BUDGET_SHARE).max(1),
            None => WALK_STEP_BUDGET,
        });
        let mut rng = self.seed;
        let mut trace = Trace {
            states: Vec::with_capacity(depth as usize + 1),
        };
        // The constants, pinned from the first model for every later step.
        let mut constants: Vec<TermId> = Vec::new();
        for step in 0..=depth {
            let mut solver = self.new_solver();
            if let Some(limit) = step_budget {
                solver.set_conflict_limit(limit);
            }
            for a in &self.assumed {
                solver.assert(*a, tm);
            }
            if step == 0 {
                let init = self.encoder.encode_at(&self.init, 0, tm).ok()?;
                solver.assert(init, tm);
                for c in &self.state_constraints {
                    let t = self.encoder.encode_at(c, 0, tm).ok()?;
                    solver.assert(t, tm);
                }
            } else {
                // The state the walk stands in, pinned.
                let standing: Vec<(String, nixie_tla::Value)> = trace.states[(step - 1) as usize]
                    .iter()
                    .filter(|(n, _)| self.encoder.is_state(n.as_str()))
                    .map(|(n, v)| (n.to_string(), v.clone()))
                    .collect();
                for p in &constants {
                    solver.assert(*p, tm);
                }
                for (n, v) in &standing {
                    let p = self.pin(n, step - 1, v, tm)?;
                    solver.assert(p, tm);
                }
                let mut chosen: Option<TermId> = None;
                if disjuncts.len() > 1 {
                    // One of `Next`'s disjuncts, drawn by the seed (the
                    // SplitMix64 stream `simulate` draws from): the same
                    // seed gives the same walk. Two queries a step, not one
                    // per disjunct – a hundred-action specification would
                    // otherwise pay a hundred queries for every step it
                    // takes. The disjunct drawn is tried alone; when it is
                    // not enabled from this state, the whole action is
                    // asked, and whatever successor it has is stepped into.
                    let draw = (next_rand(&mut rng) % disjuncts.len() as u64) as usize;
                    let d = self
                        .encoder
                        .encode_at(&disjuncts[draw], step - 1, tm)
                        .ok()?;
                    solver.push();
                    solver.assert(d, tm);
                    let enabled = solver.check(tm);
                    solver.pop();
                    if enabled == SolverResult::Sat {
                        chosen = Some(d);
                    }
                }
                if chosen.is_none() {
                    chosen = Some(self.encoder.encode_at(&self.next, step - 1, tm).ok()?);
                }
                let d = chosen?;
                solver.assert(d, tm);
                for c in &self.state_constraints {
                    let t = self.encoder.encode_at(c, step, tm).ok()?;
                    solver.assert(t, tm);
                }
                for c in &self.action_constraints {
                    let t = self.encoder.encode_at(c, step - 1, tm).ok()?;
                    solver.assert(t, tm);
                }
            }
            let sides = self.encoder.side_constraints().to_vec();
            if !sides.is_empty() {
                solver.assert(tm.mk_and(sides), tm);
            }
            if solver.check(tm) != SolverResult::Sat {
                return None;
            }
            let model = solver.model()?;
            let state = self.read_state(model, step, tm)?;
            if step == 0 {
                for (n, v) in &state {
                    if !self.encoder.is_state(n.as_str())
                        && let Some(p) = self.pin(n.as_str(), 0, v, tm)
                    {
                        constants.push(p);
                    }
                }
            }
            trace.states.push(state);
        }
        self.behaviour_holds(&trace).ok()?;
        Some(trace)
    }

    /// Check a trace really is a counterexample, with the evaluator.
    ///
    /// This is the independent half. The solver said the encoded formula is
    /// satisfiable; this asks `nixie-tla`'s evaluator – a completely separate
    /// implementation of TLA+, the one `bench/tla_eval` checks against TLC –
    /// whether the states it produced actually form a behaviour that breaks
    /// the invariant. Everything the verdict depends on is re-examined:
    /// lowering, because the evaluator walks the same kernel term; the
    /// encoding, because a mis-encoding yields states the evaluator rejects;
    /// and the solver, because a wrong `sat` yields states that do not satisfy
    /// `Init` or `Next`.
    ///
    /// The configuration's constraints are checked too, not only the three
    /// formulas. A `CONSTRAINT` narrows the model the author asked about, and
    /// a trace that leaves it is a counterexample to a different question.
    /// Whether `trace` is a behaviour of the specification, by the
    /// evaluator: `Init` in the first state, `Next` between each pair, the
    /// assumptions about the constants, and the configuration's constraints
    /// throughout. The half of [`Self::replay`] that asks nothing about an
    /// invariant; the deadlock pass's walk is held to it too.
    fn behaviour_holds(&self, trace: &Trace) -> core::result::Result<(), String> {
        let mut ev = nixie_tla::Evaluator::new();
        let Some(first) = trace.states.first() else {
            return Err("the trace has no states".into());
        };
        let holds = |what: &str, r: nixie_tla::eval::Result<nixie_tla::Value>| match r {
            Ok(nixie_tla::Value::Bool(true)) => Ok(()),
            Ok(nixie_tla::Value::Bool(false)) => Err(format!("{what} is FALSE")),
            Ok(v) => Err(format!("{what} evaluated to {v}, which is not a Boolean")),
            Err(e) => Err(format!("{what} could not be evaluated: {e}")),
        };
        // The assumptions constrain the `CONSTANT`s, and they are checked in
        // the first state because that is where the constants are. One that
        // was *dropped* was never asserted, so it is not checked here either –
        // `dropped_assumptions` is what says the search was weakened.
        for (i, a) in self.assumptions.iter().enumerate() {
            holds(&format!("`ASSUME` #{i}"), ev.eval_state(a, first))?;
        }
        holds("`Init`", ev.eval_state(&self.init, first))?;
        for (k, pair) in trace.states.windows(2).enumerate() {
            holds(
                &format!("`Next` from state {k}"),
                ev.eval_action(&self.next, &pair[0], &pair[1]),
            )?;
        }
        for (i, c) in self.state_constraints.iter().enumerate() {
            for (k, st) in trace.states.iter().enumerate() {
                holds(
                    &format!("`CONSTRAINT` #{i} in state {k}"),
                    ev.eval_state(c, st),
                )?;
            }
        }
        for (i, c) in self.action_constraints.iter().enumerate() {
            for (k, pair) in trace.states.windows(2).enumerate() {
                holds(
                    &format!("`ACTION_CONSTRAINT` #{i} from state {k}"),
                    ev.eval_action(c, &pair[0], &pair[1]),
                )?;
            }
        }
        Ok(())
    }

    fn replay(&mut self, trace: &Trace) -> core::result::Result<(), String> {
        self.behaviour_holds(trace)?;
        let mut ev = nixie_tla::Evaluator::new();
        let Some(last) = trace.states.last() else {
            return Err("the trace has no states".into());
        };
        // And the point of the whole thing: at least one named invariant
        // must actually fail, and the ones that do are recorded by name –
        // the disjunction the search violated is an encoding detail; the
        // specification's question is *which* invariant broke.
        //
        // An **action** invariant constrains a step pair, so it is evaluated
        // over the last pair of states, not the last state – the encoder
        // reads its `'` at step `j+1`, and the replay reads the same pair.
        let mut violated = Vec::new();
        for (name, inv) in &self.invs {
            let result = if let Some(param) = self.trace_params.get(name) {
                // The trace so far as the parameter's value, over the states
                // the model read back; the last state's own variables are
                // the env, as for any state invariant.
                let mut env = last.clone();
                env.insert(param.clone(), self.trace_history(trace));
                ev.eval_state(inv, &env).map_err(|e| e.to_string())
            } else if self.action_invariant_names.contains(name) {
                match trace.states.windows(2).next_back() {
                    Some([a, b]) => ev.eval_action(inv, a, b).map_err(|e| e.to_string()),
                    _ => Err("the trace has no step pair to read an action invariant over".into()),
                }
            } else {
                ev.eval_state(inv, last).map_err(|e| e.to_string())
            };
            match result {
                Ok(nixie_tla::Value::Bool(false)) => violated.push(name.clone()),
                Ok(nixie_tla::Value::Bool(true)) => {}
                Ok(v) => {
                    return Err(format!(
                        "`{name}` evaluated to {v} in the last state, which is not a Boolean"
                    ));
                }
                Err(e) => {
                    return Err(format!("`{name}` could not be evaluated: {e}"));
                }
            }
        }
        if violated.is_empty() {
            return Err("every named invariant holds in the last state".into());
        }
        self.violated_invariants = violated;
        Ok(())
    }

    /// One invariant at step `j`: an ordinary state invariant as it
    /// stands, a trace invariant with its parameter bound to the trace so
    /// far.
    fn encode_invariant_at(
        &mut self,
        name: &str,
        inv: &KeraRef,
        j: u32,
        tm: &mut TermManager,
    ) -> core::result::Result<TermId, EncodeError> {
        match self.trace_params.get(name) {
            None => self.encoder.encode_at(inv, j, tm),
            Some(param) => {
                let mut history = Vec::with_capacity(j as usize + 1);
                for k in 0..=j {
                    let mut record = std::collections::BTreeMap::new();
                    for v in &self.state_vars {
                        let value = self.encoder.state_value_at(v, k, tm)?;
                        record.insert(v.clone(), value);
                    }
                    history.push(Rc::new(crate::arena::Value::Record(record)));
                }
                let history = Rc::new(crate::arena::Value::Tuple(history));
                self.encoder.encode_at_with(inv, param, history, j, tm)
            }
        }
    }

    /// The trace so far as the value of a trace invariant's parameter: a
    /// tuple with one record over the state variables per state.
    fn trace_history(&self, trace: &Trace) -> nixie_tla::Value {
        let states = trace.states.iter().map(|state| {
            nixie_tla::Value::record(
                self.state_vars
                    .iter()
                    .filter_map(|v| {
                        let v = nixie_tla::Name::from(v);
                        state.get(&v).map(|x| (v.clone(), x.clone()))
                    })
                    .collect(),
            )
        });
        nixie_tla::Value::tuple(states.collect())
    }

    /// How many `ASSUME`s were dropped because they could not be lowered,
    /// typed or encoded.
    ///
    /// **A non-zero count weakens the search.** Fewer assumptions means more
    /// states are considered reachable, so a reported [`Outcome::Violation`]
    /// may be an artefact of a constant the specification actually pins down.
    /// It is surfaced rather than logged because a caller deciding whether to
    /// trust a counterexample needs it.
    #[must_use]
    pub fn dropped_assumptions(&self) -> usize {
        self.dropped_assumptions
    }

    /// Bound each solver query to `conflicts`, deterministically.
    ///
    /// Off by default, because a bound turns a decidable query into `Unknown`
    /// and a checker should not do that unasked. A harness running a whole
    /// corpus wants one; a caller checking a single specification usually does
    /// not.
    pub fn set_conflict_limit(&mut self, conflicts: u64) {
        self.conflict_limit = Some(conflicts);
    }

    /// Build every solver of the checks that follow with the SAT core's
    /// relevancy search (`--sat-relevancy=N`; see
    /// [`SolverSettings::sat_relevancy`]).  `0` is the plain search.
    pub fn set_sat_relevancy(&mut self, mode: u8) {
        self.solver_settings.sat_relevancy = mode;
    }

    /// A solver under the checker's settings.
    fn new_solver(&self) -> Solver {
        self.solver_settings.solver()
    }

    /// What the configuration said that this check did not act on.
    ///
    /// Empty is the good case. A non-empty list means the verdict is about a
    /// specification that differs from the configured one in a named way –
    /// surfaced for the same reason [`Bmc::dropped_assumptions`] is, because
    /// a caller deciding whether to trust a trace needs it.
    #[must_use]
    pub fn unapplied_config(&self) -> &[String] {
        &self.unapplied_config
    }

    /// The encoder, for inspecting the variables a counterexample mentions.
    #[must_use]
    pub fn encoder(&self) -> &Encoder {
        &self.encoder
    }
}

/// What kind of invariant a name is, by its trusted level.
///
/// State invariants are checked in each state; **action** invariants
/// (Apalache's `maybeActionInvariants`) mention `'` and constrain a step
/// pair, so they are checked over `(s_j, s_{j+1})`; **temporal** ones are a
/// different kind of question entirely (a lasso, not a state property) and
/// are refused – Apalache's own exit code for `--inv=<temporal>` is 255.
pub(crate) fn invariant_kind(level: Option<nixie_tla_syntax::Level>) -> InvariantKind {
    use nixie_tla_syntax::Level;
    match level {
        Some(Level::Constant) | Some(Level::State) | None => InvariantKind::State,
        Some(Level::Action) => InvariantKind::Action,
        Some(Level::Temporal) => InvariantKind::Temporal,
    }
}

/// The trusted level of a role's name, read in the report of the module
/// that defines it – the root's own, a module it extends, or the target of
/// one of its unnamed instances.
///
/// `None` when nothing visible defines the name (which the role's own
/// lookup reports), or when its level depends on something unresolved. For
/// a member reached through an instance this is the level in the
/// instantiated module, before its `WITH` substitution; a substitution can
/// raise it, so the term itself is consulted too where it matters.
pub(crate) fn role_level(
    spec: &LoadedSpec,
    module: &Module,
    reports: &[(String, nixie_tla_syntax::LevelReport)],
    name: &str,
) -> Option<nixie_tla_syntax::Level> {
    let def = nixie_tla_syntax::visible_definition(spec, module, name)?;
    reports
        .iter()
        .find(|(n, _)| n == &def.module.name.name)
        .and_then(|(_, r)| r.trusted_level_of(name))
}

/// The kind of one named invariant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum InvariantKind {
    /// Holds or fails in a single state.
    State,
    /// Constrains a step pair `(s_j, s_{j+1})`.
    Action,
    /// A temporal property – refused for `--inv`.
    Temporal,
}

/// Lower one zero-argument definition, naming what went wrong.
///
/// `module` is the root, whose unnamed instances a name may come through;
/// `home` is the scope the name is read in – the root itself, or the module
/// a `SPECIFICATION` formula was defined in.
pub(crate) fn lower_one<'a>(
    low: &mut Lowerer<'a>,
    spec: &'a LoadedSpec,
    module: &'a Module,
    home: &'a Module,
    name: &str,
) -> core::result::Result<KeraRef, SetupError> {
    if let Err(why) = visible_zero_arg(spec, home, name) {
        return Err(match why {
            Missing::NoSuch => SetupError::NoSuchDefinition(name.to_string()),
            Missing::Parametrized { arity } => SetupError::Lower {
                name: name.to_string(),
                why: format!(
                    "`{name}` takes {arity} argument(s); this role names a zero-argument definition"
                ),
            },
        });
    }
    low.lower_named_in(module, home, name)
        .map_err(|e| SetupError::Lower {
            name: name.to_string(),
            why: e.to_string(),
        })
}

/// Lower one role – a definition's name or a formula written inline – in
/// the module its conjunct was written in.
pub(crate) fn lower_role<'a>(
    low: &mut Lowerer<'a>,
    spec: &'a LoadedSpec,
    module: &'a Module,
    role: &nixie_tla_syntax::RoleSource<'a>,
) -> core::result::Result<KeraRef, SetupError> {
    let lowered = |why: nixie_tla::LowerError| SetupError::Lower {
        name: role.describe(),
        why: why.to_string(),
    };
    match role {
        // Read through a named instance (`Spec == Y!Spec`): `Y!Init`,
        // `Y!Next`, under the instance's substitution.
        nixie_tla_syntax::RoleSource::Name { name, through, .. } if !through.is_empty() => low
            .lower_member_through(through, name, nixie_tla_syntax::Span::default())
            .map_err(lowered),
        nixie_tla_syntax::RoleSource::Name { name, home, .. } => {
            lower_one(low, spec, module, home, name)
        }
        nixie_tla_syntax::RoleSource::Expr { expr, through, .. } if !through.is_empty() => {
            low.lower_expr_through(through, expr).map_err(lowered)
        }
        nixie_tla_syntax::RoleSource::Expr { expr, home, .. } => low
            .lower_expr_in(module, home, expr)
            .map_err(|e| SetupError::Lower {
                name: nixie_tla_syntax::behavior::brief(expr),
                why: e.to_string(),
            }),
    }
}

/// Why a role's name does not name a zero-argument definition.
pub(crate) enum Missing {
    /// Nothing visible carries the name.
    NoSuch,
    /// Something does, with parameters.
    Parametrized {
        /// How many.
        arity: usize,
    },
}

impl Missing {
    pub(crate) fn message(&self) -> String {
        match self {
            Self::NoSuch => {
                "no zero-argument operator definition with that name is visible here".to_string()
            }
            Self::Parametrized { arity } => {
                format!("it is an operator of {arity} argument(s), not a value")
            }
        }
    }
}

/// The zero-argument definition a role names, wherever a bare name resolves
/// in `module`'s scope: the module itself, one of its unnamed instances, or a
/// module it transitively extends. A role that is defined nowhere visible,
/// or that names a parametrized operator, is refused before lowering sees
/// it – by name, so the diagnostic is about the role and not about the first
/// free variable its body happens to leave behind.
pub(crate) fn visible_zero_arg<'m>(
    spec: &'m LoadedSpec,
    module: &'m Module,
    name: &str,
) -> core::result::Result<nixie_tla_syntax::VisibleDef<'m>, Missing> {
    match nixie_tla_syntax::visible_definition(spec, module, name) {
        Some(d) if d.params.is_empty() => Ok(d),
        Some(d) => Err(Missing::Parametrized {
            arity: d.params.len(),
        }),
        None => Err(Missing::NoSuch),
    }
}

/// The index of the state a lasso trace loops back to (issue #29):
/// the first state in which `__InLoop` holds. `__InLoop` becomes true on
/// the step **into** the loop's first repeated state, so the loop's start
/// is that state's index. `None` when no state has it – not a lasso.
fn loop_start(trace: &Trace) -> Option<usize> {
    trace
        .states
        .iter()
        .position(|st| matches!(st.get(&nixie_tla::Name::from(crate::temporal::IN_LOOP)), Some(v) if v == &nixie_tla::Value::Bool(true)))
}

/// Every empty-set literal reachable from `root`.
///
/// Explicit stack and pointer-deduplicated: a lowered term is a shared DAG.
fn collect_unsortable(root: &KeraRef, out: &mut Vec<KeraRef>) {
    let mut seen: std::collections::HashSet<*const Kera> = std::collections::HashSet::new();
    let mut stack = vec![root.clone()];
    while let Some(t) = stack.pop() {
        if !seen.insert(std::rc::Rc::as_ptr(&t)) {
            continue;
        }
        // `{}` is the motivating case – an empty set literal has no element
        // to take a sort from. `<<…>>` is here for a different reason: a tuple
        // literal *is* a sequence in TLA+, and which of the two it encodes to
        // is a question only the inferred type can answer.
        // `{}` is the motivating case – an empty set literal has no element
        // to take a sort from. `<<…>>` is here for a different reason: a tuple
        // literal *is* a sequence in TLA+, and which of the two it encodes to
        // is a question only the inferred type can answer. A recursive
        // function is here for a third: its sort has to be known *before* its
        // body is encoded, and the body is the only thing that would otherwise
        // reveal it.
        // A `FunAsSeq` node joins them for the same reason a `CHOOSE`'s
        // empty filter does: its element sort comes from the inferred
        // `Seq(a)` of the cast, not from anything the encoding can read off
        // the function value.
        // A variant node joins them: its datatype sort is the row's, which
        // only inference knows – a one-tag constructor does not know the
        // union it flows into.
        if matches!(
            t.as_ref(),
            Kera::Variant { .. } | Kera::VariantGet { .. } | Kera::VariantTag(_)
        ) {
            out.push(t.clone());
        }
        if matches!(t.as_ref(), Kera::Opaque(n, _) if n.as_str() == "FunAsSeq") {
            out.push(t.clone());
        }
        // A function set as a **value** (`w = [S -> T]`) has its element's
        // sorts only from inference when `S` or `T` is empty: there is no
        // key or value to take them from.
        if matches!(t.as_ref(), Kera::FunSet { .. }) {
            out.push(t.clone());
        }
        // `Gen(n)` and `$CaseNoMatch` have a sort only inference knows: the
        // generator's result unifies with what it is equated to, and the
        // unmatched arm's value with the `CASE` it closes.
        if matches!(
            t.as_ref(),
            Kera::Opaque(n, _)
                if matches!(n.as_str(), "Gen" | "$CaseNoMatch" | "Guess")
        ) {
            out.push(t.clone());
        }
        if matches!(t.as_ref(), Kera::SetEnum(xs) | Kera::Tuple(xs) if xs.is_empty())
            || matches!(
                t.as_ref(),
                Kera::Tuple(_)
                    | Kera::RecFun { .. }
                    | Kera::FunDef { .. }
                    // A `CHOOSE` whose filter came out empty has no member to
                    // take an element sort from; its own inferred type is the
                    // element type.
                    | Kera::Choose { .. }
                    | Kera::ChooseUnbounded { .. }
            )
        {
            out.push(t.clone());
        }
        stack.extend(t.as_ref().children().cloned());
    }
}

/// The `VARIABLE`-declared names of **every** module a specification loads,
/// not only the root: `test47.tla` EXTENDS `test47a`, which is where `x` is
/// declared, and a checker that only read the root's declarations would
/// treat `x` as a rigid `CONSTANT`. That misclassification is not cosmetic:
/// `x'` encodes to the same variable as `x`, the transition becomes a
/// self-loop, `Init /\ Next` is contradictory, and the deadlock check
/// (correctly, given that formula!) reported a step-0 deadlock – the first
/// wrong verdict of the pass, found by the corpus on the day it landed.
/// The free names used as a bounded quantifier's domain in the given terms
/// (issue #20 step 4): the candidate skolem subjects. Walked with an
/// explicit stack, pointer-deduplicated – a lowered term is a shared DAG.
fn quantifier_domain_names(roots: &[&KeraRef]) -> Vec<String> {
    let mut seen: std::collections::HashSet<*const Kera> = std::collections::HashSet::new();
    let mut out: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut stack: Vec<&KeraRef> = roots.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(Rc::as_ptr(t)) {
            continue;
        }
        if let Kera::Exists { set, .. } | Kera::Forall { set, .. } = t.as_ref()
            && let Kera::Var(n) = set.as_ref()
        {
            out.insert(n.to_string());
        }
        stack.extend(t.as_ref().children());
    }
    out.into_iter().collect()
}

/// Write one query as a standalone SMT-LIB file: the assertions, with their
/// free variables declared, so a surprising answer can be replayed in the
/// `nixie` CLI (or another solver) and attached to a report.
fn dump_query(path: &str, roots: &[nixie_core::TermId], tm: &TermManager) {
    use std::io::Write;
    let printer = nixie_core::smtlib::Printer::new(tm);
    let mut names: std::collections::BTreeMap<String, nixie_core::SortId> =
        std::collections::BTreeMap::new();
    for r in roots {
        for v in tm.free_vars(*r) {
            if let Some(d) = tm.get(v) {
                names.insert(printer.print_term(v), d.sort);
            }
        }
    }
    // The datatypes the variables' sorts name, declared – a record or a
    // variant the encoder built has a simple name now, and with its
    // declaration the file replays in the CLI as written.
    let mut datatypes: Vec<String> = Vec::new();
    for sort in names.values() {
        for decl in crate::sorts::datatype_declarations(*sort, tm) {
            if !datatypes.contains(&decl) {
                datatypes.push(decl);
            }
        }
    }
    // The subterms' sorts as well as the variables': a tuple built inside an
    // expression (the pair `SetAsFun` reads its graph through) is a datatype
    // no variable names, and a dump without its declaration does not replay
    // as written.
    let mut walked_sorts: Vec<nixie_core::SortId> = Vec::new();
    // Uninterpreted functions the assertions apply, declared with the arity
    // of their first application.
    let mut functions: std::collections::BTreeMap<
        String,
        (Vec<nixie_core::SortId>, nixie_core::SortId),
    > = std::collections::BTreeMap::new();
    let mut seen: std::collections::BTreeSet<nixie_core::TermId> = Default::default();
    let mut stack: Vec<nixie_core::TermId> = roots.to_vec();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let Some(node) = tm.get(t) else { continue };
        walked_sorts.push(node.sort);
        if let nixie_core::TermKind::Apply { func, args } = &node.kind {
            functions
                .entry(tm.resolve_str(*func).to_string())
                .or_insert_with(|| {
                    (
                        args.iter()
                            .map(|&a| tm.get(a).map(|n| n.sort))
                            .collect::<Option<Vec<_>>>()
                            .unwrap_or_default(),
                        node.sort,
                    )
                });
        }
        stack.extend(nixie_core::ast::traversal::get_children(&node.kind));
    }
    for sort in &walked_sorts {
        for decl in crate::sorts::datatype_declarations(*sort, tm) {
            if !datatypes.contains(&decl) {
                datatypes.push(decl);
            }
        }
    }
    if let Ok(mut f) = std::fs::File::create(path) {
        let _ = writeln!(f, "(set-logic ALL)");
        for decl in &datatypes {
            let _ = writeln!(f, "{decl}");
        }
        for (n, (arg_sorts, sort)) in &functions {
            let printed: Vec<String> = arg_sorts.iter().map(|s| printer.print_sort(*s)).collect();
            let _ = writeln!(
                f,
                "(declare-fun {n} ({}) {})",
                printed.join(" "),
                printer.print_sort(*sort)
            );
        }
        for (n, sort) in &names {
            let _ = writeln!(f, "(declare-fun {n} () {})", printer.print_sort(*sort));
        }
        for r in roots {
            let _ = writeln!(f, "(assert {})", printer.print_term(*r));
        }
        let _ = writeln!(f, "(check-sat)");
    }
}

/// The stuttering step of the specification, as a kernel equality (issue
/// #51): `UNCHANGED v` for the `[][Next]_v` subscript the roles name, and
/// `UNCHANGED <<every state variable>>` when they name none (`INIT`/`NEXT`,
/// which TLC reads as `[Next]_<every variable>`).
///
/// # Errors
///
/// [`SetupError::Lower`] when the subscript does not lower, and
/// [`SetupError::Level`] when it is not a state function: a primed subscript
/// is not a subscript (`[A]_x'` is not a TLA+ formula), and guessing one
/// would make the lasso over a specification nobody wrote.
pub(crate) fn stutter_step<'a>(
    subscript: Option<&nixie_tla_syntax::RoleSource<'a>>,
    spec: &'a LoadedSpec,
    module: &'a Module,
    low: &mut Lowerer<'a>,
) -> core::result::Result<KeraRef, SetupError> {
    let unchanged = match subscript {
        Some(role) => {
            let sub = lower_role(low, spec, module, role)?;
            if mentions_prime(&sub) {
                return Err(SetupError::Level {
                    name: role.describe(),
                    role: "the subscript of `[][Next]_v`",
                    found: "an action".to_string(),
                    wanted: "a state-level formula".to_string(),
                });
            }
            kernel_eq(Rc::clone(&sub), Kera::Prime(sub).rc())
        }
        None => {
            let vars = all_state_variables(spec);
            let parts: Vec<KeraRef> = vars
                .iter()
                .map(|name| {
                    let x = Kera::Var(Name::from(name.clone())).rc();
                    kernel_eq(Rc::clone(&x), Kera::Prime(x).rc())
                })
                .collect();
            Kera::And(parts).rc()
        }
    };
    Ok(unchanged)
}

/// `a = b` as a kernel node.
fn kernel_eq(a: KeraRef, b: KeraRef) -> KeraRef {
    Kera::Eq(a, b).rc()
}

/// The state variables of a specification: the `VARIABLE`s its root module
/// declares and the modules it transitively extends (`EXTENDS` re-exports
/// declarations), in the loader's dependency-first order. TLC's and
/// Apalache's set.
///
/// A variable of an instantiated module is not among them. Every one the
/// instantiated module declares is substituted – by a `WITH` clause or by
/// the same-named symbol at the instance, which the lowering insists on – so
/// none is ever free in a lowered term: `Product`'s `ThroughMutex`
/// substitutes Traps' `able` with a constant, and `able'` is no variable of
/// the product's state. Collected from every module, as it was, the explicit
/// search asked every action to determine such a variable and stopped at
/// `Init` with `able'` undetermined; and the bounded encoding carried it as
/// one more free name. A free name in a lowered term is a declared variable
/// of this closure or a declared constant; the first are here.
pub(crate) fn all_state_variables(spec: &LoadedSpec) -> Vec<String> {
    let Some(root) = spec.root_module() else {
        return Vec::new();
    };
    let closure: std::collections::HashSet<&str> = nixie_tla_syntax::extends_closure(spec, root)
        .into_iter()
        .map(|m| m.name.name.as_str())
        .collect();
    let mut out: Vec<String> = Vec::new();
    for (_, module) in &spec.modules {
        if !closure.contains(module.name.name.as_str()) {
            continue;
        }
        for unit in &module.units {
            if let UnitKind::VariableDecl(ids) = &unit.kind {
                for id in ids {
                    if !out.iter().any(|n| n == &id.name) {
                        out.push(id.name.clone());
                    }
                }
            }
        }
    }
    out
}

/// Whether a kernel term mentions `'` anywhere.
///
/// Useful for telling an `Init` predicate from an action.
#[must_use]
pub fn mentions_prime(term: &KeraRef) -> bool {
    let mut seen: std::collections::HashSet<*const Kera> = std::collections::HashSet::new();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(std::rc::Rc::as_ptr(t)) {
            continue;
        }
        if matches!(t.as_ref(), Kera::Prime(_)) {
            return true;
        }
        stack.extend(t.as_ref().children());
    }
    false
}

/// A configuration constant as a kernel term.
///
/// `None` for a value with no kernel form – only
/// [`ConfigValue::ModuleQualified`], which is recorded uninterpreted by the
/// parser precisely so that this decision is explicit here rather than
/// implied by a missing match arm.
///
/// # Model values
///
/// A bare identifier is a TLC **model value**: an uninterpreted constant,
/// distinct from every other model value and from every integer, string and
/// set (*Specifying Systems* §14.5.3). It becomes a string literal under a
/// reserved prefix, which is Apalache's encoding and costs nothing here
/// because distinct string literals are already distinct values in the
/// solver – the same mechanism floating-point literals use. The prefix is what
/// keeps a model value `n1` apart from a specification that genuinely writes
/// the string `"n1"`.
pub(crate) fn config_value_to_kera(v: &ConfigValue) -> Option<KeraRef> {
    nixie_core::stack_guard!(None);
    use std::rc::Rc;
    Some(match v {
        ConfigValue::Int(digits) => Rc::new(Kera::Int(digits.clone())),
        ConfigValue::Bool(b) => Rc::new(Kera::Bool(*b)),
        ConfigValue::Str(text) => Rc::new(Kera::Str(Name::from(text))),
        ConfigValue::ModelValue(name) => {
            Rc::new(Kera::Str(format!("{MODEL_VALUE_PREFIX}{name}").into()))
        }
        ConfigValue::Set(items) => {
            let mut out = Vec::with_capacity(items.len());
            for i in items {
                out.push(config_value_to_kera(i)?);
            }
            Rc::new(Kera::SetEnum(out))
        }
        ConfigValue::ModuleQualified { .. } => return None,
    })
}

/// The prefix that keeps a model value apart from a string of the same name.
///
/// Matches Apalache's `ConfigModelValue.STR_PREFIX`, so a specification read
/// by both tools sees the same distinctions.
pub const MODEL_VALUE_PREFIX: &str = "ModelValue_";

/// The `CONSTANT`-declared names of a module.
pub(crate) fn constant_names(module: &Module) -> std::collections::HashSet<&str> {
    module
        .constants()
        .into_iter()
        .map(|d| d.name.name.as_str())
        .collect()
}

/// The `name = expr` conjuncts of a lowered `ConstInit`, for the constants
/// `declared` names.
///
/// Only the *top level* of the conjunction, and only a bare name on one side.
/// A constant pinned by something less direct – `Cardinality(S) = 3` – is left
/// to the solver, which is where it belongs: this is substitution, and there
/// is nothing to substitute.
pub(crate) fn ground_bindings(
    body: &KeraRef,
    declared: &std::collections::HashSet<&str>,
) -> Vec<(String, KeraRef)> {
    let mut out = Vec::new();
    let mut stack = vec![body.clone()];
    while let Some(t) = stack.pop() {
        match t.as_ref() {
            Kera::And(xs) => stack.extend(xs.iter().cloned()),
            Kera::Eq(a, b) => {
                let named = |x: &KeraRef| match x.as_ref() {
                    Kera::Var(n) if declared.contains(n.as_str()) => Some(n.as_str().to_string()),
                    _ => None,
                };
                if let Some(n) = named(a) {
                    out.push((n, b.clone()));
                } else if let Some(n) = named(b) {
                    out.push((n, a.clone()));
                }
            }
            _ => {}
        }
    }
    out
}

/// SplitMix64: one step of the stream.
fn next_rand(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// SplitMix64's generator step, unused-stream form (kept for the seed's
/// first draw in `simulate`'s initialisation).
fn splitmix64(state: &mut u64) -> u64 {
    next_rand(state)
}

/// The top-level disjuncts of a transition: `\/ A \/ B` flattens to
/// `[A, B]`, and anything else is the one disjunct it is. A *sampled* step
/// takes exactly one, so the split is what makes "which one" a question the
/// PRNG can answer.
fn disjuncts_of(next: &KeraRef) -> Vec<KeraRef> {
    let mut out = Vec::new();
    let mut work = vec![Rc::clone(next)];
    while let Some(t) = work.pop() {
        if let Kera::Or(xs) = t.as_ref() {
            work.extend(xs.iter().map(Rc::clone));
        } else {
            out.push(t);
        }
    }
    // Reverse the worklist order so the disjuncts come out in source order.
    out.reverse();
    out
}

mod progress;
pub(crate) mod prove;
pub use prove::{ProductStats, SearchStats};

#[cfg(test)]
mod paranoid_tests;
