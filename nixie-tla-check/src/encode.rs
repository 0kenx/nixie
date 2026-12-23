//! Encoding KerA into Nixie's term language.
//!
//! Milestone 3 of `agent/memory/guides/tla-frontend-design.md`: the naive encoding, the first
//! point where the front end actually reaches the solver.
//!
//! # What is encoded, and what is declined
//!
//! The arithmetic and propositional fragment maps onto SMT integers and
//! booleans directly. Sets, functions, tuples and records do **not**: the
//! design doc's O3 keeps them in the kernel precisely so the encoder can hand
//! them to `nixie-theories`' set theory rather than expanding them into
//! quantifiers, and that theory integration is a later milestone.
//!
//! Until then every unencodable construct is **declined by name**. An encoder
//! that silently approximated would be the worst possible place for it: a
//! wrong answer from a model checker is exactly the outcome
//! `spec/system/overview.md` §3.7 calls a defect at any sample size.
//!
//! # Why the division operators line up
//!
//! TLA+ requires `a % b \in 0..b-1`, so `\div` rounds towards minus infinity.
//! SMT-LIB's `div`/`mod` on `Int` are Euclidean and give the same answers for
//! the positive divisors TLA+ defines. That is a genuine agreement, not an
//! assumption: `nixie-tla`'s evaluator pins the same semantics, and the
//! cross-check in `examples/encodecheck.rs` compares the two on every ground
//! definition of the corpora.

mod arith;
mod funs;
mod opaque;
mod quant;
mod records;
mod sets;

use crate::arena::{Member, SetCell, Value, cardinality, eq_values, ite_values, member_of};
use nixie_core::{SortId, TermId, TermManager};
use nixie_tla::kera::{ArithOp, CmpOp, FoldOver, Kera, KeraRef, Name, SetOp};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use thiserror::Error;

/// Why a kernel term could not be encoded.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EncodeError {
    /// A recursive walker was refused a level of the thread's stack
    /// budget (`nixie_base::stack`): the input nests too deeply for the
    /// stack this run has.
    #[error(
        "the stack budget was exhausted here: the input nests too deeply for this thread's stack"
    )]
    StackBudgetExhausted,
    /// A construct with no encoding yet.
    #[error("{0} has no encoding yet")]
    Unsupported(String),
    /// A free name whose sort could not be determined.
    #[error("`{0}` is free and its sort is unknown")]
    UnknownSort(String),
    /// Two values that had to be compared have different shapes.
    ///
    /// A type error the inferencer should have caught. Reported rather than
    /// answered `FALSE`, which would make a genuine equality unsatisfiable and
    /// could hide a counterexample.
    #[error("a set and a non-set were compared")]
    ShapeClash,
    /// A set whose candidate members cannot be enumerated.
    #[error("{0} has no enumerable members")]
    NotEnumerable(String),
    /// A set expression produced more candidates than the budget allows.
    #[error("a set expression exceeded the candidate budget of {limit}")]
    TooManyCandidates {
        /// The configured budget.
        limit: usize,
    },
    /// Nesting past the configured limit.
    #[error("the term nests deeper than the limit of {limit}")]
    DepthLimit {
        /// The configured limit.
        limit: usize,
    },
}

/// Result alias for encoding.
pub type Result<T> = core::result::Result<T, EncodeError>;

/// Default maximum encoding depth.
pub const DEFAULT_MAX_DEPTH: usize = 512;

/// The SMT name standing for `CHOOSE v : TRUE` read as a Boolean.
///
/// TLA+ says `CHOOSE` over a predicate nothing pins down picks *some* fixed
/// value, the same one wherever the expression is written -- so this is one
/// shared free constant, not a fresh one per occurrence. It is the `ELSE`
/// branch of `TLC!Assert`.
const CHOOSE_ANY_BOOL: &str = "@tla_choose_any_bool";

/// How set-valued terms reach the solver.
///
/// The two are kept side by side on purpose. The design doc's O3 is the claim
/// that a lazy theory beats the eager arena; that claim is only checkable if
/// the thing it replaces still exists and still answers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SetEncoding {
    /// Apalache's arena: a statically computed candidate list per set, with a
    /// Boolean per (candidate, set). Exact and quantifier-free, but it needs
    /// the candidates to be knowable *before* the solver runs – so it cannot
    /// represent a set-valued **state variable**, whose members are whatever
    /// the transition relation puts there.
    #[default]
    Arena,
    /// The solver's own finite-set theory (`SortKind::Set`). A set is a value
    /// with a sort, so a state variable can have one, and membership,
    /// `\cup`/`\cap`/`\`, extensional equality and cardinality are decided
    /// by the theory rather than expanded here.
    ///
    /// What it does not have is a comprehension: `{x \in S : P(x)}` and
    /// `{e(x) : x \in S}` have no native form, so they are declined in this
    /// mode rather than silently approximated.
    Native,
}

/// The identity a `CHOOSE x : x \\notin S` idiom is keyed by.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum UnboundedChooseKey {
    /// A ground set: its canonical member rendering, and the element sort.
    Ground(String, SortId),
    /// A symbolic set: its term, and the element sort.
    Term(TermId, SortId),
}

/// How one set-valued term came out.
///
/// Not the same thing as [`SetEncoding`], which says what a *new* set is built
/// as. A single problem routinely holds both: `1..3` has only an arena form
/// and a set-valued state variable only a native one.
#[derive(Debug, Clone)]
enum SetRepr {
    /// A candidate list.
    Arena(SetCell),
    /// A set-sorted SMT term.
    Native(TermId),
}

/// Default ceiling on the candidate members of a single set.
///
/// The encoding's size is driven by candidate counts, and they multiply:
/// `A \X B` is `|A| * |B|`, `SUBSET A` is `2^|A|`. A ceiling turns a blow-up
/// into a reported refusal rather than an out-of-memory kill.
pub(crate) const DEFAULT_MAX_CANDIDATES: usize = crate::frames::MAX_CANDIDATES;

/// How many members a `SUBSET`'s base may have for the powerset to be
/// expanded as a value: `2^8 = 256` subsets. The candidate budget above
/// would allow `2^12`, but each subset is a structured set the solver's
/// reduction relates to every other one (a witness per pair, a membership
/// axiom per set and element), and that product is cubic: `FoldSetInInit
/// .tla`'s `SUBSET (1..10)` – 1 024 subsets a step – grew past 4 GB and
/// aborted. A larger base is refused by name, as every blow-up is.
pub(crate) const POWERSET_BASE_MAX: usize = 8;

/// Encodes kernel terms into a [`TermManager`].
pub struct Encoder {
    /// Free names given a sort by the caller.
    sorts: HashMap<String, SortId>,
    /// Names declared `VARIABLE`, whose value differs from step to step.
    state: HashSet<String>,
    /// One SMT variable per (name, step). A constant has a single entry at
    /// step 0, because its value does not change.
    vars: HashMap<(String, u32), TermId>,
    /// The companion *domain* variable of a function-sorted name.
    ///
    /// A TLA+ function is a domain and a graph, and an SMT array is only the
    /// graph – so a function-typed `VARIABLE` needs two SMT variables, not
    /// one. Keyed exactly like [`Encoder::vars`], so a state variable gets a
    /// domain per step and a `CONSTANT` gets one for the whole unrolling:
    /// a constant function's domain cannot change either.
    var_domains: HashMap<(String, u32), TermId>,
    /// The step the term currently being encoded is read at. `'` raises it.
    step: u32,
    /// Whether any encoded term relied on a function's domain not being
    /// modelled. See [`Encoder::domain_unmodelled`].
    domain_unmodelled: bool,
    /// How set-valued terms are encoded.
    set_encoding: SetEncoding,
    /// Sorts for individual kernel nodes, keyed by pointer identity.
    ///
    /// A few terms do not carry enough information to sort themselves: `{}`
    /// is the whole motivation, since an empty set literal has no element to
    /// take an element sort from. Type inference knows, so the caller can say.
    node_sorts: HashMap<*const Kera, SortId>,
    /// Bound variables in scope, mapped to the value they stand for.
    ///
    /// A binder over a set is encoded once per candidate member, with the
    /// variable bound to that member – so the body is *instantiated*, not
    /// quantified. Lowering renames every binder uniquely, so a flat map
    /// needs no scope stack; what it does need is to be popped, because the
    /// same binder is entered once per member.
    bound: HashMap<Name, Rc<Value>>,
    /// Counter for the synthetic names [`Encoder::membership`] binds.
    fresh: u32,
    /// Ceiling on candidates in any one set.
    max_candidates: usize,
    max_depth: usize,
    depth: usize,
    /// Constraints the caller must assert alongside whatever it encoded.
    ///
    /// A recursive function is *defined* by equations rather than built as a
    /// value – `f[k] = body(k)` at every point of its domain – so encoding one
    /// produces a term (the array) and a set of facts about it. The facts have
    /// to reach the solver, and the encoder has no way to assert them itself.
    side: Vec<TermId>,
    /// Recursive functions already defined, so a second use reuses the array
    /// rather than defining a second one.
    recfuns: HashMap<(*const Kera, u32), (TermId, TermId)>,
    /// The shared constants behind `CHOOSE x : x \\notin S` occurrences,
    /// keyed by the set's identity so the same idiom over the same set is
    /// one value everywhere – which is what `CHOOSE`'s determinism
    /// requires. A ground set keys by its canonical value (two spellings,
    /// one constant); a symbolic one by its term.
    unbounded_chooses: HashMap<UnboundedChooseKey, TermId>,
    /// Domains whose member lists this encoder learned while encoding another
    /// constraint, keyed by the domain term.
    ///
    /// `f \in [S -> T]` pins `DOMAIN f = S` as an equation, which the solver
    /// reasons about but `candidates_of` cannot read back – a domain *variable*
    /// has no member list. Remembering the members the equation was built from
    /// is exact – the equation says precisely that the domain is the set of
    /// those members – and it is what lets a later `\A a \in DOMAIN f : …`
    /// over the same function enumerate instead of decline. This is the
    /// `TestHash2.tla` shape (`ConstInit` pins `hash` with `[S -> T]`, and
    /// `IsInjective` quantifies over `DOMAIN hash`).
    known_domains: HashMap<TermId, Vec<Member>>,
    /// The set variable named for a function value's domain selector, one per
    /// selector term (`normalize_fun`).
    fun_doms: HashMap<TermId, TermId>,
    /// How many `^` with a symbolic exponent were encoded, each with its
    /// unknown constant past `POW_UNROLL` (see `symbolic_power`); a
    /// counterexample that does not replay says so when this is non-zero.
    pow_tails: usize,
    /// Candidate universes for set-valued state variables (issue #20), by
    /// variable name: the frame analysis's derivation, consulted when an
    /// opaque set-sorted variable needs a candidate list.
    frames: crate::frames::Frames,
    /// The variables whose frames failed to materialise at encode time: an
    /// element that will not encode poisons the frame, which is removed, and
    /// the variable declines exactly as it did before frames existed.
    framing: std::collections::HashSet<String>,
    /// Reverse of [`Encoder::vars`]: the variable a set-sorted term is, and
    /// the step it was read at – what the frame lookup needs.
    var_of: HashMap<TermId, (String, u32)>,
    /// The **domain** side of a function-sorted state variable: its
    /// `name$dom` set term back to `(name, step)` (issue #20, step 5). A
    /// bounded quantifier over `DOMAIN b` meets exactly this term, and the
    /// function-frame key universe instantiates it.
    dom_of: HashMap<TermId, (String, u32)>,
}

/// Whether a kernel term mentions a skolem witness, walked with an explicit
/// stack and pointer deduplication (a lowered term is a shared DAG).
impl Encoder {
    /// Whether `root` reads a state variable, primed or not: its value is a
    /// function of the step it is read at.
    fn mentions_state(&self, root: &KeraRef) -> bool {
        let mut seen: std::collections::HashSet<*const Kera> = std::collections::HashSet::new();
        let mut stack = vec![root];
        while let Some(t) = stack.pop() {
            if !seen.insert(Arc::as_ptr(t)) {
                continue;
            }
            match t.as_ref() {
                Kera::Var(n) if self.state.contains(n.as_str()) => return true,
                Kera::Prime(_) => return true,
                _ => {}
            }
            stack.extend(t.as_ref().children());
        }
        false
    }
}

fn mentions_skolem_witness(root: &KeraRef) -> bool {
    let mut seen: std::collections::HashSet<*const Kera> = std::collections::HashSet::new();
    let mut stack = vec![root];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        if let Kera::Var(n) = t.as_ref()
            && nixie_tla::lower::is_skolem_witness(n.as_str())
        {
            return true;
        }
        stack.extend(t.as_ref().children());
    }
    false
}

impl Encoder {
    /// An encoder with no free names declared.
    #[must_use]
    pub fn new() -> Self {
        Self {
            sorts: HashMap::new(),
            state: HashSet::new(),
            vars: HashMap::new(),
            var_domains: HashMap::new(),
            step: 0,
            domain_unmodelled: false,
            set_encoding: SetEncoding::default(),
            node_sorts: HashMap::new(),
            bound: HashMap::new(),
            fresh: 0,
            side: Vec::new(),
            recfuns: HashMap::new(),
            unbounded_chooses: HashMap::new(),
            known_domains: HashMap::new(),
            fun_doms: HashMap::new(),
            pow_tails: 0,
            frames: crate::frames::Frames::default(),
            framing: std::collections::HashSet::new(),
            var_of: HashMap::new(),
            dom_of: HashMap::new(),
            max_candidates: DEFAULT_MAX_CANDIDATES,
            max_depth: DEFAULT_MAX_DEPTH,
            depth: 0,
        }
    }

    /// Choose how set-valued terms reach the solver.
    #[must_use]
    pub fn with_set_encoding(mut self, encoding: SetEncoding) -> Self {
        self.set_encoding = encoding;
        self
    }

    /// `b^e` for a symbolic `e`: exact for `0 <= e <= POW_UNROLL`, and one
    /// rigid unknown constant per occurrence beyond it (see the
    /// `ArithOp::Exp` arm).
    ///
    /// The powers are **named**, and their product equations are side
    /// constraints: a product under an `ite` is an atom the solver has no
    /// linear reading of (`(* b b)` in an untaken branch made the whole
    /// query `Unknown`), while `p2 = b * b` at the top is the nonlinear
    /// dispatch's ordinary business. The `ite` chain then only picks a
    /// variable.
    ///
    /// Not itself a named term with the chain as a side equation: tried,
    /// and the successor (deadlock) query – which needs a *model* of the
    /// equations rather than a refutation – went `Unknown`, where with the
    /// chain inline in the invariant it is `sat` at once.
    fn symbolic_power(&mut self, base: TermId, exp: TermId, tm: &mut TermManager) -> TermId {
        let int = tm.sorts.int_sort;
        let mut previous = tm.mk_int(1);
        // Not an uninterpreted function, which would be the exact shape
        // (a function of `b` and `e`): the solver has no reading of a
        // product and a function symbol together, and the whole query went
        // `Unknown` (`(* b b)` with `(t b e)` anywhere in it). A constant
        // per occurrence keeps the models a **superset** of the true ones –
        // every true model extends by reading each constant as its true
        // power – so an `Unsat` is a proof, and a `Sat` through a tail is
        // replayed with the true value.
        self.pow_tails += 1;
        let mut chain = tm.mk_var(&format!("@pow_tail_t{}_{}", base.0, exp.0), int);
        for k in 0..=POW_UNROLL {
            let power = if k == 0 {
                previous
            } else {
                let name = format!("@pow_{k}_t{}", base.0);
                let named = tm.mk_var(&name, int);
                let product = tm.mk_mul([previous, base]);
                self.side.push(tm.mk_eq(named, product));
                previous = named;
                named
            };
            let at_k = tm.mk_int(k);
            let here = tm.mk_eq(exp, at_k);
            chain = tm.mk_ite(here, power, chain);
        }
        chain
    }

    /// Whether a `^` with a symbolic exponent was encoded – one whose value
    /// past `POW_UNROLL` is an unknown constant to the solver and the true
    /// power to the replay.
    #[must_use]
    pub fn has_unknown_powers(&self) -> bool {
        self.pow_tails > 0
    }

    /// The constraints that the terms encoded so far depend on.
    ///
    /// Must be asserted alongside them, and **every time**: these are facts
    /// about terms, not a queue. Draining them was the first attempt, and it
    /// is wrong for a reason worth recording – the bounded check builds one
    /// solver per depth, so the equations produced while encoding `Init`
    /// reached the depth-0 query and then no other, leaving the recursive
    /// function an unconstrained array from depth 1 onwards. `Rec3.tla` then
    /// reported `Fib[1] = 2`, and the trace replay caught it.
    pub fn side_constraints(&self) -> &[TermId] {
        &self.side
    }

    /// The installed frames' subjects: the set-frame names, then the
    /// function-frame names (the paranoid containment probe enumerates
    /// them).
    pub fn framed_names(&self) -> (Vec<String>, Vec<String>) {
        (
            self.frames.universe.keys().cloned().collect(),
            self.frames.fun_universe.keys().cloned().collect(),
        )
    }

    /// Test-only: remove one element from a set frame's universe,
    /// simulating a bad analysis, so the paranoid containment probe's
    /// fail-closed path can be exercised on a frame that really does miss
    /// a member.
    #[cfg(test)]
    pub(crate) fn drop_frame_element_for_test(&mut self, name: &str, n: usize) {
        if let Some(u) = self.frames.universe.get_mut(name) {
            u.remove(n);
        }
    }

    /// Install the frame analysis's candidate universes (issue #20).
    ///
    /// Called once per [`crate::bmc::Bmc`] before the depth loop; the frames
    /// are kernel terms, so they encode per step on demand.
    pub fn set_frames(&mut self, frames: crate::frames::Frames) {
        self.frames = frames;
    }

    /// Tell the encoder the sort of one kernel node.
    ///
    /// Only consulted where a term cannot sort itself; see [`Encoder`]'s
    /// `node_sorts`.
    pub fn declare_node_sort(&mut self, node: &KeraRef, sort: SortId) {
        self.node_sorts.insert(Arc::as_ptr(node), sort);
    }

    /// Declare the sort of a rigid name – a `CONSTANT`, or a parameter.
    ///
    /// Its value is the same in every state, so it encodes to one SMT variable
    /// however many steps are unrolled.
    pub fn declare(&mut self, name: impl Into<String>, sort: SortId) {
        self.sorts.insert(name.into(), sort);
    }

    /// Declare the sort of a `VARIABLE`, whose value differs per step.
    ///
    /// A state variable encodes to a *family* of SMT variables, one per step,
    /// which is what makes an unrolling possible. Getting this distinction
    /// wrong in either direction is a soundness bug, not an inefficiency: a
    /// constant treated as a state variable can change value mid-trace, and a
    /// state variable treated as rigid can never change at all.
    pub fn declare_state(&mut self, name: impl Into<String>, sort: SortId) {
        let name = name.into();
        self.state.insert(name.clone());
        self.sorts.insert(name, sort);
    }

    /// The value of a state variable at a step, as the encoder sees it.
    ///
    /// # Errors
    ///
    /// As [`Encoder::encode`], for a variable the encoder has not declared.
    pub fn state_value_at(
        &mut self,
        var: &str,
        step: u32,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        self.step = step;
        let out = self.value(&Kera::Var(Name::from(var.to_string())).rc(), tm);
        self.step = 0;
        out
    }

    /// [`Self::encode_at`] with a name bound to a value for the duration: a
    /// trace invariant's parameter, bound to the trace so far.
    ///
    /// # Errors
    ///
    /// As [`Encoder::encode`].
    pub fn encode_at_with(
        &mut self,
        term: &KeraRef,
        name: &Name,
        value: Rc<Value>,
        step: u32,
        tm: &mut TermManager,
    ) -> Result<TermId> {
        let saved = self.bound.insert(name.clone(), value);
        let out = self.encode_at(term, step, tm);
        match saved {
            Some(v) => {
                self.bound.insert(name.clone(), v);
            }
            None => {
                self.bound.remove(name);
            }
        }
        out
    }

    /// Encode a term as read in state `step`.
    ///
    /// # Errors
    ///
    /// As [`Encoder::encode`].
    pub fn encode_at(&mut self, term: &KeraRef, step: u32, tm: &mut TermManager) -> Result<TermId> {
        self.depth = 0;
        self.step = step;
        let out = self.go(term, tm);
        self.step = 0;
        out
    }

    /// The SMT variable standing for `name` in state `step`, if it is declared.
    #[must_use]
    pub fn var_at(&self, name: &str, step: u32) -> Option<TermId> {
        let key = (name.to_string(), if self.flexible(name) { step } else { 0 });
        self.vars.get(&key).copied()
    }

    /// Whether a name gets one SMT variable **per step**: a `VARIABLE`, or a
    /// skolem witness (see [`nixie_tla::lower::is_skolem_witness`]), which
    /// stands for "some member at the step the quantifier is evaluated". A
    /// `CONSTANT` is one variable for the whole unrolling.
    fn flexible(&self, name: &str) -> bool {
        self.state.contains(name) || nixie_tla::lower::is_skolem_witness(name)
    }

    /// The names declared as state variables.
    pub fn state_names(&self) -> impl Iterator<Item = &str> {
        self.state.iter().map(String::as_str)
    }

    /// The sort a declared name was given, when it has one.
    #[must_use]
    pub fn declared_sort(&self, name: &str) -> Option<nixie_core::SortId> {
        self.sorts.get(name).copied()
    }

    /// Whether `name` is a `VARIABLE`: one SMT variable per step.
    #[must_use]
    pub fn is_state(&self, name: &str) -> bool {
        self.state.contains(name)
    }

    /// Every free name the caller gave a sort: the `VARIABLE`s and the
    /// `CONSTANT`s together.
    ///
    /// Both are needed to rebuild a state for replay. A constant does not
    /// change from step to step, but the evaluator still has to be told what
    /// it is, or the specification's own definitions cannot be evaluated at
    /// all.
    pub fn declared_names(&self) -> impl Iterator<Item = &str> {
        self.sorts.keys().map(String::as_str)
    }

    /// The companion **domain** term of a function-sorted name at `step`.
    ///
    /// An SMT array is only a graph. Reading a function back out of a model
    /// without this would give a total function over the whole index sort,
    /// which is a different value from the one the specification has.
    #[must_use]
    pub fn domain_at(&self, name: &str, step: u32) -> Option<TermId> {
        let key = (name.to_string(), if self.flexible(name) { step } else { 0 });
        self.var_domains.get(&key).copied()
    }

    /// Whether anything encoded so far depended on a function domain that the
    /// array encoding does not carry.
    ///
    /// A TLA+ function has a domain and `f[x]` outside it is *undefined*; an
    /// SMT array is total and returns some value. The encoding therefore
    /// admits behaviours the specification does not have, which can produce a
    /// spurious counterexample but can never hide a real one. Surfaced rather
    /// than logged, for the same reason `Bmc::dropped_assumptions` is: a
    /// caller deciding whether to trust a trace needs to know.
    #[must_use]
    pub fn domain_unmodelled(&self) -> bool {
        self.domain_unmodelled
    }

    /// Encode a kernel term.
    ///
    /// # Errors
    ///
    /// Returns the construct it could not encode, by name. Never approximates.
    pub fn encode(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<TermId> {
        self.depth = 0;
        self.go(term, tm)
    }

    /// Encode a kernel term to its full representation.
    ///
    /// Unlike [`Encoder::encode`] this accepts a set-valued term and hands
    /// back the candidate list, which is what a caller needs to compare two
    /// sets or to read one out of a model.
    ///
    /// # Errors
    ///
    /// As [`Encoder::encode`].
    pub fn encode_value(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<Rc<Value>> {
        self.depth = 0;
        self.value(term, tm)
    }

    /// Encode a term as read in state `step`, keeping its full representation.
    ///
    /// # Errors
    ///
    /// As [`Encoder::encode`].
    pub fn encode_value_at(
        &mut self,
        term: &KeraRef,
        step: u32,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        self.depth = 0;
        self.step = step;
        let out = self.value(term, tm);
        self.step = 0;
        out
    }

    /// Encode a term and require it to have an SMT sort of its own.
    ///
    /// A set has no sort – it is a candidate list – so anything that needs a
    /// `TermId` must go through here and gets a named refusal otherwise.
    fn go(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let v = self.value(term, tm)?;
        // An arena set at a node whose inferred sort is known reifies to the
        // native set it also is: the union of its guarded singletons, at
        // the element sort inference gave the node. That is what a function
        // **into** sets needs – `[t \in TxId |-> {}]`, `[f EXCEPT ![t] =
        // f[t] \cup {k}]` – and what a set-valued record field, tuple
        // component or `EXCEPT` value needs; before it, every one of them
        // declined "a set where a single value is needed" (KeyValueStore,
        // `mis.tla`'s `rem_nbrs` and `msgs`, `TestBags`, `Bug540`).
        if let Value::Set(cell) = &*v
            && let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied()
            && let Some(nixie_core::SortKind::Set(e)) = tm.sorts.get(sort).map(|s| s.kind.clone())
        {
            return self.native_set_of(&cell.members, e, tm);
        }
        self.reify(&v, tm)
    }

    /// A term whose value is a set, as one term at a sort the caller knows:
    /// [`Self::reify_at`] for a set-valued term, [`Self::go`] for the rest.
    fn value_at_sort(
        &mut self,
        term: &KeraRef,
        sort: SortId,
        tm: &mut TermManager,
    ) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let value = self.value(term, tm)?;
        match &*value {
            Value::Set(_) => self.reify_at(&value, sort, tm),
            _ => self.go(term, tm),
        }
    }

    /// A value as a single SMT term.
    ///
    /// A tuple and a record reify into a **single-constructor datatype**, one
    /// field per component. The structural form stays primary – it is what
    /// makes a literal index and an exact `DOMAIN` possible – and this is what
    /// it becomes when something needs a term: a member of a set of tuples, a
    /// record-valued state variable's new value, an operand of `=`.
    ///
    /// A set and a function are refused rather than reified: a set *has* a
    /// sort but its arena form is a candidate list rather than one term, and a
    /// function is a domain and a graph, so handing back the graph alone would
    /// drop the half that makes equality right.
    fn reify(&mut self, v: &Rc<Value>, tm: &mut TermManager) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match &**v {
            Value::Scalar(t) => Ok(*t),
            // A set with members that all carry one sort is the native set
            // of them (guarded singletons); an empty one, or one whose
            // members are structural with no sort of their own, has no
            // element sort to build the empty set at, and is refused.
            Value::Set(cell) => {
                let e = cell.members.first().and_then(|m| match &*m.value {
                    Value::Scalar(t) => Some(*t),
                    _ => None,
                });
                match e {
                    Some(t)
                        if cell
                            .members
                            .iter()
                            .all(|m| matches!(&*m.value, Value::Scalar(_))) =>
                    {
                        let sort = self.sort_of(t, tm)?;
                        self.native_set_of(&cell.members, sort, tm)
                    }
                    // A set of **sets** – `FiniteSetsExt`'s `KSubset(S, k)`,
                    // a filter over `SUBSET S` whose members are sets – is
                    // the native set of them, each member reified as the
                    // set it is, at the one element sort they share. An
                    // empty member takes that sort from a non-empty one;
                    // all empty is refused, as no sort can be read off.
                    _ if cell
                        .members
                        .iter()
                        .all(|m| matches!(&*m.value, Value::Set(_)))
                        && !cell.members.is_empty() =>
                    {
                        let mut element = None;
                        for m in &cell.members {
                            let Value::Set(inner) = &*m.value else {
                                continue;
                            };
                            if let Some(Value::Scalar(t)) = inner.members.first().map(|n| &*n.value)
                                && let Ok(s) = self.sort_of(*t, tm)
                            {
                                element = Some(s);
                                break;
                            }
                        }
                        let Some(element) = element else {
                            return Err(EncodeError::Unsupported(
                                "a set of empty sets, where a single value is needed: no \
                                 element sort to build the empty sets at"
                                    .into(),
                            ));
                        };
                        let set_sort = tm.sorts.set(element);
                        let mut reified = Vec::with_capacity(cell.members.len());
                        for m in &cell.members {
                            let t = self.reify_at(&m.value, set_sort, tm)?;
                            reified.push(Member {
                                value: Rc::new(Value::Scalar(t)),
                                present: m.present,
                            });
                        }
                        self.native_set_of(&reified, set_sort, tm)
                    }
                    _ => Err(EncodeError::Unsupported(
                        "a set where a single value is needed, with no element sort to build \
                             it at"
                            .into(),
                    )),
                }
            }
            // A function becomes one term – its domain and its graph under
            // one constructor – wherever a single value is needed: a member
            // of a set of functions (`SetAsFun`'s domain in `Test1226.tla`),
            // a record field (`Bug540.tla`'s `clients`), a tuple component.
            // Read back with `normalize_fun`, which every operator that
            // needs the pair calls first.
            Value::Fun { domain, array } => {
                let (domain, array) = (*domain, *array);
                let dom_sort = self.sort_of(domain, tm)?;
                let arr_sort = self.sort_of(array, tm)?;
                let (Some(nixie_core::SortKind::Set(d)), arr) = (
                    tm.sorts.get(dom_sort).map(|s| s.kind.clone()),
                    tm.sorts.get(arr_sort).map(|s| s.kind.clone()),
                ) else {
                    return Err(EncodeError::ShapeClash);
                };
                match arr {
                    Some(nixie_core::SortKind::Array { domain: key, range }) if key == d => {
                        let sort = crate::sorts::fun_sort(d, range, tm);
                        let name = tm
                            .sorts
                            .datatype_name(sort)
                            .ok_or(EncodeError::ShapeClash)?
                            .to_string();
                        Ok(tm.mk_dt_constructor(&name, [domain, array], sort))
                    }
                    _ => Err(EncodeError::Unsupported(
                        "a function whose domain and graph do not share one key sort".into(),
                    )),
                }
            }
            Value::Tuple(parts) => {
                let mut fields = Vec::with_capacity(parts.len());
                for (i, p) in parts.iter().enumerate() {
                    fields.push((crate::sorts::tuple_field(i), Rc::clone(p)));
                }
                self.reify_struct(&fields, tm)
            }
            Value::Record(entries) => {
                let mut fields = Vec::with_capacity(entries.len());
                for (name, p) in entries {
                    fields.push((crate::sorts::record_field(name), Rc::clone(p)));
                }
                self.reify_struct(&fields, tm)
            }
        }
    }

    /// A function value in the pair form, whatever form it arrived in: a
    /// function read out of a set, a record or a tuple is the datatype term
    /// `reify` built, and its domain and graph are the constructor's two
    /// fields. Anything else is returned as it came.
    ///
    /// The two fields are *named* as they are read: a fresh set variable is
    /// equated with the domain's selector, so the domain is a term the set
    /// reduction surveys and pairs with every literal it may be compared to –
    /// a selector the formula never mentions would be decided by EUF alone.
    fn normalize_fun(&mut self, v: Rc<Value>, tm: &mut TermManager) -> Result<Rc<Value>> {
        let Value::Scalar(t) = &*v else {
            return Ok(v);
        };
        let Ok(sort) = self.sort_of(*t, tm) else {
            return Ok(v);
        };
        let Some((d, _)) = crate::sorts::fun_sorts(sort, tm) else {
            return Ok(v);
        };
        let t = *t;
        let dom_sort = tm.sorts.set(d);
        let arr_sort = tm.sorts.array(
            d,
            crate::sorts::fun_sorts(sort, tm)
                .map(|(_, r)| r)
                .unwrap_or(d),
        );
        let dom = tm.mk_dt_selector(crate::sorts::FUN_DOM, t, dom_sort);
        let arr = tm.mk_dt_selector(crate::sorts::FUN_ARR, t, arr_sort);
        // One name per *selector term*, not per call: a nested function is
        // unpacked at every read (`network[x]` for each `x`, each step), and
        // a fresh set variable per read is a fresh opaque term the set
        // reduction pairs with every other – 236 of them took
        // `MC_LamportMutexTyped.tla` to 900 000 axioms and past the memory
        // cap.
        let named = match self.fun_doms.get(&dom) {
            Some(n) => *n,
            None => {
                let n = self.fresh;
                self.fresh = self.fresh.wrapping_add(1);
                let named = tm.mk_var(&format!("@fun_dom_{n}"), dom_sort);
                self.side.push(tm.mk_eq(named, dom));
                // A function *variable* unpacked: its domain's frame is the
                // variable's key universe, as for a pair-encoded one.
                if let Some((name, step)) = self.var_of.get(&t).cloned() {
                    self.dom_of.insert(named, (name, step));
                }
                self.fun_doms.insert(dom, named);
                named
            }
        };
        Ok(Rc::new(Value::Fun {
            domain: named,
            array: arr,
        }))
    }

    /// A value as a single SMT term **at a sort the caller already knows**.
    ///
    /// [`Self::reify`] has to read every sort off the value itself, and an
    /// empty set has none to read: `[In |-> {1}, Out |-> {}]` declined as "a
    /// set where a single value is needed". The sort is usually known to the
    /// caller – the element sort of the sequence a literal builds, the field
    /// sorts of the datatype that sort names – so it is passed down, and a set
    /// is built at the element sort it gives. Where the value and the sort
    /// disagree in shape, that is a shape clash, never a coercion.
    fn reify_at(&mut self, v: &Rc<Value>, sort: SortId, tm: &mut TermManager) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let built = match &**v {
            Value::Set(cell) => match tm.sorts.get(sort).map(|s| s.kind.clone()) {
                Some(nixie_core::SortKind::Set(e)) => self.native_set_of(&cell.members, e, tm)?,
                _ => return Err(EncodeError::ShapeClash),
            },
            Value::Tuple(_) | Value::Record(_) => {
                let Some(fields) = self.struct_fields(sort, tm) else {
                    return Err(EncodeError::ShapeClash);
                };
                let parts: Vec<(String, Rc<Value>)> = match &**v {
                    Value::Tuple(parts) => parts
                        .iter()
                        .enumerate()
                        .map(|(i, p)| (crate::sorts::tuple_field(i), Rc::clone(p)))
                        .collect(),
                    Value::Record(entries) => entries
                        .iter()
                        .map(|(k, p)| (crate::sorts::record_field(k), Rc::clone(p)))
                        .collect(),
                    _ => unreachable!("matched above"),
                };
                if parts.len() != fields.len() {
                    return Err(EncodeError::ShapeClash);
                }
                let mut args = Vec::with_capacity(parts.len());
                for ((name, p), (field, fs)) in parts.iter().zip(fields.iter()) {
                    if name != field {
                        return Err(EncodeError::ShapeClash);
                    }
                    args.push(self.reify_at(p, *fs, tm)?);
                }
                let name = tm
                    .sorts
                    .datatype_name(sort)
                    .ok_or(EncodeError::ShapeClash)?
                    .to_string();
                tm.mk_dt_constructor(&name, args, sort)
            }
            Value::Scalar(_) | Value::Fun { .. } => self.reify(v, tm)?,
        };
        if self.sort_of(built, tm)? != sort {
            return Err(EncodeError::ShapeClash);
        }
        Ok(built)
    }

    /// Build the datatype term for a structural value.
    ///
    /// The constructor's name is a function of the field names and their
    /// sorts, computed the same way [`crate::sorts::sort_of`] computes it –
    /// which is what makes the value the encoder builds and the sort the type
    /// checker assigned the *same* datatype rather than two that merely look
    /// alike.
    fn reify_struct(
        &mut self,
        fields: &[(String, Rc<Value>)],
        tm: &mut TermManager,
    ) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let mut args = Vec::with_capacity(fields.len());
        let mut sorts = Vec::with_capacity(fields.len());
        for (name, v) in fields {
            let t = self.reify(v, tm)?;
            sorts.push((name.clone(), self.sort_of(t, tm)?));
            args.push(t);
        }
        let sort = crate::sorts::declare_struct(&sorts, tm);
        let name = crate::sorts::struct_name(&sorts, tm);
        Ok(tm.mk_dt_constructor(&name, args, sort))
    }

    /// The datatype selector a TLA+ index names, if it is a literal.
    ///
    /// `t[2]` selects a tuple's second component and `r.f` its `f` field; both
    /// arrive here as an index expression. A non-literal index is `None`,
    /// which is a refusal rather than an approximation – a datatype has no
    /// dynamic field access, and picking one would be a guess.
    fn field_name(&self, index: &KeraRef) -> Option<String> {
        match index.as_ref() {
            Kera::Str(name) => Some(crate::sorts::record_field(name.as_str())),
            // Anything else is tried as a tuple index, which is an integer –
            // and one that need not be written as a literal, since a `.cfg`
            // substitution leaves arithmetic behind. A term that is not a
            // ground integer falls through to `None`, which is the refusal.
            _ => {
                let n = ground_int(index)?;
                let i = usize::try_from(&n).ok().filter(|k| *k >= 1)?;
                Some(crate::sorts::tuple_field(i - 1))
            }
        }
    }

    /// `t[index]` where `t` is a reified tuple or record.
    fn select_field(
        &mut self,
        t: TermId,
        sort: SortId,
        index: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        let Some(fields) = self.struct_fields(sort, tm) else {
            return Err(EncodeError::Unsupported(
                "an index into a datatype with no fields".into(),
            ));
        };
        let Some(want) = self.field_name(index) else {
            return Err(EncodeError::Unsupported(
                "a tuple or record indexed by a non-literal".into(),
            ));
        };
        let Some((name, fs)) = fields.iter().find(|(f, _)| *f == want) else {
            return Err(EncodeError::Unsupported(format!(
                "`{want}`, which this value does not have"
            )));
        };
        scalar(tm.mk_dt_selector(name, t, *fs))
    }

    /// The field names of a tuple-or-record datatype sort, in order.
    fn struct_fields(&self, sort: SortId, tm: &TermManager) -> Option<Vec<(String, SortId)>> {
        crate::sorts::struct_fields(sort, tm)
    }

    /// Encode a term as an arena candidate list, whatever the current mode.
    ///
    /// A bounded quantifier is the one construct that mixes cleanly: its
    /// *result* is a `Bool`, so the bound set can be enumerated by the arena
    /// while the body goes on using native set terms. Without this, native
    /// mode declines `\E x \in {1, 2, 3} : P` – a perfectly ordinary shape –
    /// purely because the theory has no comprehension.
    fn set_as_arena(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<SetCell> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let saved = std::mem::replace(&mut self.set_encoding, SetEncoding::Arena);
        let out = self.set(term, tm);
        self.set_encoding = saved;
        out
    }

    /// A set-valued term, in whichever representation it came out in.
    ///
    /// The two encodings are not a mode the whole problem is in – they are a
    /// property of each *term*. `1..3` only has an arena form (the theory has
    /// no range constructor) while a set-valued state variable only has a
    /// native one (its members are not knowable before the solver runs), and
    /// `x \in 1..3` has to work in either mode. Dispatching on the value
    /// rather than on the mode is what makes that true; dispatching on the
    /// mode made native mode decline a perfectly ordinary membership test.
    fn set_repr(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<SetRepr> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match &*self.value(term, tm)? {
            Value::Set(cell) => Ok(SetRepr::Arena(cell.clone())),
            Value::Scalar(t) if self.element_sort_of(*t, tm).is_ok() => Ok(SetRepr::Native(*t)),
            Value::Scalar(_) | Value::Tuple(_) | Value::Record(_) | Value::Fun { .. } => Err(
                EncodeError::NotEnumerable("a value used as a set".to_string()),
            ),
        }
    }

    /// Both operands of a binary set operation, in one representation.
    ///
    /// Native wins when either side is native, because a native set may be an
    /// opaque variable with no candidate list to fall back to, while an arena
    /// set can always be written out as a union of singletons.
    fn set_pair(
        &mut self,
        a: &KeraRef,
        b: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<(SetRepr, SetRepr)> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let (x, y) = (self.set_repr(a, tm)?, self.set_repr(b, tm)?);
        Ok(match (x, y) {
            (SetRepr::Arena(p), SetRepr::Native(q)) => {
                let elem = self.element_sort_of(q, tm)?;
                let p = self.native_set_of(&p.members, elem, tm)?;
                (SetRepr::Native(p), SetRepr::Native(q))
            }
            (SetRepr::Native(p), SetRepr::Arena(q)) => {
                let elem = self.element_sort_of(p, tm)?;
                let q = self.native_set_of(&q.members, elem, tm)?;
                (SetRepr::Native(p), SetRepr::Native(q))
            }
            same => same,
        })
    }

    /// Encode a term and require it to be a set.
    fn set(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<SetCell> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match &*self.value(term, tm)? {
            Value::Set(s) => Ok(s.clone()),
            // A set-sorted term where a candidate list is wanted. That is not
            // automatically a refusal: a term *this encoder built* is a union
            // of singletons, so its candidates can be read back off it. Only a
            // genuinely opaque one – a set variable – has none.
            Value::Scalar(t) => {
                let t = *t;
                match self
                    .framed_candidates(t, tm)
                    .or_else(|| self.candidates_of(t, 0, tm))
                {
                    Some(members) => Ok(SetCell { members }),
                    None => {
                        // `NIXIE_TLA_DEBUG_DROPS=1` names the term: which
                        // constructor the encoder could not read back is the
                        // first question every cell of this class asks.
                        if std::env::var_os("NIXIE_TLA_DEBUG_DROPS").is_some() {
                            eprintln!(
                                "[no candidate list] {}",
                                nixie_core::ast::pp::to_smt2(tm, t)
                            );
                        }
                        Err(EncodeError::NotEnumerable(
                            "a set-valued term with no candidate list to enumerate".to_string(),
                        ))
                    }
                }
            }
            Value::Tuple(_) | Value::Record(_) | Value::Fun { .. } => Err(
                EncodeError::NotEnumerable("a value used as a set".to_string()),
            ),
        }
    }

    /// The candidate list of a set-sorted term that is a **frame's own
    /// term**: a domain this encoder recorded, a framed set-valued variable
    /// at its step (issue #20), or the domain term of a function-valued
    /// variable with a key universe (issue #20, step 5). The frame never
    /// decides presence – every member is guarded by membership in the
    /// **real** variable – the set theory does.
    ///
    /// Read here, and not only in [`Self::set`], because the term reaches
    /// `set()` under structure too: `f @@ g` is defined over `DOMAIN f
    /// \cup DOMAIN g`, and a union whose left side is a domain term is
    /// read back through [`Self::candidates_of`], whose leaves are these.
    fn framed_candidates(&mut self, t: TermId, tm: &mut TermManager) -> Option<Vec<Member>> {
        nixie_core::stack_guard!(None);
        if let Some(members) = self.known_domains.get(&t) {
            return Some(members.clone());
        }
        if let Some((name, step)) = self.var_of.get(&t).cloned()
            && self.frames.universe.contains_key(&name)
        {
            return self.frame_members(&name, step, t, tm);
        }
        if let Some((name, step)) = self.dom_of.get(&t).cloned()
            && self.frames.fun_universe.contains_key(&name)
        {
            return self.fun_frame_members(&name, step, t, tm);
        }
        None
    }

    /// The universe's elements with the steps to read them at, for a
    /// quantifier (or an obligation) at `step`.
    ///
    /// An element that mentions no skolem witness is read at `step`. One
    /// that does was added by the transition of some earlier step – a
    /// witness is "some member at the step the quantifier is evaluated", one
    /// SMT variable per step, and the member it denotes stays in the set
    /// from then on – so it is read at every step `0..=step`: one too many,
    /// which only adds a candidate guarded by membership. Read at `step`
    /// alone it names the *next* transition's witness, not the member in
    /// the set: `Paxos/Consensus.tla` – `chosen' = {c}` under `\E v \in
    /// Value` – is falsified by the paranoid probe at step 1 that way.
    ///
    /// An element that reads a **state variable** is read at every step the
    /// same way, for the same reason: `t' = t \cup {Cardinality(t) + 1}` adds
    /// `Cardinality(t) + 1` *of the pre-state* of some earlier transition.
    /// Read at `step` alone it named `Cardinality(t@1) + 1`, a value never in
    /// `t@1 = {1}`, and `~(t \subseteq {})` – "some member of the universe is
    /// in `t@1`" – was refuted: a false `NoError` where Apalache and TLC
    /// report the violation at step 1.
    fn readings(&self, elems: &[KeraRef], step: u32) -> Vec<(KeraRef, u32)> {
        let mut out = Vec::with_capacity(elems.len());
        for e in elems {
            if mentions_skolem_witness(e) || self.mentions_state(e) {
                out.extend((0..=step).map(|at| (Arc::clone(e), at)));
            } else {
                out.push((Arc::clone(e), step));
            }
        }
        out
    }

    /// One universe element as a member value, at the container's element
    /// sort when it has one.
    ///
    /// The variable's element sort is the merged row's datatype, which has
    /// every tag the universe's elements carry. A one-tag `Variant` element
    /// is built **at this sort**: left at its own, the universe would hold
    /// members of several one-tag datatypes that the set's element sort
    /// cannot hold – and the containment obligation's one native set
    /// ([`Self::universe_set_at`]) could not be built at all (issue #20's
    /// three unstatable universes: `Bug1682.tla`'s `messages` and
    /// `Bug20190118.tla`'s `msgs`, whose keys are variant values). Without
    /// an element sort (`None`) the element is read as it stands.
    ///
    /// # Errors
    ///
    /// The payload does not encode, or encodes at another sort than the
    /// row's constructor for the tag takes – the element cannot be a member,
    /// and the caller declines ([`Self::frame_members`]'s rule: never a
    /// partial list).
    fn member_value(
        &mut self,
        e: &KeraRef,
        target: Option<SortId>,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        if let (Kera::Variant { tag, value }, Some(target)) = (e.as_ref(), target) {
            let Some(payload_sort) = crate::sorts::variant_ctor_payload(target, tag.as_str(), tm)
            else {
                return Err(EncodeError::Unsupported(format!(
                    "the variant row of sort {target:?} has no constructor for the tag `{tag}`"
                )));
            };
            let payload = self.value(value, tm)?;
            let reified = self.reify(&payload, tm)?;
            if self.sort_of(reified, tm)? != payload_sort {
                return Err(EncodeError::Unsupported(format!(
                    "a variant `{tag}` whose payload encodes at another sort than its row's"
                )));
            }
            return Ok(Rc::new(Value::Scalar(tm.mk_dt_constructor(
                &format!("@v_{tag}"),
                [reified],
                target,
            ))));
        }
        self.value(e, tm)
    }

    /// The arena cell of a framed set-valued variable at one step: the
    /// universe's elements, encoded at that step, each guarded by
    /// membership in the real variable term.
    ///
    /// `None` poisons the frame (see [`Encoder::framing`]) – an element that
    /// will not encode, or a re-entrant request for the same variable, means
    /// the universe cannot be materialised here, and the variable declines
    /// exactly as it did before frames existed. Never a partial list: a
    /// missing candidate could hide a member, which is the unsound
    /// direction.
    fn frame_members(
        &mut self,
        name: &str,
        step: u32,
        var_term: TermId,
        tm: &mut TermManager,
    ) -> Option<Vec<Member>> {
        nixie_core::stack_guard!(None);
        if !self.framing.insert(name.to_string()) {
            return None;
        }
        let elems = self.frames.universe.get(name)?.clone();
        let saved = std::mem::replace(&mut self.step, step);
        let readings = self.readings(&elems, step);
        let mut members = Vec::with_capacity(readings.len());
        let mut ok = true;
        // The variable's element sort – the merged row's datatype, which has
        // every tag the universe's elements carry. A one-tag `Variant`
        // element is built **at this sort**: left at its own, the universe
        // would hold members of several one-tag datatypes that the set's
        // element sort cannot hold.
        let elem_sort = self.sort_of(var_term, tm).ok().and_then(|sort| {
            match tm.sorts.get(sort).map(|s| s.kind.clone()) {
                Some(nixie_core::SortKind::Set(e)) => Some(e),
                _ => None,
            }
        });
        for (e, at) in &readings {
            self.step = *at;
            let v = match self.member_value(e, elem_sort, tm) {
                Ok(v) => v,
                Err(_) => {
                    ok = false;
                    break;
                }
            };
            let present = match &*v {
                Value::Scalar(e_term) => tm.mk_set_member(*e_term, var_term),
                structural => {
                    let v = Rc::new(structural.clone());
                    match self.reify(&v, tm) {
                        Ok(r) => tm.mk_set_member(r, var_term),
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
            };
            members.push(Member { value: v, present });
        }
        self.step = saved;
        self.framing.remove(name);
        ok.then_some(members)
    }

    /// The candidate universe of a framed variable at one step, as **one
    /// native set term** – every element unconditionally present (issue #20,
    /// step 6). This is the `U_k` of the containment obligation, not the
    /// guarded-members form a quantifier instantiates over: `v@k \subseteq
    /// U_k` is the promise the frame analysis makes, and the paranoid probe
    /// asks the solver to falsify exactly it.
    ///
    /// `None` when an element will not encode at this step – the obligation
    /// cannot be stated, and the caller fails closed.
    pub fn universe_set_at(
        &mut self,
        name: &str,
        step: u32,
        fun: bool,
        tm: &mut TermManager,
    ) -> Option<TermId> {
        let universe = if fun {
            self.frames.fun_universe.get(name)?.clone()
        } else {
            self.frames.universe.get(name)?.clone()
        };
        // `NIXIE_TLA_DEBUG_DROPS=1` names the element and stage that kept the
        // obligation from being stated (issue #20's three unstatable
        // universes were found this way): `None` alone is a refusal with
        // nothing to chase.
        let debug = std::env::var_os("NIXIE_TLA_DEBUG_DROPS").is_some();
        // The containing term is the set variable for a set frame and the
        // **domain** variable for a function frame – the array is not a
        // set and has no element sort. Read first: the element sort decides
        // which candidates are members at all.
        let holder = if fun {
            self.domain_at(name, step)
        } else {
            self.var_at(name, step)
        };
        let Some(holder) = holder else {
            if debug {
                eprintln!(
                    "[frame] `{name}` at step {step}: {} has no term at this step",
                    if fun { "its domain" } else { "the variable" }
                );
            }
            return None;
        };
        let elem = match self.element_sort_of(holder, tm) {
            Ok(sort) => sort,
            Err(err) => {
                if debug {
                    eprintln!(
                        "[frame] `{name}` at step {step}: its element sort does not encode: {err}"
                    );
                }
                return None;
            }
        };
        let saved = std::mem::replace(&mut self.step, step);
        let readings = self.readings(&universe, step);
        let mut members = Vec::with_capacity(readings.len());
        let mut ok = true;
        for (e, at) in &readings {
            self.step = *at;
            let v = match self.member_value(e, Some(elem), tm) {
                Ok(v) => v,
                Err(err) => {
                    if debug {
                        eprintln!(
                            "[frame] `{name}` at step {step}: the element {e:?} (read at step \
                             {at}) is no member at the element sort {elem:?}: {err}"
                        );
                    }
                    ok = false;
                    break;
                }
            };
            let scalar = match &*v {
                Value::Scalar(t) => *t,
                structural => {
                    let v = Rc::new(structural.clone());
                    match self.reify(&v, tm) {
                        Ok(r) => r,
                        Err(err) => {
                            if debug {
                                eprintln!(
                                    "[frame] `{name}` at step {step}: the element {e:?} (read at \
                                     step {at}) is the structural value {structural:?}, which \
                                     does not reify: {err}"
                                );
                            }
                            ok = false;
                            break;
                        }
                    }
                }
            };
            // A member at another sort than the element's is not a member of
            // this set, and the obligation could not be stated with it
            // (`native_set_of` would refuse the whole set): declined, never
            // left out – a candidate the analysis named might be the one
            // member that escapes.
            let sort = tm.get(scalar).map(|d| d.sort);
            if sort != Some(elem) {
                if debug {
                    eprintln!(
                        "[frame] `{name}` at step {step}: the candidate {e:?} (read at step {at}) \
                         encodes at sort {} ({}), not the element sort {} ({elem:?}); the \
                         obligation cannot be stated",
                        sort.map(|s| crate::sorts::render_sort(s, tm))
                            .unwrap_or_default(),
                        sort.map(|_| "").unwrap_or("none"),
                        crate::sorts::render_sort(elem, tm),
                    );
                }
                ok = false;
                break;
            }
            members.push(Member {
                value: Rc::new(Value::Scalar(scalar)),
                present: tm.mk_bool(true),
            });
        }
        self.step = saved;
        if !ok || members.is_empty() {
            if debug && members.is_empty() {
                eprintln!(
                    "[frame] `{name}` at step {step}: the universe has {} reading(s) and no \
                     member at its element sort",
                    readings.len()
                );
            }
            return None;
        }
        match self.native_set_of(&members, elem, tm) {
            Ok(t) => Some(t),
            Err(err) => {
                if debug {
                    eprintln!(
                        "[frame] `{name}` at step {step}: the universe of {} member(s) does not \
                         encode as one native set: {err}",
                        members.len()
                    );
                }
                None
            }
        }
    }

    /// The arena cell of a function-sorted state variable's domain at one
    /// step: the key universe's elements, encoded at that step, each guarded
    /// by membership in the **real** domain term (issue #20, step 5).
    ///
    /// `None` poisons the frame, exactly as [`Encoder::frame_members`] does:
    /// never a partial list – a missing key could hide a member, which is
    /// the unsound direction.
    fn fun_frame_members(
        &mut self,
        name: &str,
        step: u32,
        dom_term: TermId,
        tm: &mut TermManager,
    ) -> Option<Vec<Member>> {
        nixie_core::stack_guard!(None);
        if !self.framing.insert(format!("{name}$dom")) {
            return None;
        }
        let elems = self.frames.fun_universe.get(name)?.clone();
        let saved = std::mem::replace(&mut self.step, step);
        let readings = self.readings(&elems, step);
        let mut members = Vec::with_capacity(readings.len());
        let mut ok = true;
        for (e, at) in &readings {
            self.step = *at;
            let v = match self.value(e, tm) {
                Ok(v) => v,
                Err(_) => {
                    ok = false;
                    break;
                }
            };
            let present = match &*v {
                Value::Scalar(e_term) => tm.mk_set_member(*e_term, dom_term),
                structural => {
                    let v = Rc::new(structural.clone());
                    match self.reify(&v, tm) {
                        Ok(r) => tm.mk_set_member(r, dom_term),
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
            };
            members.push(Member { value: v, present });
        }
        self.step = saved;
        self.framing.remove(&format!("{name}$dom"));
        ok.then_some(members)
    }

    /// Read an arena candidate list back off a set-sorted term.
    ///
    /// A candidate list with each ground value named once, its presence
    /// the disjunction of the presences it had.
    ///
    /// Sound because membership is a disjunction over the candidates, and
    /// worth it because a union of a frame's members with a literal's leaves
    /// the same value twice – `f @@ g` over `DOMAIN f \cup DOMAIN g`, with
    /// `f`'s frame holding `2` under `2 \in DOMAIN f` and `g`'s domain
    /// holding `2` outright: merged, the guard is `true`, and the function
    /// constructor's store and the domain's singleton lose their `ite`
    /// (`Test951.tla`'s `myfun @@ [e \in 2..4 |-> 42]`: seven guarded
    /// stores a step, four after, three of them plain).
    fn merge_members(&mut self, xs: Vec<Member>, tm: &mut TermManager) -> Vec<Member> {
        let mut out: Vec<Member> = Vec::with_capacity(xs.len());
        for m in xs {
            let same = out.iter_mut().find(|kept| match (&*kept.value, &*m.value) {
                (Value::Scalar(a), Value::Scalar(b)) => a == b || same_ground_value(*a, *b, tm),
                _ => false,
            });
            match same {
                Some(kept) => kept.present = tm.mk_or([kept.present, m.present]),
                None => out.push(m),
            }
        }
        out
    }

    /// The inverse of [`Encoder::native_set_of`], and the reason the hybrid
    /// works at all: a bounded quantifier is *instantiated* per candidate, so
    /// `\A i \in DOMAIN f : P(i)` needs a candidate list for a domain that
    /// is, by now, a set-sorted term. Every set this encoder builds is a union
    /// of (conditional) singletons – the normal form CVC5 uses for a set
    /// constant – so the list is recoverable exactly.
    ///
    /// `None` for anything else, which is an honest refusal rather than an
    /// approximation: a set *variable* has no candidate list, and inventing
    /// one would check a different specification.
    fn candidates_of(
        &mut self,
        set: TermId,
        depth: usize,
        tm: &mut TermManager,
    ) -> Option<Vec<Member>> {
        nixie_core::stack_guard!(None);
        use nixie_core::TermKind;
        // The term was built by this encoder, so it is as deep as the
        // specification is; bounded anyway, and a refusal beyond the bound.
        if depth > self.max_depth {
            return None;
        }
        let kind = tm.get(set).map(|t| t.kind.clone())?;
        match kind {
            TermKind::SetEmpty(_) => Some(Vec::new()),
            TermKind::SetSingleton(e) => Some(vec![Member {
                value: Rc::new(Value::Scalar(e)),
                present: tm.mk_bool(true),
            }]),
            TermKind::SetUnion(a, b) => {
                let mut xs = self.candidates_of(a, depth + 1, tm)?;
                xs.extend(self.candidates_of(b, depth + 1, tm)?);
                let xs = self.merge_members(xs, tm);
                (xs.len() <= self.max_candidates).then_some(xs)
            }
            // The same three rules the arena uses for `\cup`, `\cap` and
            // `\`: an intersection keeps the left candidates guarded by
            // membership on the right, a difference by its negation.
            TermKind::SetInter(a, b) => {
                let xs = self.candidates_of(a, depth + 1, tm)?;
                self.guard_by_membership(xs, b, false, tm)
            }
            TermKind::SetMinus(a, b) => {
                let xs = self.candidates_of(a, depth + 1, tm)?;
                self.guard_by_membership(xs, b, true, tm)
            }
            // A conditional set contributes each branch under its condition.
            TermKind::Ite(c, a, b) => {
                let not_c = tm.mk_not(c);
                let mut out = Vec::new();
                for (guard, side) in [(c, a), (not_c, b)] {
                    for m in self.candidates_of(side, depth + 1, tm)? {
                        out.push(Member {
                            present: tm.mk_and([guard, m.present]),
                            value: m.value,
                        });
                    }
                }
                (out.len() <= self.max_candidates).then_some(out)
            }
            // A leaf the structure was built over: a frame's own term, read
            // through its frame.
            _ => self.framed_candidates(set, tm),
        }
    }

    /// The candidate list of a native **subset witness** – `base \cap f`
    /// with `f` a skolem witness, what the skolemizing pass writes a
    /// positive `\E b \in SUBSET base` as (issue #185) – when its base has
    /// one: the base's candidates, each guarded by membership in `f`. `None`
    /// for any other term, and for a base with no candidate list.
    fn subset_witness_candidates(
        &mut self,
        set: TermId,
        tm: &mut TermManager,
    ) -> Option<Vec<Member>> {
        nixie_core::stack_guard!(None);
        let nixie_core::TermKind::SetInter(_, f) = tm.get(set)?.kind.clone() else {
            return None;
        };
        let (name, _) = self.var_of.get(&f)?;
        if !nixie_tla::lower::is_skolem_witness(name) {
            return None;
        }
        self.candidates_of(set, 0, tm)
    }

    /// Whether `s` is `DOMAIN f` for a sequence-typed `f`, by the type
    /// inference gave the node.
    fn sequence_domain(&mut self, s: &KeraRef, tm: &mut TermManager) -> Result<bool> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match s.as_ref() {
            Kera::Domain(f) => {
                let v = self.value(f, tm)?;
                Ok(match &*v {
                    Value::Scalar(t) => {
                        crate::sorts::seq_element(self.sort_of(*t, tm)?, tm).is_some()
                    }
                    _ => false,
                })
            }
            _ => Ok(false),
        }
    }

    /// The element sort of a domain that has no candidate list, for the
    /// variable a symbolic quantifier binds.
    ///
    /// # Errors
    ///
    /// A domain that is neither a range, a sequence's nor a native set: no
    /// sort to quantify over, so the binder declines as before.
    fn symbolic_element_sort(&mut self, set: &KeraRef, tm: &mut TermManager) -> Result<SortId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match set.as_ref() {
            Kera::Range(..) => Ok(tm.sorts.int_sort),
            Kera::Domain(_) if self.sequence_domain(set, tm)? => Ok(tm.sorts.int_sort),
            // A comprehension's elements are its base's, a variant filter's
            // are the tag's payload, a binary set operation's are its
            // operands'.
            Kera::Filter { set, .. } => self.symbolic_element_sort(set, tm),
            Kera::VariantFilter { tag, set } => {
                let base = self.symbolic_element_sort(set, tm)?;
                crate::sorts::variant_ctor_payload(base, tag.as_str(), tm).ok_or_else(|| {
                    EncodeError::Unsupported(format!(
                        "`VariantFilter` on a variant row without the tag `{tag}`"
                    ))
                })
            }
            Kera::SetBin(_, a, b) => self
                .symbolic_element_sort(a, tm)
                .or_else(|_| self.symbolic_element_sort(b, tm)),
            _ => match self.set_repr(set, tm)? {
                SetRepr::Native(t) => self.element_sort_of(t, tm),
                SetRepr::Arena(_) => Err(EncodeError::Unsupported(
                    "a quantifier domain with no sort".into(),
                )),
            },
        }
    }

    /// `x \in S` for the symbolic route, through the structure of `S` where
    /// `S` has no native term of its own: a filter is its base and its
    /// predicate with `x` for the binder (`x \in {v \in B : P} <=> x \in
    /// B /\ P(x)`), a binary set operation is its operands' memberships, a
    /// variant filter is "the payload of a same-tag member" as one
    /// existential over the base. Everything else goes through the ordinary
    /// `\in` dispatch.
    ///
    /// # Errors
    ///
    /// A part that does not encode.
    fn symbolic_membership(
        &mut self,
        v: &KeraRef,
        set: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match set.as_ref() {
            Kera::Filter {
                var: binder,
                set: base,
                pred,
            } => {
                let in_base = self.symbolic_membership(v, base, tm)?;
                // The element as a term at the base's element sort: an
                // empty set written as the element (`{} \notin {s \in SUBSET
                // S : Cardinality(s) = k}`) has no sort of its own to be
                // reified at.
                let x = match self.symbolic_element_sort(base, tm) {
                    Ok(sort) => self.value_at_sort(v, sort, tm)?,
                    Err(e) => {
                        let _ = e;
                        self.go(v, tm)?
                    }
                };
                let p = self.with_bound(binder, Rc::new(Value::Scalar(x)), pred, tm)?;
                let Value::Scalar(p) = &*p else {
                    return Err(EncodeError::Unsupported("a set-valued predicate".into()));
                };
                Ok(tm.mk_and([in_base, *p]))
            }
            Kera::VariantFilter { tag, set: base } => {
                // `(exists w (and (member w base) (is@tag w) (= x (@vp w))))`
                let base_sort = self.symbolic_element_sort(base, tm)?;
                let payload_sort = crate::sorts::variant_ctor_payload(base_sort, tag.as_str(), tm)
                    .ok_or_else(|| {
                        EncodeError::Unsupported(format!(
                            "`VariantFilter` on a variant row without the tag `{tag}`"
                        ))
                    })?;
                let wname = Name::from(format!("@@q{}_w", self.fresh));
                self.fresh = self.fresh.wrapping_add(1);
                let w = tm.mk_var(wname.as_str(), base_sort);
                let w_term = Arc::new(Kera::Var(wname.clone()));
                let saved = self.bound.insert(wname.clone(), Rc::new(Value::Scalar(w)));
                let in_base = self.symbolic_membership(&w_term, base, tm);
                match saved {
                    Some(prev) => {
                        self.bound.insert(wname.clone(), prev);
                    }
                    None => {
                        self.bound.remove(&wname);
                    }
                }
                let in_base = in_base?;
                let x = self.go(v, tm)?;
                let tester = tm.mk_dt_tester(&format!("@v_{tag}"), w);
                let payload = tm.mk_dt_selector("@vp", w, payload_sort);
                let same = tm.mk_eq(x, payload);
                let body = tm.mk_and([in_base, tester, same]);
                Ok(tm.mk_exists([(wname.as_str(), base_sort)], body))
            }
            Kera::SetBin(op, a, b) => {
                let x = self.symbolic_membership(v, a, tm)?;
                let y = self.symbolic_membership(v, b, tm)?;
                Ok(match op {
                    SetOp::Union => tm.mk_or([x, y]),
                    SetOp::Intersect => tm.mk_and([x, y]),
                    SetOp::Difference => {
                        let not_y = tm.mk_not(y);
                        tm.mk_and([x, not_y])
                    }
                })
            }
            _ => {
                let in_set = self.value(&Kera::In(Arc::clone(v), Arc::clone(set)).rc(), tm)?;
                match &*in_set {
                    Value::Scalar(t) => Ok(*t),
                    _ => Err(EncodeError::Unsupported("a set-valued predicate".into())),
                }
            }
        }
    }

    /// A bounded quantifier over a domain with **no candidate list**, as a
    /// quantifier of the solver's own: the binder becomes one SMT variable,
    /// the domain a membership atom on it, and the body is encoded once with
    /// the variable bound – so every `\`in`, select and side constraint the
    /// body produces is the same term it would be under instantiation.
    ///
    /// `\A x \in S : P` is `(forall ((x T)) (=> (member x S) P))` and `\E`
    /// its dual. For the questions a bounded check asks this is exact where
    /// instantiation would have been: a violated invariant's `\E` is
    /// skolemized and a model is a model, a refuted one is refuted; a `\A`
    /// asserted in `Init`/`Next` is decided by the solver's quantifier
    /// machinery, and when it cannot certify a model the verdict is its own
    /// `Unknown` – never a guess. Before this, such a binder declined: the
    /// domain of a sequence, `1..n` for a symbolic `n`, a native set reached
    /// through a select (`unchecked[self]` in `Test1425.tla`).
    ///
    /// # Errors
    ///
    /// The domain has no sort, or the body encodes to a non-Boolean.
    fn quantify_symbolic(
        &mut self,
        universal: bool,
        var: &Name,
        set: &KeraRef,
        body: &KeraRef,
        why: &str,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let elem_sort = self
            .symbolic_element_sort(set, tm)
            .map_err(|_| EncodeError::NotEnumerable(why.to_string()))?;
        // A name no state variable or witness can carry: the reserved
        // prefix keeps the two apart in the decoder.
        let name = Name::from(format!("@@q{}_{}", self.fresh, var));
        self.fresh = self.fresh.wrapping_add(1);
        let x = tm.mk_var(name.as_str(), elem_sort);
        let v = Arc::new(Kera::Var(var.clone()));
        let saved = self.bound.insert(var.clone(), Rc::new(Value::Scalar(x)));
        // Membership through the domain's structure: the native set, the
        // range, the sequence window and a comprehension each read as they
        // do everywhere.
        let in_set = self.symbolic_membership(&v, set, tm)?;
        let side_before = self.side.len();
        let b = self.value(body, tm)?;
        // The body's own side constraints mention the bound variable and
        // belong inside the quantifier; asserted at the top, the variable
        // would be a free constant and the constraint a statement about
        // that one value.
        let sides = self.side.split_off(side_before);
        match saved {
            Some(prev) => {
                self.bound.insert(var.clone(), prev);
            }
            None => {
                self.bound.remove(var);
            }
        }
        let Value::Scalar(b) = &*b else {
            return Err(EncodeError::Unsupported("a set-valued predicate".into()));
        };
        let b = if sides.is_empty() {
            *b
        } else {
            let sides = tm.mk_and(sides);
            tm.mk_and([*b, sides])
        };
        let q = if universal {
            let not_in = tm.mk_not(in_set);
            let guarded = tm.mk_or([not_in, b]);
            tm.mk_forall([(name.as_str(), elem_sort)], guarded)
        } else {
            let guarded = tm.mk_and([in_set, b]);
            tm.mk_exists([(name.as_str(), elem_sort)], guarded)
        };
        scalar(q)
    }

    /// Strengthen each candidate by membership (or non-membership) in `other`.
    ///
    /// `None` if a candidate has no SMT term to test with, which cannot happen
    /// for a list [`Encoder::candidates_of`] built – every one of those comes
    /// from a singleton. Refused rather than left unguarded all the same: an
    /// unguarded candidate is claimed *present* when it may not be, and a
    /// spurious member of the set an invariant quantifies over can satisfy an
    /// existential that should have failed, which hides a violation.
    fn guard_by_membership(
        &mut self,
        members: Vec<Member>,
        other: TermId,
        negated: bool,
        tm: &mut TermManager,
    ) -> Option<Vec<Member>> {
        let mut out = Vec::with_capacity(members.len());
        for m in members {
            let Value::Scalar(e) = &*m.value else {
                return None;
            };
            let inside = tm.mk_set_member(*e, other);
            let g = if negated { tm.mk_not(inside) } else { inside };
            let present = tm.mk_and([m.present, g]);
            out.push(Member {
                present,
                value: m.value,
            });
        }
        Some(out)
    }

    fn value(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        self.depth += 1;
        if self.depth > self.max_depth {
            self.depth -= 1;
            return Err(EncodeError::DepthLimit {
                limit: self.max_depth,
            });
        }
        let out = self.go_inner(term, tm);
        self.depth -= 1;
        if let Err(e) = &out
            && std::env::var_os("NIXIE_TLA_DEBUG_DROPS").is_some()
            && matches!(
                e,
                EncodeError::NotEnumerable(_) | EncodeError::Unsupported(_)
            )
        {
            let text = format!("{term:?}");
            eprintln!(
                "[encode error at depth {}] {e}: {}",
                self.depth,
                &text[text.len().saturating_sub(700)..]
            );
        }
        out
    }

    /// Build a set, refusing one that outgrew the candidate budget.
    fn mk_set(&self, members: Vec<Member>) -> Result<Rc<Value>> {
        if members.len() > self.max_candidates {
            return Err(EncodeError::TooManyCandidates {
                limit: self.max_candidates,
            });
        }
        Ok(Rc::new(Value::Set(SetCell { members })))
    }

    /// Encode `body` once with `var` bound to `value`.
    ///
    /// This is instantiation, not quantification: the body is encoded afresh
    /// for each candidate member, which is what keeps the result quantifier-free
    /// and lets the propositional structure do the work.
    fn with_bound(
        &mut self,
        var: &Name,
        value: Rc<Value>,
        body: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let saved = self.bound.insert(var.clone(), value);
        let out = self.value(body, tm);
        match saved {
            Some(v) => self.bound.insert(var.clone(), v),
            None => self.bound.remove(var),
        };
        out
    }

    /// Encode `body` once with two names bound at the same time.
    ///
    /// A fold's operator takes an accumulator and an element, and the two have
    /// to be in scope together. Nesting [`Encoder::with_bound`] would do it,
    /// but it also has to *unbind* in the right order, and doing that by hand
    /// at the call site is how a binding leaks.
    fn with_two_bound(
        &mut self,
        first: &Name,
        fv: Rc<Value>,
        second: &Name,
        sv: Rc<Value>,
        body: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let saved_first = self.bound.insert(first.clone(), fv);
        let saved_second = self.bound.insert(second.clone(), sv);
        let out = self.value(body, tm);
        match saved_second {
            Some(v) => self.bound.insert(second.clone(), v),
            None => self.bound.remove(second),
        };
        match saved_first {
            Some(v) => self.bound.insert(first.clone(), v),
            None => self.bound.remove(first),
        };
        out
    }

    /// The components of a **literal** sequence, for the right-hand side of
    /// `\o`.
    ///
    /// Read off the kernel term where it is a tuple literal, so it works
    /// whichever shape the literal encoded to – and refused otherwise, since a
    /// symbolic sequence has no statically known number of elements to append.
    fn seq_items(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<Vec<Rc<Value>>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        if let Kera::Tuple(xs) = term.as_ref() {
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                out.push(self.value(x, tm)?);
            }
            return Ok(out);
        }
        match &*self.value(term, tm)? {
            Value::Tuple(items) => Ok(items.clone()),
            _ => Err(EncodeError::Unsupported(
                "`\\o` with a right side that is not a literal sequence".into(),
            )),
        }
    }

    /// Equality of two sequences in the datatype shape: same length, and
    /// the same element at every index – `fun[off + i]` on each side. The
    /// datatype's own equality compares the graphs and the offsets, which is
    /// not TLA+'s: `SubSeq(<<1, 2, 3>>, m, 3) = <<2, 3>>` has a different
    /// graph from the literal's, and was reported unequal for every `m` (a
    /// counterexample the replay refused). With a literal length the
    /// comparison is unrolled; with a symbolic one the datatype's structural
    /// equality stands, as it did before – see the note inside.
    fn seq_eq(&mut self, p: TermId, q: TermId, tm: &mut TermManager) -> Result<TermId> {
        let sort = self.sort_of(p, tm)?;
        let Some(elem) = crate::sorts::seq_element(sort, tm) else {
            return Err(EncodeError::ShapeClash);
        };
        let (off_p, off_q) = (self.seq_off(p, tm), self.seq_off(q, tm));
        let (len_p, len_q) = (self.seq_len(p, tm), self.seq_len(q, tm));
        let (fun_p, fun_q) = (self.seq_fun(p, elem, tm), self.seq_fun(q, elem, tm));
        let literal = |t: TermId| match tm.get(t).map(|d| d.kind.clone()) {
            Some(nixie_core::TermKind::IntConst(n)) => Some(n),
            _ => None,
        };
        let pointwise = |i: TermId, tm: &mut TermManager| {
            let at_p = tm.mk_add([off_p, i]);
            let at_q = tm.mk_add([off_q, i]);
            let read_p = tm.mk_select(fun_p, at_p);
            let read_q = tm.mk_select(fun_q, at_q);
            tm.mk_eq(read_p, read_q)
        };
        // A literal length on both sides: unrolled, exact. Otherwise the
        // datatype's structural equality, as before this existed – exact
        // for two whole sequences built over the shared base array, which
        // is every sequence a state variable is assigned (`h' = Append(h,
        // e)`), stricter than TLA+ only for a window against a fresh
        // literal, and that counterexample the replay refuses (`Unknown`,
        // never a false `Error`). The quantified pointwise form was tried
        // here and the solver cannot instantiate it: a growing queue's
        // first step went from decided to undecided.
        match (literal(len_p), literal(len_q)) {
            (Some(a), Some(b)) => {
                if a != b {
                    return Ok(tm.mk_bool(false));
                }
                let n = usize::try_from(&a).map_err(|_| EncodeError::ShapeClash)?;
                let mut conj = Vec::with_capacity(n);
                for i in 1..=n {
                    let i = tm.mk_int(num_bigint::BigInt::from(i as u64));
                    conj.push(pointwise(i, tm));
                }
                Ok(if conj.is_empty() {
                    tm.mk_bool(true)
                } else {
                    tm.mk_and(conj)
                })
            }
            _ => Ok(tm.mk_eq(p, q)),
        }
    }

    /// Membership of `e` in `set` when the two are spelled in the two
    /// sequence shapes: `e` a sequence datatype and the set's members tuple
    /// datatypes, or `e` a tuple and the members sequences. `None` when the
    /// sorts already agree or the crossing does not apply.
    fn seq_cross_membership(
        &mut self,
        e: TermId,
        set: TermId,
        tm: &mut TermManager,
    ) -> Result<Option<TermId>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let e_sort = self.sort_of(e, tm)?;
        let Ok(elem) = self.element_sort_of(set, tm) else {
            return Ok(None);
        };
        if e_sort == elem {
            return Ok(None);
        }
        let is_seq = |s: SortId| crate::sorts::seq_element(s, tm).is_some();
        let is_tuple = |s: SortId| {
            tm.sorts.is_datatype(s)
                && crate::sorts::struct_fields(s, tm).is_some_and(|fs| {
                    fs.iter()
                        .enumerate()
                        .all(|(i, (f, _))| *f == crate::sorts::tuple_field(i))
                })
        };
        match (is_seq(e_sort), is_seq(elem)) {
            (true, true) => {
                // Both sequences at different element sorts, or two
                // sequence datatypes: not this crossing's business.
                let _ = is_tuple;
                Ok(None)
            }
            (true, false) if is_tuple(elem) => {
                // The members as sequences, at `e`'s element sort when every
                // component shares it.
                let members = self.candidates_of(set, 0, tm).ok_or_else(|| {
                    EncodeError::NotEnumerable("a set of tuples crossed with a sequence".into())
                })?;
                let mut out = Vec::with_capacity(members.len());
                for m in members {
                    let Value::Scalar(t) = &*m.value else {
                        return Ok(None);
                    };
                    let as_seq = self.tuple_datatype_as_seq(*t, elem, tm)?;
                    out.push(Member {
                        value: Rc::new(Value::Scalar(as_seq)),
                        present: m.present,
                    });
                }
                let seq_sort = crate::sorts::seq_sort(
                    crate::sorts::seq_element(e_sort, tm).ok_or(EncodeError::ShapeClash)?,
                    tm,
                );
                let rebuilt = self.native_set_of(&out, seq_sort, tm)?;
                Ok(Some(tm.mk_set_member(e, rebuilt)))
            }
            (false, true) if is_tuple(e_sort) => {
                let as_seq = self.tuple_datatype_as_seq(e, e_sort, tm)?;
                Ok(Some(tm.mk_set_member(as_seq, set)))
            }
            _ => Ok(None),
        }
    }

    /// A tuple-datatype term as the sequence it also is: `<<t[1], …, t[n]>>`
    /// over the shared base array, at the one sort every field has.
    fn tuple_datatype_as_seq(
        &mut self,
        t: TermId,
        sort: SortId,
        tm: &mut TermManager,
    ) -> Result<TermId> {
        let fields = self
            .struct_fields(sort, tm)
            .ok_or(EncodeError::ShapeClash)?;
        let mut items = Vec::with_capacity(fields.len());
        for (name, field_sort) in &fields {
            let sel = tm.mk_dt_selector(name, t, *field_sort);
            items.push(sel);
        }
        let elem = match items.first() {
            None => {
                return Err(EncodeError::Unsupported(
                    "an empty tuple crossed with a sequence: no element sort".into(),
                ));
            }
            Some(first) => {
                let e = self.sort_of(*first, tm)?;
                let same = items
                    .iter()
                    .map(|i| self.sort_of(*i, tm))
                    .collect::<Result<Vec<_>>>()?
                    .iter()
                    .all(|s| *s == e);
                if !same {
                    return Err(EncodeError::Unsupported(
                        "a heterogeneous tuple crossed with a sequence".into(),
                    ));
                }
                e
            }
        };
        let seq_sort = crate::sorts::seq_sort(elem, tm);
        let mut built = self.empty_seq(seq_sort, elem, tm)?;
        for i in items {
            built = self.seq_append(built, i, seq_sort, tm)?;
        }
        Ok(built)
    }

    /// Two values as sequence terms, when exactly one of them is a structural
    /// tuple and the other is a sequence.
    ///
    /// `None` when the pair is not that mixture, which leaves every other
    /// comparison exactly as it was.
    fn seq_pair(
        &mut self,
        x: &Rc<Value>,
        y: &Rc<Value>,
        tm: &mut TermManager,
    ) -> Result<Option<(TermId, TermId)>> {
        let seq_of = |this: &Self, v: &Rc<Value>, tm: &TermManager| match &**v {
            Value::Scalar(t) => this
                .sort_of(*t, tm)
                .ok()
                .filter(|s| crate::sorts::seq_element(*s, tm).is_some())
                .map(|s| (*t, s)),
            _ => None,
        };
        let (tuple, seq, sort, flipped) = match (seq_of(self, x, tm), seq_of(self, y, tm)) {
            (None, Some((t, sort))) if matches!(&**x, Value::Tuple(_)) => (x, t, sort, false),
            (Some((t, sort)), None) if matches!(&**y, Value::Tuple(_)) => (y, t, sort, true),
            _ => return Ok(None),
        };
        let Value::Tuple(items) = &**tuple else {
            return Ok(None);
        };
        let Some(elem) = crate::sorts::seq_element(sort, tm) else {
            return Ok(None);
        };
        let mut built = self.empty_seq(sort, elem, tm)?;
        for item in items.clone() {
            let e = self.reify_at(&item, elem, tm)?;
            built = self.seq_append(built, e, sort, tm)?;
        }
        Ok(Some(if flipped { (seq, built) } else { (built, seq) }))
    }

    /// The empty sequence at a sequence sort.
    ///
    /// Built over the **shared** base array, which is what makes two sequences
    /// with the same elements equal: the datatype's equality compares the
    /// array at every index, so two empty sequences over different bases would
    /// compare unequal. See [`crate::arena::fun_base`] for the same argument
    /// about functions.
    fn empty_seq(&mut self, sort: SortId, elem: SortId, tm: &mut TermManager) -> Result<TermId> {
        let int = tm.sorts.int_sort;
        let arr = tm.sorts.array(int, elem);
        let base = self.fun_base(arr, tm);
        let zero = tm.mk_int(num_bigint::BigInt::from(0));
        let name = tm
            .sorts
            .datatype_name(sort)
            .ok_or(EncodeError::ShapeClash)?
            .to_string();
        Ok(tm.mk_dt_constructor(&name, [zero, zero, base], sort))
    }

    /// `Len(s)`.
    fn seq_len(&self, seq: TermId, tm: &mut TermManager) -> TermId {
        let int = tm.sorts.int_sort;
        tm.mk_dt_selector(crate::sorts::SEQ_LEN, seq, int)
    }

    /// Where `s`'s window starts in its graph: `s[i]` is `fun[off + i]`.
    fn seq_off(&self, seq: TermId, tm: &mut TermManager) -> TermId {
        let int = tm.sorts.int_sort;
        tm.mk_dt_selector(crate::sorts::SEQ_OFF, seq, int)
    }

    /// `s[i]`, for a sequence in the datatype shape.
    fn seq_at(
        &mut self,
        seq: TermId,
        index: TermId,
        sort: SortId,
        tm: &mut TermManager,
    ) -> Result<TermId> {
        let Some(elem) = crate::sorts::seq_element(sort, tm) else {
            return Err(EncodeError::ShapeClash);
        };
        let off = self.seq_off(seq, tm);
        let fun = self.seq_fun(seq, elem, tm);
        let at = tm.mk_add([off, index]);
        Ok(tm.mk_select(fun, at))
    }

    /// The graph of `s`, as an array from `1..`.
    fn seq_fun(&self, seq: TermId, elem: SortId, tm: &mut TermManager) -> TermId {
        let int = tm.sorts.int_sort;
        let arr = tm.sorts.array(int, elem);
        tm.mk_dt_selector(crate::sorts::SEQ_FUN, seq, arr)
    }

    /// `Append(s, e)` – `e` written one past the end, and the length raised.
    fn seq_append(
        &mut self,
        seq: TermId,
        e: TermId,
        sort: SortId,
        tm: &mut TermManager,
    ) -> Result<TermId> {
        let Some(elem) = crate::sorts::seq_element(sort, tm) else {
            return Err(EncodeError::ShapeClash);
        };
        let off = self.seq_off(seq, tm);
        let len = self.seq_len(seq, tm);
        let fun = self.seq_fun(seq, elem, tm);
        let one = tm.mk_int(num_bigint::BigInt::from(1));
        let next = tm.mk_add([len, one]);
        // One past the end *of the window*, not of the array.
        let at = tm.mk_add([off, next]);
        let stored = tm.mk_store(fun, at, e);
        let name = tm
            .sorts
            .datatype_name(sort)
            .ok_or(EncodeError::ShapeClash)?
            .to_string();
        Ok(tm.mk_dt_constructor(&name, [off, next, stored], sort))
    }

    fn shape(&self, r: Option<TermId>) -> Result<TermId> {
        r.ok_or(EncodeError::ShapeClash)
    }

    /// The sort of an encoded term.
    fn sort_of(&self, t: TermId, tm: &TermManager) -> Result<SortId> {
        tm.get(t)
            .map(|d| d.sort)
            .ok_or_else(|| EncodeError::Unsupported("a term with no sort".into()))
    }

    /// An arena candidate list as a single set-sorted term.
    ///
    /// The bridge between the two set encodings, and it only goes this way:
    /// candidates carry a `present` Boolean, which becomes a conditional
    /// singleton, whereas a set-sorted term has no candidate list to recover.
    ///
    /// `element` is passed rather than read off the first candidate because an
    /// empty domain has no candidate to read it from, and guessing there would
    /// build the empty set at the wrong sort – a different value.
    /// The range universe of a function-into-sets state variable at a step,
    /// as the candidate list of one read of it: each element read where the
    /// step puts it, guarded by membership in `read` (the real
    /// `select(array, index)` term). `None` when no element is a member at
    /// the read's element sort, or the read has none.
    fn range_members_at(
        &mut self,
        name: &str,
        step: u32,
        read: TermId,
        tm: &mut TermManager,
    ) -> Option<SetCell> {
        nixie_core::stack_guard!(None);
        let universe = self.frames.range_universe.get(name)?.clone();
        let elem = match self.element_sort_of(read, tm) {
            Ok(e) => e,
            Err(_) => return None,
        };
        let saved = self.step;
        let readings = self.readings(&universe, step);
        let mut members = Vec::with_capacity(readings.len());
        let mut ok = true;
        for (e, at) in &readings {
            self.step = *at;
            let v = match self.member_value(e, Some(elem), tm) {
                Ok(v) => v,
                Err(_) => {
                    ok = false;
                    break;
                }
            };
            let scalar = match &*v {
                Value::Scalar(t) => *t,
                structural => {
                    let v = Rc::new(structural.clone());
                    match self.reify(&v, tm) {
                        Ok(r) => r,
                        Err(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
            };
            if tm.get(scalar).map(|d| d.sort) != Some(elem) {
                ok = false;
                break;
            }
            members.push(Member {
                present: tm.mk_set_member(scalar, read),
                value: Rc::new(Value::Scalar(scalar)),
            });
        }
        self.step = saved;
        if !ok || members.is_empty() {
            return None;
        }
        Some(SetCell { members })
    }

    /// The candidate list of a binary set operation over a left list, a
    /// right list and the right term: the same three rules the arena uses for
    /// `\cup`, `\cap` and `\` – an intersection keeps the left candidates
    /// guarded by membership in the right term, a difference by its
    /// negation, a union keeps both lists (the caller merges the
    /// duplicates, as the arena's union does). A structural member is
    /// reified first: its membership is a term's.
    ///
    /// # Errors
    ///
    /// A structural member that does not reify.
    fn bin_members(
        &mut self,
        op: SetOp,
        xs: Vec<Member>,
        ys: &[Member],
        right: TermId,
        tm: &mut TermManager,
    ) -> Result<Vec<Member>> {
        let mut members = Vec::new();
        match op {
            SetOp::Union => {
                members.extend(xs);
                members.extend(ys.iter().cloned());
            }
            SetOp::Intersect | SetOp::Difference => {
                for m in xs {
                    let e = self.reify(&m.value, tm)?;
                    let mut inside = tm.mk_set_member(e, right);
                    if matches!(op, SetOp::Difference) {
                        inside = tm.mk_not(inside);
                    }
                    members.push(Member {
                        present: tm.mk_and([m.present, inside]),
                        value: m.value,
                    });
                }
            }
        }
        Ok(members)
    }

    fn native_set_of(
        &mut self,
        members: &[Member],
        element: SortId,
        tm: &mut TermManager,
    ) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let set_sort = tm.sorts.set(element);
        let empty = tm.mk_set_empty_at(set_sort);
        // The members in one canonical order, by their terms: a set spelled
        // two ways – `{2, 6} \cup {3}` and `{2, 6, 3}` – is one term then,
        // and an equality between a guess of one and a membership in the
        // other is decided rather than left to an equality atom nobody
        // relates (`TestSets.tla`'s `Guess` of a filter over a set of sets).
        // Hash-consing makes the order a function of the members alone.
        let mut keys = Vec::with_capacity(members.len());
        for m in members {
            let k = match &*m.value {
                Value::Scalar(k) => *k,
                // A structural member (a tuple, a record) is not stuck: it
                // reifies to the datatype the sorts module already gives
                // it – the same reification the function-constructor arm
                // applies to its keys, and what lets `SetAsFun`'s `CHOOSE`
                // run over a set of pairs. Only genuinely unscalarisable
                // members (a set or function *inside* the domain) still
                // refuse, through `reify`'s own error.
                _ => self.reify(&m.value, tm)?,
            };
            if self.sort_of(k, tm)? != element {
                return Err(EncodeError::Unsupported(
                    "a function domain whose members do not share one sort".into(),
                ));
            }
            keys.push((k, m.present));
        }
        keys.sort_by_key(|(k, _)| *k);
        let mut acc = empty;
        for (k, present) in keys {
            let single = tm.mk_set_singleton(k);
            // A candidate that may not be present contributes conditionally.
            // `ite` at a set sort is decided by the set theory, so this needs
            // no case split of its own – but a *literally true* guard is
            // folded away: the theories reason about `a ∪ b` far better than
            // about `ite(true, a, {}) ∪ b`, and `CHOOSE x \in S : TRUE`'s
            // filter is the motivating all-true case.
            let piece = if matches!(present, t if matches!(tm.get(t).map(|d| d.kind.clone()), Some(nixie_core::TermKind::True)))
            {
                single
            } else {
                tm.mk_ite(present, single, empty)
            };
            acc = tm.mk_set_union(acc, piece);
        }
        Ok(acc)
    }

    /// The shared base array every function graph is built on; see
    /// [`crate::arena::fun_base`] for why it is shared.
    /// A `Gen(n)` value of `sort` (see the encoder's arm): a fresh scalar,
    /// a set of at most `bound` guarded fresh members, or a function of at
    /// most `bound` guarded fresh points.
    ///
    /// # Errors
    ///
    /// A sort the generator does not build – a set of sets, a function into
    /// sets, a datatype – is declined by name: an arbitrary value of those is
    /// not one term, and guessing a shape would check a smaller
    /// specification than the one written.
    fn gen_value(&mut self, sort: SortId, bound: usize, tm: &mut TermManager) -> Result<Rc<Value>> {
        use nixie_core::SortKind;
        let mut fresh_var = |name: &str, sort: SortId, tm: &mut TermManager| {
            let n = self.fresh;
            self.fresh = self.fresh.wrapping_add(1);
            tm.mk_var(&format!("@gen_{name}_{n}_at{}", self.step), sort)
        };
        // An uninterpreted sort is excluded: an open type variable
        // (`TlaOpaque*`) or a declared type has values the read-back cannot
        // name, so a trace carrying a generator's fresh one would not
        // replay. `s = Gen(3)` with `s` unannotated is the case – annotate
        // the variable, and the generator has a sort to build at.
        let is_scalar = |s: SortId, tm: &TermManager| {
            matches!(
                tm.sorts.get(s).map(|s| &s.kind),
                Some(SortKind::Bool | SortKind::Int | SortKind::Real | SortKind::String)
            )
        };
        match tm.sorts.get(sort).map(|s| s.kind.clone()) {
            Some(_) if is_scalar(sort, tm) => scalar(fresh_var("", sort, tm)),
            Some(SortKind::Set(elem)) if is_scalar(elem, tm) => {
                let mut members = Vec::with_capacity(bound);
                for _ in 0..bound {
                    let e = fresh_var("e", elem, tm);
                    members.push(Member {
                        value: scalar(e)?,
                        present: fresh_var("b", tm.sorts.bool_sort, tm),
                    });
                }
                self.mk_set(members)
            }
            Some(SortKind::Array { domain, range })
                if is_scalar(domain, tm) && is_scalar(range, tm) =>
            {
                let mut members = Vec::with_capacity(bound);
                let mut entries = Vec::with_capacity(bound);
                for _ in 0..bound {
                    let k = fresh_var("k", domain, tm);
                    let v = fresh_var("v", range, tm);
                    let present = fresh_var("b", tm.sorts.bool_sort, tm);
                    members.push(Member {
                        value: scalar(k)?,
                        present,
                    });
                    entries.push((k, v, present));
                }
                let domain_set = self.native_set_of(&members, domain, tm)?;
                let array_sort = tm.sorts.array(domain, range);
                let mut array = self.fun_base(array_sort, tm);
                for (k, v, present) in entries {
                    let old = tm.mk_select(array, k);
                    let chosen = tm.mk_ite(present, v, old);
                    array = tm.mk_store(array, k, chosen);
                }
                Ok(Rc::new(Value::Fun {
                    domain: domain_set,
                    array,
                }))
            }
            _ => Err(EncodeError::Unsupported(
                "`Gen` of a value that is not a scalar, a set of scalars or a function between scalars (a variable of an open or uninterpreted type has no values to generate – annotate it)".into(),
            )),
        }
    }

    fn fun_base(&mut self, array_sort: SortId, tm: &mut TermManager) -> TermId {
        crate::arena::fun_base(array_sort, tm)
    }

    /// The element sort of a set-sorted term.
    fn element_sort_of(&self, set: TermId, tm: &TermManager) -> Result<SortId> {
        let sort = self.sort_of(set, tm)?;
        match tm.sorts.get(sort).map(|s| &s.kind) {
            Some(nixie_core::SortKind::Set(e)) => Ok(*e),
            _ => Err(EncodeError::Unsupported(
                "a term used as a set that does not have a set sort".into(),
            )),
        }
    }

    /// `value \in set`, where `value` is already encoded and `set` is not.
    ///
    /// Goes back through the ordinary `\in` dispatch rather than picking a
    /// membership encoding here, by binding the value to a synthetic name.
    /// That is not a trick for its own sake: `\in` has four different
    /// encodings depending on the set – a standard infinite set, a native set
    /// term, an arena candidate list – and reproducing the choice at a second
    /// site is how the two drift apart.
    fn membership(&mut self, v: Rc<Value>, set: &KeraRef, tm: &mut TermManager) -> Result<TermId> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let name = Name::from(format!("@img{}", self.fresh));
        self.fresh = self.fresh.wrapping_add(1);
        let node: KeraRef = Arc::new(Kera::In(Arc::new(Kera::Var(name.clone())), Arc::clone(set)));
        let saved = self.bound.insert(name.clone(), v);
        let out = self.value(&node, tm);
        match saved {
            Some(x) => self.bound.insert(name, x),
            None => self.bound.remove(&name),
        };
        match &*out? {
            Value::Scalar(t) => Ok(*t),
            _ => Err(EncodeError::Unsupported(
                "a membership test that did not produce a Boolean".into(),
            )),
        }
    }

    #[allow(clippy::too_many_lines)]
    fn go_inner(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match term.as_ref() {
            Kera::Bool(b) => scalar(tm.mk_bool(*b)),
            Kera::Int(digits) => {
                // Parsed into a big integer, never through `i64`: a wide
                // literal must survive exactly.
                let value: num_bigint::BigInt = digits
                    .parse()
                    .map_err(|_| EncodeError::Unsupported(format!("the numeral `{digits}`")))?;
                scalar(tm.mk_int(value))
            }
            // A TLA+ string is an atom: it is only ever compared for equality
            // and never taken apart. `StringLit` gives that exactly, and the
            // string theory is already in Nelson-Oppen.
            Kera::Str(text) => scalar(tm.mk_string_lit(text.as_str())),
            // A standard infinite set reaching here is being used as a
            // *value* rather than in a membership test – `s = Nat`, say. It
            // has no finite representation, and making it an opaque set
            // constant would leave it unconstrained, so it is declined.
            Kera::Var(_) | Kera::Opaque(_, _) if standard_set(term).is_some() => {
                let name = standard_set(term).map_or("a standard set", |n| n);
                Err(EncodeError::Unsupported(format!(
                    "`{name}` used as a value (it is infinite)"
                )))
            }
            Kera::Var(n) => {
                // A binder's variable shadows everything: it stands for the
                // candidate member currently being instantiated.
                if let Some(v) = self.bound.get(n) {
                    return Ok(Rc::clone(v));
                }
                // A rigid name is the same variable at every step; a
                // `VARIABLE` – and a skolem witness, which is "some member"
                // anew at every step the quantifier is evaluated – get one
                // per step.
                let flexible = self.flexible(n.as_str());
                let step = if flexible { self.step } else { 0 };
                let key = (n.as_str().to_string(), step);
                if let Some(t) = self.vars.get(&key).copied() {
                    return match self.var_domains.get(&key).copied() {
                        Some(domain) => Ok(Rc::new(Value::Fun { domain, array: t })),
                        None => scalar(t),
                    };
                }
                let Some(sort) = self.sorts.get(n.as_str()).copied() else {
                    return Err(EncodeError::UnknownSort(n.to_string()));
                };
                let smt_name = if flexible {
                    format!("{n}@{step}")
                } else {
                    n.as_str().to_string()
                };
                let t = tm.mk_var(&smt_name, sort);
                self.vars.insert(key.clone(), t);
                self.var_of.insert(t, (n.as_str().to_string(), step));
                // A function-sorted name gets its domain as a second variable.
                // Without it the name would be a bare graph, and `f = g`, and
                // `DOMAIN f`, would both be answered by the array alone – the
                // first unsoundly (see `arena::eq_values`), the second not at
                // all.
                if let Some(nixie_core::SortKind::Array { domain, .. }) =
                    tm.sorts.get(sort).map(|s| s.kind.clone())
                {
                    let set_sort = tm.sorts.set(domain);
                    let d = tm.mk_var(&format!("{smt_name}$dom"), set_sort);
                    self.var_domains.insert(key, d);
                    self.dom_of.insert(d, (n.as_str().to_string(), step));
                    return Ok(Rc::new(Value::Fun {
                        domain: d,
                        array: t,
                    }));
                }
                scalar(t)
            }
            // `x'` is `x` read one step later. Priming distributes over
            // everything in TLA+ – `(x + 1)'` is `x' + 1` – so raising the step
            // for the whole subterm is the definition, not an approximation.
            Kera::Prime(a) => {
                let Some(next) = self.step.checked_add(1) else {
                    return Err(EncodeError::Unsupported(
                        "a term primed past the step limit".into(),
                    ));
                };
                let saved = std::mem::replace(&mut self.step, next);
                let out = self.value(a, tm);
                self.step = saved;
                out
            }
            Kera::Not(a) => {
                let x = self.go(a, tm)?;
                scalar(tm.mk_not(x))
            }
            Kera::And(xs) => {
                let mut args = Vec::with_capacity(xs.len());
                for x in xs {
                    args.push(self.go(x, tm)?);
                }
                scalar(tm.mk_and(args))
            }
            Kera::Or(xs) => {
                let mut args = Vec::with_capacity(xs.len());
                for x in xs {
                    args.push(self.go(x, tm)?);
                }
                scalar(tm.mk_or(args))
            }
            Kera::Ite(c, t, e) => self.encode_ite(term, c, t, e, tm),
            Kera::Eq(a, b) => self.encode_eq(a, b, tm),
            Kera::In(_, _) => self.encode_in(term, tm),
            Kera::FunSet { set, cod } => self.encode_fun_set(term, set, cod, tm),
            Kera::SetBin(_, _, _) => self.encode_set_bin(term, tm),
            Kera::SetEnum(_)
            | Kera::Range(_, _)
            | Kera::Filter { .. }
            | Kera::Map { .. }
            | Kera::Powerset(_)
            | Kera::BigUnion(_) => self.encode_set_construct(term, tm),
            Kera::Tuple(_)
            | Kera::Record(_)
            | Kera::Variant { .. }
            | Kera::VariantTag(_)
            | Kera::VariantGet { .. }
            | Kera::VariantFilter { .. }
            | Kera::RecordSet(_)
            | Kera::Times(_) => self.encode_tuple_record_variant(term, tm),
            Kera::Forall { var, set, body } => {
                let base = match self.set_as_arena(set, tm) {
                    Ok(cell) => cell,
                    Err(EncodeError::NotEnumerable(why)) => {
                        return self.quantify_symbolic(true, var, set, body, &why, tm);
                    }
                    Err(e) => return Err(e),
                };
                let mut conj = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let b = self.with_bound(var, Rc::clone(&m.value), body, tm)?;
                    let Value::Scalar(b) = &*b else {
                        return Err(EncodeError::Unsupported("a set-valued predicate".into()));
                    };
                    let not_present = tm.mk_not(m.present);
                    conj.push(tm.mk_or([not_present, *b]));
                }
                scalar(tm.mk_and(conj))
            }
            Kera::Exists { var, set, body } => {
                let base = match self.set_as_arena(set, tm) {
                    Ok(cell) => cell,
                    Err(EncodeError::NotEnumerable(why)) => {
                        return self.quantify_symbolic(false, var, set, body, &why, tm);
                    }
                    Err(e) => return Err(e),
                };
                let mut disj = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let b = self.with_bound(var, Rc::clone(&m.value), body, tm)?;
                    let Value::Scalar(b) = &*b else {
                        return Err(EncodeError::Unsupported("a set-valued predicate".into()));
                    };
                    disj.push(tm.mk_and([m.present, *b]));
                }
                scalar(tm.mk_or(disj))
            }

            Kera::Neg(a) => {
                let x = self.go(a, tm)?;
                let zero = tm.mk_int(0);
                scalar(tm.mk_sub(zero, x))
            }
            Kera::Arith(op, a, b) => self.encode_arith(*op, a, b, tm),
            Kera::FunDef { var, set, body } => self.encode_fun_def(term, var, set, body, tm),
            Kera::RecFun(it) => {
                let nixie_tla::kera::RecFun {
                    name,
                    var,
                    set,
                    body,
                } = &**it;
                self.encode_rec_fun(term, name, var, set, body, tm)
            }
            Kera::FunApp(f, i) => self.encode_fun_app(term, f, i, tm),
            Kera::Except { fun, index, value } => self.encode_except(term, fun, index, value, tm),
            Kera::Cmp(op, a, b) => {
                let x = self.go(a, tm)?;
                let y = self.go(b, tm)?;
                scalar(match op {
                    CmpOp::Lt => tm.mk_lt(x, y),
                    CmpOp::Le => tm.mk_le(x, y),
                    CmpOp::Gt => tm.mk_gt(x, y),
                    CmpOp::Ge => tm.mk_ge(x, y),
                })
            }
            // `DOMAIN` is exact for the structural values: a tuple's domain is
            // `1..n` and a record's is its field names. For an array-backed
            // function it is not represented at all, and is refused rather
            // than answered with something plausible.
            Kera::Domain(f) => self.encode_domain(f, tm),
            Kera::Fold(it) => {
                let nixie_tla::kera::Fold {
                    over,
                    acc,
                    elem,
                    base,
                    collection,
                    body,
                } = &**it;
                self.encode_fold(term, over, acc, elem, base, collection, body, tm)
            }
            Kera::Choose { var, set, body } => self.encode_choose(term, var, set, body, tm),
            Kera::ChooseUnbounded { var, body } => {
                self.encode_choose_unbounded(term, var, body, tm)
            }
            Kera::Opaque(_, _) => self.encode_opaque(term, tm),
            // A recursive operator's call has no finite unfolding, and the
            // encoder has no fixpoint: declined by name. The explicit-state
            // engine (`--engine=explicit`) evaluates it instead.
            Kera::Value(_) => Err(EncodeError::Unsupported(
                "a value folded ahead of time (the explicit-state engine's)".into(),
            )),
            Kera::Memo { .. } => Err(EncodeError::Unsupported(
                "a memoised subterm (the explicit-state engine's)".into(),
            )),
            Kera::Let { .. } => Err(EncodeError::Unsupported(
                "a kept `LET` binding (the explicit-state engine's lowering; the encoder \
                 inlines `LET`)"
                    .into(),
            )),
            Kera::Enabled(_) => Err(EncodeError::Unsupported(
                "`ENABLED` (no SMT encoding here; the explicit-state engine enumerates the \
                 action's successors)"
                    .into(),
            )),
            Kera::RecCall { name, .. } => Err(EncodeError::Unsupported(format!(
                "a call of the recursive operator `{name}` (no SMT encoding; the explicit-state \
                 engine evaluates it)"
            ))),
        }
    }
}

impl Default for Encoder {
    fn default() -> Self {
        Self::new()
    }
}

/// The name of a standard *infinite* set, if the term is one.
///
/// These cannot be represented by a finite-set theory, and must not be turned
/// into opaque set constants either – an unconstrained `Nat` admits models in
/// which `0` is not a natural number.
fn standard_set(term: &KeraRef) -> Option<&'static str> {
    let name = match term.as_ref() {
        Kera::Var(n) => n.as_str(),
        Kera::Opaque(n, args) if args.is_empty() => n.as_str(),
        _ => return None,
    };
    match name {
        "Nat" => Some("Nat"),
        "Int" => Some("Int"),
        "Real" => Some("Real"),
        "STRING" => Some("STRING"),
        "BOOLEAN" => Some("BOOLEAN"),
        _ => None,
    }
}

/// A binary set operation with a standard *infinite* set on one side, as
/// `(op, the-standard-side-is-first, x, y)`.
///
/// `Nat \ {0}` and `Nat \cap S` are the shapes an `ASSUME` uses to pin a
/// constant, and neither has a finite member list on the standard side.
fn bin_standard(s: &KeraRef) -> Option<(SetOp, bool, &KeraRef, &KeraRef)> {
    let Kera::SetBin(op, x, y) = s.as_ref() else {
        return None;
    };
    match (standard_set(x).is_some(), standard_set(y).is_some()) {
        (true, _) => Some((*op, true, x, y)),
        (false, true) => Some((*op, false, x, y)),
        (false, false) => None,
    }
}

/// `e \in <a standard infinite set>`, structurally: `Nat` is `e >= 0`, and
/// the others contain every value of the sort the type checker already
/// assigned, so membership in them is `TRUE`.
///
/// `None` for a name with no structural reading, which is a refusal rather
/// than a guess.
fn in_standard(e: TermId, name: &str, tm: &mut TermManager) -> Option<TermId> {
    match name {
        // `x \in Nat` is `x >= 0` for an integer `x`.
        "Nat" => {
            let zero = tm.mk_int(0);
            Some(tm.mk_ge(e, zero))
        }
        // Every value of the matching sort is in these, and the type checker
        // has already established the sort.
        "Int" | "Real" | "STRING" | "BOOLEAN" => Some(tm.mk_bool(true)),
        _ => None,
    }
}

/// Wrap an SMT term as a value.
fn scalar(t: TermId) -> Result<Rc<Value>> {
    Ok(Rc::new(Value::Scalar(t)))
}

// ======== the `ApaFoldSet` order-independence audit ========
//
// TLA+ specifies no order for folding a set, so a fold whose result depends
// on the order is a fold with no value. `ApaFoldSet` is Apalache's operator
// and Apalache documents the same assumption ("the operator should be AC")
// without enforcing it; Nixie enforces it, because a silent order-dependent
// answer is exactly the class of wrong answer `spec/system/overview.md` §3.7
// calls a defect at any sample size.
//
// The classes below are **syntactic and conservative**: every one carries a
// one-line argument for why the n-fold composition of that shape commutes,
// and everything not in a class declines. The classes were chosen against
// the corpus – `+` (`Sum`), `\cup` (`FoldSetSet`, `RemakeSet`), counting
// (`p + IF P(q) THEN 1 ELSE 0`, which is an `Add` chain whose non-`acc`
// leaf is an `IF` on `q` only), `Max`/`Min`, and the function-update idiom
// `[f EXCEPT ![x] = f[x] + 1]` (`Antipatterns`, `FoldSetFun`).

/// Whether the n-fold composition of `body(acc, elem)` commutes, so that
/// folding a set in any order – candidate order here, sorted order in the
/// evaluator – gives the same value.
///
/// Called on a lowered operator body, which is user input, so every helper
/// walks with an explicit stack and a budget.
/// Whether an `EXCEPT` index is the fold's element: the element itself, or
/// the tuple `<<e[1], …, e[n]>>` of its components, over a collection that
/// is a product of exactly `n` sets – so that distinct elements give
/// distinct keys, and writes at them never collide.
fn key_is_the_element(index: &KeraRef, elem: &Name, collection: &KeraRef) -> bool {
    if matches!(index.as_ref(), Kera::Var(n) if n == elem) {
        return true;
    }
    let Kera::Tuple(items) = index.as_ref() else {
        return false;
    };
    let Kera::Times(parts) = collection.as_ref() else {
        return false;
    };
    if items.len() != parts.len() {
        return false;
    }
    items
        .iter()
        .enumerate()
        .all(|(i, item)| match item.as_ref() {
            Kera::FunApp(f, ix) => {
                matches!(f.as_ref(), Kera::Var(n) if n == elem)
                    && matches!(ix.as_ref(), Kera::Int(k) if k.parse::<usize>().ok() == Some(i + 1))
            }
            _ => false,
        })
}

fn set_fold_order_independent(
    body: &KeraRef,
    acc: &Name,
    elem: &Name,
    collection: &KeraRef,
) -> bool {
    // The element parameter unused: the operator is `g(acc)`, and iterating
    // one function is order-independent by inspection.
    if !mentions(body, elem) {
        return true;
    }
    // The accumulator unused and the element used: the value is whichever
    // element is folded last. Order-dependent, always.
    if !mentions(body, acc) {
        return false;
    }
    // An `EXCEPT` update of the accumulator: `[f EXCEPT ![x] = e]`.
    if let Kera::Except { fun, index, value } = body.as_ref()
        && matches!(fun.as_ref(), Kera::Var(n) if n == acc)
    {
        // The index is the element itself, and the accumulator is read only
        // as `f[x]`. Every element is folded once (the duplicate guard), and
        // a step writes only its own index, so each `f[x]` read sees the
        // *original* value whatever order the steps run in. This is
        // `Antipatterns`' `addOneInCdm` and the `FoldSetFun` shape.
        if matches!(index.as_ref(), Kera::Var(n) if n == elem) && acc_read_only_at(value, acc, elem)
        {
            return true;
        }
        // The key written as the element's own components – `![p, q]` with
        // `p == pair[1]` and `q == pair[2]` over `Proc \X Proc` – and a
        // value that does not read the accumulator at all. The key is the
        // element (a product of as many sets as the key has components, so
        // no two elements share one), and each step depends on nothing the
        // other steps wrote: `FoldExcept.tla`'s `SubtractInLoop`.
        if !mentions(index, acc)
            && !mentions(value, acc)
            && key_is_the_element(index, elem, collection)
        {
            return true;
        }
        // A fixed index and a fixed value rewrite the same entry to the same
        // value however many times it runs: idempotent, so order-free. The
        // value must not mention the element either, or "last write wins"
        // would decide it.
        if !mentions(index, acc)
            && !mentions(index, elem)
            && !mentions(value, acc)
            && !mentions(value, elem)
        {
            return true;
        }
        return false;
    }
    // A `Max`/`Min`-shaped conditional: `IF a-side > b-side THEN a-side ELSE
    // b-side` (either comparison direction, either branch order). `Max` and
    // `Min` are associative, commutative and idempotent, which is more than
    // order-independence needs.
    if is_min_max(body, acc, elem) {
        return true;
    }
    // Bag addition, as the `Bags` desugaring writes it:
    // `[x \\in DOMAIN a \\cup DOMAIN b |-> CopiesIn(a,x) + CopiesIn(b,x)]`.
    // Pointwise addition of naturals is commutative and associative, so a
    // fold whose every step adds one contribution is order-independent –
    // this is `BagUnion`, and `BagOfAll`'s step reduces to it.
    if is_bag_addition(body, acc, elem) {
        return true;
    }
    // An AC chain: `a + b + …`, `a * b * …`, `a \cup b`, `a \cap b`,
    // `a /\ b`, `a \/ b`. Flattened to its leaves, the composition commutes
    // when each step contributes its non-accumulator leaves once and the
    // accumulator at most once – for `+` and `*` an accumulator leaf twice
    // squares it (`a * a * b` over `{2, 3}` really does depend on the order),
    // while the idempotent set/Boolean operators tolerate any count.
    ac_chain_shape(body, acc).is_some()
}

/// The AC operators a fold body may be built from, with whether repeats of
/// the accumulator leaf are harmless.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AcKind {
    /// `+`: `c₀ + k·acc + Σ mᵢ·xᵢ` commutes iff `k ≤ 1`.
    Add,
    /// `*`: same shape multiplicatively, `k ≤ 1`.
    Mul,
    /// `\cup`, `\cap`, `/\`, `\/{}`: idempotent, any count.
    Idem,
}

/// Whether `body` is a chain of one AC operator whose leaves are the
/// accumulator (bare) or accumulator-free, returning the class it is.
///
/// `None` when the top operator is not one of the four, a leaf mentions the
/// accumulator without *being* it, or (for `+`/`*`) the accumulator leaf
/// occurs more than once. Mixed chains (`a + b * c`) are leaves of the outer
/// operator, and a leaf mentioning `acc` declines the whole chain.
fn ac_chain_shape(body: &KeraRef, acc: &Name) -> Option<AcKind> {
    let kind = match body.as_ref() {
        Kera::Arith(ArithOp::Add, _, _) => AcKind::Add,
        Kera::Arith(ArithOp::Mul, _, _) => AcKind::Mul,
        Kera::SetBin(SetOp::Union, _, _) | Kera::SetBin(SetOp::Intersect, _, _) => AcKind::Idem,
        Kera::And(_) | Kera::Or(_) => AcKind::Idem,
        _ => return None,
    };
    // Flatten the homogeneous chain with an explicit stack and a budget: the
    // body is user input.
    let mut stack = vec![body.clone()];
    let mut budget = 100_000usize;
    let mut acc_leaves = 0usize;
    while let Some(t) = stack.pop() {
        budget = budget.checked_sub(1)?;
        // Only the *same* operator continues the chain: an `And` under an
        // `Or` is a leaf, and mixing `+` with `*` makes every mixed subterm a
        // leaf that mentions the accumulator and declines the whole chain.
        let body_op = match body.as_ref() {
            Kera::SetBin(o, _, _) => Some(*o),
            _ => None,
        };
        let same_chain = match t.as_ref() {
            Kera::Arith(ArithOp::Add, a, b) if kind == AcKind::Add => {
                stack.push(a.clone());
                stack.push(b.clone());
                true
            }
            Kera::Arith(ArithOp::Mul, a, b) if kind == AcKind::Mul => {
                stack.push(a.clone());
                stack.push(b.clone());
                true
            }
            Kera::SetBin(op, a, b) if kind == AcKind::Idem && Some(*op) == body_op => {
                stack.push(a.clone());
                stack.push(b.clone());
                true
            }
            Kera::And(xs) if kind == AcKind::Idem && matches!(body.as_ref(), Kera::And(_)) => {
                stack.extend(xs.iter().cloned());
                true
            }
            Kera::Or(xs) if kind == AcKind::Idem && matches!(body.as_ref(), Kera::Or(_)) => {
                stack.extend(xs.iter().cloned());
                true
            }
            _ => false,
        };
        if same_chain {
            continue;
        }
        // A leaf. The bare accumulator counts once; anything else must not
        // mention it. A leaf that mentions the accumulator without being it
        // – `(a + 1) + x`, `a * a + x` – makes the composition order-
        // dependent, and is not guessed at.
        if matches!(t.as_ref(), Kera::Var(n) if n == acc) {
            acc_leaves += 1;
            if kind != AcKind::Idem && acc_leaves > 1 {
                return None;
            }
        } else if mentions(&t, acc) {
            return None;
        }
    }
    Some(kind)
}

/// Whether `e` is `IF x > y THEN x ELSE y` in some arrangement – the `Max`
/// shape – or the `Min` one, over one `acc`-only and one `elem`-only side.
fn is_min_max(e: &KeraRef, acc: &Name, elem: &Name) -> bool {
    let Kera::Ite(cond, then, other) = e.as_ref() else {
        return false;
    };
    let Kera::Cmp(_, x, y) = cond.as_ref() else {
        return false;
    };
    // Each side of the comparison and each branch is either `acc`-only or
    // `elem`-only, and the two branches are the two sides in either order
    // (`Max`: the greater is returned; `Min`: the lesser – both are AC).
    let side = |t: &KeraRef| {
        if !mentions(t, elem) {
            Some(0u8)
        } else if !mentions(t, acc) {
            Some(1u8)
        } else {
            None
        }
    };
    let (Some(a), Some(b)) = (side(x), side(y)) else {
        return false;
    };
    if a == b {
        return false; // both sides of one polarity: not a max/min of the two
    }
    let (Some(t), Some(u)) = (side(then), side(other)) else {
        return false;
    };
    t != u && matches!((t, u), (0, 1) | (1, 0))
}

/// Whether `body` is a **bag-addition** step over `acc`: the `\\oplus`
/// desugaring
/// `[x \\in DOMAIN P \\cup DOMAIN Q |-> CopiesIn(P,x) + CopiesIn(Q,x)]`
/// where `acc` occurs in exactly one of the two bag operands (`P`), and the
/// other (`Q`) is accumulator-free.
///
/// The commutation argument is the shape's, not the operands': each step adds
/// one accumulator-free contribution pointwise, so composing the steps in any
/// order sums the same contributions at every point. `BagUnion` is the
/// special case `Q = elem`; `BagOfAll`'s step is `Q = [y \\in {F(elem)} |->
/// B[elem]]`. An `acc` on *both* sides (`Add(acc[x], g(acc)[x])`) is refused:
/// there the step depends on the accumulator twice and order can matter.
fn is_bag_addition(e: &KeraRef, acc: &Name, elem: &Name) -> bool {
    let Kera::FunDef { var, set, body } = e.as_ref() else {
        return false;
    };
    let _ = elem;
    let Kera::SetBin(SetOp::Union, a, b) = set.as_ref() else {
        return false;
    };
    // `CopiesIn(P, x) == IF x \\in DOMAIN P THEN P[x] ELSE 0`, with the same
    // `P` in the guard and the read (pointer-identical: the desugaring
    // builds it once and shares it).
    let copies_in = |t: &KeraRef| -> Option<KeraRef> {
        let Kera::Ite(c, tb, eb) = t.as_ref() else {
            return None;
        };
        let Kera::In(i, s) = c.as_ref() else {
            return None;
        };
        if !matches!(i.as_ref(), Kera::Var(v) if v == var) {
            return None;
        }
        let Kera::Domain(p1) = s.as_ref() else {
            return None;
        };
        let Kera::FunApp(p2, i2) = tb.as_ref() else {
            return None;
        };
        if !matches!(i2.as_ref(), Kera::Var(v) if v == var) || p1 != p2 {
            return None;
        }
        if !matches!(eb.as_ref(), Kera::Int(_)) {
            return None;
        }
        Some(Arc::clone(p1))
    };
    // The domain union must be exactly the two operands' domains.
    let Kera::Arith(ArithOp::Add, x, y) = body.as_ref() else {
        return false;
    };
    let (Some(p), Some(q)) = (copies_in(x), copies_in(y)) else {
        return false;
    };
    let dom_ok =
        |d: &KeraRef, op: &KeraRef| -> bool { matches!(d.as_ref(), Kera::Domain(o) if o == op) };
    if !((dom_ok(a, &p) && dom_ok(b, &q)) || (dom_ok(a, &q) && dom_ok(b, &p))) {
        return false;
    }
    // Exactly one side mentions the accumulator: the other is the
    // order-independent contribution.
    let mp = mentions(&p, acc);
    let mq = mentions(&q, acc);
    mp != mq
}

/// Whether `acc` is read in `e` only as `acc[elem]`.
///
/// Under an `EXCEPT` at index `elem`, such a read always sees the original
/// value (no other step writes that index), which is what makes the function
/// update idiom order-independent. Any other mention – a read at a different
/// index, the function as a whole – is a real dependency on the accumulated
/// state and refuses the classification.
fn acc_read_only_at(e: &KeraRef, acc: &Name, elem: &Name) -> bool {
    let mut seen: HashSet<*const Kera> = HashSet::new();
    let mut stack = vec![e.clone()];
    let mut budget = 100_000usize;
    while let Some(t) = stack.pop() {
        // Fails closed: a term too large to inspect is a term not proven
        // order-independent.
        if budget == 0 {
            return false;
        }
        budget -= 1;
        if !seen.insert(Arc::as_ptr(&t)) {
            continue;
        }
        match t.as_ref() {
            // The one allowed read: the point this same step writes.
            Kera::FunApp(f, i)
                if matches!(f.as_ref(), Kera::Var(n) if n == acc)
                    && matches!(i.as_ref(), Kera::Var(n) if n == elem) => {}
            // The accumulator as a whole – a dependency on the entire
            // accumulated state, not one original point.
            Kera::Var(n) if n == acc => return false,
            _ => stack.extend(t.as_ref().children().cloned()),
        }
    }
    true
}

/// Whether a name occurs in a term, walked with an explicit stack.
fn mentions(term: &KeraRef, name: &Name) -> bool {
    let mut seen: HashSet<*const Kera> = HashSet::new();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        if matches!(t.as_ref(), Kera::Var(n) if n == name) {
            return true;
        }
        stack.extend(t.as_ref().children());
    }
    false
}

/// Whether a set expression has at most one member *as written*: a literal
/// `{}` or `{e}`. Every other shape – a longer literal, a range, anything
/// symbolic – has either more members or members not known at encode time,
/// both of which need the operator audit above.
/// Every permutation of `0..n`, by Heap's algorithm.
fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut a: Vec<usize> = (0..n).collect();
    let mut c = vec![0usize; n];
    out.push(a.clone());
    let mut i = 1;
    while i < n {
        if c[i] < i {
            let j = if i % 2 == 0 { 0 } else { c[i] };
            a.swap(j, i);
            out.push(a.clone());
            c[i] += 1;
            i = 1;
        } else {
            c[i] = 0;
            i += 1;
        }
    }
    out
}

fn at_most_one_element(t: &KeraRef) -> bool {
    matches!(t.as_ref(), Kera::SetEnum(xs) if xs.len() <= 1)
}

/// The integer a term denotes, if it is a literal (possibly negated).
fn literal_int(term: &KeraRef) -> Option<num_bigint::BigInt> {
    nixie_core::stack_guard!(None);
    match term.as_ref() {
        Kera::Int(d) => d.parse().ok(),
        Kera::Neg(a) => literal_int(a).map(|v| -v),
        _ => None,
    }
}

/// The integer a **ground** term denotes.
///
/// Used where a *candidate list* or a component index has to be built, which
/// is the one place a symbolic value cannot be carried: `a..b` needs to know
/// how many elements there are, not merely how to compare them, and a
/// heterogeneous tuple has no well-sorted answer for a dynamic index.
///
/// A literal is not enough, and assuming it was is what kept a large part of
/// the corpus out. `CONSTANT N = 4` is a *substitution*, so `0 .. N-1` becomes
/// `0 .. (4-1)` – as ground as `0 .. 3` and rejected all the same. The value
/// has to be computed, not pattern-matched.
///
/// It is computed by `nixie-tla`'s evaluator, which is the right authority
/// rather than a convenience: it is the implementation of TLA+ arithmetic that
/// `bench/tla_eval` checks against TLC, and a second constant folder here
/// would be a second semantics to keep in agreement. It fails closed – a free
/// name, an overflow or the depth limit all give `None`, which is the refusal
/// that was already there.
/// The largest result `a ^ b` is folded to, in bits: generous for the
/// widths specifications name (`2^256`, `2^256 - 1`), and a refusal by name
/// beyond, rather than a literal the arithmetic would carry through every
/// row it enters.
const POW_FOLD_BITS: u64 = 4096;

/// `a ^ b` for two ground integers, as one integer literal: the
/// evaluator's own value, so the replay can only agree (it decides `0 ^ 0`,
/// a negative exponent and an overflow), within [`POW_FOLD_BITS`].
fn folded_power(
    a: num_bigint::BigInt,
    b: num_bigint::BigInt,
    tm: &mut TermManager,
) -> Result<TermId> {
    let refused = |why: &str| {
        Err(EncodeError::Unsupported(format!(
            "`^` with a ground base and exponent where {why}"
        )))
    };
    // The result's size is known before it is computed: `bits(a) * b`.
    let Ok(e) = u32::try_from(&b) else {
        return refused("the exponent is negative or beyond the folding budget");
    };
    if u128::from(a.bits().max(1)) * u128::from(e) > u128::from(POW_FOLD_BITS) {
        return refused("the result exceeds the folding budget of 4096 bits");
    }
    // Folded in unbounded integers, not through the evaluator: `Value::Int`
    // is an `i128`, and `2^256` (`SafeMath.tla`) is past it. `0^0 = 1` is
    // the TLA+ value, as the evaluator's is.
    Ok(tm.mk_int(a.pow(e)))
}

/// The range sort of an array sort.
fn element_sort_of_array(sort: SortId, tm: &mut TermManager) -> Option<SortId> {
    match tm.sorts.get(sort).map(|s| s.kind.clone())? {
        nixie_core::SortKind::Array { range, .. } => Some(range),
        _ => None,
    }
}

/// The state variable a function term reads, and whether it is primed:
/// `msgs[k]` or `msgs'[k]`.
fn state_var_of(f: &KeraRef) -> Option<(String, bool)> {
    match f.as_ref() {
        Kera::Var(n) => Some((n.to_string(), false)),
        Kera::Prime(inner) => match inner.as_ref() {
            Kera::Var(n) => Some((n.to_string(), true)),
            _ => None,
        },
        _ => None,
    }
}

/// The integer a term is, when it is a literal.
fn int_lit(t: TermId, tm: &TermManager) -> Option<num_bigint::BigInt> {
    match tm.get(t).map(|n| &n.kind) {
        Some(nixie_core::TermKind::IntConst(n)) => Some(n.clone()),
        _ => None,
    }
}

/// A read of a store chain at an index the chain stores: the stored value.
///
/// `(select (store … k v) i)` is `v` when `k` and `i` are one interned
/// term, the inner array when both are literals and differ, and unchanged
/// otherwise. A pure simplification, so a term it leaves alone is a term
/// it could not read – never a wrong one.
fn read_at_a_literal(mut t: TermId, tm: &TermManager) -> TermId {
    loop {
        let Some(nixie_core::TermKind::Select(array, index)) = tm.get(t).map(|n| n.kind.clone())
        else {
            return t;
        };
        let mut a = array;
        let mut read = None;
        while let Some(nixie_core::TermKind::Store(inner, k, v)) = tm.get(a).map(|n| n.kind.clone())
        {
            if k == index {
                read = Some(v);
                break;
            }
            match (int_lit(k, tm), int_lit(index, tm)) {
                (Some(kv), Some(iv)) if kv != iv => a = inner,
                _ => break,
            }
        }
        match read {
            Some(v) => t = v,
            None => return t,
        }
    }
}

/// How far a `^` with a symbolic exponent is written out exactly.
const POW_UNROLL: u64 = 16;

/// Whether every candidate's presence guard is literally `true`: a literal's
/// candidates, as a frame's or a filter's are not.
fn members_all_present(ms: &[Member], tm: &TermManager) -> bool {
    ms.iter().all(|m| {
        matches!(
            tm.get(m.present).map(|d| d.kind.clone()),
            Some(nixie_core::TermKind::True)
        )
    })
}

/// The default value of a sort, as Apalache's `DefaultValueFactory` makes
/// it: `0`, `FALSE`, the string `None`, the empty set, the empty function.
/// `None` for a sort it has no default for (a datatype, a record, a
/// sequence): nothing is guessed in its place.
fn default_value(sort: SortId, tm: &mut TermManager) -> Option<TermId> {
    use nixie_core::SortKind;
    match tm.sorts.get(sort).map(|s| s.kind.clone()) {
        Some(SortKind::Int) => Some(tm.mk_int(num_bigint::BigInt::from(0))),
        Some(SortKind::Bool) => Some(tm.mk_bool(false)),
        Some(SortKind::String) => Some(tm.mk_string_lit("None")),
        Some(SortKind::Set(e)) => {
            let set_sort = tm.sorts.set(e);
            Some(tm.mk_set_empty_at(set_sort))
        }
        Some(SortKind::Array { domain, range }) => {
            let array_sort = tm.sorts.array(domain, range);
            Some(crate::arena::fun_base(array_sort, tm))
        }
        _ => None,
    }
}

/// `str.++`, folded when both sides are literals – the rewrite every SMT
/// solver's simplifier makes. A log line built from literal pieces is then
/// one literal, and the query has no string operation in it at all.
fn str_concat(a: TermId, b: TermId, tm: &mut TermManager) -> TermId {
    use nixie_core::TermKind;
    if let (Some(TermKind::StringLit(x)), Some(TermKind::StringLit(y))) =
        (tm.get(a).map(|t| &t.kind), tm.get(b).map(|t| &t.kind))
    {
        let joined = format!("{x}{y}");
        return tm.mk_string_lit(&joined);
    }
    tm.mk_str_concat(a, b)
}

/// Whether two terms are the same ground scalar literal (an integer, a
/// string; Booleans are singletons): the identity a set constructor does
/// not apply.
fn same_ground_value(a: TermId, b: TermId, tm: &TermManager) -> bool {
    use nixie_core::TermKind;
    match (tm.get(a).map(|t| &t.kind), tm.get(b).map(|t| &t.kind)) {
        (Some(TermKind::IntConst(x)), Some(TermKind::IntConst(y))) => x == y,
        (Some(TermKind::StringLit(x)), Some(TermKind::StringLit(y))) => x == y,
        _ => false,
    }
}

fn ground_int(term: &KeraRef) -> Option<num_bigint::BigInt> {
    if let Some(n) = literal_int(term) {
        return Some(n);
    }
    match nixie_tla::Evaluator::new().eval(term) {
        Ok(nixie_tla::Value::Int(i)) => Some(i.into()),
        _ => None,
    }
}

/// The tags of a variant datatype, in declaration order.
fn variant_tags(sort: SortId, tm: &TermManager) -> Option<Vec<String>> {
    let name = tm.sorts.datatype_name(sort)?;
    let def = tm.sorts.get_datatype(name)?;
    def.constructors
        .iter()
        .map(|c| {
            tm.sorts
                .resolve_spur(c.name)
                .strip_prefix("@v_")
                .map(str::to_string)
        })
        .collect()
}

/// A scalar `Value` for one term.
fn scalar_clone(t: TermId) -> Rc<Value> {
    Rc::new(Value::Scalar(t))
}

fn describe(k: &Kera) -> String {
    let s = match k {
        Kera::Str(_) => "a string literal",
        Kera::Forall { .. } | Kera::Exists { .. } => "a quantifier",
        Kera::Choose { .. } | Kera::ChooseUnbounded { .. } => "`CHOOSE`",
        Kera::In(_, _) => "`\\in`",
        // The set theory *is* wired into the solver; what this names is the
        // construct the encoding could not serve – usually a base set with
        // no candidate list to enumerate from. Saying "not wired up" here
        // sent readers looking for a wiring bug that was not there.
        Kera::SetEnum(_)
        | Kera::Filter { .. }
        | Kera::Map { .. }
        | Kera::SetBin(_, _, _)
        | Kera::Powerset(_)
        | Kera::BigUnion(_)
        | Kera::Range(_, _)
        | Kera::Times(_) => "a set expression with no enumerable members to build it from",
        Kera::FunDef { .. } => "a function constructor `[x \\in S |-> e]`",
        Kera::Domain(_) => "`DOMAIN`",
        Kera::FunSet { .. } => "a function set `[S -> T]`",
        Kera::Tuple(_) => "a tuple",
        Kera::Record(_) | Kera::RecordSet(_) => "a record",
        Kera::Opaque(n, _) => return format!("`{n}`"),
        _ => "this construct",
    };
    s.to_string()
}
