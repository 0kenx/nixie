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

use crate::arena::{Member, SetCell, Value, cardinality, eq_values, ite_values, member_of};
use nixie_core::{SortId, TermId, TermManager};
use nixie_tla::kera::{ArithOp, CmpOp, FoldOver, Kera, KeraRef, Name, SetOp};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use thiserror::Error;

/// Why a kernel term could not be encoded.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum EncodeError {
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
pub(crate) const DEFAULT_MAX_CANDIDATES: usize = 4_096;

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
            if !seen.insert(Rc::as_ptr(t)) {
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
        if !seen.insert(Rc::as_ptr(t)) {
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
        self.node_sorts.insert(Rc::as_ptr(node), sort);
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
        let out = self.value(&Kera::Var(Name(var.to_string())).rc(), tm);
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
            && let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied()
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
            Kera::Str(name) => Some(crate::sorts::record_field(name)),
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
                out.extend((0..=step).map(|at| (Rc::clone(e), at)));
            } else {
                out.push((Rc::clone(e), step));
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
        if let (Kera::Variant { tag, value }, Some(target)) = (e.as_ref(), target) {
            let Some(payload_sort) = crate::sorts::variant_ctor_payload(target, tag, tm) else {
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
        match set.as_ref() {
            Kera::Range(..) => Ok(tm.sorts.int_sort),
            Kera::Domain(_) if self.sequence_domain(set, tm)? => Ok(tm.sorts.int_sort),
            // A comprehension's elements are its base's, a variant filter's
            // are the tag's payload, a binary set operation's are its
            // operands'.
            Kera::Filter { set, .. } => self.symbolic_element_sort(set, tm),
            Kera::VariantFilter { tag, set } => {
                let base = self.symbolic_element_sort(set, tm)?;
                crate::sorts::variant_ctor_payload(base, tag, tm).ok_or_else(|| {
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
                let payload_sort = crate::sorts::variant_ctor_payload(base_sort, tag, tm)
                    .ok_or_else(|| {
                        EncodeError::Unsupported(format!(
                            "`VariantFilter` on a variant row without the tag `{tag}`"
                        ))
                    })?;
                let wname = Name(format!("@@q{}_w", self.fresh));
                self.fresh = self.fresh.wrapping_add(1);
                let w = tm.mk_var(wname.as_str(), base_sort);
                let w_term = Rc::new(Kera::Var(wname.clone()));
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
                let in_set = self.value(&Kera::In(Rc::clone(v), Rc::clone(set)).rc(), tm)?;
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
        let elem_sort = self
            .symbolic_element_sort(set, tm)
            .map_err(|_| EncodeError::NotEnumerable(why.to_string()))?;
        // A name no state variable or witness can carry: the reserved
        // prefix keeps the two apart in the decoder.
        let name = Name(format!("@@q{}_{}", self.fresh, var.0));
        self.fresh = self.fresh.wrapping_add(1);
        let x = tm.mk_var(&name.0, elem_sort);
        let v = Rc::new(Kera::Var(var.clone()));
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
            tm.mk_forall([(name.0.as_str(), elem_sort)], guarded)
        } else {
            let guarded = tm.mk_and([in_set, b]);
            tm.mk_exists([(name.0.as_str(), elem_sort)], guarded)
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
        let name = Name(format!("@img{}", self.fresh));
        self.fresh = self.fresh.wrapping_add(1);
        let node: KeraRef = Rc::new(Kera::In(Rc::new(Kera::Var(name.clone())), Rc::clone(set)));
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
            Kera::Str(text) => scalar(tm.mk_string_lit(text)),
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
                let key = (n.0.clone(), step);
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
                    n.0.clone()
                };
                let t = tm.mk_var(&smt_name, sort);
                self.vars.insert(key.clone(), t);
                self.var_of.insert(t, (n.0.clone(), step));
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
                    self.dom_of.insert(d, (n.0.clone(), step));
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
            Kera::Ite(c, t, e) => {
                let c = self.go(c, tm)?;
                let (tv, ev) = (self.value(t, tm)?, self.value(e, tm)?);
                // An `IF` over values that are not one term, read part by
                // part. A function is a domain and a graph, and `IF c THEN f
                // ELSE g` is a function whose domain is `IF c THEN DOMAIN f
                // ELSE DOMAIN g` and whose graph is the same choice of
                // graphs – exact, since it is `f` or `g` whole. A set in
                // candidate form is the candidates of both sides, the one
                // side's present only where `c`, the other's only where
                // `~c`: membership is a disjunction over candidates, so a
                // value on both sides is counted twice and correctly.
                //
                // The lasso encoding writes one such `IF` for **every**
                // function-valued state variable (`__saved_f' = IF __InLoop'
                // = __InLoop THEN __saved_f ELSE f`), and refused it as "a
                // function where a single value is needed": no specification
                // with a function variable reached a liveness check
                // (`Bug2107.tla`, three cells of Apalache's suite).
                match (&*tv, &*ev) {
                    (
                        Value::Fun {
                            domain: dt,
                            array: at,
                        },
                        Value::Fun {
                            domain: de,
                            array: ae,
                        },
                    ) => {
                        let domain = tm.mk_ite(c, *dt, *de);
                        let array = tm.mk_ite(c, *at, *ae);
                        Ok(Rc::new(Value::Fun { domain, array }))
                    }
                    (Value::Set(_), Value::Set(_))
                    | (Value::Set(_), Value::Scalar(_))
                    | (Value::Scalar(_), Value::Set(_)) => {
                        let repr = |v: &Rc<Value>| match &**v {
                            Value::Set(cell) => Some(SetRepr::Arena(cell.clone())),
                            Value::Scalar(t) if self.element_sort_of(*t, tm).is_ok() => {
                                Some(SetRepr::Native(*t))
                            }
                            _ => None,
                        };
                        match (repr(&tv), repr(&ev)) {
                            (Some(x @ SetRepr::Native(_)), Some(y @ SetRepr::Native(_))) => {
                                let (SetRepr::Native(x), SetRepr::Native(y)) = (x, y) else {
                                    unreachable!("matched Native above");
                                };
                                scalar(tm.mk_ite(c, x, y))
                            }
                            (Some(SetRepr::Arena(x)), Some(SetRepr::Arena(y))) => {
                                let mut members = Vec::new();
                                for m in &x.members {
                                    members.push(Member {
                                        value: Rc::clone(&m.value),
                                        present: tm.mk_and([c, m.present]),
                                    });
                                }
                                let not_c = tm.mk_not(c);
                                for m in &y.members {
                                    members.push(Member {
                                        value: Rc::clone(&m.value),
                                        present: tm.mk_and([not_c, m.present]),
                                    });
                                }
                                self.mk_set(members)
                            }
                            (Some(x), Some(y)) => {
                                // One side in each form: to the native form,
                                // as `set_pair` promotes – an arena set is a
                                // union of singletons, so it can always be
                                // written out, and a native one may be an
                                // opaque variable that has no candidates.
                                let (p, q) = match (&x, &y) {
                                    (SetRepr::Native(p), SetRepr::Arena(q)) => {
                                        let elem = self.element_sort_of(*p, tm)?;
                                        (*p, self.native_set_of(&q.members, elem, tm)?)
                                    }
                                    (SetRepr::Arena(p), SetRepr::Native(q)) => {
                                        let elem = self.element_sort_of(*q, tm)?;
                                        (self.native_set_of(&p.members, elem, tm)?, *q)
                                    }
                                    _ => unreachable!("one side of each form, checked above"),
                                };
                                scalar(tm.mk_ite(c, p, q))
                            }
                            _ => Err(EncodeError::Unsupported(
                                "an `IF` over a set and a value of another shape".into(),
                            )),
                        }
                    }
                    _ => {
                        let t = self.reify(&tv, tm)?;
                        let e = self.reify(&ev, tm)?;
                        scalar(tm.mk_ite(c, t, e))
                    }
                }
            }
            // Equality is structural: extensional for sets, `=` otherwise.
            //
            // Two sets may arrive in different representations – `DOMAIN r` is
            // an arena candidate list while `{"a", "b"}` in native mode is a
            // set term – so they are promoted to one first, the same way a
            // binary set operation does. Without that the comparison is a
            // shape clash, which is an honest refusal of a perfectly ordinary
            // equality.
            Kera::Eq(a, b) => {
                // A function read out of a set, a record or a tuple is the
                // datatype term; compared with the pair form elsewhere, it
                // is unpacked first, and the equality is the pair's.
                let x = self.value(a, tm)?;
                let x = self.normalize_fun(x, tm)?;
                let y = self.value(b, tm)?;
                let y = self.normalize_fun(y, tm)?;
                let mixed = matches!(
                    (&*x, &*y),
                    (Value::Set(_), Value::Scalar(_)) | (Value::Scalar(_), Value::Set(_))
                );
                if mixed
                    && let Ok((p, q)) = self.set_pair(a, b, tm)
                    && let (SetRepr::Native(p), SetRepr::Native(q)) = (p, q)
                {
                    return scalar(tm.mk_eq(p, q));
                }
                // A **sequence** compared with a tuple. `<<>>` is both, and
                // which one it encoded to depends on the sort inference gave
                // that literal – so `h = <<>>` can have a sequence on one side
                // and a structural tuple on the other. Comparing those as
                // different shapes would report two TLA+-equal values unequal,
                // which is a counterexample the specification does not have.
                //
                // Promoted rather than declined, the same way a mixed pair of
                // set representations is.
                if let Some((p, q)) = self.seq_pair(&x, &y, tm)? {
                    return scalar(self.seq_eq(p, q, tm)?);
                }
                // Two sequences in the datatype shape: pointwise over their
                // windows, not the datatype's structural equality.
                if let (Value::Scalar(p), Value::Scalar(q)) = (&*x, &*y)
                    && self
                        .sort_of(*p, tm)
                        .is_ok_and(|s| crate::sorts::seq_element(s, tm).is_some())
                    && self
                        .sort_of(*q, tm)
                        .is_ok_and(|s| crate::sorts::seq_element(s, tm).is_some())
                {
                    return scalar(self.seq_eq(*p, *q, tm)?);
                }
                let t = match eq_values(&x, &y, tm) {
                    Some(t) => t,
                    // Two values of one sort in two shapes – a record
                    // variable against a record literal whose field is a
                    // function, a tuple against a reified tuple: reified,
                    // the datatype's equality is the componentwise one.
                    None => {
                        let p = self.reify(&x, tm)?;
                        let q = self.reify(&y, tm)?;
                        if self.sort_of(p, tm)? != self.sort_of(q, tm)? {
                            return Err(EncodeError::ShapeClash);
                        }
                        tm.mk_eq(p, q)
                    }
                };
                scalar(t)
            }
            // The standard *infinite* sets are not sets this encoding can
            // hold, and must never become opaque set constants: an
            // unconstrained `Nat` lets the solver decide `0 \notin Nat`, so
            // `TypeOK == x \in Nat` "fails" in the initial state. That is a
            // false counterexample, and it was found on `AddTwo.tla`.
            //
            // Membership in them *is* exactly expressible, so it is encoded
            // rather than declined:
            // `f \in [S -> T]`: exactly "the domain is `S`, and every value on
            // it is in `T`". This is how `TypeOK` states a function variable's
            // type in most specifications, so it is worth encoding rather than
            // declining – and it is only *statable* because the function value
            // carries its domain.
            //
            // The set of functions itself is still refused as a value: `[S -> T]`
            // has `|T|^|S|` members and enumerating it is not a plan.
            Kera::In(f, s) if matches!(s.as_ref(), Kera::FunSet { .. }) => {
                let Kera::FunSet { set, cod } = s.as_ref() else {
                    return Err(EncodeError::Unsupported("a function set".into()));
                };
                let value = self.value(f, tm)?;
                let value = self.normalize_fun(value, tm)?;
                let Value::Fun { domain, array } = &*value else {
                    return Err(EncodeError::Unsupported(
                        "`\\in [S -> T]` applied to something that is not a function".into(),
                    ));
                };
                let (domain, array) = (*domain, *array);
                let elem = self.element_sort_of(domain, tm)?;
                let base = self.set_as_arena(set, tm)?;
                let want = self.native_set_of(&base.members, elem, tm)?;
                // Remember that this domain's members are exactly `set`'s, so
                // a later `DOMAIN f` (a quantifier, a fold) enumerates instead
                // of declining. See `known_domains`.
                self.known_domains
                    .entry(domain)
                    .or_insert_with(|| base.members.clone());
                let mut conj = vec![tm.mk_eq(domain, want)];
                for m in &base.members {
                    let Value::Scalar(key) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "a function domain whose members have no SMT sort".into(),
                        ));
                    };
                    let image = Rc::new(Value::Scalar(tm.mk_select(array, *key)));
                    let inside = self.membership(image, cod, tm)?;
                    // A candidate that is not in `S` constrains nothing.
                    let absent = tm.mk_not(m.present);
                    conj.push(tm.mk_or([absent, inside]));
                }
                scalar(tm.mk_and(conj))
            }
            // `[S -> T]` as a **value** – `w = [{1, 2, 3} -> {1, 2, 3}]` in
            // `test1.tla`, `[{} -> {}] = {EmptyFun}` in `EmptyFunctionSet.tla`
            // – is the set of the functions from `S` to `T`, enumerated when
            // both are literals and there are at most 64 of them: one member
            // per choice of values, the domain term shared, each graph a
            // store chain over the shared base. Anything larger, or over a
            // set that is not a literal, has no list worth writing, and
            // declines by name.
            Kera::FunSet { set, cod } => {
                // A domain that is a conditional is two function sets under
                // the condition – `[IF empty THEN {} ELSE {1} -> {}]` is
                // `{EmptyFun}` or `{}` by `empty` (`EmptyFunctionSet.tla`) –
                // and the set of functions over a *symbolic* domain has no
                // list to write.
                if let Kera::Ite(c, a, b) = set.as_ref() {
                    let cond = self.go(c, tm)?;
                    let branch = |this: &mut Self, dom: &KeraRef, tm: &mut TermManager| {
                        let node: KeraRef = Rc::new(Kera::FunSet {
                            set: Rc::clone(dom),
                            cod: Rc::clone(cod),
                        });
                        if let Some(sort) = this.node_sorts.get(&Rc::as_ptr(term)).copied() {
                            this.node_sorts.insert(Rc::as_ptr(&node), sort);
                        }
                        this.value(&node, tm)
                    };
                    let va = branch(self, a, tm)?;
                    let vb = branch(self, b, tm)?;
                    return match ite_values(cond, &va, &vb, tm) {
                        Some(v) => Ok(Rc::new(v)),
                        None => Err(EncodeError::ShapeClash),
                    };
                }
                const MAX_FUNCTIONS: usize = 64;
                let base = self.set_as_arena(set, tm)?;
                let cod_cell = self.set_as_arena(cod, tm)?;
                if !members_all_present(&base.members, tm)
                    || !members_all_present(&cod_cell.members, tm)
                {
                    return Err(EncodeError::NotEnumerable(
                        "a function set `[S -> T]` over a domain or codomain that is not a \
                         literal"
                            .into(),
                    ));
                }
                let count: Option<usize> = if cod_cell.members.is_empty() {
                    Some(if base.members.is_empty() { 1 } else { 0 })
                } else {
                    cod_cell
                        .members
                        .len()
                        .checked_pow(u32::try_from(base.members.len().max(1)).unwrap_or(u32::MAX))
                };
                if count.is_none_or(|n| n > MAX_FUNCTIONS) {
                    return Err(EncodeError::TooManyCandidates {
                        limit: MAX_FUNCTIONS,
                    });
                }
                // The domain's element sort and the range's: from the
                // members when there are any, else from the sort inference
                // gave the term (`Set(Fun(d, r))`).
                let node = self
                    .node_sorts
                    .get(&Rc::as_ptr(term))
                    .copied()
                    .and_then(|s| match tm.sorts.get(s).map(|k| k.kind.clone()) {
                        // A function as a set member is the `@fun` datatype
                        // (`sorts::member_sort_of`); read its two sorts back.
                        Some(nixie_core::SortKind::Set(f)) => {
                            match tm.sorts.get(f).map(|k| k.kind.clone()) {
                                Some(nixie_core::SortKind::Array { domain, range }) => {
                                    Some((domain, range))
                                }
                                _ => crate::sorts::fun_sorts(f, tm),
                            }
                        }
                        _ => None,
                    });
                let mut keys = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let Value::Scalar(k) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "a function set whose domain members have no SMT sort".into(),
                        ));
                    };
                    keys.push(*k);
                }
                let dom_elem = match keys.first() {
                    Some(k) => Some(self.sort_of(*k, tm)?),
                    None => node.map(|(d, _)| d),
                };
                let mut values = Vec::with_capacity(cod_cell.members.len());
                for m in &cod_cell.members {
                    values.push(self.reify(&m.value, tm)?);
                }
                let rng = match values.first() {
                    Some(v) => Some(self.sort_of(*v, tm)?),
                    None => node.map(|(_, r)| r),
                };
                let (Some(dom_elem), Some(rng)) = (dom_elem, rng) else {
                    return Err(EncodeError::Unsupported(
                        "a function set over an empty domain or codomain, with no sorts to \
                         build the functions at"
                            .into(),
                    ));
                };
                let dom = self.native_set_of(&base.members, dom_elem, tm)?;
                let array_sort = tm.sorts.array(dom_elem, rng);
                // Every choice of a value per key: the graphs, over the base.
                let mut members: Vec<Member> = Vec::with_capacity(count.unwrap_or(0));
                if count == Some(0) {
                    // `[S -> {}]` with `S` non-empty: no function at all.
                } else if base.members.is_empty() {
                    let array = self.fun_base(array_sort, tm);
                    members.push(Member {
                        value: Rc::new(Value::Fun { domain: dom, array }),
                        present: tm.mk_bool(true),
                    });
                } else {
                    let mut choice = vec![0usize; keys.len()];
                    loop {
                        let mut array = self.fun_base(array_sort, tm);
                        for (k, &c) in keys.iter().zip(choice.iter()) {
                            array = tm.mk_store(array, *k, values[c]);
                        }
                        members.push(Member {
                            value: Rc::new(Value::Fun { domain: dom, array }),
                            present: tm.mk_bool(true),
                        });
                        // Next choice, odometer style.
                        let mut i = 0;
                        while i < choice.len() {
                            choice[i] += 1;
                            if choice[i] < values.len() {
                                break;
                            }
                            choice[i] = 0;
                            i += 1;
                        }
                        if i == choice.len() {
                            break;
                        }
                    }
                }
                self.mk_set(members)
            }
            Kera::In(a, s) if standard_set(s).is_some() => {
                let Some(name) = standard_set(s) else {
                    return Err(EncodeError::Unsupported("a standard set".into()));
                };
                let x = self.go(a, tm)?;
                in_standard(x, name, tm)
                    .map(|t| Rc::new(Value::Scalar(t)))
                    .ok_or_else(|| EncodeError::Unsupported(format!("`{name}` as a set")))
            }
            // `x \in SUBSET Int` holds of every set of integers: the type
            // checker gave `x` a set sort over `Int`, and every member of it
            // is an integer. Read as a membership in the powerset of a set
            // to enumerate, it declined as "`Int` used as a value" – which is
            // what refused `TypeOkay == myVariable \in [P -> SUBSET Int]`
            // (`FunInInfiniteSubset.tla`). `SUBSET Nat` is not read this
            // way: its members must also be non-negative, and the set
            // theory has no "every member" to say it with.
            Kera::In(a, s) if matches!(s.as_ref(), Kera::Powerset(base) if standard_set(base) == Some("Int")) =>
            {
                // Encoded, not skipped: its encoding may record a domain or
                // a witness that another occurrence reads.
                let _ = self.go(a, tm)?;
                scalar(tm.mk_bool(true))
            }
            // `x \in a..b` is `a <= x /\ x <= b` – Apalache's own rewrite
            // (`ExprOptimizer`), and the difference between a range with a
            // symbolic bound being checkable and not: the arena needs ground
            // ends to enumerate, the comparison needs nothing. This is the
            // single largest blocker class in the corpus ("`..` with a
            // non-literal upper bound", 21+ specifications).
            Kera::In(x, s) if matches!(s.as_ref(), Kera::Range(_, _)) => {
                let Kera::Range(lo, hi) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("..".into()));
                };
                let e = self.go(x, tm)?;
                let l = self.go(lo, tm)?;
                let h = self.go(hi, tm)?;
                let ge = tm.mk_ge(e, l);
                let le = tm.mk_le(e, h);
                scalar(tm.mk_and([ge, le]))
            }
            // `r \in [f_1 : S_1, …, f_n : S_n]` is the conjunction of the
            // field memberships – never an enumeration of the cartesian
            // product, which is what the arena path would need. Each field's
            // membership goes back through the ordinary dispatch, so a range
            // or a standard set as `S_i` composes (`SetMembershipSimplifier`'s
            // structural rule, the same one `Nat` already takes).
            Kera::In(r, s) if matches!(s.as_ref(), Kera::RecordSet(_)) => {
                let Kera::RecordSet(fs) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("a record set".into()));
                };
                let mut conj = Vec::with_capacity(fs.len());
                for (name, set) in fs {
                    let field: KeraRef =
                        Rc::new(Kera::FunApp(Rc::clone(r), Rc::new(Kera::Str(name.clone()))));
                    let v = self.value(&field, tm)?;
                    conj.push(self.membership(v, set, tm)?);
                }
                scalar(tm.mk_and(conj))
            }
            // `t \in S_1 \\X … \\X S_n` is likewise componentwise.
            Kera::In(t, s) if matches!(s.as_ref(), Kera::Times(_)) => {
                let Kera::Times(sets) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("\\X".into()));
                };
                let mut conj = Vec::with_capacity(sets.len());
                for (i, set) in sets.iter().enumerate() {
                    let index = Rc::new(Kera::Int((i + 1).to_string()));
                    let field: KeraRef = Rc::new(Kera::FunApp(Rc::clone(t), index));
                    let v = self.value(&field, tm)?;
                    conj.push(self.membership(v, set, tm)?);
                }
                scalar(tm.mk_and(conj))
            }
            // `s \in Seq(S)`: pointwise, `\A i \in 1..Len(s) : s[i] \in S`,
            // enumerated when the elements are statically known – a literal
            // tuple – and declined otherwise (a symbolic sequence's length
            // has no enumeration until the frames work lands). Never a
            // blanket TRUE for a "type-defining" `S`: `<<1, -2>> \notin
            // Seq(Nat)` is a fact about values, and the type checker only
            // ever knew the elements were `Int`.
            Kera::In(a, s) if matches!(s.as_ref(), Kera::Opaque(n, xs) if n.as_str() == "Seq" && xs.len() == 1) =>
            {
                let Kera::Opaque(_, xs) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("Seq".into()));
                };
                let inner = Rc::clone(&xs[0]);
                // A literal tuple's components are the whole membership
                // question; each goes through the ordinary `\in` dispatch,
                // so `Nat`, ranges and set terms all compose.
                let parts: Option<Vec<Rc<Value>>> = match a.as_ref() {
                    Kera::Tuple(ks) => {
                        let mut out = Vec::with_capacity(ks.len());
                        for k in ks {
                            out.push(self.value(k, tm)?);
                        }
                        Some(out)
                    }
                    _ => match &*self.value(a, tm)? {
                        Value::Tuple(vs) => Some(vs.clone()),
                        _ => None,
                    },
                };
                match parts {
                    Some(ps) => {
                        let mut conj = Vec::with_capacity(ps.len());
                        for p in ps {
                            conj.push(self.membership(p, &inner, tm)?);
                        }
                        // Empty is `TRUE`: the empty sequence is in every
                        // `Seq(S)`, elements or no elements.
                        scalar(tm.mk_and(conj))
                    }
                    None => Err(EncodeError::Unsupported(
                        "`\\in Seq(S)` over a sequence whose elements are not \
                         statically known (a symbolic length has no enumeration)"
                            .into(),
                    )),
                }
            }
            // `x \in SUBSET T` is subset-or-equal, decided by the set theory
            // – no 2^n expansion, no candidate list. This is Apalache's
            // `PowSetCtorRule` in substance: keep the powerset symbolic and
            // decide membership structurally.
            Kera::In(a, s) if matches!(s.as_ref(), Kera::Powerset(_)) => {
                let Kera::Powerset(base) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("SUBSET".into()));
                };
                let elem = self.go(a, tm)?;
                let inner = match standard_set(base) {
                    // `x \\subseteq Nat` has no native set to test against
                    // (the standard infinite sets are not values), and it
                    // says "every member of `x` is a natural": one universal
                    // over the element sort, its body the membership reading
                    // `\\in Nat` already has. `{1} \\in SUBSET Nat` was
                    // refused here for want of a term for `Nat`.
                    Some(kind) => {
                        let sort = self.sort_of(elem, tm)?;
                        let Some(nixie_core::SortKind::Set(el)) =
                            tm.sorts.get(sort).map(|x| x.kind.clone())
                        else {
                            return Err(EncodeError::Unsupported(
                                "SUBSET of a base with no element sort".into(),
                            ));
                        };
                        let e_name = format!("@@q{}_e", self.fresh);
                        self.fresh = self.fresh.wrapping_add(1);
                        let e = tm.mk_var(&e_name, el);
                        let member = tm.mk_set_member(e, elem);
                        let in_base = match (kind, el) {
                            ("Int", _) if el == tm.sorts.int_sort => tm.mk_bool(true),
                            ("Nat", _) if el == tm.sorts.int_sort => {
                                let zero = tm.mk_int(num_bigint::BigInt::from(0));
                                tm.mk_ge(e, zero)
                            }
                            _ => {
                                return Err(EncodeError::Unsupported(format!(
                                    "`{kind}` as a base with no membership reading"
                                )));
                            }
                        };
                        let not_member = tm.mk_not(member);
                        let guarded = tm.mk_or([not_member, in_base]);
                        tm.mk_forall([(e_name.as_str(), el)], guarded)
                    }
                    None => match self.set_repr(base, tm)? {
                        SetRepr::Native(t) => t,
                        SetRepr::Arena(cell) => {
                            // The base's element sort is the sort of its members;
                            // when there are none, the element being tested is a
                            // set whose element sort is the one to use (a subset
                            // of the empty set is `{}` at that sort). Anything
                            // else has no sort to build the empty base at, and is
                            // declined rather than guessed.
                            let e = match cell.members.first().map(|m| &*m.value) {
                                Some(Value::Scalar(k)) => self.sort_of(*k, tm)?,
                                _ => {
                                    let s = self.sort_of(elem, tm)?;
                                    match tm.sorts.get(s).map(|x| x.kind.clone()) {
                                        Some(nixie_core::SortKind::Set(el)) => el,
                                        _ => {
                                            return Err(EncodeError::Unsupported(
                                                "SUBSET of a base with no element sort".into(),
                                            ));
                                        }
                                    }
                                }
                            };
                            self.native_set_of(&cell.members, e, tm)?
                        }
                    },
                };
                scalar(tm.mk_set_subset(elem, inner))
            }
            // Membership in a binary set operation whose one side is a
            // standard **infinite** set is encoded structurally on that side,
            // because the standard side has no finite representation to
            // enumerate: `N \in Nat \ {0}` is `N >= 0 /\ N /= 0`, not a
            // candidate list. Without this, an `ASSUME` pinning a constant
            // with exactly this shape cannot be encoded, is dropped, and the
            // search runs with an arbitrary `N` – the `EWD840.tla` shape.
            //
            // The finite side goes back through the ordinary `\in` dispatch
            // (by re-encoding a synthesized `In` node), so every other
            // membership encoding – native, arena, structural – applies to it
            // unchanged. A recursion here is always on the *non-standard*
            // side, so it cannot loop.
            Kera::In(a, s) if bin_standard(s).is_some() => {
                let (op, std_first, x, y) = bin_standard(s).expect("checked above");
                // `elem` as an SMT term, needed for the structural side; a
                // structural membership only exists for scalar elements.
                let mut side = |t: &KeraRef, structural: bool| -> Result<TermId> {
                    if structural {
                        let name = standard_set(t).expect("caller checked");
                        let e = self.go(a, tm)?;
                        in_standard(e, name, tm)
                            .ok_or_else(|| EncodeError::Unsupported(format!("`{name}` as a set")))
                    } else {
                        let node: KeraRef = Rc::new(Kera::In(Rc::clone(a), Rc::clone(t)));
                        match &*self.value(&node, tm)? {
                            Value::Scalar(v) => Ok(*v),
                            _ => Err(EncodeError::Unsupported(
                                "a membership test that did not produce a Boolean".into(),
                            )),
                        }
                    }
                };
                let lhs = side(x, std_first);
                let rhs = side(y, !std_first);
                let (l, r) = (lhs?, rhs?);
                let combined = match op {
                    SetOp::Union => tm.mk_or([l, r]),
                    SetOp::Intersect => tm.mk_and([l, r]),
                    // `a \ b`: in `a` and not in `b`.
                    SetOp::Difference => {
                        if std_first {
                            let not_r = tm.mk_not(r);
                            tm.mk_and([l, not_r])
                        } else {
                            let not_l = tm.mk_not(l);
                            tm.mk_and([not_l, r])
                        }
                    }
                };
                scalar(combined)
            }
            // `i \in DOMAIN s` for a sequence `s` is `1 <= i <= Len(s)`:
            // the window's domain, as two comparisons – the same reading
            // `x \in a..b` gets, and for the same reason (no literal
            // length to enumerate).
            Kera::In(a, s)
                if matches!(s.as_ref(), Kera::Domain(_)) && self.sequence_domain(s, tm)? =>
            {
                let Kera::Domain(f) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("`DOMAIN`".into()));
                };
                let seq = match &*self.value(f, tm)? {
                    Value::Scalar(t) => *t,
                    _ => return Err(EncodeError::ShapeClash),
                };
                let i = self.go(a, tm)?;
                let len = self.seq_len(seq, tm);
                let one = tm.mk_int(num_bigint::BigInt::from(1));
                let ge = tm.mk_ge(i, one);
                let le = tm.mk_le(i, len);
                scalar(tm.mk_and([ge, le]))
            }
            // Membership follows the *set's* representation, not the mode.
            // `x \in 1..3` in native mode reaches an arena candidate list,
            // because `..` has no native form; dispatching on the mode
            // declined it.
            Kera::In(a, s) => match self.set_repr(s, tm)? {
                SetRepr::Native(set) => {
                    // An element that is a set is a term at the set's
                    // element sort: an empty `{}` written as the element has
                    // no sort of its own to be reified at.
                    let e = match self.element_sort_of(set, tm) {
                        Ok(sort) => self.value_at_sort(a, sort, tm)?,
                        Err(_) => self.go(a, tm)?,
                    };
                    // A sequence datatype against a set of tuple datatypes,
                    // or the reverse – the same crossing `=` makes
                    // (`seq_pair`), for membership: `ApaFoldSet(Append, <<>>,
                    // {1, 2, 3}) \in { <<1, 2, 3>>, … }` has the fold's
                    // result as a sequence and the literal's members as
                    // tuples, and a membership across two sorts is nothing
                    // the solver can decide.
                    if let Some(t) = self.seq_cross_membership(e, set, tm)? {
                        return scalar(t);
                    }
                    scalar(tm.mk_set_member(e, set))
                }
                SetRepr::Arena(cell) => {
                    let v = self.value(a, tm)?;
                    // A **set as an element** – `{} \\notin kSubset(1, {1, 2,
                    // 3})` (`FiniteSetsExt`) – has no structural equality
                    // against a candidate that is a set: both are terms,
                    // reified at the one element sort, and membership is
                    // their equality under each candidate's guard.
                    if matches!(&*v, Value::Set(_))
                        || cell
                            .members
                            .iter()
                            .any(|m| matches!(&*m.value, Value::Set(_)))
                    {
                        if cell.members.is_empty() {
                            return scalar(tm.mk_false());
                        }
                        // The element sort is read off the first member that
                        // has one: a filter keeps every candidate of its base
                        // under a guard, the empty subset included.
                        let mut element = None;
                        for m in &cell.members {
                            if let Ok(t) = self.reify(&m.value, tm)
                                && let Ok(s) = self.sort_of(t, tm)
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
                        let e = self.reify_at(&v, element, tm)?;
                        let mut disj = Vec::with_capacity(cell.members.len());
                        for m in &cell.members {
                            let mt = self.reify_at(&m.value, element, tm)?;
                            let same = tm.mk_eq(e, mt);
                            disj.push(tm.mk_and([m.present, same]));
                        }
                        return scalar(tm.mk_or(disj));
                    }
                    let t = self.shape(member_of(&v, &cell, tm))?;
                    scalar(t)
                }
            },
            // A **subset witness** (issue #185): the skolemizing pass
            // writes `\E b \in SUBSET S : P(b)` as `P(S \cap f)`, `f` a
            // fresh set. Over a base with a candidate list of its own –
            // `{x \in 1..4 : x \notin s}`, a filter of a literal – the
            // witness keeps that list, each member guarded by its
            // membership in `f`: one free Boolean per member, Apalache's
            // cherry-pick over `SUBSET`. Whatever reads it (a cardinality,
            // an equality, a quantifier) then reads a structured set, as it
            // read each enumerated subset; promoted to one native term like
            // any other mixed pair, its `Cardinality` is the theory's own
            // `set.card`, which a query as small as "three of these five"
            // came back undecided on. Over a native base – a set variable –
            // the intersection is the native term below, which is the
            // point of the rewrite.
            Kera::SetBin(SetOp::Intersect, a, b)
                if matches!(b.as_ref(), Kera::Var(n)
                    if !self.bound.contains_key(n)
                        && nixie_tla::lower::is_skolem_witness(n.as_str()))
                    && matches!(self.value(a, tm).as_deref(), Ok(Value::Set(_))) =>
            {
                let cell = self.set(a, tm)?;
                let witness = self.go(b, tm)?;
                let mut members = Vec::with_capacity(cell.members.len());
                for m in &cell.members {
                    let e = self.reify(&m.value, tm)?;
                    let chosen = tm.mk_set_member(e, witness);
                    members.push(Member {
                        value: Rc::clone(&m.value),
                        present: tm.mk_and([m.present, chosen]),
                    });
                }
                self.mk_set(members)
            }
            Kera::SetBin(op, a, b) => match self.set_pair(a, b, tm)? {
                // Two native terms whose candidates are all *present* – two
                // literals, `{2, 6} \cup {3}` – are rebuilt over them, in
                // the canonical order, so that they and `{2, 6, 3}` are one
                // term. A candidate list with guarded members is a frame's or
                // a filter's: rebuilding it would write every member of the
                // universe out with its guard (`s \cup {x}` for a framed `s`
                // is one union term, not a hundred guarded singletons – the
                // memory and time of `SetSndRcv.tla`, `Invariants.tla` and
                // `MC3_TwoPhaseTyped.tla` went up by that), so such a side
                // is combined as it stands, as before.
                (SetRepr::Native(x), SetRepr::Native(y)) => {
                    let rebuilt = match (self.candidates_of(x, 0, tm), self.candidates_of(y, 0, tm))
                    {
                        (Some(xs), Some(ys))
                            if members_all_present(&xs, tm) && members_all_present(&ys, tm) =>
                        {
                            let members = self.bin_members(*op, xs, &ys, y, tm)?;
                            let members = self.merge_members(members, tm);
                            let elem = self.element_sort_of(x, tm)?;
                            Some(self.native_set_of(&members, elem, tm)?)
                        }
                        _ => None,
                    };
                    scalar(match rebuilt {
                        Some(t) => t,
                        None => match op {
                            SetOp::Union => tm.mk_set_union(x, y),
                            SetOp::Intersect => tm.mk_set_inter(x, y),
                            SetOp::Difference => tm.mk_set_minus(x, y),
                        },
                    })
                }
                (SetRepr::Arena(x), SetRepr::Arena(y)) => {
                    let mut members = Vec::new();
                    match op {
                        // Candidates of both sides, each keeping its own
                        // membership. Duplicates across the two lists are
                        // fine: membership is a disjunction, so counting a
                        // value twice changes nothing. Cardinality
                        // de-duplicates separately.
                        SetOp::Union => {
                            members.extend(x.members.iter().cloned());
                            members.extend(y.members.iter().cloned());
                            members = self.merge_members(members, tm);
                        }
                        SetOp::Intersect => {
                            for m in &x.members {
                                let inside = self.shape(member_of(&m.value, &y, tm))?;
                                members.push(Member {
                                    value: Rc::clone(&m.value),
                                    present: tm.mk_and([m.present, inside]),
                                });
                            }
                        }
                        SetOp::Difference => {
                            for m in &x.members {
                                let inside = self.shape(member_of(&m.value, &y, tm))?;
                                let outside = tm.mk_not(inside);
                                members.push(Member {
                                    value: Rc::clone(&m.value),
                                    present: tm.mk_and([m.present, outside]),
                                });
                            }
                        }
                    }
                    self.mk_set(members)
                }
                // `set_pair` promotes to a single representation, so a mixed
                // pair cannot reach here. Written as a refusal rather than an
                // `unreachable!`: the rule against `expect` is exactly about
                // "cannot happen" arms surviving a refactor.
                _ => Err(EncodeError::ShapeClash),
            },

            // ======== sets ========
            // Native: a set literal is a union of singletons, which is also
            // the normal form CVC5 uses for a set constant.
            Kera::SetEnum(xs) if self.set_encoding == SetEncoding::Native => {
                // One canonical order (see [`Self::native_set_of`]): the
                // same elements spelled in another order are the same term.
                let mut singles: Vec<TermId> = Vec::with_capacity(xs.len());
                for x in xs {
                    let e = self.go(x, tm)?;
                    singles.push(tm.mk_set_singleton(e));
                }
                singles.sort_unstable();
                let mut acc: Option<TermId> = None;
                for single in singles {
                    acc = Some(match acc {
                        None => single,
                        Some(prev) => tm.mk_set_union(prev, single),
                    });
                }
                match acc {
                    Some(t) => scalar(t),
                    // `{}` carries no element to take a sort from, so the
                    // sort has to come from the caller's type inference.
                    // Declined, never guessed: an empty set at the wrong
                    // element sort is a different value.
                    None => match self.node_sorts.get(&Rc::as_ptr(term)).copied() {
                        Some(set_sort) => scalar(tm.mk_set_empty_at(set_sort)),
                        None => Err(EncodeError::Unsupported(
                            "`{}` with no element sort to give it".into(),
                        )),
                    },
                }
            }
            Kera::SetEnum(xs) => {
                let yes = tm.mk_bool(true);
                let mut members = Vec::with_capacity(xs.len());
                for x in xs {
                    members.push(Member {
                        value: self.value(x, tm)?,
                        present: yes,
                    });
                }
                self.mk_set(members)
            }
            // `a..b` is enumerable only when both ends are *ground*. A
            // symbolic bound has no finite candidate list, and inventing one
            // would silently check a different specification – but ground is
            // not the same as literal, and reading it as literal is what kept
            // `0 .. N-1` out after a `.cfg` had already pinned `N`.
            Kera::Range(a, b) => {
                let lo = ground_int(a).ok_or_else(|| {
                    EncodeError::NotEnumerable("`..` with a non-literal lower bound".into())
                })?;
                let hi = ground_int(b).ok_or_else(|| {
                    EncodeError::NotEnumerable("`..` with a non-literal upper bound".into())
                })?;
                let yes = tm.mk_bool(true);
                let mut members = Vec::new();
                let mut i = lo.clone();
                while i <= hi {
                    if members.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    members.push(Member {
                        value: Rc::new(Value::Scalar(tm.mk_int(i.clone()))),
                        present: yes,
                    });
                    i += 1;
                }
                self.mk_set(members)
            }
            // A comprehension in native mode is declined **only when its base
            // set has no candidate list**. When the base is enumerable – a
            // literal, a range, a set this encoder built, or a framed state
            // set – the filter/map is built as an arena cell and converted
            // back with `native_set_of`, exactly as a bounded quantifier
            // already crosses that line through `set_as_arena`. Declining
            // the enumerable case was what blocked `MustardWatch.tla`'s
            // `{t \in Threads : …}` in `Init`, where the base is a literal.
            Kera::Filter { var, set, pred } if self.set_encoding == SetEncoding::Native => {
                // A filter over an infinite **integer** set whose predicate
                // bounds the binder from both sides by ground literals –
                // `{v \in Int : v >= 0 /\ v <= 50}`, Apalache's `Range`
                // idiom in its liveness cells – has exactly the ground range
                // for members. The predicate is still evaluated per candidate
                // below (`present`), so a bound read wrong could only ever
                // *offer* a non-member, never drop one; and no two-sided
                // ground bound means no candidates, the honest refusal.
                // (only `Int`/`Nat` bases: an infinite set is the case the arena cannot enumerate)
                let base = match nixie_tla::kera::bounded_int_range(
                    var,
                    pred,
                    matches!(set.as_ref(), Kera::Var(n) if n.as_str() == "Nat"),
                ) {
                    Some((lo, hi)) => {
                        if hi - lo > self.max_candidates as i128 {
                            return Err(EncodeError::NotEnumerable(
                                "an integer filter whose bounds exceed the candidate budget"
                                    .to_string(),
                            ));
                        }
                        let mut members = Vec::with_capacity((hi - lo + 1) as usize);
                        for v in lo..=hi {
                            members.push(Member {
                                value: Rc::new(Value::Scalar(tm.mk_int(v))),
                                present: tm.mk_bool(true),
                            });
                        }
                        SetCell { members }
                    }
                    None => self.set_as_arena(set, tm)?,
                };
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let keep = self.with_bound(var, Rc::clone(&m.value), pred, tm)?;
                    let Value::Scalar(keep) = &*keep else {
                        return Err(EncodeError::Unsupported(
                            "a set-valued filter predicate".into(),
                        ));
                    };
                    members.push(Member {
                        value: Rc::clone(&m.value),
                        present: tm.mk_and([m.present, *keep]),
                    });
                }
                self.mk_set(members)
            }
            Kera::Map { var, set, expr } if self.set_encoding == SetEncoding::Native => {
                let base = self.set_as_arena(set, tm)?;
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let mapped = self.with_bound(var, Rc::clone(&m.value), expr, tm)?;
                    members.push(Member {
                        value: mapped,
                        present: m.present,
                    });
                }
                self.mk_set(members)
            }
            Kera::Filter { var, set, pred } => {
                let base = self.set(set, tm)?;
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let keep = self.with_bound(var, Rc::clone(&m.value), pred, tm)?;
                    let Value::Scalar(keep) = &*keep else {
                        return Err(EncodeError::Unsupported(
                            "a set-valued filter predicate".into(),
                        ));
                    };
                    members.push(Member {
                        value: Rc::clone(&m.value),
                        present: tm.mk_and([m.present, *keep]),
                    });
                }
                self.mk_set(members)
            }
            Kera::Map { var, set, expr } => {
                let base = self.set(set, tm)?;
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let mapped = self.with_bound(var, Rc::clone(&m.value), expr, tm)?;
                    members.push(Member {
                        value: mapped,
                        present: m.present,
                    });
                }
                self.mk_set(members)
            }

            // `UNION S` flattens one level: every candidate of every candidate,
            // present when both the inner set and the member are.
            // `SUBSET S` as a **value**: the full 2^n expansion over the
            // base's candidate list, bounded by `max_candidates` – the same
            // budget that guards every other blow-up, and for the same
            // reason: 2^n turns a large set into an out-of-memory kill
            // where the budget turns it into a named refusal. Members are
            // conditional exactly when the base's candidates are.
            //
            // Only the *value* needs the expansion. Membership took the
            // structural shortcut above, so a `SUBSET` that is only ever
            // tested never enumerates at all.
            Kera::Powerset(base) => {
                let cell = self.set(base, tm)?;
                // The base's size bounds the expansion (`POWERSET_BASE_MAX`),
                // counted over the base's **distinct ground values**: an
                // arena cell keeps its duplicates (`{one, two, 3, three,
                // three}` in `TestSets.tla`, which the set constructor
                // "will miss" on purpose), and two candidates that are one
                // value make one subset, not two.
                let mut distinct: Vec<Member> = Vec::with_capacity(cell.members.len());
                for m in &cell.members {
                    let dup = match &*m.value {
                        Value::Scalar(t) => distinct.iter().any(|d| match &*d.value {
                            Value::Scalar(u) => u == t || same_ground_value(*u, *t, tm),
                            _ => false,
                        }),
                        _ => false,
                    };
                    if !dup {
                        distinct.push(Member {
                            value: Rc::clone(&m.value),
                            present: m.present,
                        });
                    }
                }
                if distinct.len() > POWERSET_BASE_MAX {
                    return Err(EncodeError::Unsupported(format!(
                        "`SUBSET` of a set with {} members: a powerset is expanded \
                         up to 2^{} (its subsets are structured sets the solver \
                         relates pairwise)",
                        distinct.len(),
                        POWERSET_BASE_MAX
                    )));
                }
                let cell = SetCell { members: distinct };
                // Bit-parallel over the candidate list: `out` starts as the
                // one empty-subset candidate and each base member doubles it.
                let mut out = vec![Member {
                    value: Rc::new(Value::Set(SetCell {
                        members: Vec::new(),
                    })),
                    present: tm.mk_bool(true),
                }];
                for m in &cell.members {
                    if out.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    let mut next = Vec::with_capacity(out.len() * 2);
                    for sub in &out {
                        // Without this member.
                        next.push(Member {
                            value: Rc::clone(&sub.value),
                            present: sub.present,
                        });
                        // With it – its own presence guards the choice.
                        let Value::Set(inner) = &*sub.value else {
                            return Err(EncodeError::ShapeClash);
                        };
                        let mut members = inner.members.clone();
                        members.push(Member {
                            value: Rc::clone(&m.value),
                            present: m.present,
                        });
                        next.push(Member {
                            value: Rc::new(Value::Set(SetCell { members })),
                            present: tm.mk_and([sub.present, m.present]),
                        });
                    }
                    out = next;
                }
                self.mk_set(out)
            }
            Kera::BigUnion(a) => {
                let outer = self.set(a, tm)?;
                let mut members = Vec::new();
                for m in &outer.members {
                    // A member that is a native set term (`{}` encodes to
                    // `set.empty` at its sort; a set this encoder built is a
                    // union of guarded singletons) is read back into its
                    // candidates, as a quantifier over it would be.
                    let inner = match &*m.value {
                        Value::Set(inner) => Some(inner.clone()),
                        Value::Scalar(t) => self
                            .framed_candidates(*t, tm)
                            .or_else(|| self.candidates_of(*t, 0, tm))
                            .map(|members| SetCell { members }),
                        _ => None,
                    };
                    let Some(inner) = inner else {
                        return Err(EncodeError::NotEnumerable(
                            "`UNION` of something that is not a set of sets".into(),
                        ));
                    };
                    for k in &inner.members {
                        members.push(Member {
                            value: Rc::clone(&k.value),
                            present: tm.mk_and([m.present, k.present]),
                        });
                    }
                }
                self.mk_set(members)
            }

            // ======== tuples and records ========
            // Structural, not an SMT value: TLA+ tuples and records are
            // heterogeneous, so flattening them into an array would force
            // every component to one sort.
            // `<<…>>` is a tuple *and* a sequence – TLA+ does not distinguish
            // them – so which one it encodes to is decided by the sort the
            // caller's type inference gave this node, not by the term. `<<>>`
            // is the case that forces it: an empty tuple has no component to
            // take a sort from, and `history = <<>>` where `history` is a
            // `Seq(Str)` is comparing against the empty *sequence*.
            Kera::Tuple(xs)
                if self
                    .node_sorts
                    .get(&Rc::as_ptr(term))
                    .copied()
                    .and_then(|s| crate::sorts::seq_element(s, tm))
                    .is_some() =>
            {
                let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                    return Err(EncodeError::ShapeClash);
                };
                let Some(elem) = crate::sorts::seq_element(sort, tm) else {
                    return Err(EncodeError::ShapeClash);
                };
                let mut seq = self.empty_seq(sort, elem, tm)?;
                for x in xs {
                    let v = self.value(x, tm)?;
                    let v = self.reify_at(&v, elem, tm)?;
                    seq = self.seq_append(seq, v, sort, tm)?;
                }
                scalar(seq)
            }
            Kera::Tuple(xs) => {
                let mut parts = Vec::with_capacity(xs.len());
                for x in xs {
                    parts.push(self.value(x, tm)?);
                }
                Ok(Rc::new(Value::Tuple(parts)))
            }
            Kera::Record(fs) => {
                let mut fields = std::collections::BTreeMap::new();
                for (k, v) in fs {
                    fields.insert(k.clone(), self.value(v, tm)?);
                }
                Ok(Rc::new(Value::Record(fields)))
            }
            // ======== variants (issue #17) ========
            // `Variant("Tag", v)`: the datatype constructor application.
            // The sort is the row's datatype, supplied by inference (the
            // node cannot sort itself: a one-tag node does not know the
            // union it flows into), and the payload is reified to the
            // constructor's payload sort – a structural payload (a record)
            // becomes the datatype term it is.
            Kera::Variant { tag, value } => {
                let v = self.value(value, tm)?;
                let sort = self
                    .node_sorts
                    .get(&Rc::as_ptr(term))
                    .copied()
                    .ok_or_else(|| {
                        EncodeError::Unsupported(
                            "`Variant` whose variant row has no sort yet".into(),
                        )
                    })?;
                let payload_sort =
                    crate::sorts::variant_ctor_payload(sort, tag, tm).ok_or_else(|| {
                        EncodeError::Unsupported(format!(
                            "`Variant(\"{tag}\")` on a row that has no such tag"
                        ))
                    })?;
                let payload = self.reify(&v, tm)?;
                if self.sort_of(payload, tm)? != payload_sort {
                    return Err(EncodeError::Unsupported(format!(
                        "`Variant(\"{tag}\")` whose payload is not at the tag's sort"
                    )));
                }
                scalar(tm.mk_dt_constructor(&format!("@v_{tag}"), [payload], sort))
            }
            // `VariantTag(v)`: a chain of testers, one per constructor of the
            // row's datatype. The final arm is the last tag – the chain
            // covers every constructor, so the solver never reaches it.
            Kera::VariantTag(v) => {
                let target = self.value(v, tm)?;
                let Value::Scalar(t) = &*target else {
                    return Err(EncodeError::Unsupported(
                        "`VariantTag` of a value that is not a variant".into(),
                    ));
                };
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                let tags = variant_tags(sort, tm).ok_or_else(|| {
                    EncodeError::Unsupported(
                        "`VariantTag` of a value whose sort is not a variant row".into(),
                    )
                })?;
                let [first, rest @ ..] = tags.as_slice() else {
                    return Err(EncodeError::Unsupported(
                        "`VariantTag` of an empty variant row".into(),
                    ));
                };
                let mut out = tm.mk_string_lit(first);
                for tag in rest {
                    let tester = tm.mk_dt_tester(&format!("@v_{tag}"), t);
                    let lit = tm.mk_string_lit(tag);
                    out = tm.mk_ite(tester, lit, out);
                }
                scalar(out)
            }
            // `VariantGet{tag, v, or_else}`: the payload selector. On the
            // wrong tag, the selector is an SMT datatype accessor off its
            // own constructor – underspecified by the theory, which is
            // exactly the "fresh unconstrained value, never a fixed
            // default" the issue asks for. `or_else` turns it into the
            // given value under a tester.
            Kera::VariantGet {
                tag,
                value,
                or_else,
            } => {
                let target = self.value(value, tm)?;
                let Value::Scalar(t) = &*target else {
                    return Err(EncodeError::Unsupported(
                        "`VariantGet` of a value that is not a variant".into(),
                    ));
                };
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                let payload_sort =
                    crate::sorts::variant_ctor_payload(sort, tag, tm).ok_or_else(|| {
                        EncodeError::Unsupported(format!(
                            "`VariantGet` on a variant row without the tag `{tag}`"
                        ))
                    })?;
                let selected = tm.mk_dt_selector("@vp", t, payload_sort);
                let Some(e) = or_else else {
                    return scalar(selected);
                };
                let ev = self.value(e, tm)?;
                let eterm = self.reify(&ev, tm)?;
                if self.sort_of(eterm, tm)? != payload_sort {
                    return Err(EncodeError::Unsupported(
                        "`VariantGetOrElse` whose default is not at the tag's sort".into(),
                    ));
                }
                let tester = tm.mk_dt_tester(&format!("@v_{tag}"), t);
                scalar(tm.mk_ite(tester, selected, eterm))
            }
            // `VariantFilter("Tag", S)`: the candidates of `S`, kept under
            // the tag's tester and mapped to their payloads. A filter and a
            // map in one pass – exact, because the tester decides and the
            // payload selector reads the same constructor.
            Kera::VariantFilter { tag, set } => {
                let cell = self.set(set, tm)?;
                let mut members = Vec::with_capacity(cell.members.len());
                for m in &cell.members {
                    let Value::Scalar(t) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "`VariantFilter` over a non-variant member".into(),
                        ));
                    };
                    let t = *t;
                    let sort = self.sort_of(t, tm)?;
                    let payload_sort = crate::sorts::variant_ctor_payload(sort, tag, tm)
                        .ok_or_else(|| {
                            EncodeError::Unsupported(format!(
                                "`VariantFilter` on a variant row without the tag `{tag}`"
                            ))
                        })?;
                    let tester = tm.mk_dt_tester(&format!("@v_{tag}"), t);
                    let present = tm.mk_and([m.present, tester]);
                    members.push(Member {
                        value: scalar_clone(tm.mk_dt_selector("@vp", t, payload_sort)),
                        present,
                    });
                }
                self.mk_set(members)
            }
            // `[a : S, b : T]` is the set of records with one field drawn from
            // each set – a cartesian product over the field sets.
            Kera::RecordSet(fs) => {
                /// A partial record under construction, with the guard that
                /// says every field chosen so far is really in its set.
                type Partial = (Vec<(String, Rc<Value>)>, TermId);
                let mut combos: Vec<Partial> = vec![(Vec::new(), tm.mk_bool(true))];
                for (name, set) in fs {
                    let cell = self.set(set, tm)?;
                    let mut next = Vec::new();
                    for (prefix, guard) in &combos {
                        for m in &cell.members {
                            let mut fields = prefix.clone();
                            fields.push((name.clone(), Rc::clone(&m.value)));
                            next.push((fields, tm.mk_and([*guard, m.present])));
                        }
                    }
                    if next.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    combos = next;
                }
                let members = combos
                    .into_iter()
                    .map(|(fields, present)| Member {
                        value: Rc::new(Value::Record(fields.into_iter().collect())),
                        present,
                    })
                    .collect();
                self.mk_set(members)
            }
            // `A \X B \X ...` is the set of tuples, one component per set.
            Kera::Times(sets) => {
                let mut combos: Vec<(Vec<Rc<Value>>, TermId)> =
                    vec![(Vec::new(), tm.mk_bool(true))];
                for set in sets {
                    let cell = self.set(set, tm)?;
                    let mut next = Vec::new();
                    for (prefix, guard) in &combos {
                        for m in &cell.members {
                            let mut parts = prefix.clone();
                            parts.push(Rc::clone(&m.value));
                            next.push((parts, tm.mk_and([*guard, m.present])));
                        }
                    }
                    if next.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    combos = next;
                }
                let members = combos
                    .into_iter()
                    .map(|(parts, present)| Member {
                        value: Rc::new(Value::Tuple(parts)),
                        present,
                    })
                    .collect();
                self.mk_set(members)
            }

            // ======== binders over a set ========
            // Instantiated, not quantified: one copy of the body per candidate.
            // A domain with no candidate list – a native set the solver
            // owns, `1..n` for a symbolic `n`, the domain of a sequence –
            // is quantified instead ([`Self::quantify_symbolic`]): exact for
            // the satisfiability questions a violation asks, and the
            // solver's own `Unknown` where a model of a universal cannot be
            // certified. Declining was the only alternative.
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
            Kera::Arith(op, a, b) => {
                let x = self.go(a, tm)?;
                let y = self.go(b, tm)?;
                scalar(match op {
                    ArithOp::Add => tm.mk_add([x, y]),
                    ArithOp::Sub => tm.mk_sub(x, y),
                    ArithOp::Mul => tm.mk_mul([x, y]),
                    // SMT-LIB `div`/`mod` on Int are Euclidean, which is what
                    // TLA+ requires for the positive divisors it defines.
                    ArithOp::Div => tm.mk_div(x, y),
                    ArithOp::Mod => tm.mk_mod(x, y),
                    // `^` with a **ground** exponent is a product – exact,
                    // linear once unfolded, and the only form with a value
                    // the replay can confirm. A negative exponent is
                    // undefined in TLA+ and refused; a symbolic one is
                    // non-linear and declined by name rather than
                    // approximated by an uninterpreted function whose models
                    // nothing could replay.
                    ArithOp::Exp => {
                        // A ground base to a ground exponent is **one
                        // literal**, the one the evaluator computes – so the
                        // replay reads the same value by construction – up
                        // to a budget on its size. Unfolding `2^256` as 256
                        // multiplications refused it (`SafeMath.tla`); the
                        // oracle folds it too (`ConstSimplifierBase`), up to
                        // `Double.MaxValue`.
                        // An exponent that is a read of a store chain at
                        // a literal index (`__B[__y]` in the carried
                        // `ProductBag`) is the stored value: the solver
                        // has no reading of a product whose operand is an
                        // `ite` over array reads, and the literal has
                        // none of the problem.
                        let x = read_at_a_literal(x, tm);
                        let y = read_at_a_literal(y, tm);
                        let a0 = ground_int(a).or_else(|| int_lit(x, tm));
                        let b0 = ground_int(b).or_else(|| int_lit(y, tm));
                        if let (Some(a0), Some(b0)) = (a0.clone(), b0.clone()) {
                            let lit = folded_power(a0, b0, tm)?;
                            return scalar(lit);
                        }
                        if b0.is_none() {
                            // A **symbolic** exponent is exact up to
                            // `POW_UNROLL` and uninterpreted beyond it, as
                            // `Guess` is "some member": `b^e` is the chain
                            // `e = 0 ? 1 : e = 1 ? b : … : e = K ? b^K : c`,
                            // `c` a rigid unknown constant. Apalache hands `^` to the
                            // SMT solver's nonlinear arithmetic; this is the
                            // same function where the exponent is small,
                            // and a proof is a proof over the larger set of
                            // models (any value for the tail), while a
                            // counterexample is replayed with the true
                            // `b^e` – one resting on the tail's arbitrary
                            // value is refused, `Unknown`, never a false
                            // `Error`.
                            return scalar(self.symbolic_power(x, y, tm));
                        }
                        let n = b0.expect("a ground exponent, as just tested");
                        if n < num_bigint::BigInt::ZERO {
                            return Err(EncodeError::Unsupported(
                                "`^` with a negative exponent (undefined in TLA+)".into(),
                            ));
                        }
                        let Ok(exp) = u32::try_from(&n) else {
                            return Err(EncodeError::Unsupported(
                                "`^` with an exponent too large to unfold".into(),
                            ));
                        };
                        if exp > 64 {
                            return Err(EncodeError::Unsupported(
                                "`^` with an exponent above the unfolding budget of 64".into(),
                            ));
                        }
                        if exp == 0 {
                            tm.mk_int(1)
                        } else {
                            let mut acc = x;
                            for _ in 1..exp {
                                acc = tm.mk_mul([acc, x]);
                            }
                            acc
                        }
                    }
                })
            }
            // `[x \in S |-> e]` is the only place a TLA+ function is written
            // down, and it is where both halves of a function value come from:
            // the domain is `S`, and the graph is `e` evaluated at each of its
            // members.
            //
            // The domain is enumerated by the arena – `S` is written in the
            // specification, so its candidates are exactly what the arena
            // computes – and then turned into one set-sorted term, so the
            // resulting value carries a domain the solver can reason about
            // rather than one the encoder merely knew at build time.
            Kera::FunDef { var, set, body } => {
                let base = self.set_as_arena(set, tm)?;
                let mut entries = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    // Reified, not required to be scalar already: a domain of
                    // tuples and a range of records are both ordinary, and
                    // both are datatypes now.
                    let key = self.reify(&m.value, tm)?;
                    let image = self.with_bound(var, Rc::clone(&m.value), body, tm)?;
                    let val = self.reify(&image, tm)?;
                    entries.push((key, val, m.present));
                }
                // Sorts come from the entries when there are any, and from the
                // caller's type inference when there are none: `[x \in {} |-> e]`
                // is a real function and its sort is not recoverable from the
                // term. Declined rather than guessed.
                let (dom_sort, rng_sort) = match entries.first() {
                    Some((k, v, _)) => (self.sort_of(*k, tm)?, self.sort_of(*v, tm)?),
                    None => {
                        let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                            if std::env::var_os("NIXIE_TLA_DEBUG_SORT").is_some() {
                                eprintln!("[fundef-sort-miss2] ptr={:?}", Rc::as_ptr(term));
                            }
                            return Err(EncodeError::Unsupported(
                                "a function over an empty domain, with no sort to give it".into(),
                            ));
                        };
                        match tm.sorts.get(sort).map(|s| s.kind.clone()) {
                            Some(nixie_core::SortKind::Array { domain, range }) => (domain, range),
                            _ if crate::sorts::seq_element(sort, tm).is_some() => {
                                // `[i \in 1..n |-> e]` handed to a sequence
                                // operator is typed `Seq(e)` – a sequence
                                // *is* a function on `1..n`, and the empty one
                                // is the function on `Int` at `e` (the
                                // operators take the cast; the comparison with
                                // a tuple crosses the shapes in `eq_values`).
                                (
                                    tm.sorts.int_sort,
                                    crate::sorts::seq_element(sort, tm)
                                        .ok_or(EncodeError::ShapeClash)?,
                                )
                            }
                            _ => {
                                return Err(EncodeError::Unsupported(
                                    "a function whose declared sort is not an array".into(),
                                ));
                            }
                        }
                    }
                };
                for (k, v, _) in &entries {
                    if self.sort_of(*k, tm)? != dom_sort || self.sort_of(*v, tm)? != rng_sort {
                        return Err(EncodeError::Unsupported(
                            "a function whose domain or values do not share one sort".into(),
                        ));
                    }
                }
                let domain = self.native_set_of(&base.members, dom_sort, tm)?;
                let array_sort = tm.sorts.array(dom_sort, rng_sort);
                let mut array = self.fun_base(array_sort, tm);
                for (key, val, present) in &entries {
                    // A candidate that may not be present must not be written
                    // unconditionally. The conditional is put on the *value*
                    // rather than on the store, so every `ite` here is at the
                    // range sort – the generic mux pass owns that, while an
                    // `ite` between two arrays is left for the array theory to
                    // recurse through and is better not built at all.
                    let old = tm.mk_select(array, *key);
                    let chosen = tm.mk_ite(*present, *val, old);
                    array = tm.mk_store(array, *key, chosen);
                }
                Ok(Rc::new(Value::Fun { domain, array }))
            }
            // A TLA+ function application is an array select, and `EXCEPT` is
            // a store. Both are exact *inside* the function's domain. Outside
            // it TLA+ leaves `f[x]` undefined while the array returns some
            // value, which admits behaviours the specification does not have:
            // that can manufacture a counterexample, never hide one.
            // `f[x \in S] == … f[…] …`.
            //
            // Over a **finite** domain a recursive function needs no fixpoint
            // and no quantifier: it is an array, plus one equation per point
            // of the domain saying what the function is there. The body is
            // encoded once per point with the function itself in scope, so
            // `f[k-1]` inside it is a `select` on the very array being
            // defined – the knot ties itself.
            //
            // The equations cannot be part of the value, because a value is a
            // term and these are facts; they go out through
            // [`Encoder::take_side_constraints`], and a caller that does not
            // assert them is checking a specification whose recursive
            // functions are arbitrary.
            //
            // Defined **once** per (node, step). A second use of the same
            // function must be the same array, or `f[1] = f[1]` could be
            // false.
            Kera::RecFun {
                name,
                var,
                set,
                body,
            } => {
                let key = (Rc::as_ptr(term), self.step);
                if let Some((domain, array)) = self.recfuns.get(&key).copied() {
                    return Ok(Rc::new(Value::Fun { domain, array }));
                }
                // The sort has to be known before the body is encoded, and the
                // body is the only thing that would reveal it – so it comes
                // from the caller's type inference, exactly as an empty set's
                // does.
                let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "a recursive function whose sort was not supplied".into(),
                    ));
                };
                let Some(nixie_core::SortKind::Array { domain: dom, .. }) =
                    tm.sorts.get(sort).map(|s| s.kind.clone())
                else {
                    return Err(EncodeError::Unsupported(
                        "a recursive function whose declared sort is not an array".into(),
                    ));
                };
                let cell = self.set(set, tm)?;
                let members = cell.members.clone();
                let domain = self.native_set_of(&members, dom, tm)?;
                let array = tm.mk_var(&format!("@recfun_{}_{}", name, self.step), sort);
                self.recfuns.insert(key, (domain, array));
                let me = Rc::new(Value::Fun { domain, array });
                for m in &members {
                    let Value::Scalar(k) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "a recursive function over a domain whose members have no sort".into(),
                        ));
                    };
                    let k = *k;
                    let at = self.with_two_bound(
                        name,
                        Rc::clone(&me),
                        var,
                        Rc::clone(&m.value),
                        body,
                        tm,
                    )?;
                    let value = self.reify(&at, tm)?;
                    let here = tm.mk_select(array, k);
                    let eq = tm.mk_eq(here, value);
                    // A candidate that is not in the domain says nothing about
                    // the function, so the equation is guarded by its
                    // presence: an arena candidate list over-approximates.
                    let guarded = tm.mk_implies(m.present, eq);
                    self.side.push(guarded);
                }
                Ok(me)
            }
            Kera::FunApp(f, i) => {
                // `<<a, b>>[1]` is `a`, whichever shape the literal's sort
                // gave it. Taken apart structurally, the component keeps its
                // own representation – an arena set stays an arena set –
                // rather than being reified into the sequence's element sort
                // and read back out of the graph (issue #182: a literal that
                // meets a sequence is sequence-sorted now).
                if let Kera::Tuple(xs) = f.as_ref()
                    && let Some(n) = ground_int(i)
                    && let Some(k) = usize::try_from(&n).ok().filter(|k| *k >= 1)
                    && let Some(x) = xs.get(k - 1)
                {
                    return self.value(x, tm);
                }
                let target = self.value(f, tm)?;
                let target = self.normalize_fun(target, tm)?;
                // A read of a **function-into-sets state variable**
                // (`msgs[n]`, `mis.tla`) is enumerated over the variable's
                // range universe, each candidate guarded by membership in
                // the real read: the native set term alone has no candidate
                // list, and a variant filter, a powerset or a quantifier over
                // it declined. The universe is a superset of the set's
                // members at every step (the frame argument), so the guard
                // keeps the reading exact.
                if let Value::Fun { array, .. } = &*target
                    && let Some((name, primed)) = state_var_of(f)
                    && self.frames.range_universe.contains_key(&name)
                {
                    let at = self.step + u32::from(primed);
                    let index = self.go(i, tm)?;
                    let read = tm.mk_select(*array, index);
                    if let Some(cell) = self.range_members_at(&name, at, read, tm) {
                        return Ok(Rc::new(Value::Set(cell)));
                    }
                }
                // A **sequence** is indexed through its window: `s[i]` is
                // `fun[off + i]`, and the index need not be a literal – which
                // is the point, since `events[Len(events)]` is how a
                // specification reads the last thing that happened.
                if let Value::Scalar(seq) = &*target
                    && let Ok(sort) = self.sort_of(*seq, tm)
                    && crate::sorts::seq_element(sort, tm).is_some()
                {
                    let seq = *seq;
                    let index = self.go(i, tm)?;
                    let at = self.seq_at(seq, index, sort, tm)?;
                    return scalar(at);
                }
                match &*target {
                    // A tuple is a function on `1..n`, so a literal index
                    // selects a component. A non-literal index into a
                    // heterogeneous tuple has no well-sorted answer, and is
                    // refused rather than approximated.
                    Value::Tuple(parts) => {
                        // The index as the encoder reads it, too: `hist[Len(hist)]`
                        // on a bound tuple is `Len` of a structural tuple, a
                        // literal once encoded – and a window read through the
                        // reified sequence would hide the component from the
                        // set reduction (a trace invariant's `hist[Len(hist)].In`
                        // went `Unknown` behind `select(store …)`).
                        let literal = match ground_int(i) {
                            Some(n) => Some(n),
                            None => int_lit(self.go(i, tm)?, tm),
                        };
                        let Some(n) = literal else {
                            // A *sequence* literal read at a symbolic index –
                            // `s[i]` inside `{ s[i] : i \in DOMAIN s }`, the
                            // community `ToSet` – is a window read: the tuple
                            // as the sequence datatype it also is, at the
                            // element sort inference gave the literal. A
                            // heterogeneous tuple has no such reading and is
                            // refused, as before.
                            // At the sort inference gave the literal when
                            // that is a sequence; else at the one sort every
                            // component has – a homogeneous tuple is a
                            // sequence of that element type, which is also
                            // what the TLA+ `<<1, 2, 3>>` literal denotes.
                            let mut items = Vec::with_capacity(parts.len());
                            for item in parts.clone() {
                                items.push(self.reify(&item, tm)?);
                            }
                            let elem = match self
                                .node_sorts
                                .get(&Rc::as_ptr(f))
                                .copied()
                                .and_then(|s| crate::sorts::seq_element(s, tm))
                            {
                                Some(e) => Some(e),
                                None => match items.first() {
                                    None => None,
                                    Some(first) => {
                                        let e = self.sort_of(*first, tm)?;
                                        let all = items
                                            .iter()
                                            .all(|t| self.sort_of(*t, tm).is_ok_and(|s| s == e));
                                        all.then_some(e)
                                    }
                                },
                            };
                            let Some(elem) = elem else {
                                return Err(EncodeError::Unsupported(
                                    "a tuple indexed by a non-literal".into(),
                                ));
                            };
                            let sort = crate::sorts::seq_sort(elem, tm);
                            let mut built = self.empty_seq(sort, elem, tm)?;
                            for e in items {
                                built = self.seq_append(built, e, sort, tm)?;
                            }
                            let index = self.go(i, tm)?;
                            let at = self.seq_at(built, index, sort, tm)?;
                            return scalar(at);
                        };
                        let idx = usize::try_from(&n).ok().filter(|k| *k >= 1);
                        let Some(v) = idx.and_then(|k| parts.get(k - 1)) else {
                            return Err(EncodeError::Unsupported(format!(
                                "index {n} into a {}-tuple",
                                parts.len()
                            )));
                        };
                        Ok(Rc::clone(v))
                    }
                    // A record is a function on its field names; `r.f` lowers
                    // to exactly this shape.
                    Value::Record(fields) => {
                        let Kera::Str(name) = i.as_ref() else {
                            return Err(EncodeError::Unsupported(
                                "a record indexed by a non-literal field name".into(),
                            ));
                        };
                        let Some(v) = fields.get(name) else {
                            return Err(EncodeError::Unsupported(format!(
                                "field `{name}`, which the record does not have"
                            )));
                        };
                        Ok(Rc::clone(v))
                    }
                    // The domain is carried, so nothing is being approximated
                    // away here. `f[x]` for an `x` outside the domain is
                    // *undefined* in TLA+ and the array answers with whatever
                    // the base holds – the standard underspecified reading,
                    // and the same one Apalache takes.
                    Value::Fun { array, .. } => {
                        let idx = self.go(i, tm)?;
                        scalar(tm.mk_select(*array, idx))
                    }
                    // A tuple or record that reached here as a *term* rather
                    // than structurally – a member of a set of tuples, or a
                    // record-valued state variable. It is a datatype, so the
                    // index selects a field.
                    Value::Scalar(t)
                        if self.sort_of(*t, tm).is_ok_and(|s| tm.sorts.is_datatype(s)) =>
                    {
                        let t = *t;
                        let sort = self.sort_of(t, tm)?;
                        self.select_field(t, sort, i, tm)
                    }
                    // A bare array with no domain: a function reached through
                    // a select (`f[x][y]`), where the inner sort carries no
                    // domain of its own.
                    Value::Scalar(arr) => {
                        let idx = self.go(i, tm)?;
                        self.domain_unmodelled = true;
                        scalar(tm.mk_select(*arr, idx))
                    }
                    Value::Set(_) => Err(EncodeError::Unsupported(
                        "a set applied as a function".into(),
                    )),
                }
            }
            Kera::Except { fun, index, value } => {
                let target = self.value(fun, tm)?;
                let target = self.normalize_fun(target, tm)?;
                match &*target {
                    Value::Tuple(parts) => {
                        let Some(n) = ground_int(index) else {
                            return Err(EncodeError::Unsupported(
                                "`EXCEPT` on a tuple at a non-literal index".into(),
                            ));
                        };
                        let at = usize::try_from(&n).ok().filter(|k| *k >= 1);
                        let Some(at) = at.filter(|k| *k <= parts.len()) else {
                            return Err(EncodeError::Unsupported(format!(
                                "`EXCEPT` at index {n} of a {}-tuple",
                                parts.len()
                            )));
                        };
                        let mut parts = parts.clone();
                        parts[at - 1] = self.value(value, tm)?;
                        Ok(Rc::new(Value::Tuple(parts)))
                    }
                    Value::Record(fields) => {
                        let Kera::Str(name) = index.as_ref() else {
                            return Err(EncodeError::Unsupported(
                                "`EXCEPT` on a record at a non-literal field".into(),
                            ));
                        };
                        if !fields.contains_key(name) {
                            return Err(EncodeError::Unsupported(format!(
                                "`EXCEPT` on field `{name}`, which the record does not have"
                            )));
                        }
                        let mut fields = fields.clone();
                        fields.insert(name.clone(), self.value(value, tm)?);
                        Ok(Rc::new(Value::Record(fields)))
                    }
                    // `[f EXCEPT ![i] = v]` keeps the domain: Apalache's
                    // both `FunExcept` rules copy `dom(f)` over unchanged
                    // ("the domain, as it does not change"), and TLC errors
                    // on an out-of-domain key, so no checkable specification
                    // relies on the result at one. The stored point at such
                    // a key is invisible to `DOMAIN g` and to domain-relative
                    // equality – checked here exactly as the ecosystem does.
                    Value::Fun { domain, array } => {
                        let idx = self.go(index, tm)?;
                        // The stored value at the graph's range sort: a set
                        // stored into a function into sets (`msgs' = [msgs
                        // EXCEPT ![2] = X]`, `X` a subset) is a term there,
                        // and the empty subset has no sort of its own.
                        let val = match tm.get(*array).map(|a| a.sort) {
                            Some(arr_sort) => match element_sort_of_array(arr_sort, tm) {
                                Some(range) => self.value_at_sort(value, range, tm)?,
                                None => self.go(value, tm)?,
                            },
                            None => self.go(value, tm)?,
                        };
                        let array = tm.mk_store(*array, idx, val);
                        Ok(Rc::new(Value::Fun {
                            domain: *domain,
                            array,
                        }))
                    }
                    // `EXCEPT` on a reified tuple or record rebuilds the
                    // constructor with one field replaced. Taking it apart and
                    // putting it back is exact: a single-constructor datatype
                    // has no other shape to be.
                    Value::Scalar(t)
                        if self.sort_of(*t, tm).is_ok_and(|s| tm.sorts.is_datatype(s)) =>
                    {
                        let t = *t;
                        let sort = self.sort_of(t, tm)?;
                        let Some(fields) = self.struct_fields(sort, tm) else {
                            return Err(EncodeError::Unsupported(
                                "`EXCEPT` on a datatype with no fields".into(),
                            ));
                        };
                        let Some(want) = self.field_name(index) else {
                            return Err(EncodeError::Unsupported(
                                "`EXCEPT` on a tuple or record at a non-literal index".into(),
                            ));
                        };
                        if !fields.iter().any(|(f, _)| *f == want) {
                            return Err(EncodeError::Unsupported(format!(
                                "`EXCEPT` at `{want}`, which this value does not have"
                            )));
                        }
                        let replacement = self.go(value, tm)?;
                        let mut args = Vec::with_capacity(fields.len());
                        for (f, fs) in &fields {
                            if *f == want {
                                args.push(replacement);
                            } else {
                                args.push(tm.mk_dt_selector(f, t, *fs));
                            }
                        }
                        let name = crate::sorts::struct_name(&fields, tm);
                        scalar(tm.mk_dt_constructor(&name, args, sort))
                    }
                    Value::Scalar(arr) => {
                        let idx = self.go(index, tm)?;
                        let val = self.go(value, tm)?;
                        self.domain_unmodelled = true;
                        scalar(tm.mk_store(*arr, idx, val))
                    }
                    Value::Set(_) => Err(EncodeError::Unsupported("`EXCEPT` on a set".into())),
                }
            }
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
            Kera::Domain(f) => {
                let target = self.value(f, tm)?;
                let target = self.normalize_fun(target, tm)?;
                let yes = tm.mk_bool(true);
                match &*target {
                    Value::Tuple(parts) => {
                        let members = (1..=parts.len())
                            .map(|i| Member {
                                value: Rc::new(Value::Scalar(tm.mk_int(i as i64))),
                                present: yes,
                            })
                            .collect();
                        self.mk_set(members)
                    }
                    Value::Record(fields) => {
                        let members = fields
                            .keys()
                            .map(|k| Member {
                                value: Rc::new(Value::Scalar(tm.mk_string_lit(k))),
                                present: yes,
                            })
                            .collect();
                        self.mk_set(members)
                    }
                    // Exact, which is the whole point of carrying a domain.
                    Value::Fun { domain, .. } => scalar(*domain),
                    // A **sequence's** domain is `1..Len(s)`, a length this
                    // encoder has no literal for: as a candidate list it has
                    // no members to offer. Read through the datatype's
                    // fields instead, it became `{1, 2, 3}` – one candidate
                    // per selector, unguarded – and `PizzaOrder.tla`'s
                    // `\A i, j \in DOMAIN delivered[c]` was asked about
                    // three indices whatever the sequence's length (a
                    // violation the replay refused, so `Unknown`). A
                    // quantifier over it takes the symbolic route
                    // ([`Self::quantify_symbolic`]); as a value it declines.
                    Value::Scalar(t)
                        if crate::sorts::seq_element(self.sort_of(*t, tm)?, tm).is_some() =>
                    {
                        // A sequence *built here* with a literal length on
                        // its constructor – `SubSeq(s, 1, 3)` of a literal,
                        // `__ApalacheMkSeq(3, F)`, `Reverse(<<1, 2, 3>>)` –
                        // has the domain `1..len` as a candidate list: the
                        // window is `1..len` wherever it starts in the graph.
                        // One built at a symbolic length has no list to
                        // offer, and declines as before.
                        let literal_len = match tm.get(*t).map(|d| d.kind.clone()) {
                            Some(nixie_core::TermKind::DtConstructor { args, .. })
                                if args.len() == 3 =>
                            {
                                match tm.get(args[1]).map(|d| d.kind.clone()) {
                                    Some(nixie_core::TermKind::IntConst(n)) => Some(n),
                                    _ => None,
                                }
                            }
                            _ => None,
                        };
                        match literal_len {
                            Some(n) if n >= num_bigint::BigInt::from(0) => {
                                let count = usize::try_from(&n).map_err(|_| {
                                    EncodeError::Unsupported("a sequence longer than usize".into())
                                })?;
                                if count > self.max_candidates {
                                    return Err(EncodeError::TooManyCandidates {
                                        limit: self.max_candidates,
                                    });
                                }
                                let members = (1..=count)
                                    .map(|i| Member {
                                        value: Rc::new(Value::Scalar(
                                            tm.mk_int(num_bigint::BigInt::from(i as u64)),
                                        )),
                                        present: yes,
                                    })
                                    .collect();
                                self.mk_set(members)
                            }
                            _ => Err(EncodeError::NotEnumerable(
                                "`DOMAIN` of a sequence whose length is not a literal".to_string(),
                            )),
                        }
                    }
                    // A reified tuple or record still knows its own domain:
                    // the field names are in the datatype declaration.
                    Value::Scalar(t)
                        if self.sort_of(*t, tm).is_ok_and(|s| tm.sorts.is_datatype(s)) =>
                    {
                        let sort = self.sort_of(*t, tm)?;
                        let Some(fields) = self.struct_fields(sort, tm) else {
                            return Err(EncodeError::Unsupported(
                                "`DOMAIN` of a datatype with no fields".into(),
                            ));
                        };
                        let members = fields
                            .iter()
                            .enumerate()
                            .map(|(i, (f, _))| Member {
                                value: Rc::new(Value::Scalar(match f.strip_prefix("@f") {
                                    Some(name) => tm.mk_string_lit(name),
                                    None => tm.mk_int((i + 1) as i64),
                                })),
                                present: yes,
                            })
                            .collect();
                        self.mk_set(members)
                    }
                    Value::Scalar(_) | Value::Set(_) => Err(EncodeError::Unsupported(
                        "`DOMAIN` of a function the array encoding does not carry a domain for"
                            .into(),
                    )),
                }
            }

            // A fold, which is `FoldSetRule` / `FoldSeqRule` in Apalache.
            //
            // The accumulator starts at the base and is stepped once per
            // element, with the operator's body encoded afresh each time –
            // instantiation, exactly as a binder over a set already works
            // here. That is what keeps the result quantifier-free.
            //
            // What makes a *set* fold harder than a sequence fold is that an
            // arena candidate list is an over-approximation in two ways at
            // once: a candidate may not be in the set, and two candidates may
            // denote the same value. A step therefore only takes effect when
            // the candidate is present **and** is not a duplicate of an
            // earlier present one, which is the same guard `cardinality` uses
            // and the same one Apalache builds in `SetOps.dedup`. Without the
            // second half, `ApaFoldSet(+, 0, {x, y})` would answer `x + y`
            // when `x = y`.
            Kera::Fold {
                over,
                acc,
                elem,
                base,
                collection,
                body,
            } => {
                let mut a = self.value(base, tm)?;
                match over {
                    FoldOver::Set => {
                        // A set has no fold order: TLA+ leaves it unspecified,
                        // so the value of the fold is only well defined when
                        // the operator's n-fold composition is order-
                        // independent – associativity and commutativity in the
                        // usual case. Folding in candidate order regardless
                        // (which is what this used to do) makes the answer a
                        // function of the order the candidates were written
                        // in, which is not a property of the specification:
                        // the *evaluator* folds in sorted order, so the two
                        // disagree on `ApaFoldSet(F, 0, {3, 2})` for
                        // `F(a, b) == a * b + a` – the encoder answered `8`
                        // and the replay expected `9`.
                        //
                        // So the operator is classified first. An order-
                        // independent one folds in candidate order. Any
                        // other folds in **some** order – which is Apalache's
                        // semantics: `FoldSetRule` enumerates the set by an
                        // unknown bijection and lets the solver pick it, so
                        // a violation reachable under some order is reported
                        // and `NoError` means every order. Here the orders
                        // are the permutations of a small literal set, the
                        // result an `ite` over them under a fresh index: the
                        // same existential, written out. A set that is not a
                        // small fully-present candidate list has too many
                        // orders to write, and declines as before.
                        let order_independent =
                            set_fold_order_independent(body, acc, elem, collection)
                                || at_most_one_element(collection);
                        // A fold needs a candidate list, exactly as a bounded
                        // quantifier does, so it goes through the same
                        // coercion: a set-sorted term this encoder built is a
                        // union of singletons and its candidates read back off
                        // it, while a genuinely opaque set variable has none
                        // and is declined. Answering from the base alone would
                        // be the shape of the bug Apalache fixed for infinite
                        // sets (their issue 1691), and the same wrong answer.
                        let cell = self.set(collection, tm)?;
                        // The base `<<>>` starts the accumulator in the
                        // *sequence* shape when the elements are scalar, for
                        // the reason the sequence branch below gives: a step
                        // that appends yields a one-element sequence, and an
                        // `ite` between that and the empty tuple has no one
                        // shape to be (`SequencesExt!SetToSeq`).
                        if let Value::Tuple(parts) = &*a
                            && parts.is_empty()
                            && let Some(Value::Scalar(f)) = cell.members.first().map(|m| &*m.value)
                            && let Ok(elem_sort) = self.sort_of(*f, tm)
                        {
                            let seq_sort = crate::sorts::seq_sort(elem_sort, tm);
                            a = Rc::new(Value::Scalar(self.empty_seq(seq_sort, elem_sort, tm)?));
                        }
                        // One fold, in the order the members are given: a step
                        // takes effect only when the candidate is present
                        // **and** is not a duplicate of an earlier present
                        // one – the guard `cardinality` uses and the one
                        // Apalache builds in `SetOps.dedup`. Without the
                        // second half, `ApaFoldSet(+, 0, {x, y})` would answer
                        // `x + y` when `x = y`.
                        fn fold_in_order(
                            this: &mut Encoder,
                            members: &[Member],
                            mut a: Rc<Value>,
                            acc: &Name,
                            elem: &Name,
                            body: &KeraRef,
                            tm: &mut TermManager,
                        ) -> Result<Rc<Value>> {
                            for (i, m) in members.iter().enumerate() {
                                let mut counts = vec![m.present];
                                for earlier in &members[..i] {
                                    let same =
                                        this.shape(eq_values(&m.value, &earlier.value, tm))?;
                                    let dup = tm.mk_and([earlier.present, same]);
                                    counts.push(tm.mk_not(dup));
                                }
                                let counts = tm.mk_and(counts);
                                let stepped = this.with_two_bound(
                                    acc,
                                    Rc::clone(&a),
                                    elem,
                                    Rc::clone(&m.value),
                                    body,
                                    tm,
                                )?;
                                let picked = ite_values(counts, &stepped, &a, tm)
                                    .ok_or(EncodeError::ShapeClash)?;
                                a = Rc::new(picked);
                            }
                            Ok(a)
                        }
                        if order_independent {
                            a = fold_in_order(self, &cell.members, a, acc, elem, body, tm)?;
                        } else {
                            const MAX_ORDERED_MEMBERS: usize = 6;
                            if !members_all_present(&cell.members, tm)
                                || cell.members.len() > MAX_ORDERED_MEMBERS
                            {
                                return Err(EncodeError::Unsupported(
                                    "an `ApaFoldSet` whose operator is not associative and \
                                     commutative, over a set that is not a literal of at most 6 \
                                     members: TLA+ specifies no fold order for a set, and every \
                                     order would have to be written out"
                                        .into(),
                                ));
                            }
                            let n = cell.members.len();
                            let results = permutations(n)
                                .into_iter()
                                .map(|p| {
                                    let members: Vec<Member> =
                                        p.iter().map(|&i| cell.members[i].clone()).collect();
                                    fold_in_order(
                                        self,
                                        &members,
                                        Rc::clone(&a),
                                        acc,
                                        elem,
                                        body,
                                        tm,
                                    )
                                })
                                .collect::<Result<Vec<_>>>()?;
                            // A fresh result, constrained to be one of
                            // the orders' results – a disjunction of
                            // equalities, which the solver decides, where a
                            // 720-way `ite` over datatype terms it did not.
                            // The solver picks the order, as Apalache's
                            // bijection does. A function's result is a
                            // domain and a graph, so the fresh value is a
                            // pair of them.
                            if results.iter().all(|r| matches!(&**r, Value::Fun { .. })) {
                                let (dom_sort, arr_sort) = match &*results[0] {
                                    Value::Fun { domain, array } => {
                                        (self.sort_of(*domain, tm)?, self.sort_of(*array, tm)?)
                                    }
                                    _ => unreachable!("all results are functions"),
                                };
                                let n = self.fresh;
                                self.fresh = self.fresh.wrapping_add(1);
                                let dom = tm.mk_var(&format!("@@fold_order_dom_{n}"), dom_sort);
                                let arr = tm.mk_var(&format!("@@fold_order_arr_{n}"), arr_sort);
                                let mut same = Vec::with_capacity(results.len());
                                for r in &results {
                                    let Value::Fun { domain, array } = &**r else {
                                        unreachable!("all results are functions");
                                    };
                                    let d = tm.mk_eq(dom, *domain);
                                    let g = tm.mk_eq(arr, *array);
                                    same.push(tm.mk_and([d, g]));
                                }
                                self.side.push(tm.mk_or(same));
                                a = Rc::new(Value::Fun {
                                    domain: dom,
                                    array: arr,
                                });
                            } else {
                                let mut terms = Vec::with_capacity(results.len());
                                for r in &results {
                                    terms.push(self.reify(r, tm)?);
                                }
                                let sort = self.sort_of(terms[0], tm)?;
                                let name = format!("@@fold_order_{}", self.fresh);
                                self.fresh = self.fresh.wrapping_add(1);
                                let picked = tm.mk_var(&name, sort);
                                let same = terms
                                    .iter()
                                    .map(|t| tm.mk_eq(picked, *t))
                                    .collect::<Vec<_>>();
                                self.side.push(tm.mk_or(same));
                                a = Rc::new(Value::Scalar(picked));
                            }
                        }
                    }

                    // A sequence has neither problem: every element is there,
                    // once, in order. It does have to *be* a sequence – a
                    // literal tuple, which is what a TLA+ sequence is – and a
                    // sequence-sorted state variable has no encoding yet, so
                    // it is declined rather than approximated.
                    FoldOver::SeqLeft => {
                        // Read off the *kernel* term rather than the encoded
                        // value. `<<…>>` is a tuple and a sequence at once, so
                        // whether it encodes to a structural tuple or to a
                        // sequence datatype depends on the sort inference gave
                        // it – and a fold over a literal does not care which.
                        // Taking the components here is exact either way.
                        let items: Vec<Rc<Value>> = match collection.as_ref() {
                            Kera::Tuple(xs) => {
                                let mut out = Vec::with_capacity(xs.len());
                                for x in xs {
                                    out.push(self.value(x, tm)?);
                                }
                                out
                            }
                            _ => match &*self.value(collection, tm)? {
                                Value::Tuple(items) => items.clone(),
                                _ => {
                                    return Err(EncodeError::Unsupported(
                                        "a fold over a sequence that is not a literal".into(),
                                    ));
                                }
                            },
                        };
                        // The base `<<>>` is a tuple *and* a sequence, and
                        // inference keeps whichever shape is more precise –
                        // which for a fold over a literal comparison target
                        // can be the *tuple* shape, while the steps produce
                        // sequences (`Append`). Starting the accumulator in
                        // the sequence shape (same value: the empty sequence)
                        // keeps every step at one sort – the issue's
                        // "the base takes the accumulator's sort".
                        if let Value::Tuple(parts) = &*a
                            && parts.is_empty()
                            && let Some(first) = items.first()
                            && let Value::Scalar(f) = &**first
                            && let Ok(elem_sort) = self.sort_of(*f, tm)
                        {
                            let seq_sort = crate::sorts::seq_sort(elem_sort, tm);
                            a = Rc::new(Value::Scalar(self.empty_seq(seq_sort, elem_sort, tm)?));
                        }
                        for item in items {
                            a = self.with_two_bound(acc, a, elem, item, body, tm)?;
                        }
                    }
                }
                Ok(a)
            }

            // `CHOOSE x \\in S : P` – an arbitrary-but-fixed element of the
            // filter `{x \\in S : P}`, as `set.choose` over its native set.
            // The set theory owns the semantics: extensionally equal filters
            // give the same value (congruence – which is TLA+'s determinism
            // requirement exactly, and *more* precise than Apalache's
            // per-occurrence CherryPick), and an empty filter leaves the
            // value unconstrained but consistent, which matches the one
            // thing TLA+ promises about it.
            Kera::Choose { var, set, body } => {
                let filter: KeraRef = Rc::new(Kera::Filter {
                    var: var.clone(),
                    set: Rc::clone(set),
                    pred: Rc::clone(body),
                });
                let Value::Set(cell) = &*self.value(&filter, tm)? else {
                    return Err(EncodeError::Unsupported(
                        "`CHOOSE` over a set with no candidate list".into(),
                    ));
                };
                // The element sort: from the members when there are any, and
                // from the caller's inference when the filter came out empty
                // (`CHOOSE x \\in {} : TRUE` is a term with a type).
                let elem_sort = match cell.members.first().map(|m| &*m.value) {
                    Some(Value::Scalar(k)) => self.sort_of(*k, tm)?,
                    _ => {
                        let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                            return Err(EncodeError::Unsupported(
                                "`CHOOSE` over an empty filter, with no element sort to give it"
                                    .into(),
                            ));
                        };
                        sort
                    }
                };
                let filtered = self.native_set_of(&cell.members, elem_sort, tm)?;
                scalar(tm.mk_set_choose(filtered))
            }
            // `CHOOSE x : x \\notin S` – the fresh-value idiom. One shared
            // constant per filter set: TLA+ says `CHOOSE` picks the same
            // value wherever it is written, so two occurrences over the same
            // `S` are one constant, and the non-membership it asked for is a
            // fact about that constant rather than a guess.
            Kera::ChooseUnbounded { var, body } => {
                if let Kera::Not(inner) = body.as_ref()
                    && let Kera::In(x, s) = inner.as_ref()
                    && matches!(x.as_ref(), Kera::Var(n) if n == var)
                {
                    let inside = self.value(s, tm)?;
                    let Value::Scalar(set_term) = &*inside else {
                        return Err(EncodeError::Unsupported(
                            "`CHOOSE x : x \\notin S` over a set with no term form".into(),
                        ));
                    };
                    let set_term = *set_term;
                    let Some(elem_sort) = self.element_sort_of(set_term, tm).ok() else {
                        return Err(EncodeError::Unsupported(
                            "`CHOOSE x : x \\notin S` over a set with no element sort".into(),
                        ));
                    };
                    // The key is the set's **canonical value** when it is
                    // ground – two spellings of the same set (`{1, 2}` and
                    // `{2, 1}`) are one idiom and must share one constant,
                    // which is what CHOOSE's determinism says. A set that is
                    // not ground keeps its term identity.
                    let ground_key = match nixie_tla::Evaluator::new().eval(s) {
                        Ok(nixie_tla::Value::Set(members)) => {
                            let mut parts: Vec<String> =
                                members.iter().map(|v| format!("{v:?}")).collect();
                            parts.sort();
                            Some(parts.join(","))
                        }
                        _ => None,
                    };
                    let key: UnboundedChooseKey = match &ground_key {
                        Some(k) => UnboundedChooseKey::Ground(k.clone(), elem_sort),
                        None => UnboundedChooseKey::Term(set_term, elem_sort),
                    };
                    let chosen = self.unbounded_chooses.entry(key).or_insert_with(|| {
                        let n = self.fresh;
                        self.fresh = self.fresh.wrapping_add(1);
                        tm.mk_var(&format!("@choose_fresh_{n}"), elem_sort)
                    });
                    let member = tm.mk_set_member(*chosen, set_term);
                    let outside = tm.mk_not(member);
                    self.side.push(outside);
                    scalar(*chosen)
                } else {
                    Err(EncodeError::Unsupported(
                        "an unbounded `CHOOSE` whose predicate is not the fresh-value idiom \\
                         (`CHOOSE x : x \\notin S`)"
                            .into(),
                    ))
                }
            }
            // TLC's `ToString`, for the values whose printed form is one SMT
            // term: an integer in decimal (`str.from_int` is defined on the
            // naturals, so a negative one is its magnitude behind a `-`), a
            // Boolean as `TRUE` / `FALSE`, and a string in double quotes, as
            // TLC prints it. Anything structured is declined by name.
            Kera::Opaque(name, args) if name.as_str() == "ToString" && args.len() == 1 => {
                let Value::Scalar(t) = &*self.value(&args[0], tm)? else {
                    return Err(EncodeError::Unsupported(
                        "`ToString` of a structured value".into(),
                    ));
                };
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                // A literal prints here, so the query holds no conversion.
                let printed = match tm.get(t).map(|d| &d.kind) {
                    Some(nixie_core::TermKind::IntConst(n)) => Some(n.to_string()),
                    Some(nixie_core::TermKind::True) => Some("TRUE".to_string()),
                    Some(nixie_core::TermKind::False) => Some("FALSE".to_string()),
                    _ => None,
                };
                if let Some(printed) = printed {
                    scalar(tm.mk_string_lit(&printed))
                } else if sort == tm.sorts.int_sort {
                    let zero = tm.mk_int(num_bigint::BigInt::from(0));
                    let natural = tm.mk_ge(t, zero);
                    let digits = tm.mk_int_to_str(t);
                    let magnitude = tm.mk_neg(t);
                    let magnitude = tm.mk_int_to_str(magnitude);
                    let minus = tm.mk_string_lit("-");
                    let negative = tm.mk_str_concat(minus, magnitude);
                    scalar(tm.mk_ite(natural, digits, negative))
                } else if sort == tm.sorts.bool_sort {
                    let yes = tm.mk_string_lit("TRUE");
                    let no = tm.mk_string_lit("FALSE");
                    scalar(tm.mk_ite(t, yes, no))
                } else if sort == tm.sorts.string_sort() {
                    let quote = tm.mk_string_lit("\"");
                    let open = str_concat(quote, t, tm);
                    scalar(str_concat(open, quote, tm))
                } else {
                    Err(EncodeError::Unsupported(
                        "`ToString` of a value that is not an integer, a Boolean or a string"
                            .into(),
                    ))
                }
            }
            // The `Sequences` operators, on the datatype `sorts::seq_sort`
            // builds: a length and an array from `1..`. Every one of them is
            // exact – nothing here approximates – and the ones that are not
            // here are declined by name.
            Kera::Opaque(name, args)
                if matches!(
                    (name.as_str(), args.len()),
                    ("Len", 1)
                        // Apalache's sequence capacity, the length here (see
                        // the lowerer): the carried modules' one use of it.
                        | ("__ApalacheSeqCapacity", 1)
                        | ("Append", 2)
                        | ("Head", 1)
                        | ("Tail", 1)
                        | ("\\o", 2)
                        | ("SubSeq", 3)
                        | ("FunAsSeq", 2)
                ) =>
            {
                // A sequence has two shapes here, and the operators take
                // either – the same discipline `set_repr` follows for sets.
                // `<<"a", "b">>` is a tuple *and* a sequence, and which one it
                // encoded to depends on the sort inference gave the literal;
                // an operator that only understood the datatype would decline
                // `Len(<<"a", "b">>)`, which is how this came up.
                let mut value = self.value(&args[0], tm)?;
                // TLC's strings are sequences of characters, and `\o` joins
                // two of them: the SMT string concatenation, exactly. Type
                // inference has already made both sides strings or neither.
                if name.as_str() == "\\o"
                    && let Value::Scalar(lhs) = &*value
                    && self.sort_of(*lhs, tm)? == tm.sorts.string_sort()
                {
                    let lhs = *lhs;
                    let Value::Scalar(rhs) = &*self.value(&args[1], tm)? else {
                        return Err(EncodeError::Unsupported(
                            "`\\o` of a string and something that is not one".into(),
                        ));
                    };
                    return scalar(str_concat(lhs, *rhs, tm));
                }
                value = self.normalize_fun(value, tm)?;
                // `SubSeq(literal, m, n)` with a symbolic bound: the literal
                // as the sequence datatype it also is, so that the window
                // arithmetic below applies – offset `m - 1`, length
                // `n - m + 1`, nothing copied. The element sort is the
                // literal's when inference gave it a sequence, else the one
                // sort every component has.
                if name.as_str() == "SubSeq"
                    && let Value::Tuple(parts) = &*value
                    && (ground_int(&args[1]).is_none() || ground_int(&args[2]).is_none())
                {
                    let mut items = Vec::with_capacity(parts.len());
                    for item in parts.clone() {
                        items.push(self.reify(&item, tm)?);
                    }
                    let elem = match self
                        .node_sorts
                        .get(&Rc::as_ptr(&args[0]))
                        .copied()
                        .and_then(|s| crate::sorts::seq_element(s, tm))
                    {
                        Some(e) => Some(e),
                        None => match items.first() {
                            None => None,
                            Some(first) => {
                                let e = self.sort_of(*first, tm)?;
                                let all = items
                                    .iter()
                                    .all(|t| self.sort_of(*t, tm).is_ok_and(|s| s == e));
                                all.then_some(e)
                            }
                        },
                    };
                    let Some(elem) = elem else {
                        return Err(EncodeError::Unsupported(
                            "`SubSeq` of a heterogeneous tuple with a symbolic bound".into(),
                        ));
                    };
                    let sort = crate::sorts::seq_sort(elem, tm);
                    let mut built = self.empty_seq(sort, elem, tm)?;
                    for e in items {
                        built = self.seq_append(built, e, sort, tm)?;
                    }
                    value = Rc::new(Value::Scalar(built));
                }
                if let Value::Tuple(items) = &*value {
                    let items = items.clone();
                    return match name.as_str() {
                        "Len" | "__ApalacheSeqCapacity" => {
                            let n = i64::try_from(items.len()).map_err(|_| {
                                EncodeError::Unsupported("a sequence longer than i64".into())
                            })?;
                            scalar(tm.mk_int(num_bigint::BigInt::from(n)))
                        }
                        "Append" => {
                            let e = self.value(&args[1], tm)?;
                            let mut out = items;
                            out.push(e);
                            Ok(Rc::new(Value::Tuple(out)))
                        }
                        "Tail" => {
                            if items.is_empty() {
                                return Err(EncodeError::Unsupported(
                                    "`Tail` of the empty sequence".into(),
                                ));
                            }
                            Ok(Rc::new(Value::Tuple(items[1..].to_vec())))
                        }
                        "SubSeq" => {
                            let (from, to) = (ground_int(&args[1]), ground_int(&args[2]));
                            let (Some(from), Some(to)) = (from, to) else {
                                return Err(EncodeError::Unsupported(
                                    "`SubSeq` of a literal with a symbolic bound".into(),
                                ));
                            };
                            // TLA+ counts from 1, and an empty range is the
                            // empty sequence rather than an error.
                            let lo = usize::try_from(&from).unwrap_or(1).max(1);
                            let hi = usize::try_from(&to).unwrap_or(0).min(items.len());
                            let picked = if lo > hi {
                                Vec::new()
                            } else {
                                items[lo - 1..hi].to_vec()
                            };
                            Ok(Rc::new(Value::Tuple(picked)))
                        }
                        "\\o" => {
                            let rest = self.seq_items(&args[1], tm)?;
                            let mut out = items;
                            out.extend(rest);
                            Ok(Rc::new(Value::Tuple(out)))
                        }
                        // `Head(<<>>)` is undefined in TLA+. A structural
                        // tuple has no value to offer for it and none is
                        // invented.
                        _ => items.first().map(Rc::clone).ok_or_else(|| {
                            EncodeError::Unsupported("`Head` of the empty sequence".into())
                        }),
                    };
                }
                // `FunAsSeq(f, len)` – the cast itself: a window of length
                // `len` at offset 0 over the function's own array, so
                // `s[i]` reads `f[i]` exactly and every read past `len` is
                // dead by the window's length. The element sort is the one
                // inference gave this term (`Seq(a)`); the array's own sort
                // must agree – the cast is exact or it is refused.
                if name.as_str() == "FunAsSeq" {
                    let Value::Fun { array, .. } = &*value else {
                        return Err(EncodeError::Unsupported(
                            "`FunAsSeq` applied to something that is not a function".into(),
                        ));
                    };
                    let array = *array;
                    let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                        return Err(EncodeError::Unsupported(
                            "`FunAsSeq` whose element sort was not inferred".into(),
                        ));
                    };
                    let Some(elem) = crate::sorts::seq_element(sort, tm) else {
                        return Err(EncodeError::Unsupported(
                            "`FunAsSeq` whose inferred sort is not a sequence".into(),
                        ));
                    };
                    let array_sort = self.sort_of(array, tm)?;
                    match tm.sorts.get(array_sort).map(|s| s.kind.clone()) {
                        Some(nixie_core::SortKind::Array { domain, range })
                            if domain == tm.sorts.int_sort && range == elem => {}
                        _ => {
                            return Err(EncodeError::Unsupported(
                                "`FunAsSeq` over a function whose array is not Int-keyed at the \
                                 sequence's element sort"
                                    .into(),
                            ));
                        }
                    }
                    let len = self.go(&args[1], tm)?;
                    let zero = tm.mk_int(num_bigint::BigInt::from(0));
                    let seq_sort = crate::sorts::seq_sort(elem, tm);
                    let ctor = tm
                        .sorts
                        .datatype_name(seq_sort)
                        .ok_or(EncodeError::ShapeClash)?
                        .to_string();
                    return scalar(tm.mk_dt_constructor(&ctor, [zero, len, array], seq_sort));
                }
                // A function on a finite, fully present domain is the
                // sequence of its values – `__ApalacheMkSeq`'s result, which
                // the carried modules hand to `SubSeq` – read here as the
                // `FunAsSeq` cast at the domain's size. The element sort is
                // the array's range, which must agree with the one inference
                // gave the term.
                let seq_value: Rc<Value> = match &*value {
                    Value::Fun { domain, array } => {
                        let members = self.candidates_of(*domain, 0, tm).ok_or_else(|| {
                            EncodeError::NotEnumerable(
                                "a function over a domain with no candidate list, read as a \
                                 sequence"
                                    .into(),
                            )
                        })?;
                        if !members_all_present(&members, tm) {
                            return Err(EncodeError::Unsupported(
                                "a function over a guarded domain, read as a sequence".into(),
                            ));
                        }
                        let n = i64::try_from(members.len()).map_err(|_| {
                            EncodeError::Unsupported("a sequence longer than i64".into())
                        })?;
                        let array_sort = self.sort_of(*array, tm)?;
                        let Some(nixie_core::SortKind::Array {
                            domain,
                            range: elem,
                        }) = tm.sorts.get(array_sort).map(|s| s.kind.clone())
                        else {
                            return Err(EncodeError::Unsupported(
                                "a function read as a sequence whose graph is not an array".into(),
                            ));
                        };
                        if domain != tm.sorts.int_sort {
                            return Err(EncodeError::Unsupported(
                                "a function read as a sequence whose array is not Int-keyed".into(),
                            ));
                        }
                        // When inference gave the term a sort, it is this one.
                        if let Some(given) = self.node_sorts.get(&Rc::as_ptr(term)).copied()
                            && crate::sorts::seq_element(given, tm) != Some(elem)
                        {
                            return Err(EncodeError::Unsupported(
                                "a function read as a sequence at another element sort than its \
                                 graph's"
                                    .into(),
                            ));
                        }
                        let sort = crate::sorts::seq_sort(elem, tm);
                        let ctor = tm
                            .sorts
                            .datatype_name(sort)
                            .ok_or(EncodeError::ShapeClash)?
                            .to_string();
                        let zero = tm.mk_int(num_bigint::BigInt::from(0));
                        let len = tm.mk_int(num_bigint::BigInt::from(n));
                        Rc::new(Value::Scalar(tm.mk_dt_constructor(
                            &ctor,
                            [zero, len, *array],
                            sort,
                        )))
                    }
                    _ => Rc::clone(&value),
                };
                let Value::Scalar(target) = &*seq_value else {
                    return Err(EncodeError::Unsupported(format!(
                        "`{name}` applied to something that is not a sequence"
                    )));
                };
                let target = *target;
                let sort = self.sort_of(target, tm)?;
                let Some(elem) = crate::sorts::seq_element(sort, tm) else {
                    return Err(EncodeError::Unsupported(format!(
                        "`{name}` applied to something that is not a sequence"
                    )));
                };
                match name.as_str() {
                    "Len" | "__ApalacheSeqCapacity" => scalar(self.seq_len(target, tm)),
                    "Append" => {
                        let v = self.value(&args[1], tm)?;
                        let e = self.reify(&v, tm)?;
                        if self.sort_of(e, tm)? != elem {
                            return Err(EncodeError::Unsupported(
                                "`Append` of a value at the wrong element sort".into(),
                            ));
                        }
                        let out = self.seq_append(target, e, sort, tm)?;
                        scalar(out)
                    }
                    // `Tail(s)` moves the window forward by one and shortens
                    // it. Nothing is copied and no element moves, which is the
                    // whole reason the offset is in the representation.
                    //
                    // TLA+ leaves `Tail(<<>>)` undefined, and so does this: the
                    // length becomes `-1`, a sequence nothing can read from,
                    // rather than an error about a state the specification may
                    // never reach.
                    "Tail" => {
                        let off = self.seq_off(target, tm);
                        let len = self.seq_len(target, tm);
                        let fun = self.seq_fun(target, elem, tm);
                        let one = tm.mk_int(num_bigint::BigInt::from(1));
                        let minus = tm.mk_int(num_bigint::BigInt::from(-1));
                        let off2 = tm.mk_add([off, one]);
                        let len2 = tm.mk_add([len, minus]);
                        let name = tm
                            .sorts
                            .datatype_name(sort)
                            .ok_or(EncodeError::ShapeClash)?
                            .to_string();
                        scalar(tm.mk_dt_constructor(&name, [off2, len2, fun], sort))
                    }
                    // `SubSeq(s, m, n)` moves the window and resizes it:
                    // element `i` of the result is element `m + i - 1` of `s`,
                    // so the offset gains `m - 1` and the length becomes
                    // `n - m + 1`. Nothing is copied, for the same reason
                    // `Tail` copies nothing – and `Tail` is exactly
                    // `SubSeq(s, 2, Len(s))`.
                    //
                    // The bounds may be symbolic: they are arithmetic on the
                    // offset and the length, not a count of anything that has
                    // to be enumerated.
                    "SubSeq" => {
                        let from = self.go(&args[1], tm)?;
                        let to = self.go(&args[2], tm)?;
                        let off = self.seq_off(target, tm);
                        let fun = self.seq_fun(target, elem, tm);
                        let one = tm.mk_int(num_bigint::BigInt::from(1));
                        let minus = tm.mk_int(num_bigint::BigInt::from(-1));
                        let shift = tm.mk_add([from, minus]);
                        let off2 = tm.mk_add([off, shift]);
                        let span = tm.mk_sub(to, from);
                        let len2 = tm.mk_add([span, one]);
                        let name = tm
                            .sorts
                            .datatype_name(sort)
                            .ok_or(EncodeError::ShapeClash)?
                            .to_string();
                        scalar(tm.mk_dt_constructor(&name, [off2, len2, fun], sort))
                    }
                    // `s \o t` where `t` is a *literal*, which is the only
                    // shape a bounded encoding can take exactly: appending its
                    // elements one at a time. Concatenating two symbolic
                    // sequences needs their lengths known, and is declined
                    // rather than approximated.
                    "\\o" => {
                        let rest = self.seq_items(&args[1], tm)?;
                        let mut out = target;
                        for item in rest {
                            // A record or a tuple element arrives *structural*
                            // – field by field – and a sequence holds one term
                            // per element, so it is reified into its datatype
                            // here. This is the ordinary crossing between the
                            // two forms, not a special case: a queue of
                            // records is the shape every generated
                            // specification uses.
                            let e = self.reify(&item, tm)?;
                            out = self.seq_append(out, e, sort, tm)?;
                        }
                        scalar(out)
                    }
                    // `Head(s)` is `s[1]`. TLA+ leaves it *undefined* on the
                    // empty sequence, and so does this: the array's value
                    // there is whatever the base holds, which is an
                    // unconstrained term – some value, never a chosen one.
                    _ => {
                        let one = tm.mk_int(num_bigint::BigInt::from(1));
                        let at = self.seq_at(target, one, sort, tm)?;
                        scalar(at)
                    }
                }
            }

            // TLC's tracing and assertion operators, encoded as `TLC.tla`
            // *defines* them rather than approximated:
            //
            //     Print(out, val)  == val
            //     PrintT(out)      == TRUE
            //     Assert(val, out) == IF val = TRUE THEN TRUE
            //                                       ELSE CHOOSE v : TRUE
            //
            // `out` is the string TLC would print. It cannot reach the value,
            // so it is deliberately not encoded: declining a specification
            // because its *message* has no encoding would be a refusal about
            // the wrong term.
            //
            // The `ELSE` branch is the whole difficulty. `CHOOSE v : TRUE` is
            // a value TLA+ leaves unspecified -- some fixed member of the
            // universe, the same one at every occurrence -- so a failing
            // `Assert` does **not** have the value `FALSE`. Encoding it as
            // `FALSE` would turn TLC's abort into a violation the
            // specification does not have; encoding it as `TRUE` would hide
            // one. It is encoded as a single shared free Boolean, which is
            // exactly what "unspecified" means and is the only reading that
            // neither manufactures nor hides a counterexample.
            //
            // The free Boolean is chosen by the solver *within the query*, so
            // a failing `Assert` under an invariant still reports a
            // `Violation` -- it means "there is a behaviour, and a reading of
            // the unspecified value, under which the invariant fails", which
            // is a genuine failure to establish it and is what TLC reports by
            // halting. In `Init` or `Next` the same freedom means the state is
            // *not* pruned, so no counterexample is deleted. That is the
            // asymmetry the rest of the encoder keeps: a `Violation` may be
            // spurious, `NoViolationWithin` stays sound.
            Kera::Opaque(name, args)
                if matches!(
                    (name.as_str(), args.len()),
                    ("Print", 2) | ("PrintT", 1) | ("Assert", 2)
                ) =>
            {
                match name.as_str() {
                    "PrintT" => scalar(tm.mk_bool(true)),
                    "Print" => self.value(&args[1], tm),
                    // `Assert`. Inference already unifies the condition with
                    // `BOOLEAN`, so `val = TRUE` is `val`; the check below is
                    // what makes that a fact rather than a belief.
                    _ => {
                        let encoded = self.value(&args[0], tm)?;
                        let Value::Scalar(cond) = &*encoded else {
                            return Err(EncodeError::Unsupported(
                                "`Assert` of a condition that is not a scalar".into(),
                            ));
                        };
                        let cond = *cond;
                        let bool_sort = tm.sorts.bool_sort;
                        if self.sort_of(cond, tm)? != bool_sort {
                            return Err(EncodeError::Unsupported(
                                "`Assert` of a condition that is not Boolean".into(),
                            ));
                        }
                        // One name for every occurrence: `CHOOSE` picks the
                        // same value each time it is written, and two
                        // independent free Booleans would let one failing
                        // `Assert` be read two ways at once.
                        let arbitrary = tm.mk_var(CHOOSE_ANY_BOOL, bool_sort);
                        scalar(tm.mk_or([cond, arbitrary]))
                    }
                }
            }

            // Standard-module operators whose meaning is arena-level.
            // Cardinality follows the set's representation too: the theory
            // decides it for a native set, the de-duplicating sum for an
            // arena one.
            // `IsABag(B) == \\A x \\in DOMAIN B : B[x] > 0` over the
            // function value, whose domain is carried. Kept as an operator
            // rather than desugared in the lowerer because the evaluator
            // answers it totally (`IsABag(42)` is FALSE, not an error).
            // `Gen(n)`: Apalache's generator of a value of the type the
            // inference gives the node – an arbitrary scalar, a set of at
            // most `n` arbitrary members, a function of at most `n` arbitrary
            // points – "under-constrained, so the model is the largest one
            // the bound admits". One fresh value per occurrence (`Bug2973.tla`:
            // `a = Gen(1), b = Gen(1), a /= b` is satisfiable), one per step
            // when it is written under a prime-bearing formula, like a
            // skolem witness. The bound is structural: each candidate is
            // guarded by a fresh Boolean, so the set's cardinality and the
            // function's domain are at most `n` by construction, and no
            // cardinality reasoning is needed to see it.
            Kera::Opaque(name, args) if name.as_str() == "Gen" && args.len() == 1 => {
                let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "`Gen` with no sort from the type inference".into(),
                    ));
                };
                let bound = ground_int(&args[0])
                    .and_then(|n| usize::try_from(n).ok())
                    .filter(|&n| n <= 64)
                    .ok_or_else(|| {
                        EncodeError::Unsupported(
                            "`Gen` of a bound that is not a small literal".into(),
                        )
                    })?;
                self.gen_value(sort, bound, tm)
            }
            // `Guess(S)`: Apalache's nondeterministic pick – a fresh member
            // of `S`; when `S` is empty, the *default value* of the element
            // sort (`DefaultValueFactory`: `0`, `FALSE`, the string `None`,
            // the empty set, the empty function), so that two occurrences
            // of one empty guess agree as Apalache's do (`TestGuessEmpty`:
            // `x <= 0 \/ x > 0` with `x == Guess({})`). Not its
            // `Apalache.tla` body, a `CHOOSE`: that fixes one member, and an
            // invariant that fails for another would hold for the fixed one.
            // A sort with no default (a record, a sequence) leaves the empty
            // case free: more behaviours than Apalache's, and a violation
            // found through one does not replay.
            Kera::Opaque(name, args) if name.as_str() == "Guess" && args.len() == 1 => {
                let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "`Guess` with no sort from the type inference".into(),
                    ));
                };
                let set_term = match self.set_repr(&args[0], tm)? {
                    SetRepr::Native(t) => t,
                    SetRepr::Arena(cell) => self.native_set_of(&cell.members, sort, tm)?,
                };
                let n = self.fresh;
                self.fresh = self.fresh.wrapping_add(1);
                let guess = tm.mk_var(&format!("@guess_{n}_at{}", self.step), sort);
                let member = tm.mk_set_member(guess, set_term);
                let otherwise = match default_value(sort, tm) {
                    Some(d) => {
                        let set_sort = tm.sorts.set(sort);
                        let empty = tm.mk_set_empty_at(set_sort);
                        let is_empty = tm.mk_eq(set_term, empty);
                        let is_default = tm.mk_eq(guess, d);
                        tm.mk_and([is_empty, is_default])
                    }
                    None => tm.mk_true(),
                };
                let either = tm.mk_or([member, otherwise]);
                self.side.push(either);
                scalar(guess)
            }
            // `$CaseNoMatch`: what Sany puts in a `CASE` with no `OTHER`
            // arm. TLA+ leaves the expression undefined there; Apalache
            // reads it as one fixed, unknown value of the arm's sort, and so
            // does this – a rigid constant, the same wherever it is written.
            // A behaviour through an unmatched arm is one TLA+ does not
            // have, so a violation found through it is replayed as the
            // undefined step it is (`Unknown`), and a proof over the larger
            // set of behaviours is a proof.
            Kera::Opaque(name, args) if name.as_str() == "$CaseNoMatch" && args.is_empty() => {
                let Some(sort) = self.node_sorts.get(&Rc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "`$CaseNoMatch` with no sort from the type inference".into(),
                    ));
                };
                scalar(tm.mk_var(&format!("@case_no_match_{}", sort.0), sort))
            }
            // Apalache's own refusal, by its own message: the carried
            // community modules name the operators it does not support
            // this way (`MapThenFoldSet`, `FoldBag`, `TupleOf`, …), and the
            // checker fails at rewriting time when one is reached. Refused
            // here when reached, for the same reason and with the same words.
            Kera::Opaque(name, args)
                if name.as_str() == "__NotSupportedByModelChecker" && args.len() == 1 =>
            {
                let Kera::Str(what) = args[0].as_ref() else {
                    return Err(EncodeError::Unsupported(
                        "`__NotSupportedByModelChecker` with a non-literal message".into(),
                    ));
                };
                let what = what.clone();
                Err(EncodeError::Unsupported(format!(
                    "an operator Apalache's own modules refuse by the model checker: {what}"
                )))
            }
            Kera::Opaque(name, args) if matches!((name.as_str(), args.len()), ("IsABag", 1)) => {
                let f = self.value(&args[0], tm)?;
                let f = self.normalize_fun(f, tm)?;
                let Value::Fun { domain, array } = &*f else {
                    return Err(EncodeError::Unsupported(
                        "`IsABag` of something that is not a function".into(),
                    ));
                };
                let (domain, array) = (*domain, *array);
                let cell = self.candidates_of(domain, 0, tm).ok_or_else(|| {
                    EncodeError::NotEnumerable(
                        "`IsABag` over a domain with no candidate list".into(),
                    )
                })?;
                let zero = tm.mk_int(0);
                let mut conj = Vec::with_capacity(cell.len());
                for m in cell.iter() {
                    let Value::Scalar(k) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "a function domain whose members have no SMT sort".into(),
                        ));
                    };
                    let read = tm.mk_select(array, *k);
                    let positive = tm.mk_gt(read, zero);
                    conj.push(tm.mk_implies(m.present, positive));
                }
                scalar(tm.mk_and(conj))
            }
            Kera::Opaque(name, args)
                if matches!(
                    (name.as_str(), args.len()),
                    ("Cardinality", 1) | ("IsFiniteSet", 1)
                ) =>
            {
                // `Cardinality(a..b)` is arithmetic – `IF a <= b THEN
                // b - a + 1 ELSE 0` – rather than an enumeration, so a
                // symbolic bound costs nothing (Apalache's `ExprOptimizer`
                // does the same). Note `a..b` may be *empty*: TLA+ ranges
                // are empty when `a > b`, not ill-formed.
                if name.as_str() == "Cardinality"
                    && matches!(args[0].as_ref(), Kera::Range(_, _))
                    && let Kera::Range(lo, hi) = args[0].as_ref()
                {
                    let l = self.go(lo, tm)?;
                    let h = self.go(hi, tm)?;
                    let nonempty = tm.mk_le(l, h);
                    let one = tm.mk_int(1);
                    let span = tm.mk_sub(h, l);
                    let count = tm.mk_add([span, one]);
                    let zero = tm.mk_int(0);
                    return scalar(tm.mk_ite(nonempty, count, zero));
                }
                let repr = self.set_repr(&args[0], tm)?;
                match (name.as_str(), repr) {
                    // A subset witness over a set variable is a native
                    // intersection (issue #185), and its cardinality is
                    // counted over its base's candidates, as each
                    // enumerated subset's was: the theory's `set.card` is
                    // the weaker reading, and `Fix365_ExistsSubset.tla` –
                    // `\E X \in SUBSET S : Cardinality(X) >= 2 /\ S' = X`
                    // – came back undecided on it.
                    ("Cardinality", SetRepr::Native(set)) => {
                        match self.subset_witness_candidates(set, tm) {
                            Some(members) => {
                                let t = self.shape(cardinality(&SetCell { members }, tm))?;
                                scalar(t)
                            }
                            None => scalar(tm.mk_set_card(set)),
                        }
                    }
                    ("Cardinality", SetRepr::Arena(cell)) => {
                        let t = self.shape(cardinality(&cell, tm))?;
                        scalar(t)
                    }
                    // Every set either encoding can hold is finite: the arena
                    // by construction, and the theory is the theory of
                    // *finite* sets.
                    _ => scalar(tm.mk_bool(true)),
                }
            }
            // Every other construct has an arm: a new one fails to compile
            // here rather than declining unnamed.
            Kera::Opaque(_, _) => Err(EncodeError::Unsupported(describe(term.as_ref()))),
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
        Some(Rc::clone(p1))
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
        if !seen.insert(Rc::as_ptr(&t)) {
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
            _ => stack.extend(t.as_ref().children().into_iter().cloned()),
        }
    }
    true
}

/// Whether a name occurs in a term, walked with an explicit stack.
fn mentions(term: &KeraRef, name: &Name) -> bool {
    let mut seen: HashSet<*const Kera> = HashSet::new();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Rc::as_ptr(t)) {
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
