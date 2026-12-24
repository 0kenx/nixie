//! Lowering the surface tree to [`crate::kera`].
//!
//! # Shape of the walk
//!
//! `spec/system/term-language.md` §3.4 forbids unbounded native recursion over
//! user-controlled input, and a surface tree parsed from a `.tla` file is
//! exactly that. The
//! walk therefore carries its own stack, with resume state in the frame: a
//! an `Expand` frame pushes one kernel value, a `Build` frame pops the
//! children it asked for and pushes the node built from them, and scope frames
//! bracket the parts of a term where a binder or an inlined parameter is
//! visible.
//!
//! # Inlining
//!
//! Operator applications are inlined by *re-lowering the operator's body* with
//! its parameters bound to the already-lowered arguments, rather than by
//! building a term and substituting afterwards. That keeps one mechanism
//! instead of two, and it is what makes `LET` free: a `LET` definition is just
//! a binding in scope. For an evaluating consumer (`with_let_bindings`) an
//! argument the body reads, whose evaluation allocates, branches or iterates
//! and that is not an action, is bound to a name the body reads, as a `LET`
//! definition is, and evaluated once (`Frame::WrapLets`); a read, or
//! arithmetic over reads, is bound to itself, a read of it being a read
//! either way (`is_a_read`, `is_a_value`).
//!
//! Every binder is renamed to a unique name on the way down (`x` becomes
//! `x#3`), which removes variable capture as a concern entirely – an inlined
//! argument can mention any name at all and still cannot be captured by a
//! binder in the body it is substituted into.
//!
//! Recursive operators have no finite unfolding, so inlining is bounded and
//! reports [`crate::LowerErrorKind::InlineLimit`] rather than looping.

use crate::error::{LowerError, LowerErrorKind, Result};
use crate::eval::BuildHasher;
use crate::kera::{ArithOp, CmpOp, FoldOver, Kera, KeraRef, Name, SetOp, Temporal};
use nixie_tla_syntax::Span;
use nixie_tla_syntax::ast::{
    Bound, CaseArm, ExceptSel, Expr, ExprKind, Module, Pattern, QuantKind, Unit, UnitKind,
};
use std::sync::Arc;

/// The lowerer's tables, by a name's text: on the evaluator's fixed, fast
/// hasher ([`crate::eval::BuildHasher`]) rather than the standard library's
/// – a lookup hashes the text once per scope frame it walks, and the
/// lowering hashes names by the million. A fixed hasher has the maps
/// iterate in one order on every run, as the evaluator's do.
type HashMap<K, V> = std::collections::HashMap<K, V, BuildHasher>;

// The `impl Lowerer` halves, split out so this file holds the types, the
// free rewriting helpers and construction only (issue #64).
mod actions;
mod canonical;
mod frames;
mod modules;
mod operators;
mod scope;

mod shared;
mod temporal;

pub use actions::{ActionMark, ActionMarks, Inlined as ActionInlined, Written};
pub use canonical::Canonical;

/// Default maximum inlining depth.
///
/// The nesting of inlined definitions along one path, and the guard against
/// one that inlines forever. A thousand and twenty-four, not sixty-four: a
/// model's definitions nest a hundred deep along a path from `Next` to a
/// string, unremarkably, and read through a module that extends the model
/// – every `<Model>Checks.tla` – each use is expanded again, where the
/// root's own path has the earlier lowering of a definition to hand. What
/// the guard is for still ends promptly: a definition that inlines itself
/// reaches a thousand levels in a fraction of a second, and the step
/// budget is behind it.
pub const DEFAULT_MAX_INLINE_DEPTH: usize = 1024;
/// Default budget, in steps of the lowering walk.
///
/// Bounds total work rather than nesting: inlining splices a body in at every
/// use, so a term can be enormous without being deep.
///
/// Set to fail *fast*. Inlining is memoised on the identity of an operator's
/// already-lowered arguments, which collapses the common
/// `F(x) == G(x) + G(x)` blowup, but the memo misses when two structurally
/// equal arguments are lowered separately and so are not pointer-identical.
/// A handful of corpus files (`test23.tla` and relatives, ~1.3% of
/// definitions) still exhaust the budget. Hash-consing the kernel would close
/// it properly; until then the budget keeps the failure to a prompt
/// diagnostic instead of an apparent hang.
///
/// A million, not a hundred thousand: a model's `Next` is a product of a
/// score of actions over a set of tasks, and lowered past the smaller
/// budget. The failure stays prompt – a million steps of the walk are a
/// fraction of a second – where the blow-up is exponential and would exhaust
/// any budget.
pub const DEFAULT_STEP_BUDGET: usize = 1_000_000;

/// The built-in operator symbol a name denotes, if it is one that can be
/// passed as an operator argument. The AC, unambiguously-binary set –
/// Apalache's own `ToEtcExpr` accepts exactly these as first-class.
fn builtin_operator_symbol(name: &str) -> Option<&'static str> {
    match name {
        "+" => Some("+"),
        "*" => Some("*"),
        "\\cup" | "\\union" => Some("\\cup"),
        "\\cap" | "\\intersect" => Some("\\cap"),
        "\\/" => Some("\\/"),
        "/\\" => Some("/\\"),
        _ => None,
    }
}

/// A module instantiation: `I == INSTANCE M WITH a <- e`.
///
/// `EXTENDS` makes another module's definitions visible unchanged; `INSTANCE`
/// makes them visible *after substituting* for the declared constants and
/// variables of the instantiated module. That substitution is the whole
/// difference, and it is why an instance member cannot simply be inlined the
/// way an extended one can.
#[derive(Debug, Clone)]
pub(crate) struct Instantiation<'a> {
    module: &'a Module,
    /// The module where the instance was declared – the scope an implicit
    /// substitution (a declared name with no `WITH`) resolves against.
    /// `None` for a `LET`-scoped instance, whose declaring scope is whatever
    /// module the lowering walk is inside at the use site.
    source: Option<&'a Module>,
    /// Explicit `WITH` replacements, by the instantiated module's name.
    with: Vec<(String, &'a Expr)>,
    /// Parameters of a parameterised instance, `I(p) == INSTANCE M WITH …`.
    params: Vec<String>,
    /// The target is a **built-in** module – one this front end knows by
    /// its operators and has no text for (`Apalache`, `Bags`, …). There is
    /// nothing to look through and nothing to substitute: a member `I!op`
    /// is the built-in `op`, and lowers as the bare name does. `module`
    /// then stands for the instantiating module and is never looked through.
    builtin: bool,
}

/// The modules this front end knows by their operators rather than by
/// text: the standard ones the loader skips, and Apalache's own.
fn builtin_module(name: &str) -> bool {
    nixie_tla_syntax::module::BUILTIN_MODULES.contains(&name)
}

/// What the frames of [`Lowerer::push_instance_frames`] look through an
/// instance at: a member's definition – `name`, reached through the instance
/// `instance` when it is a named one, `I == INSTANCE …` – or a formula the
/// specification writes inline.
#[derive(Debug, Clone)]
pub(crate) enum Member {
    /// A member's definition.
    Op {
        /// The member.
        name: String,
        /// The instance's name, for a named instance.
        instance: Option<String>,
    },
    /// A formula written inline in the specification.
    Inline,
}

/// Where the replacement for one substituted name comes from.
#[derive(Debug, Clone)]
pub(crate) enum SubstSource<'a> {
    /// A surface expression to lower (`WITH v <- e`, or a same-named
    /// nullary definition visible at the instance).
    Expr(&'a Expr),
    /// An already-lowered kernel value (an enclosing instance's
    /// substitution, a `.cfg`-pinned constant, a declared variable).
    Value(KeraRef),
    /// A function definition `f[x \\in S] == e` visible at the instance,
    /// which denotes its function value.
    Fun(String, &'a [Bound], &'a Expr),
    /// An **operator** substituted for a declared operator constant –
    /// `INSTANCE M WITH P <- Q` where the instantiated module declares
    /// `CONSTANT P(_, _)` and `Q` takes arguments. Applied at each use of
    /// `P` inside `M`, as an operator parameter is; never lowered to one
    /// value, because an operator has none.
    Op(OpSubst<'a>),
}

/// An operator substituted for a declared operator constant, with where it
/// was written: its body means what it means there, not in the module it is
/// applied in, which may call another thing by a name the body reads.
#[derive(Debug, Clone)]
pub(crate) struct OpSubst<'a> {
    def: Def<'a>,
    /// The lexical environment at the instance.
    env: Env<'a>,
    /// The instance contexts in force there, outermost first.
    ctx: Vec<Arc<InstanceCtx<'a>>>,
}

/// The instance being looked through while lowering.
///
/// Names inside an instantiated module's definition resolve against *that*
/// module and through *its* substitution, not against the module doing the
/// instantiating.
#[derive(Debug)]
pub(crate) struct InstanceCtx<'a> {
    module: &'a Module,
    subst: HashMap<String, KeraRef>,
    /// The operator substitutions of this instance, by the declared name
    /// they replace (see [`SubstSource::Op`]).
    ops: HashMap<String, OpSubst<'a>>,
    /// Whether the module is read in its own scope: an instance with no
    /// substitution and no parameters, declared by the module itself
    /// ([`Lowerer::lower_extended`]) – how a definition of a module the
    /// root extends is lowered. Under such a context a recursive operator
    /// is called rather than inlined, as it is at the root: its body, lowered
    /// once under the module's own context, means at this use what it means
    /// there, which is not so under a substitution.
    identity: bool,
    /// What the nullary definitions of the module, and of those it extends,
    /// lower to under this context, by their bodies' addresses: what the root's cache
    /// ([`Lowerer::cache`]) is outside of every instance.
    lowered: std::sync::Mutex<HashMap<usize, KeraRef>>,
    /// The hash of what the context is ([`InstanceCtx::same`]), by which the
    /// lowerer finds the context shared by every use of one content
    /// ([`Lowerer::context`]).
    hash: u64,
}

impl InstanceCtx<'_> {
    /// The hash of a context of `module` read as itself when `identity`,
    /// substituting `subst` and `ops`: over the names with the addresses of
    /// their values. Two of one content hash alike, and are told apart by
    /// [`Self::same`].
    fn hash_of(
        module: &Module,
        identity: bool,
        subst: &HashMap<String, KeraRef>,
        ops: &HashMap<String, OpSubst<'_>>,
    ) -> u64 {
        use std::hash::{BuildHasher as _, Hasher as _};
        let mut h = BuildHasher::default().build_hasher();
        h.write_usize(std::ptr::from_ref(module).addr());
        h.write_u8(u8::from(identity));
        let mut entries: Vec<(&str, usize)> = subst
            .iter()
            .map(|(n, v)| (n.as_str(), Arc::as_ptr(v) as usize))
            .collect();
        entries.extend(
            ops.iter()
                .map(|(n, o)| (n.as_str(), std::ptr::from_ref(o.def.body).addr())),
        );
        entries.sort_unstable();
        for (n, at) in entries {
            h.write(n.as_bytes());
            h.write_usize(at);
        }
        h.finish()
    }

    /// Whether this is `other` as a context: the module, its identity, and
    /// every substitution by name and by the node it holds.
    fn same(
        &self,
        module: &Module,
        identity: bool,
        subst: &HashMap<String, KeraRef>,
        ops: &HashMap<String, OpSubst<'_>>,
    ) -> bool {
        std::ptr::eq(self.module, module)
            && self.identity == identity
            && self.subst.len() == subst.len()
            && self.ops.len() == ops.len()
            && subst
                .iter()
                .all(|(n, v)| self.subst.get(n).is_some_and(|w| Arc::ptr_eq(w, v)))
            && ops.iter().all(|(n, o)| {
                self.ops.get(n).is_some_and(|p| {
                    std::ptr::eq(p.def.body, o.def.body) && Arc::ptr_eq(&p.env, &o.env)
                })
            })
    }
}

/// The key that marks a scope as the first of an instanced module: a name
/// not bound from there up is not bound ([`Lowerer::lookup`]), whatever the
/// scopes around the use of the instance bind. In the scope itself, and not
/// an index beside the stack, since an operator argument's lexical
/// environment replaces the stack while its body is lowered. No identifier.
const INSTANCE_BOUNDARY: &str = "!";

/// A recursive operator whose body is to be lowered once
/// ([`Lowerer::recursive_definitions`]): the name its calls carry, its
/// definition, and – reached under a substituting `INSTANCE` – the chain of
/// instance contexts the call was made under, which the body is lowered
/// under. `None` at the root and under a module read in its own scope, where
/// the body means what it means in the module defining it.
pub(crate) struct PendingRec<'a> {
    /// The key: the operator's name, or one per instance context under a
    /// substitution ([`Lowerer::rec_key`]).
    key: String,
    /// The definition.
    def: Def<'a>,
    /// The instance contexts in force at the call, outermost first.
    chain: Option<Vec<Arc<InstanceCtx<'a>>>>,
}

/// What an installed lexical environment put aside until its body is lowered.
struct SavedScopes<'a> {
    scopes: Vec<HashMap<String, Binding<'a>>>,
    /// Each definition the environment overrode, with its previous entry.
    defs: Vec<(String, Option<Def<'a>>)>,
}

/// An instance a `LET` names, and the module the `LET` is written in.
type LetInstance<'a> = (Option<&'a Module>, Instantiation<'a>);

/// What a `LET`'s definitions shadowed – each name's previous binding, in
/// the order they were entered – for [`Lowerer::exit_let`] to restore.
type LetScope<'a> = (
    Vec<(String, Option<Def<'a>>)>,
    Vec<(String, Option<LetInstance<'a>>)>,
);

/// A user operator definition available for inlining.
#[derive(Debug, Clone)]
pub(crate) struct Def<'a> {
    /// Parameter names with their arities. A non-zero arity marks a
    /// *higher-order* parameter: `Op(F(_), x)` takes an operator, not a value,
    /// and the argument has to be bound as an operator to be applied.
    params: Arc<[(String, usize)]>,
    body: &'a Expr,
    /// Whether the lowered form may be cached and shared.
    ///
    /// True for a module-level definition: TLA+ has no dynamic scoping, so a
    /// top-level body can only mention other top-level names, declared
    /// symbols and its own binders – its lowering does not depend on where it
    /// is used. False for a `LET` definition, whose name is scoped and may be
    /// shadowed.
    cacheable: bool,
}

/// Skolemize positive existentials over the **standard infinite sets**.
///
/// `\\E x \\in Nat : P(x)`, in a position the solver is asked to *satisfy*,
/// becomes a fresh constant `c` with `c \\in Nat /\\ P(c)` – Apalache's
/// `QuantRule.skolemExists` for the one domain family that needs it, since
/// the alternative is enumerating an infinite set. A finite set's
/// existential is already served exactly by the arena's candidate
/// instantiation, and skolemizing it would *lose* precision for no gain –
/// with one exception, the powerset below.
///
/// **A positive existential over the powerset of a set that is not a
/// literal** (issue #185): `\\E b \\in SUBSET S : P(b)` becomes `P(S
/// \\cap f)`, `f` a fresh set – every subset of `S` is `S \\cap f` for
/// some `f`, and every `S \\cap f` is a subset of `S`, so the two are the
/// same claim. The witness is a subset **by construction**: no membership
/// conjunct to assert, and every reader of a set – the frame analysis, the
/// encoder's candidate lists – already reads an intersection through its
/// left side. This is Apalache's cherry-pick over `SUBSET` (one free
/// Boolean per member of `S`) in the native set theory, and what it
/// replaces is the `2^|S|` instantiation of `P` (`witness_for` has the
/// boundary).
///
/// **Polarity is soundness here.** An existential under an odd number of
/// negations is a universal claim (`\\A x \\in Nat : ...` is `~\\E x \\in
/// Nat : ~...`), and skolemizing that answers a different question; the
/// walk tracks polarity (`Polarity`) through `Not`, `And`, `Or` and the
/// arms of an `IF`. A negative-position `\\A` over an infinite set becomes,
/// by the same reading, a positive `\\E` and **is** skolemized – after
/// rewriting `~\\A x : P` to `\\E x : ~P` by hand, which keeps one rule.
///
/// **And so is the position.** One witness stands for one choice, so a
/// quantifier is rewritten only where one choice is what it asks for:
///
/// * not under a **universal** binder (a positive `\\A`, a negative `\\E`):
///   `\\A i \\in {1, 2} : \\E k \\in Nat : k = i` needs a `k` per `i`, and
///   one witness for both read it as unsatisfiable;
/// * not in a **term position** – the operand of `=`, a set filter's
///   predicate, a function's body, an `IF`'s condition: `x' = (\\E k \\in
///   Nat : k > 5)` is `x' = TRUE`, and a witness there lets the solver pick
///   `k = 0` for `x' = FALSE`.
///
/// Both are `Polarity::Both`, where nothing is rewritten: the quantifier
/// keeps its enumeration (or its refusal, over an infinite set).
///
/// **The root polarity is the caller's to know.** `Init`, `Next` and the
/// constraint definitions are asserted as they stand – polarity true. An
/// invariant enters the solver **negated**, so its positive-position `\\E`
/// is the query's negative-position `\\E` (a universal claim, never
/// skolemized) and its positive-position `\\A` is the query's existential
/// (skolemized): callers pass `false` for the invariant role. Getting this
/// backwards was the first version of this pass, and it manufactured a
/// counterexample out of `\\E y \\in Nat : x < y` – the witness the model
/// picked made the *invariant* false, which is not what an existential
/// invariant means.
///
/// Walked with an explicit stack: the tree is user input. The rewrite
/// rebuilds only the spine it changed; shared subtrees are reused as they
/// are.
pub fn skolemize_infinite_existentials_at(root: &KeraRef, root_positive: bool) -> KeraRef {
    let counter = std::cell::RefCell::new(0usize);
    skolemize_walk(root, Polarity::of(root_positive), &counter, &Syms::new())
}

/// Where a subformula stands in the formula the solver is asked to satisfy.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Polarity {
    /// Asserted: under an even number of negations, and under no binder
    /// that makes it one instance of many.
    Pos,
    /// Denied: under an odd number of negations.
    Neg,
    /// Neither alone – a term position, or the body of a universal binder.
    /// Nothing below is rewritten.
    Both,
}

impl Polarity {
    fn of(positive: bool) -> Self {
        if positive { Self::Pos } else { Self::Neg }
    }
    fn flip(self) -> Self {
        match self {
            Self::Pos => Self::Neg,
            Self::Neg => Self::Pos,
            Self::Both => Self::Both,
        }
    }
}

/// What marks a skolem witness's name: `x!skolem3` is the witness the
/// skolemizing pass minted for an existential over `x`.
///
/// A witness stands for "some member, **at the step where the quantifier is
/// evaluated**": `\E k \in Nat : x' = x + k` in `Next` picks a `k` at
/// every step. The encoder gives a witness one SMT variable per step for
/// exactly that reason – one rigid constant for the whole unrolling would
/// keep every step to the same `k`, and `0 -> 2 -> 5` under
/// `k \in {2, 3}` (written `\E k \in Nat : (k = 2 \/ k = 3) /\ x' = x + k`)
/// would never be reached, for a false "no counterexample".
pub const SKOLEM_MARK: &str = "!skolem";

/// Whether a free name is a skolem witness (see [`SKOLEM_MARK`]).
#[must_use]
pub fn is_skolem_witness(name: &str) -> bool {
    name.rsplit_once(SKOLEM_MARK)
        .is_some_and(|(_, tail)| !tail.is_empty() && tail.bytes().all(|b| b.is_ascii_digit()))
}

/// Which **symbolic set names** a positive existential may be skolemized
/// over (issue #20, step 4): `\E d \in Data : P(d)` becomes
/// `c \in Data /\ P(c)` – satisfiability-exact, the membership kept as a
/// constraint the set theory reasons about. The caller supplies the names
/// the frame analysis could NOT derive a universe for; everything else
/// keeps the arena's enumeration, which is stronger per witness.
#[derive(Default)]
pub struct Syms {
    /// The names, sorted.
    names: Vec<String>,
}

impl Syms {
    /// The empty set: only the standard infinite sets skolemize (the
    /// pre-step-4 behaviour).
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    /// Build from an iterator of names, any order.
    #[must_use]
    pub fn from_names<I: IntoIterator<Item = String>>(names: I) -> Self {
        let mut names: Vec<String> = names.into_iter().collect();
        names.sort();
        names.dedup();
        Self { names }
    }
    fn contains(&self, n: &str) -> bool {
        self.names.binary_search(&n.to_string()).is_ok()
    }
}

/// [`skolemize_infinite_existentials_at`] with symbolic set names: a
/// positive existential over a **named** set in `syms` skolemizes exactly
/// as one over the infinite sets does.
pub fn skolemize_with_syms_at(root: &KeraRef, root_positive: bool, syms: &Syms) -> KeraRef {
    let counter = std::cell::RefCell::new(0usize);
    skolemize_walk(root, Polarity::of(root_positive), &counter, syms)
}

/// The walk proper, sharing one name counter with everything it spawns.
///
/// One counter per top-level pass is load-bearing: the rewritten body of a
/// skolemized quantifier is itself walked (through the cached form below),
/// and independently-numbered sub-walks would mint the same `%`-fresh or
/// `!skolem` name twice – two witnesses or binders the encoder would then
/// read as one.
fn skolemize_walk(
    root: &KeraRef,
    root_polarity: Polarity,
    counter: &std::cell::RefCell<usize>,
    syms: &Syms,
) -> KeraRef {
    nixie_base::stack_guard!(KeraRef::clone(root));
    /// What a frame still owes.
    pub(crate) enum Frame<'a> {
        /// Visit a term at a polarity.
        Visit(&'a KeraRef, Polarity),
        /// All children visited; rebuild this node from the `n` rewritten
        /// children sitting on the value stack, which must be exactly the
        /// `base` entries the frame recorded plus those `n` – one value per
        /// child, nothing left below disturbed.
        Rebuild(&'a KeraRef, Polarity, usize, usize),
    }

    let mut seen: crate::eval::Map<(*const Kera, Polarity), KeraRef> = crate::eval::Map::default();
    let mut stack: Vec<Frame> = vec![Frame::Visit(root, root_polarity)];
    let mut values: Vec<KeraRef> = Vec::new();

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(t, pol) => {
                // A lowered tree is a shared DAG: the same subterm can sit
                // under many parents. Visiting it once per parent would redo
                // (and re-copy) any rewrite inside it once per occurrence –
                // identical binder names in several nodes, which the
                // binder-uniqueness invariant exists to refuse. One result
                // per (node, polarity), shared by pointer, is both the fix
                // and the cheaper walk.
                if let Some(hit) = seen.get(&(Arc::as_ptr(t), pol)) {
                    values.push(Arc::clone(hit));
                    continue;
                }
                // The rewrite: a positive `\\E x \\in S : P`, or a negative
                // `\\A x \\in S : P` read as `~\\E x \\in S : ~P`, with `S`
                // a domain a witness serves ([`witness_for`]).
                let existential = match (pol, t.as_ref()) {
                    (Polarity::Pos, Kera::Exists { var, set, body }) => {
                        Some((var, set, Arc::clone(body), false))
                    }
                    (Polarity::Neg, Kera::Forall { var, set, body }) => {
                        Some((var, set, Kera::Not(Arc::clone(body)).rc(), true))
                    }
                    _ => None,
                };
                if let Some((var, set, body, negated)) = existential
                    && let Some(witness) = witness_for(var, set, &body, syms)
                {
                    let mut c = counter.borrow_mut();
                    *c += 1;
                    let fresh = Name::from(format!("{var}{SKOLEM_MARK}{}", *c));
                    drop(c);
                    let (member, witnessed) = match witness {
                        // `c \\in S /\\ P(c)`.
                        Witness::Member => (
                            Some(Kera::In(Kera::Var(fresh.clone()).rc(), Arc::clone(set)).rc()),
                            rename_var(&body, var, &fresh),
                        ),
                        // `P(S \\cap f)`: a subset by construction, so
                        // there is no membership to assert.
                        Witness::Subset(base) => {
                            let subset = Kera::SetBin(
                                SetOp::Intersect,
                                Arc::clone(base),
                                Kera::Var(fresh.clone()).rc(),
                            )
                            .rc();
                            (None, subst_term(&body, var, &subset))
                        }
                    };
                    let refreshed = alpha_refresh_binders(&witnessed, counter);
                    let body = skolemize_infinite_existentials_cached(
                        &refreshed, &mut seen, counter, syms,
                    );
                    let inner = match member {
                        Some(member) => Kera::And(vec![member, body]).rc(),
                        None => body,
                    };
                    let out = if negated {
                        Kera::Not(inner).rc()
                    } else {
                        inner
                    };
                    seen.insert((Arc::as_ptr(t), pol), Arc::clone(&out));
                    values.push(out);
                    continue;
                }
                // No rewrite: descend with the polarity each child carries.
                // Nothing below a both-polarity position is rewritten, so
                // the subtree is returned as it is.
                let n = t.as_ref().children().len();
                if n == 0 || pol == Polarity::Both {
                    values.push(Arc::clone(t));
                    continue;
                }
                stack.push(Frame::Rebuild(t, pol, n, values.len()));
                for (child, polarity) in children_with_polarity(t, pol).into_iter().rev() {
                    stack.push(Frame::Visit(child, polarity));
                }
            }
            Frame::Rebuild(t, pol, n, base) => {
                // The stack discipline: every child of this node – whether
                // it was a leaf, a memo hit, a rewrite, or a descent of its
                // own – pushed exactly one value, and nothing below `base`
                // was touched. This is what makes the `split_off` below
                // take exactly this node's children and no more. (The
                // original `Mark` frame asserted the pre-children length
                // *after* the children had pushed – an invariant no
                // non-leaf node can satisfy, so every debug build with a
                // set-valued variable tripped it; found while running the
                // paranoid tests in debug for #44.)
                debug_assert_eq!(
                    values.len(),
                    base + n,
                    "each child must push exactly one value"
                );
                let kids: Vec<KeraRef> = values.split_off(values.len() - n);
                // Preserve sharing: if every child is the *same* `Arc` it was,
                // the node is unchanged and the original is returned – not a
                // structural copy. This is not an optimization: lowering
                // shares one inlined definition across its uses, the
                // binder-uniqueness invariant deduplicates by pointer, and a
                // rebuilt-everything pass would put one binder in two nodes
                // and trip that invariant where the source never did.
                let old_kids = t.as_ref().children();
                let unchanged = old_kids
                    .zip(kids.iter())
                    .all(|(o, k)| std::sync::Arc::ptr_eq(o, k));
                let rebuilt = if unchanged {
                    Arc::clone(t)
                } else {
                    refresh_own_binders(rebuild(t, true, &kids), counter)
                };
                seen.insert((Arc::as_ptr(t), pol), Arc::clone(&rebuilt));
                values.push(rebuilt);
            }
        }
    }
    values.pop().unwrap_or_else(|| Arc::clone(root))
}

/// [`skolemize_infinite_existentials_at`] at positive polarity – the form
/// for formulas asserted as they stand.
pub fn skolemize_infinite_existentials(root: &KeraRef) -> KeraRef {
    skolemize_infinite_existentials_at(root, true)
}

/// The cached recursive form used inside a rewrite: the witnessed body of a
/// skolemized existential is itself walked, at positive polarity – it is
/// asserted where the existential stood (a negative `\\A` was turned into
/// the existential of its negated body first).
fn skolemize_infinite_existentials_cached(
    t: &KeraRef,
    seen: &mut crate::eval::Map<(*const Kera, Polarity), KeraRef>,
    counter: &std::cell::RefCell<usize>,
    syms: &Syms,
) -> KeraRef {
    nixie_base::stack_guard!(KeraRef::clone(t));
    // Cheap outer reuse: a body already rewritten at this polarity is the
    // same term. (The full driver above does its own memoism by identity.)
    if let Some(hit) = seen.get(&(Arc::as_ptr(t), Polarity::Pos)) {
        return Arc::clone(hit);
    }
    let out = skolemize_walk(t, Polarity::Pos, counter, syms);
    seen.insert((Arc::as_ptr(t), Polarity::Pos), Arc::clone(&out));
    out
}

/// Rename every binder in `t` to a globally new name.
///
/// A skolem rewrite copies the quantifier's body – `rename_var` rebuilds
/// the spine – and a lowered tree is a shared DAG: the same subterm can sit
/// under the copy *and* elsewhere in the original. Both copies would carry
/// the same binder names, and the binder-uniqueness invariant (rightly)
/// refuses the result. Refreshing every binder in the copied side, once,
/// with names from the pass's shared counter (`<old>%<n>`, a spelling the
/// lowerer never mints) keeps the copy's meaning and the invariant.
///
/// This is a true α-renaming – binder *fields* and their occurrences move
/// together – which [`rename_var`] alone is not: it substitutes free
/// occurrences and leaves binder fields verbatim, so using it here would
/// detach occurrences from their binders and keep the collision it was
/// meant to remove.
fn alpha_refresh_binders(t: &KeraRef, counter: &std::cell::RefCell<usize>) -> KeraRef {
    let mut binders: Vec<Name> = Vec::new();
    let mut visited: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack: Vec<&KeraRef> = vec![t];
    while let Some(x) = stack.pop() {
        if !visited.insert(Arc::as_ptr(x)) {
            continue;
        }
        for b in x.as_ref().binders() {
            binders.push(b.clone());
        }
        for c in x.as_ref().children() {
            stack.push(c);
        }
    }
    let mut renames: HashMap<Name, Name> = HashMap::default();
    for b in binders {
        let fresh = {
            let mut c = counter.borrow_mut();
            *c += 1;
            Name::from(format!("{b}%{}", *c))
        };
        renames.insert(b, fresh);
    }
    alpha_rename(t, &renames)
}

/// Refresh the binders *of this node itself* (not its descendants'), for a
/// node the walk rebuilt because a child changed.
///
/// The unchanged-children shortcut above returns the original pointer, so a
/// shared subterm stays shared. A rebuilt one is a *copy* that may coexist
/// with the original at another position (a definition inlined at two
/// polarities) – and the copy carries the node's binder. Renaming it, with
/// occurrences confined to this node, restores global uniqueness.
fn refresh_own_binders(t: KeraRef, counter: &std::cell::RefCell<usize>) -> KeraRef {
    let own: Vec<Name> = t.as_ref().binders().iter().map(|b| (*b).clone()).collect();
    if own.is_empty() {
        return t;
    }
    let mut renames: HashMap<Name, Name> = HashMap::default();
    for b in own {
        let fresh = {
            let mut c = counter.borrow_mut();
            *c += 1;
            Name::from(format!("{b}%{}", *c))
        };
        renames.insert(b, fresh);
    }
    alpha_rename(&t, &renames)
}

/// α-rename `t`: map binder fields *and* variable occurrences through
/// `renames`, preserving sharing.
///
/// A lowered term's binder names are globally unique, so a flat map is
/// capture-free by construction: no occurrence of a mapped name can be
/// under a *different* binder of the same spelling. The walk is explicit
/// (user-controlled depth), memoised by pointer (a shared DAG stays
/// shared), and returns the *original* `Arc` for any subtree with nothing to
/// rename – so unchanged parts keep their identity with the source tree,
/// which is what the binder-uniqueness invariant and the encoder's term
/// interning both rely on.
fn alpha_rename(t: &KeraRef, renames: &HashMap<Name, Name>) -> KeraRef {
    if renames.is_empty() {
        return Arc::clone(t);
    }
    pub(crate) enum Frame<'a> {
        Visit(&'a KeraRef),
        Rebuild(&'a KeraRef, usize),
    }
    let mut memo: crate::eval::Map<*const Kera, KeraRef> = crate::eval::Map::default();
    let mut stack: Vec<Frame> = vec![Frame::Visit(t)];
    let mut values: Vec<KeraRef> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(x) => {
                if let Some(hit) = memo.get(&Arc::as_ptr(x)) {
                    values.push(Arc::clone(hit));
                    continue;
                }
                if let Kera::Var(n) = x.as_ref()
                    && let Some(to) = renames.get(n)
                {
                    let out = Kera::Var(to.clone()).rc();
                    memo.insert(Arc::as_ptr(x), Arc::clone(&out));
                    values.push(out);
                    continue;
                }
                let n = x.as_ref().children().len();
                if n == 0 {
                    values.push(Arc::clone(x));
                    continue;
                }
                stack.push(Frame::Rebuild(x, n));
                for c in x.as_ref().children().rev() {
                    stack.push(Frame::Visit(c));
                }
            }
            Frame::Rebuild(x, n) => {
                let kids: Vec<KeraRef> = values.split_off(values.len() - n);
                let old_kids = x.as_ref().children();
                let binders_renamed = x.as_ref().binders().iter().any(|b| renames.contains_key(b));
                let out = if !binders_renamed
                    && old_kids.zip(kids.iter()).all(|(o, k)| Arc::ptr_eq(o, k))
                {
                    Arc::clone(x)
                } else {
                    rebuild_renamed(x, &kids, renames)
                };
                memo.insert(Arc::as_ptr(x), Arc::clone(&out));
                values.push(out);
            }
        }
    }
    values.pop().unwrap_or_else(|| Arc::clone(t))
}

/// Rename every occurrence of `from` in `t` to `to`.
///
/// The skolem rewrite's body substitution: `\E y \\in S : P(y)` becomes
/// `c \\in S /\\ P(c)`, and `P(y)` still speaks of `y` until this runs.
/// Walked with an explicit stack; the spine rebuild reuses [`rebuild`], so
/// one shape serves both passes.
fn rename_var(t: &KeraRef, from: &Name, to: &Name) -> KeraRef {
    pub(crate) enum Frame<'a> {
        Visit(&'a KeraRef),
        Rebuild(&'a KeraRef, usize),
    }
    // Memoised by pointer, and returning the *original* `Arc` wherever
    // nothing below changed: a lowered term is a shared DAG, and a rewrite
    // that copied per occurrence would put one binder name in several
    // nodes – the exact shape the binder-uniqueness invariant refuses.
    // Keeping the copy shared keeps the (unique) names unique.
    let mut memo: crate::eval::Map<*const Kera, KeraRef> = crate::eval::Map::default();
    let mut stack = vec![Frame::Visit(t)];
    let mut values: Vec<KeraRef> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(x) => {
                if let Some(hit) = memo.get(&Arc::as_ptr(x)) {
                    values.push(Arc::clone(hit));
                    continue;
                }
                if matches!(x.as_ref(), Kera::Var(n) if n == from) {
                    values.push(Kera::Var(to.clone()).rc());
                    continue;
                }
                let n = x.as_ref().children().len();
                if n == 0 {
                    values.push(Arc::clone(x));
                    continue;
                }
                stack.push(Frame::Rebuild(x, n));
                for c in x.as_ref().children().rev() {
                    stack.push(Frame::Visit(c));
                }
            }
            Frame::Rebuild(x, n) => {
                let kids: Vec<KeraRef> = values.split_off(values.len() - n);
                let old_kids = x.as_ref().children();
                let rebuilt = if old_kids.zip(kids.iter()).all(|(o, k)| Arc::ptr_eq(o, k)) {
                    Arc::clone(x)
                } else {
                    rebuild(x, true, &kids)
                };
                memo.insert(Arc::as_ptr(x), Arc::clone(&rebuilt));
                values.push(rebuilt);
            }
        }
    }
    values.pop().unwrap_or_else(|| Arc::clone(t))
}

/// [`rebuild`] with the node's binder fields mapped through `renames`.
///
/// Only the binder-carrying kinds differ; everything else is [`rebuild`]
/// exactly. Binder fields and their occurrences are renamed *together* by
/// the caller ([`alpha_rename`]) – renaming one without the other is how a
/// bound occurrence becomes a free variable wearing the wrong name.
fn rebuild_renamed(t: &KeraRef, kids: &[KeraRef], renames: &HashMap<Name, Name>) -> KeraRef {
    let k = |i: usize| Arc::clone(&kids[i]);
    let mv = |n: &Name| renames.get(n).cloned().unwrap_or_else(|| n.clone());
    match t.as_ref() {
        Kera::Forall { var, .. } => Kera::Forall {
            var: mv(var),
            set: k(0),
            body: k(1),
        }
        .rc(),
        Kera::Exists { var, .. } => Kera::Exists {
            var: mv(var),
            set: k(0),
            body: k(1),
        }
        .rc(),
        Kera::Choose { var, .. } => Kera::Choose {
            var: mv(var),
            set: k(0),
            body: k(1),
        }
        .rc(),
        Kera::ChooseUnbounded { var, .. } => Kera::ChooseUnbounded {
            var: mv(var),
            body: k(0),
        }
        .rc(),
        Kera::RecFun(it) => {
            let crate::kera::RecFun { name, var, .. } = &**it;
            Kera::RecFun(Box::new(crate::kera::RecFun {
                name: mv(name),
                var: mv(var),
                set: k(0),
                body: k(1),
            }))
            .rc()
        }
        Kera::FunDef { var, .. } => Kera::FunDef {
            var: mv(var),
            set: k(0),
            body: k(1),
        }
        .rc(),
        Kera::Filter { var, .. } => Kera::Filter {
            var: mv(var),
            set: k(0),
            pred: k(1),
        }
        .rc(),
        Kera::Map { var, .. } => Kera::Map {
            var: mv(var),
            set: k(0),
            expr: k(1),
        }
        .rc(),
        Kera::Let { var, .. } => Kera::Let {
            var: mv(var),
            value: k(0),
            body: k(1),
        }
        .rc(),
        Kera::Fold(it) => {
            let crate::kera::Fold {
                over, acc, elem, ..
            } = &**it;
            let (base, collection, body) = (k(0), k(1), k(2));
            Kera::Fold(Box::new(crate::kera::Fold {
                over: *over,
                acc: mv(acc),
                elem: mv(elem),
                base,
                collection,
                body,
            }))
            .rc()
        }
        _ => rebuild(t, true, kids),
    }
}

/// Substitute every occurrence of the free variable `from` in `t` by `to`.
///
/// The frame-analysis instantiation step: an assignment collected under an
/// existential binder is written per candidate of the binder's domain, and
/// this writes the candidate in. Capture-free for the same reason
/// the α-rename pass is – lowering's binder names are globally unique, so no
/// occurrence of `from` can be under a binder that shadows it.
///
/// Memoised by pointer and unchanged-preserving, so the shared-DAG shape of
/// a lowered term survives instantiation.
pub fn subst_term(t: &KeraRef, from: &Name, to: &KeraRef) -> KeraRef {
    pub(crate) enum Frame<'a> {
        Visit(&'a KeraRef),
        Rebuild(&'a KeraRef, usize),
    }
    let mut memo: crate::eval::Map<*const Kera, KeraRef> = crate::eval::Map::default();
    let mut stack: Vec<Frame> = vec![Frame::Visit(t)];
    let mut values: Vec<KeraRef> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(x) => {
                if let Some(hit) = memo.get(&Arc::as_ptr(x)) {
                    values.push(Arc::clone(hit));
                    continue;
                }
                if matches!(x.as_ref(), Kera::Var(n) if n == from) {
                    values.push(Arc::clone(to));
                    continue;
                }
                let n = x.as_ref().children().len();
                if n == 0 {
                    values.push(Arc::clone(x));
                    continue;
                }
                stack.push(Frame::Rebuild(x, n));
                for c in x.as_ref().children().rev() {
                    stack.push(Frame::Visit(c));
                }
            }
            Frame::Rebuild(x, n) => {
                let kids: Vec<KeraRef> = values.split_off(values.len() - n);
                let old_kids = x.as_ref().children();
                let out = if old_kids.zip(kids.iter()).all(|(o, k)| Arc::ptr_eq(o, k)) {
                    Arc::clone(x)
                } else {
                    rebuild(x, true, &kids)
                };
                memo.insert(Arc::as_ptr(x), Arc::clone(&out));
                values.push(out);
            }
        }
    }
    values.pop().unwrap_or_else(|| Arc::clone(t))
}

/// Remove every prime: `x'` reads `x`. The reading of an initial predicate
/// that has primes (`Slicer5.tla`): it names the initial state throughout,
/// as Apalache's `InitPrimed` pass makes it. `UNCHANGED v` lowers to
/// `v' = v`, which becomes `v = v` – true, which is what `UNCHANGED` in
/// `Init` says. Memoised by pointer and unchanged-preserving, like
/// [`subst_term`].
#[must_use]
pub fn strip_primes(t: &KeraRef) -> KeraRef {
    pub(crate) enum Frame<'a> {
        Visit(&'a KeraRef),
        Rebuild(&'a KeraRef, usize),
    }
    let mut memo: crate::eval::Map<*const Kera, KeraRef> = crate::eval::Map::default();
    let mut stack: Vec<Frame> = vec![Frame::Visit(t)];
    let mut values: Vec<KeraRef> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(x) => {
                if let Some(hit) = memo.get(&Arc::as_ptr(x)) {
                    values.push(Arc::clone(hit));
                    continue;
                }
                if let Kera::Prime(inner) = x.as_ref() {
                    stack.push(Frame::Visit(inner));
                    continue;
                }
                let n = x.as_ref().children().len();
                if n == 0 {
                    values.push(Arc::clone(x));
                    continue;
                }
                stack.push(Frame::Rebuild(x, n));
                for c in x.as_ref().children().rev() {
                    stack.push(Frame::Visit(c));
                }
            }
            Frame::Rebuild(x, n) => {
                let kids: Vec<KeraRef> = values.split_off(values.len() - n);
                let old_kids = x.as_ref().children();
                let out = if old_kids.zip(kids.iter()).all(|(o, k)| Arc::ptr_eq(o, k)) {
                    Arc::clone(x)
                } else {
                    rebuild(x, true, &kids)
                };
                memo.insert(Arc::as_ptr(x), Arc::clone(&out));
                values.push(out);
            }
        }
    }
    values.pop().unwrap_or_else(|| Arc::clone(t))
}

/// Pin the **current** state of an action to given terms (issue #47).
///
/// Every unprimed free variable named in `values` is replaced by its term,
/// and a primed subterm is left exactly as it is: the next state stays free,
/// which is what lets the result ask "is there a next state satisfying
/// this?" of the solver once the current one is fixed. The same binder
/// discipline as [`subst_term`]. Memoised by pointer and unchanged-preserving.
#[must_use]
pub fn pin_unprimed<S>(t: &KeraRef, values: &std::collections::HashMap<Name, KeraRef, S>) -> KeraRef
where
    S: std::hash::BuildHasher,
{
    pub(crate) enum Frame<'a> {
        Visit(&'a KeraRef),
        Rebuild(&'a KeraRef, usize),
    }
    let mut memo: crate::eval::Map<*const Kera, KeraRef> = crate::eval::Map::default();
    let mut stack: Vec<Frame> = vec![Frame::Visit(t)];
    let mut out: Vec<KeraRef> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Visit(x) => {
                if let Some(hit) = memo.get(&Arc::as_ptr(x)) {
                    out.push(Arc::clone(hit));
                    continue;
                }
                // The next state is not being pinned: a primed subterm is
                // returned as it stands, primes and all.
                if matches!(x.as_ref(), Kera::Prime(_)) {
                    out.push(Arc::clone(x));
                    continue;
                }
                if let Kera::Var(n) = x.as_ref()
                    && let Some(to) = values.get(n)
                {
                    out.push(Arc::clone(to));
                    continue;
                }
                let n = x.as_ref().children().len();
                if n == 0 {
                    out.push(Arc::clone(x));
                    continue;
                }
                stack.push(Frame::Rebuild(x, n));
                for c in x.as_ref().children().rev() {
                    stack.push(Frame::Visit(c));
                }
            }
            Frame::Rebuild(x, n) => {
                let kids: Vec<KeraRef> = out.split_off(out.len() - n);
                let old_kids = x.as_ref().children();
                let rebuilt = if old_kids.zip(kids.iter()).all(|(o, k)| Arc::ptr_eq(o, k)) {
                    Arc::clone(x)
                } else {
                    rebuild(x, true, &kids)
                };
                memo.insert(Arc::as_ptr(x), Arc::clone(&rebuilt));
                out.push(rebuilt);
            }
        }
    }
    out.pop().unwrap_or_else(|| Arc::clone(t))
}

/// Which `Variants` operator an application is, when it looks like one.
enum VariantCall {
    /// `Variant("Tag", v)`.
    Variant,
    /// `VariantTag(v)`.
    Tag,
    /// `VariantGetUnsafe("Tag", v)`.
    GetUnsafe,
    /// `VariantGetOrElse("Tag", v, e)`.
    GetOrElse,
    /// `VariantFilter("Tag", S)`.
    Filter,
}

/// The `Variants` operator an application names, when the arity matches and
/// the tag argument is a **string literal** – the shape the typed operators
/// require. `None` otherwise, and a local definition of the same name keeps
/// its own meaning (the `folds_here` rule).
fn variant_kind(name: &str, args: &[Expr]) -> Option<VariantCall> {
    let tag_is_literal = |args: &[Expr]| {
        args.first().is_some_and(|a| {
            matches!(&a.kind, ExprKind::Str(_))
                || matches!(&a.kind, ExprKind::Paren(inner) if matches!(inner.kind, ExprKind::Str(_)))
        })
    };
    match (name, args.len()) {
        ("Variant", 2) if tag_is_literal(args) => Some(VariantCall::Variant),
        ("VariantTag", 1) => Some(VariantCall::Tag),
        ("VariantGetUnsafe", 2) if tag_is_literal(args) => Some(VariantCall::GetUnsafe),
        ("VariantGetOrElse", 3) if tag_is_literal(args) => Some(VariantCall::GetOrElse),
        ("VariantFilter", 2) if tag_is_literal(args) => Some(VariantCall::Filter),
        _ => None,
    }
}

/// Whether a definition's body has a **polymorphic** type: one with a type
/// variable that no name of the body fixes, as `{}` (`Set(a)`), `<<>>`,
/// a variant constructor (`Tag(a) | b`), `EmptyBag` and an unbounded
/// `CHOOSE` do. A nullary definition whose lowered form is shared between
/// its uses is typed once, and the variable would be resolved at the first
/// use and clash at the next: `Empty == {}` used as `Set(Int)` and as
/// `Set(Str)` was a type error, and `Option.tla`'s `None` – `Variant("None",
/// UNIT)` – refused every `OptionMap` used at two types. Such a body is
/// not shared; it is lowered afresh at each use, as Apalache's inlining
/// does, and each use gets its own variable.
fn polymorphic_body(body: &Expr) -> bool {
    let mut stack = vec![body];
    while let Some(e) = stack.pop() {
        match &e.kind {
            nixie_tla_syntax::ExprKind::SetEnum(items) if items.is_empty() => return true,
            nixie_tla_syntax::ExprKind::Tuple(items) if items.is_empty() => return true,
            nixie_tla_syntax::ExprKind::Choose { domain: None, .. } => return true,
            nixie_tla_syntax::ExprKind::Apply { head, args } => {
                if let Some(name) = head.base().map(|id| id.name.as_str())
                    && matches!(
                        name,
                        "Variant"
                            | "VariantTag"
                            | "VariantFilter"
                            | "VariantGetUnsafe"
                            | "VariantGetOrElse"
                            | "EmptyBag"
                            | "Gen"
                            | "Guess"
                            | "__ApalacheSeqCapacity"
                    )
                {
                    return true;
                }
                stack.extend(args.iter());
            }
            nixie_tla_syntax::ExprKind::Name(q)
                if q.base()
                    .is_some_and(|n| n.name == "EmptyBag" || n.name == "UNIT") =>
            {
                return true;
            }
            nixie_tla_syntax::ExprKind::Let { defs, body } => {
                // A `LET`'s definitions are not subexpressions; a polymorphic
                // one inlined into the body is the body's polymorphism.
                for d in defs {
                    if let nixie_tla_syntax::UnitKind::OpDef { body, .. } = &d.kind {
                        stack.push(body);
                    }
                }
                stack.push(body);
            }
            _ => stack.extend(e.subexprs()),
        }
    }
    false
}

/// How a skolemized existential's bound variable is witnessed.
enum Witness<'a> {
    /// A fresh name `c`, constrained by `c \\in S`.
    Member,
    /// `base \\cap f` for a fresh set `f`: the binder ranged over `SUBSET
    /// base`, and this is a subset of it by construction.
    Subset(&'a KeraRef),
}

/// The witness an existential `\\E var \\in set : body` is skolemized with
/// at a position where it may be, or `None` when it keeps its enumeration.
///
/// * The standard infinite sets always (enumerating them is impossible),
///   and a **named symbolic set** the caller marked (issue #20 step 4 – a
///   set the frame analysis could not derive a universe for, whose
///   enumeration the arena would decline): a constrained name.
/// * `SUBSET base` (issue #185): the intersection of `base` with a fresh
///   set, where `base` **names something** – a set variable, a symbolic
///   constant, a binder: its enumeration is over the subsets of a candidate
///   universe, each member's presence the solver's to decide, at every
///   step. A **closed** base (`SUBSET (1..5)`) keeps its enumeration: its
///   subsets are literals, the body folds over each when it is encoded,
///   and that is the stronger form per witness – `Invariants.tla`, whose
///   `Init` picks `S \\in SUBSET (1..5)`, takes 2.3 times as long at
///   length 10 with a witness as with its sixteen literal sets. Not over a
///   standard infinite `base` either – `Int \\cap f` has no encoding, where
///   `x \\in SUBSET Int` has one – and not when the body primes the bound
///   variable: `b'` is `b`, and the prime of `base \\cap f` would read
///   `base` in the next state.
///
/// Everything else keeps its enumeration, which is stronger per witness.
fn witness_for<'a>(
    var: &Name,
    set: &'a KeraRef,
    body: &KeraRef,
    syms: &Syms,
) -> Option<Witness<'a>> {
    if let Kera::Powerset(base) = set.as_ref() {
        let infinite = infinite_set_of(base).is_some()
            || matches!(base.as_ref(), Kera::SetBin(_, x, y)
                if infinite_set_of(x).is_some() || infinite_set_of(y).is_some());
        return (!infinite && names_something(base) && !primes_var(body, var))
            .then_some(Witness::Subset(base));
    }
    if infinite_set_of(set).is_some() {
        return Some(Witness::Member);
    }
    let member = match set.as_ref() {
        Kera::Var(n) => syms.contains(n.as_str()),
        // A set operation over a standard infinite set – `Nat \ {0}`, the
        // idiom `FoldExcept.tla` bounds a delay with. It cannot be
        // enumerated any more than `Nat` can, and the witness's membership
        // `c \in Nat \ {0}` is encoded structurally, as any membership in
        // that shape is. Left to the enumeration, `\E delta \in Nat \
        // {0}` declined as "`Nat` used as a value".
        Kera::SetBin(_, x, y) => infinite_set_of(x).is_some() || infinite_set_of(y).is_some(),
        _ => false,
    };
    member.then_some(Witness::Member)
}

/// Whether `t` mentions a free name – a variable, a constant, a nullary
/// operator the lowerer left standing – so that its value is not a literal
/// of the specification's text. A binder's own variable counts: the term
/// is read once per instance. Walked with an explicit stack,
/// pointer-deduplicated.
fn names_something(t: &KeraRef) -> bool {
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack: Vec<&KeraRef> = vec![t];
    while let Some(x) = stack.pop() {
        if !seen.insert(Arc::as_ptr(x)) {
            continue;
        }
        match x.as_ref() {
            Kera::Var(_) | Kera::Prime(_) => return true,
            Kera::Opaque(_, args) if args.is_empty() => return true,
            other => stack.extend(other.children()),
        }
    }
    false
}

/// Whether `t` reads the variable `var` under a prime. Walked with an
/// explicit stack, pointer-deduplicated per priming context.
fn primes_var(t: &KeraRef, var: &Name) -> bool {
    let mut seen: crate::eval::Set<(*const Kera, bool)> = crate::eval::Set::default();
    let mut stack: Vec<(&KeraRef, bool)> = vec![(t, false)];
    while let Some((x, primed)) = stack.pop() {
        if !seen.insert((Arc::as_ptr(x), primed)) {
            continue;
        }
        match x.as_ref() {
            Kera::Var(n) if primed && n == var => return true,
            Kera::Prime(inner) => stack.push((inner, true)),
            other => stack.extend(other.children().map(|c| (c, primed))),
        }
    }
    false
}

/// The standard infinite sets, as membership domains a skolem can be
/// constrained by. `Real` is excluded: the front end has no reals.
fn infinite_set_of(set: &KeraRef) -> Option<&'static str> {
    let name = match set.as_ref() {
        Kera::Var(n) => n.as_str(),
        Kera::Opaque(n, args) if args.is_empty() => n.as_str(),
        _ => return None,
    };
    match name {
        "Nat" | "Int" | "STRING" | "BOOLEAN" => Some(match name {
            "Nat" => "Nat",
            "Int" => "Int",
            "STRING" => "STRING",
            _ => "BOOLEAN",
        }),
        _ => None,
    }
}

/// Each child of `t` with the polarity it inherits at `pol`, which is
/// [`Polarity::Pos`] or [`Polarity::Neg`]: a both-polarity node is not
/// descended into.
///
/// Only the connectives pass a polarity on. Every other node is a term over
/// its children – `=`, `\\in`, a set constructor, an application – and a
/// formula below one is read at both truth values.
fn children_with_polarity(t: &KeraRef, pol: Polarity) -> Vec<(&KeraRef, Polarity)> {
    let kids = t.as_ref().children();
    match t.as_ref() {
        // `Not` flips. The kernel spells `a => b` as `~a \/ b`, so this is
        // also what reads an implication's antecedent at the opposite
        // polarity – once: the `Or` arm that flipped a `Not`-headed
        // disjunct as well flipped it back, and `(\E k \in Nat : k > 5) =>
        // x = 1` was skolemized as if its antecedent were asserted.
        Kera::Not(_) => kids.into_iter().map(|k| (k, pol.flip())).collect(),
        Kera::And(_) | Kera::Or(_) => kids.into_iter().map(|k| (k, pol)).collect(),
        // An `Ite` condition holds at *both* polarities: never rewritten,
        // never trusted. The arms inherit the position's polarity.
        Kera::Ite(c, a, b) => vec![(c, Polarity::Both), (a, pol), (b, pol)],
        // A quantifier that was not rewritten is instantiated per candidate
        // of its domain. Where that is a disjunction – a positive `\E`, a
        // negative `\A` – one witness below serves whichever disjunct holds,
        // and the body keeps the polarity. Where it is a conjunction, each
        // instance needs its own witness, which one name is not.
        Kera::Exists { set, body, .. } => {
            let inner = if pol == Polarity::Pos {
                pol
            } else {
                Polarity::Both
            };
            vec![(set, Polarity::Both), (body, inner)]
        }
        Kera::Forall { set, body, .. } => {
            let inner = if pol == Polarity::Neg {
                pol
            } else {
                Polarity::Both
            };
            vec![(set, Polarity::Both), (body, inner)]
        }
        _ => kids.into_iter().map(|k| (k, Polarity::Both)).collect(),
    }
}

/// Rebuild `t` from rewritten children, preserving the node's meaning.
pub(crate) fn rebuild(t: &KeraRef, _pos: bool, kids: &[KeraRef]) -> KeraRef {
    let k = |i: usize| Arc::clone(&kids[i]);
    let rebuilt = match t.as_ref() {
        Kera::Prime(_) => Kera::Prime(k(0)),
        Kera::Not(_) => Kera::Not(k(0)),
        Kera::Powerset(_) => Kera::Powerset(k(0)),
        Kera::BigUnion(_) => Kera::BigUnion(k(0)),
        Kera::Domain(_) => Kera::Domain(k(0)),
        Kera::Neg(_) => Kera::Neg(k(0)),
        Kera::And(_) => Kera::And(kids.to_vec()),
        Kera::Or(_) => Kera::Or(kids.to_vec()),
        Kera::SetEnum(_) => Kera::SetEnum(kids.to_vec()),
        Kera::Tuple(_) => Kera::Tuple(kids.to_vec()),
        Kera::Times(_) => Kera::Times(kids.to_vec()),
        Kera::Ite(_, _, _) => Kera::Ite(k(0), k(1), k(2)),
        Kera::Forall { var, .. } => Kera::Forall {
            var: var.clone(),
            set: k(0),
            body: k(1),
        },
        Kera::Exists { var, .. } => Kera::Exists {
            var: var.clone(),
            set: k(0),
            body: k(1),
        },
        Kera::Choose { var, .. } => Kera::Choose {
            var: var.clone(),
            set: k(0),
            body: k(1),
        },
        Kera::ChooseUnbounded { var, .. } => Kera::ChooseUnbounded {
            var: var.clone(),
            body: k(0),
        },
        Kera::RecFun(it) => {
            let crate::kera::RecFun { name, var, .. } = &**it;
            Kera::RecFun(Box::new(crate::kera::RecFun {
                name: name.clone(),
                var: var.clone(),
                set: k(0),
                body: k(1),
            }))
        }
        Kera::FunDef { var, .. } => Kera::FunDef {
            var: var.clone(),
            set: k(0),
            body: k(1),
        },
        Kera::Filter { var, .. } => Kera::Filter {
            var: var.clone(),
            set: k(0),
            pred: k(1),
        },
        Kera::Map { var, .. } => Kera::Map {
            var: var.clone(),
            set: k(0),
            expr: k(1),
        },
        Kera::Variant { tag, .. } => Kera::Variant {
            tag: tag.clone(),
            value: k(0),
        },
        Kera::VariantTag(_) => Kera::VariantTag(k(0)),
        Kera::VariantGet { tag, or_else, .. } => {
            // Two children with an `or_else`, one without: the child order
            // is [`Kera::children`]'s – `value` then `or_else`.
            Kera::VariantGet {
                tag: tag.clone(),
                value: k(0),
                or_else: or_else.as_ref().map(|_| k(1)),
            }
        }
        Kera::VariantFilter { tag, .. } => Kera::VariantFilter {
            tag: tag.clone(),
            set: k(0),
        },
        Kera::Eq(_, _) => Kera::Eq(k(0), k(1)),
        Kera::In(_, _) => Kera::In(k(0), k(1)),
        Kera::SetBin(op, _, _) => Kera::SetBin(*op, k(0), k(1)),
        Kera::Range(_, _) => Kera::Range(k(0), k(1)),
        Kera::FunApp(_, _) => Kera::FunApp(k(0), k(1)),
        Kera::Arith(op, _, _) => Kera::Arith(*op, k(0), k(1)),
        Kera::Cmp(op, _, _) => Kera::Cmp(*op, k(0), k(1)),
        Kera::Except { .. } => Kera::Except {
            fun: k(0),
            index: k(1),
            value: k(2),
        },
        Kera::FunSet { .. } => Kera::FunSet {
            set: k(0),
            cod: k(1),
        },
        Kera::Record(fs) => Kera::Record(
            fs.iter()
                .zip(kids.iter())
                .map(|((n, _), v)| (n.clone(), Arc::clone(v)))
                .collect(),
        ),
        Kera::RecordSet(fs) => Kera::RecordSet(
            fs.iter()
                .zip(kids.iter())
                .map(|((n, _), v)| (n.clone(), Arc::clone(v)))
                .collect(),
        ),
        Kera::Fold(it) => {
            let crate::kera::Fold {
                over, acc, elem, ..
            } = &**it;
            let (base, collection, body) = (k(0), k(1), k(2));
            Kera::Fold(Box::new(crate::kera::Fold {
                over: *over,
                acc: acc.clone(),
                elem: elem.clone(),
                base,
                collection,
                body,
            }))
        }
        Kera::Opaque(n, _) => Kera::Opaque(n.clone(), kids.to_vec().into()),
        Kera::RecCall { name, .. } => Kera::RecCall {
            name: name.clone(),
            args: kids.to_vec().into(),
        },
        Kera::Enabled(_) => Kera::Enabled(k(0)),
        Kera::Value(v) => Kera::Value(v.clone()),
        Kera::Memo { vars, node, .. } => Kera::Memo {
            vars: Arc::clone(vars),
            body: k(0),
            node: *node,
        },
        Kera::Let { var, .. } => Kera::Let {
            var: var.clone(),
            value: k(0),
            body: k(1),
        },
        // Literals and names have no children; the visitor never rebuilds them.
        Kera::Var(_) | Kera::Int(_) | Kera::Str(_) | Kera::Bool(_) => {
            return Arc::clone(t);
        }
    };
    rebuilt.rc()
}

/// Whether every binder in a lowered tree is unique.
///
/// Lowering's invariant: each binder gets a fresh name, so substitution is
/// capture-free and inference can key bound variables by name alone. A
/// repeated binder breaks both silently – two independent variables read as
/// one – which is exactly how `EmptyBag`'s fixed `bag_e#0` made every bag in
/// a specification share one element type. Checked over the whole tree with
/// an explicit stack and pointer deduplication (a lowered term is a shared
/// DAG).
///
/// Public so the checker and the corpus harness can assert it too.
pub fn binder_uniqueness(root: &KeraRef) -> core::result::Result<(), String> {
    let mut seen: crate::eval::Set<String> = crate::eval::Set::default();
    let mut visited: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack: Vec<&KeraRef> = vec![root];
    while let Some(t) = stack.pop() {
        if !visited.insert(std::sync::Arc::as_ptr(t)) {
            continue;
        }
        for name in t.as_ref().binders() {
            if !seen.insert(name.as_str().to_string()) {
                return Err(format!(
                    "the binder `{name}` occurs more than once: two independent variables \
                     would read as one in inference, substitution and encoding"
                ));
            }
        }
        stack.extend(t.as_ref().children());
    }
    Ok(())
}

/// Why a configuration replacement could not be applied.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ReplaceError {
    /// The right-hand side names nothing this lowerer has.
    #[error("`{0}` is not defined in this specification")]
    NoSuchDefinition(String),
    /// The two definitions take different numbers of parameters.
    #[error("`{name}` takes {wanted} parameter(s) but `{with}` takes {found}")]
    ArityMismatch {
        /// The name being replaced.
        name: String,
        /// Its arity.
        wanted: usize,
        /// The replacement.
        with: String,
        /// The replacement's arity.
        found: usize,
    },
}

/// What a name is bound to while lowering.
#[derive(Debug, Clone)]
pub(crate) enum Binding<'a> {
    /// A built-in operator symbol passed as an argument – `FooBar(7, +)`.
    /// No surface body exists to inline, so the application site lowers
    /// `Op(a, b)` through the ordinary operator table under a two-name
    /// scope: the exact meaning of the symbol, with none of the guessing a
    /// synthesized body would invite.
    BuiltinOp(&'static str),
    /// An inlined value: an operator parameter, a `LET` definition, or a
    /// component of a destructured tuple pattern.
    Value(KeraRef),
    /// A renamed bound variable.
    Bound(Name),
    /// An operator passed as an argument – a named definition or a `LAMBDA`.
    /// Bound rather than lowered, because an operator has no value until it is
    /// applied.
    Op {
        /// Its parameters, with arities.
        params: Arc<[(String, usize)]>,
        /// Its body.
        body: &'a Expr,
        /// The **lexical environment** of the body: the scope frames in
        /// force where the operator was defined – a `LET` definition's or a
        /// `LAMBDA`'s – which are installed when the body is lowered at a
        /// use site, in place of the use site's own scopes. `None` for a
        /// top-level definition, whose body can only name top-level things.
        ///
        /// Without it a free name of the body was resolved in the *caller's*
        /// scope: `OptionFunApp(__f, __o) == LET __app(__x) == __f[__x] IN
        /// OptionMap(__app, __o)` gave `__f` OptionMap's own parameter
        /// `__f(_)` – "`__f` takes 1 argument(s) but was given 0" – where it
        /// names the function. TLA+ has no dynamic scoping, and the
        /// capture is what makes the lowerer agree.
        env: Option<Env<'a>>,
    },
}

/// A captured environment: the lexical one of an operator body (see
/// [`Binding::Op::env`]) – the scope frames, and the `LET`-installed
/// definitions visible where it was written, which a free nullary name of
/// the body resolves through.
#[derive(Debug)]
pub(crate) struct EnvData<'a> {
    /// The scope frames in force.
    pub scopes: Vec<HashMap<String, Binding<'a>>>,
    /// The definitions `LET`s in force had installed, by name.
    pub defs: HashMap<String, Def<'a>>,
}

/// A captured environment, shared by every use of the operator it belongs to.
pub(crate) type Env<'a> = Arc<EnvData<'a>>;

/// Lowers surface expressions to the kernel.
pub struct Lowerer<'a> {
    defs: HashMap<String, Def<'a>>,
    /// Values a TLC configuration pinned, `CONSTANT N = 3`.
    ///
    /// Already-lowered kernel terms rather than surface expressions: they come
    /// from a `.cfg`, which has no TLA+ syntax tree behind it, and they are
    /// closed constants so there is nothing to resolve in them.
    constants: HashMap<String, KeraRef>,
    /// Per-module definitions, so a name inside an instantiated module
    /// resolves against that module rather than against the flat root view.
    module_defs: HashMap<String, HashMap<String, Def<'a>>>,
    /// The named instantiations `I == INSTANCE M …` of each module, by the
    /// module that declares them: two modules of one specification may each
    /// name an instance `K`, and neither name means anything in the other
    /// ([`Lowerer::instance`]).
    module_instances: HashMap<String, HashMap<String, Instantiation<'a>>>,
    /// The named instantiations of the `LET`s open now, each with the module
    /// its `LET` is written in.
    instances: HashMap<String, LetInstance<'a>>,
    /// Unnamed `INSTANCE M …`, whose members are visible without a prefix.
    open_instances: Vec<Instantiation<'a>>,
    /// The instance contexts currently being looked through, innermost last.
    ctx: Vec<Arc<InstanceCtx<'a>>>,
    /// The contexts set aside while a substituted operator's body is read.
    ctx_saves: Vec<Vec<Arc<InstanceCtx<'a>>>>,
    /// Function definitions `f[x \in S] == e`, which denote a *value* rather
    /// than an operator and so are expanded as `[x \in S |-> e]` at use sites.
    funs: HashMap<String, (&'a [Bound], &'a Expr)>,
    /// Function definitions currently being lowered, so a reference to one
    /// from inside its own body is *kept* rather than expanded again.
    ///
    /// `Fib[k \in 0..15] == … Fib[k-1] …` is ordinary TLA+ and needs no
    /// `RECURSIVE` keyword. Expanding it reproduces the body inside itself and
    /// the only thing that stops is the lowering budget.
    recursing: crate::eval::Set<String>,
    /// The zero-argument `LET` definitions in scope, during the temporal
    /// walk, whose bodies are temporal-level themselves: the level report
    /// knows module-level names only, so `LET T == [](x < 2) IN T /\ …`
    /// would read `T` as a state-level leaf and lower its body by the
    /// ordinary path, where `[]` has no kernel form.
    let_temporal: crate::eval::Set<String>,
    /// The level report of each module of the specification, as the walk
    /// reads a member reached through an instance (`I!Runs`,
    /// [`Lowerer::temporal_member`]) in the module that defines it: the
    /// walk's own report is the property's module's, which lists that
    /// module's names only. A module missing here is checked on its own
    /// ([`Lowerer::module_levels`]).
    module_levels: HashMap<String, Arc<nixie_tla_syntax::LevelReport>>,
    /// Whether a subscripted action lowers to a **step term** – set only
    /// while the temporal walk lowers an action-level operand of `[]`/`<>`
    /// ([`Self::lower_action_leaf`]). Everywhere else `[A]_v` is refused:
    /// an action is spec structure, not a kernel expression.
    action_leaves: bool,
    scopes: Vec<HashMap<String, Binding<'a>>>,
    /// Per scope frame pushed: what a lexical environment installed for an
    /// operator body ([`Lowerer::enter_scoped`]) put aside – the scope stack
    /// and the definitions it overrode – or `None` for an ordinary frame.
    scope_saves: Vec<Option<SavedScopes<'a>>>,
    /// The lexical environment of each `LET` definition in scope, by name:
    /// the frames in force when its `LET` was entered.
    let_envs: HashMap<String, Env<'a>>,
    /// One entry per `LET` entered and not yet left: the environments its
    /// operator definitions shadowed, to restore on exit.
    let_env_saves: Vec<Vec<(String, Option<Env<'a>>)>>,
    /// The `LET RECURSIVE` operators in scope ([`Lowerer::with_recursive_calls`]),
    /// each by its surface name to the name of its definition for this
    /// entry of its `LET`: each entry – each inlining of the operator the
    /// `LET` is in – lowers its own, in its own lexical environment.
    let_rec: HashMap<String, String>,
    /// One entry per `LET` entered and not yet left: the `let_rec` names it
    /// shadowed, to restore on exit.
    let_rec_saves: Vec<Vec<(String, Option<String>)>>,
    /// Numbers the `LET RECURSIVE` definitions apart.
    let_rec_count: usize,
    /// Binder names chosen during `expand`, keyed by the surface node's start
    /// offset so that `build` can recover them. The walk visits each node's
    /// expand and build exactly once, so one entry per node suffices.
    binder_names: HashMap<u32, Vec<Name>>,
    /// The marks the explicit-state engine names a step by
    /// ([`Self::with_action_names`]), by the identity of the lowered node:
    /// `None` for a lowerer not built to mark.
    action_marks: Option<actions::Recorded<'a>>,
    /// The definition each body a configuration put in another's place is of
    /// ([`Self::replace_definition`]), by the body's address: TLC names a
    /// step after the definition it entered, `Mut_Pop` under `Pop <- Mut_Pop`.
    replacing: HashMap<*const Expr, String>,
    /// The nodes lowered so far, one of each ([`Self::with_shared_terms`]).
    shared: Option<shared::Shared>,
    /// One entry per inlined body being lowered and not yet left: the
    /// application it inlines, to mark the body's root with when it is done
    /// ([`Frame::PopInline`]).
    inline_open: Vec<Option<ActionInlined<'a>>>,
    /// One entry per instance member being lowered and not yet left: what to
    /// mark its body's root as ([`Frame::PopInstanceCtx`]).
    instance_action: Vec<Option<ActionInlined<'a>>>,
    /// The lists of names bound around the applications marked, each once
    /// ([`Self::bound_surface_names`]).
    bound_names: hashbrown::HashTable<Arc<[String]>>,
    /// Lowered forms of nullary module-level definitions.
    ///
    /// Inlining re-lowers a body at every use, so `A == B + B` with
    /// `B == C + C` doubles at each level and a chain of a dozen such
    /// definitions is exponential. Sharing the `Arc` collapses that back to
    /// linear, and is sound precisely because a top-level body's meaning does
    /// not depend on where it is used.
    cache: HashMap<String, KeraRef>,
    /// Every loaded module by name, for resolving `INSTANCE`.
    modules: HashMap<String, &'a Module>,
    /// Per module, by its address: what it extends ([`Self::reach`]), until
    /// another module is added.
    reaches: std::cell::RefCell<HashMap<*const Module, Arc<modules::Reach<'a>>>>,
    /// Higher-order arguments resolved by `expand`, keyed by the application's
    /// start offset, waiting for the matching `Inline` frame.
    pending_ops: HashMap<u32, Vec<(String, Binding<'a>)>>,
    /// Per surface body, by its address: the names it reads ([`reads_of`]).
    /// A definition's body is inlined at every application of it, and its
    /// parameters are asked of it one by one ([`Self::body_reads`]); it is
    /// walked once, not once per application and parameter.
    body_reads: HashMap<*const Expr, Arc<crate::eval::Set<String>>>,
    /// Per lowered node, by its address: the node, and whether it mentions
    /// `'` anywhere ([`Self::mentions_prime`]). The node is held, so its
    /// address is not reused while the entry is.
    primes: HashMap<*const Kera, (KeraRef, bool)>,
    /// Names declared `RECURSIVE`, plus definitions that mention
    /// themselves – the inline limit on either is a recursion diagnostic,
    /// not a depth one.
    recursive_names: crate::eval::Set<String>,
    /// `INSTANCE` targets that could not be resolved, with their spans –
    /// reported once, after `add_spec`, rather than silently dropped.
    missing_instances: Vec<(String, Span)>,
    /// `WITH` clauses on an `INSTANCE` of a built-in module, which declares
    /// nothing they could substitute – by module, with the instance's span.
    builtin_with: Vec<(String, Span)>,
    /// The module whose member the walk is lowering – the scope a
    /// `LET`-scoped instance's implicit substitutions resolve against when
    /// no instance context is open.
    lower_module: Option<&'a Module>,
    /// The root module, whose scope a configuration's `name <- with` is
    /// read in: the definition the name stands for there is the one
    /// replaced, in the module that defines it ([`Self::replace_definition`]).
    root: Option<&'a Module>,
    fresh: usize,
    inline_depth: usize,
    max_inline_depth: usize,
    step_budget: usize,
    /// Whether a quantifier over a literal set of strings that indexes by its
    /// variable is unrolled into its instances (see
    /// [`Lowerer::with_field_unrolling`]).
    unroll_field_quantifiers: bool,
    /// Whether a call of a recursive operator lowers to a
    /// [`Kera::RecCall`] ([`Lowerer::with_recursive_calls`]) instead of
    /// being inlined until the depth limit refuses it.
    recursive_calls: bool,
    /// The recursive operators called so far whose bodies are not lowered
    /// yet, in the order first called.
    rec_pending: Vec<PendingRec<'a>>,
    /// The instance contexts a recursive definition's key names by address
    /// ([`Lowerer::rec_key`]), kept as long as the keys are: one dropped, a
    /// later context could be allocated at its address and take its
    /// definitions for its own.
    rec_contexts: Vec<Arc<InstanceCtx<'a>>>,
    /// The recursive operators' definitions, lowered
    /// ([`Lowerer::recursive_definitions`]).
    rec_defs: std::collections::BTreeMap<String, crate::kera::RecDef>,
    /// Whether `ENABLED A` lowers to a [`Kera::Enabled`]
    /// ([`Lowerer::with_enabled`]) instead of being refused.
    enabled_nodes: bool,
    /// Whether a `LET` of plain definitions lowers to [`Kera::Let`]
    /// bindings ([`Lowerer::with_let_bindings`]) instead of being inlined.
    let_bindings: bool,
    /// The instance contexts by their content: a use of an instance finds
    /// the context every use of that content shares ([`Self::context`]), so
    /// what is kept under a context is kept for all of them.
    contexts: hashbrown::HashTable<Arc<InstanceCtx<'a>>>,
    /// What an application of a body came to, by the values its names are
    /// bound to ([`AppKey`]): a body inlined at many uses under one set of
    /// values is lowered once ([`Self::app_key`]).
    apps: HashMap<AppKey, AppMemo<'a>>,
    /// How many applications are kept; the most is [`MOST_APPS`].
    apps_kept: usize,
    /// The steps a body's lowering took, by the body: one of few is not
    /// kept, its key costing what its lowering does ([`LEAST_STEPS`]).
    body_steps: HashMap<usize, u64>,
    /// The steps of the walk a kept application saves the next that takes
    /// it, charged to the budget as if made ([`Self::app_hit`]).
    app_charge: usize,
    /// The frames every walk of this lowerer has run, for the steps a body
    /// took.
    frames: u64,
}

/// An application of a body by the values its names are bound to: the
/// body's address, the contexts in force by identity, and per name of the
/// scopes in force bound to a lowered value, the hash of the name and the
/// value's address, in order. Equal keys are told apart by their names
/// ([`AppMemo::names`]), a hash being a hash.
type AppKey = (usize, Box<[usize]>, Box<[(u64, usize)]>);

/// A kept application: what it came to, with the mark its body's root
/// carried before the application's own, the steps it took, and its names.
struct AppMemo<'a> {
    names: Box<[String]>,
    value: KeraRef,
    mark: Option<ActionMark<'a>>,
    steps: u64,
}

/// The most applications kept: each holds its body's root and its key, and
/// the largest model of the corpus has a hundred and ten thousand.
const MOST_APPS: usize = 1 << 17;

/// The steps under which a body is not kept by its values: the first
/// application of a body is lowered before its steps are known, and one of
/// a few is cheaper lowered again than keyed.
const LEAST_STEPS: u64 = 8;

/// The most instance contexts kept by content; past it a context is its
/// use's own, as every one was.
const MOST_CONTEXTS: usize = 1 << 14;

/// A step of the lowering walk.
pub(crate) enum Frame<'a> {
    Expand(&'a Expr),
    /// Pop `n` kernel values and build this surface node from them.
    Build(&'a Expr, usize),
    /// Push a scope frame – an operator body's parameters under their
    /// operator's lexical environment, which replaces the use site's scopes
    /// until the matching [`Frame::PopScope`].
    PushScope {
        scope: HashMap<String, Binding<'a>>,
        env: Option<Env<'a>>,
    },
    PopScope,
    /// Bind `@` to the value being replaced, for an `EXCEPT` update. Peeks the
    /// function and index already on the value stack rather than popping them.
    BindExceptAt {
        /// How many index expressions make up this update's path step.
        path_len: usize,
        /// The path lengths of the updates *before* this one, in order.
        ///
        /// Needed for both halves of what `@` means in a multi-update
        /// `EXCEPT`. It locates the function on the shared value stack – which
        /// is not a fixed distance below the top, because each earlier update
        /// left its own indices and value there – and it rebuilds the
        /// partially-updated function that `@` actually refers to.
        before: Vec<usize>,
        /// With the bindings kept ([`Lowerer::with_let_bindings`]): the name
        /// the partially-updated function is bound to, `@` reading it by
        /// name rather than through the updates replayed.
        acc: Option<Name>,
    },
    /// Build `[f EXCEPT …]` with its accumulators bound ([`Frame::BindExceptAt::acc`]):
    /// the base and then, per update, its path and value on the stack, as
    /// [`build_except`] reads them.
    BuildExceptLets {
        /// The updates, for their paths' lengths.
        updates: &'a [nixie_tla_syntax::ast::ExceptUpdate],
        /// One name per update: the first the base, the `k`-th what the
        /// updates before the `k`-th left.
        accs: Vec<Name>,
        /// For diagnostics.
        span: Span,
    },
    /// Wrap the body on the stack in a [`Kera::Let`] per argument an inlined
    /// operator reads by name rather than by its term.
    WrapLets {
        /// The arguments, outermost first: the names and their terms.
        bound: Vec<(Name, KeraRef)>,
    },
    /// Inline an operator: pop one value per parameter, bind them, and
    /// continue into `body`.
    Inline {
        name: String,
        params: Arc<[(String, usize)]>,
        body: &'a Expr,
        span: Span,
        /// Cache the result under this name once the body is lowered.
        cache_as: Option<String>,
        /// The definition's lexical environment (see [`Binding::Op::env`]).
        env: Option<Env<'a>>,
        /// The arguments as written, and the module the application is in:
        /// what the action mark of the body's root keeps
        /// ([`Lowerer::with_action_names`]).
        applied: (&'a [Expr], Option<&'a Module>),
    },
    /// Leave an inlined body: drop its scope and the depth it consumed.
    PopInline,
    /// Expand a function definition's `bounds`/`body` as `[x \in S |-> e]`.
    ///
    /// The name is carried so a reference to the function from inside its own
    /// body can be recognised and kept.
    ExpandFun(String, &'a [Bound], &'a Expr),
    /// Stop treating this name as being lowered.
    PopRecursion(String),
    /// Build `BagOfAll(F, B)` from `2` values: `B` first, then `F(elem)`
    /// under a scope binding `F`'s parameter to the fold's element name. The
    /// result is the Apalache rewire in kernel form:
    /// `ApaFoldSet(\\partial, elem => partial (+) [y \\in {F(elem)} |-> B[elem]],
    ///  EmptyBag, DOMAIN B)` – a fold whose step adds one singleton bag, so
    /// the order of the fold is immaterial (bag addition is commutative and
    /// associative, being pointwise `+`).
    BuildBagOfAll {
        /// The fold's accumulator name (the partial bag).
        acc: Name,
        /// The fold's element name.
        elem: Name,
        /// The result function's binder (the mapped-to value `F(elem)`).
        out: Name,
    },
    /// Build `SelectSeq(seq, F(_))` from `1` value: `F(elem)` under a scope
    /// binding `F`'s parameter to the fold's element name. Apalache's own
    /// rewire, in kernel form:
    /// `ApaFoldSeqLeft((s, e) => IF F(e) THEN Append(s, e) ELSE s, <<>>, seq)`.
    BuildSelectSeq {
        /// The fold's accumulator name (the growing sequence).
        acc: Name,
        /// The fold's element name.
        elem: Name,
    },
    /// Rebuild a one-argument application as `Opaque(name, arg)`: the names
    /// Apalache binds in its own right, whose carried text is a dummy
    /// (`__ApalacheSeqCapacity`, `__NotSupportedByModelChecker`).
    OpaqueAs {
        /// The kernel name.
        name: Name,
    },
    /// Build `__ApalacheMkSeq(N, F)`: `<<F(1), …, F(N)>>` as the function
    /// `[i \in 1..N |-> F(i)]`. The bound `N` is on the stack below the
    /// operator's body, lowered with its parameter bound to `var` – a term
    /// rather than a literal, so the encoder says where it is not enumerable.
    BuildMkSeqOver {
        /// The bound variable's fresh name.
        var: Name,
    },
    /// Build the [`Kera::Let`] bindings of `vars`, in order, around a body:
    /// the definitions' values and then the body on the stack.
    BuildLets {
        /// The bound names, renamed apart.
        vars: Vec<Name>,
        /// For diagnostics.
        span: Span,
    },
    /// Record the value on the stack as the body of the `LET RECURSIVE`
    /// definition `name`, of parameters `params`.
    StoreRecDef {
        /// The definition's name for this entry of its `LET`.
        name: String,
        /// The parameters, renamed apart.
        params: Vec<Name>,
        /// For diagnostics.
        span: Span,
    },
    /// Build a [`Kera::RecCall`] of `name` from the `argc` values on the
    /// stack.
    BuildRecCall {
        /// The recursive operator.
        name: String,
        /// How many arguments are on the stack.
        argc: usize,
        /// For diagnostics.
        span: Span,
    },
    /// Build `sym(x, y)` for a built-in operator symbol passed as an
    /// argument: two values on the stack, one infix table lookup.
    BuildBuiltinOp {
        /// The binary operator's canonical spelling.
        sym: &'static str,
        /// For diagnostics.
        span: Span,
    },
    /// Push one prebuilt kernel value. For interceptions that synthesize a
    /// kernel term the surface never wrote (`Repeat`'s `<<1..N>>`).
    Kera(KeraRef),
    /// Bind a mapped fold's operator parameters: pop the lowered mapping
    /// function, bind `p0` to `map[x]` and `p1` to the accumulator, and
    /// enter that scope for the operator body.
    BindMappedFold {
        /// The operator's element parameter, bound to `fun[elem]`.
        p0: String,
        /// The operator's accumulator parameter.
        p1: String,
        /// The fold's element binder.
        elem: Name,
        /// The fold's accumulator binder.
        acc: Name,
        /// The collection: `DOMAIN fun` when `None`, the surface index set
        /// otherwise.
        indices: Option<&'a Expr>,
    },
    /// Build `FunAsSeq(f, len)` from the lowered `f` (below) and `len`
    /// (top): `Opaque("FunAsSeq", [f, len])`, for the encoder's window
    /// construction.
    BuildFunAsSeq,
    /// Build `Variant(tag, v)` from the lowered payload.
    BuildVariant {
        /// The literal tag.
        tag: String,
    },
    /// Build `VariantTag(v)` from the lowered variant.
    BuildVariantTag,
    /// Build `VariantGet(tag, v[, e])`: `v` (bottom), then `e` (top) when
    /// there is one.
    BuildVariantGet {
        /// The literal tag.
        tag: String,
        /// Whether an `or_else` default follows the variant.
        has_else: bool,
    },
    /// Build `VariantFilter(tag, S)` from the lowered set.
    BuildVariantFilter {
        /// The literal tag.
        tag: String,
    },
    /// Build `MkSeq` from the mapped body: the `[i \\in 1..n |-> body]`
    /// function constructor over the literal range.
    BuildMkSeq {
        /// The domain binder (the operator's parameter).
        var: Name,
        /// The literal length.
        n: i128,
    },
    /// Build a fold from `3` values (base, collection, operator body).
    BuildFold {
        /// Whether the collection is a set or a sequence.
        over: FoldOver,
        /// The name the operator's accumulator parameter was renamed to.
        acc: Name,
        /// The name its element parameter was renamed to.
        elem: Name,
    },
    /// Build that function definition from `domains + 1` values: one term per
    /// bound variable's domain, then the body. Several domains become a
    /// product, matching `[x \in S, y \in T |-> e]`.
    BuildFun {
        /// The variable the function binds.
        var: Name,
        /// How many domains are on the value stack.
        domains: usize,
        /// The name the body refers to itself by, when it does.
        recursive: Option<Name>,
    },
    /// Restore operator definitions shadowed by a `LET`, and any `LET`-scoped
    /// instances (`LET M == INSTANCE A IN …`) with the module-level bindings
    /// they shadowed, in the same order.
    PopLetDefs(
        Vec<(String, Option<Def<'a>>)>,
        Vec<(String, Option<LetInstance<'a>>)>,
    ),
    /// Push a ready-made kernel value (a record field name in an `EXCEPT`
    /// path, which has no surface expression of its own).
    PushLiteral(KeraRef),
    /// Pop `n` values and push them as one tuple. Used for a multi-argument
    /// `EXCEPT` selector, `![i, j]`, which is one index and not two.
    BuildTuple(usize),
    /// Enter an instance: pop the lowered `WITH` replacements and the member's
    /// arguments, and look through the instantiated module under them.
    PushInstanceCtx {
        module: &'a Module,
        /// Names the popped substitution values belong to, in order – every
        /// substituted name, `WITH` and implicit alike.
        subst_names: Vec<String>,
        /// The operator substitutions, in order – carried in the frame, not
        /// on the value stack: an operator has no value to push.
        subst_ops: Vec<(String, OpSubst<'a>)>,
        /// The member's own parameters, bound to the popped arguments.
        member_params: Arc<[(String, usize)]>,
        /// What to mark the member's lowered body as, for the action names
        /// ([`Lowerer::with_action_names`]).
        action: Option<ActionInlined<'a>>,
        /// The module read in its own scope ([`InstanceCtx::identity`]).
        identity: bool,
    },
    /// Leave an instance.
    PopInstanceCtx,
    /// Lower the nullary member of an unnamed instance where it now stands:
    /// inside the context of the instance whose module sees it so.
    OpenMember(Instantiation<'a>, String, Span),
    /// Mark the value on top with where the expression it is of is written
    /// ([`Lowerer::mark_site`]).
    Site(&'a Expr),
    /// Read what follows under these instance contexts, the ones in force
    /// set aside until [`Frame::LeaveCtx`]: a substituted operator's body
    /// ([`OpSubst`]).
    EnterCtx(Vec<Arc<InstanceCtx<'a>>>),
    /// Put back the contexts [`Frame::EnterCtx`] set aside.
    LeaveCtx,
    /// Remember the lowered form of a nullary module-level definition.
    CacheStore(String),
    /// Remember it for the instance context it was lowered under, by its
    /// body ([`InstanceCtx::lowered`]).
    KeepInCtx(Arc<InstanceCtx<'a>>, usize),
    /// A member's body under the instance context just pushed
    /// ([`Frame::PushInstanceCtx`]): what an application of it under these
    /// values came to ([`Lowerer::app_key`]), or the body lowered and kept.
    MemberBody(&'a Expr),
    /// The application of `body` whose key is `key` is lowered: keep what it
    /// came to, which took `since` frames ([`Lowerer::keep_app`]).
    AppKept(Option<(AppKey, Box<[String]>)>, &'a Expr, u64),
}

impl<'a> Lowerer<'a> {
    /// A lowerer with no definitions in scope.
    #[must_use]
    pub fn new() -> Self {
        Self {
            defs: HashMap::default(),
            constants: HashMap::default(),
            module_defs: HashMap::default(),
            module_instances: HashMap::default(),
            instances: HashMap::default(),
            ctx_saves: Vec::new(),
            rec_contexts: Vec::new(),
            open_instances: Vec::new(),
            ctx: Vec::new(),
            funs: HashMap::default(),
            recursing: crate::eval::Set::default(),
            let_temporal: crate::eval::Set::default(),
            module_levels: HashMap::default(),
            action_leaves: false,
            scopes: Vec::new(),
            scope_saves: Vec::new(),
            let_envs: HashMap::default(),
            let_env_saves: Vec::new(),
            let_rec: HashMap::default(),
            let_rec_saves: Vec::new(),
            let_rec_count: 0,
            binder_names: HashMap::default(),
            action_marks: None,
            replacing: HashMap::default(),
            shared: None,
            inline_open: Vec::new(),
            instance_action: Vec::new(),
            bound_names: hashbrown::HashTable::new(),
            cache: HashMap::default(),
            modules: HashMap::default(),
            reaches: std::cell::RefCell::default(),
            pending_ops: HashMap::default(),
            body_reads: HashMap::default(),
            primes: HashMap::default(),
            missing_instances: Vec::new(),
            builtin_with: Vec::new(),
            lower_module: None,
            root: None,
            recursive_names: crate::eval::Set::default(),
            fresh: 0,
            inline_depth: 0,
            max_inline_depth: DEFAULT_MAX_INLINE_DEPTH,
            step_budget: DEFAULT_STEP_BUDGET,
            unroll_field_quantifiers: false,
            recursive_calls: false,
            rec_pending: Vec::new(),
            rec_defs: std::collections::BTreeMap::new(),
            enabled_nodes: false,
            let_bindings: false,
            contexts: hashbrown::HashTable::new(),
            apps: HashMap::default(),
            apps_kept: 0,
            body_steps: HashMap::default(),
            app_charge: 0,
            frames: 0,
        }
    }

    /// Unroll `\A f \in {"a", "b"} : P(f)` into `P("a") /\ P("b")` (and `\E`
    /// into the disjunction) when `P` indexes something by `f`.
    ///
    /// That is how a specification reads a **record's fields by a bound
    /// name**, `\A f \in {"sent", "done"} : s[f] \in BOOLEAN`. The fields
    /// have their own types, so `s[f]` has no single one and inference
    /// rejects the specification TLC accepts; each instance reads one field
    /// by name and types on its own. The rewrite is exact, but it copies the
    /// body once per name, so it is an option: a caller takes it after a
    /// specification failed to type without it, and a function keyed by
    /// strings – which types either way – keeps its quantifier.
    #[must_use]
    pub fn with_field_unrolling(mut self) -> Self {
        self.unroll_field_quantifiers = true;
        self
    }

    /// Lower a call of a `RECURSIVE` operator (or of one whose body names
    /// itself) to a [`Kera::RecCall`] rather than inlining it, which never
    /// ends. The operator's body is lowered once, with its parameters free,
    /// by [`Self::recursive_definitions`], which a caller evaluating the
    /// terms needs.
    ///
    /// For an evaluating consumer only – the explicit-state engine. A call
    /// is taken this way when the operator is a module-level definition of
    /// first-order parameters reached outside any `INSTANCE`; anything else
    /// is inlined, and refused at the depth limit, as before.
    #[must_use]
    pub fn with_recursive_calls(mut self) -> Self {
        self.recursive_calls = true;
        self
    }

    /// Give the temporal walk ([`Self::lower_temporal`]) the level reports
    /// of the specification's modules ([`nixie_tla_syntax::check_spec`]).
    ///
    /// A property's own report lists the names of the module it was
    /// written in; a member it reaches through an instance (`Runs ==
    /// I!Runs`, `HubSteps == K!ZombieKeepsItsMutex /\ …`) is temporal-level
    /// where the module defining it says so, and that is read there. Without
    /// the reports a module is checked on its own, which leaves a name it
    /// extends unresolved and a member temporal only through that name
    /// unseen.
    #[must_use]
    pub fn with_levels(mut self, reports: &[(String, nixie_tla_syntax::LevelReport)]) -> Self {
        self.module_levels = reports
            .iter()
            .map(|(n, r)| (n.clone(), Arc::new(r.clone())))
            .collect();
        self
    }

    /// Lower `ENABLED A` to a [`Kera::Enabled`] node rather than refusing
    /// it: for a consumer that evaluates it by enumerating `A`'s successors
    /// (the explicit-state engine). The SMT encoder declines the node.
    #[must_use]
    pub fn with_enabled(mut self) -> Self {
        self.enabled_nodes = true;
        self
    }

    /// Lower a `LET` whose definitions are all plain (no parameters, not
    /// recursive) to [`Kera::Let`] bindings rather than inlining each
    /// definition at every use: for a consumer that evaluates the binding
    /// once (the explicit-state engine). `LET a == F(x) b == G(a) IN … b
    /// … b …` evaluated `F` at every use of `b`, and `b` at each of its
    /// own. An operator's argument the body reads, whose evaluation
    /// allocates, branches or iterates and that is not an action, is bound
    /// the same way (`is_a_read`, `is_a_value`), and the accumulators of an
    /// `EXCEPT` whose updates read `@` (`build_except_lets`). The SMT
    /// encoder declines the node.
    #[must_use]
    pub fn with_let_bindings(mut self) -> Self {
        self.let_bindings = true;
        self
    }

    /// The definitions of the recursive operators the terms lowered so far
    /// call ([`Self::with_recursive_calls`]), each body lowered once; a body
    /// that calls another recursive operator brings that one in too.
    ///
    /// # Errors
    ///
    /// The first error lowering a body.
    pub fn recursive_definitions(
        &mut self,
    ) -> Result<std::collections::BTreeMap<String, crate::kera::RecDef>> {
        // A `LET` around a call is evaluated inside the body, under its
        // binders: their names are their own.
        self.name_binders_by_height(false);
        while !self.rec_pending.is_empty() {
            let PendingRec { key, def, chain } = self.rec_pending.remove(0);
            let name = key;
            if self.rec_defs.contains_key(&name) {
                continue;
            }
            let mut scope = HashMap::default();
            let mut params = Vec::with_capacity(def.params.len());
            for (p, _) in def.params.iter() {
                let fresh = self.fresh_name(p);
                scope.insert(p.clone(), Binding::Bound(fresh.clone()));
                params.push(fresh);
            }
            // A placeholder first: a body that calls itself finds its name
            // already taken and does not queue it again.
            self.rec_defs.insert(
                name.clone(),
                crate::kera::RecDef {
                    name: Name::from(name.clone()),
                    params: params.clone(),
                    body: Kera::t(),
                    closed: true,
                },
            );
            if let Some(chain) = chain {
                // Under the instance contexts the call was made under,
                // pushed as the frame machine pushes them
                // (`Frame::PushInstanceCtx`): the innermost's substitution
                // is in force for the body's names, as it was for the call,
                // and the recursive call inside the body – met through the
                // same contexts – carries this definition's key, so it is
                // this definition's own. Inlined, the operator expanded into
                // itself until the depth limit stopped it: a model's
                // recursive operator, reached through an instance with a
                // `WITH` clause (a kernel model's Rows, which instances Capabilities
                // and its `RECURSIVE Under`), could not be lowered at all.
                let depth = self.ctx.len();
                for c in &chain {
                    self.ctx.push(Arc::clone(c));
                    self.scopes.push(HashMap::default());
                    self.instance_action.push(None);
                }
                self.enter_scoped(&None, scope);
                let body = self.run_frames(vec![Frame::Expand(def.body)], def.body.span);
                self.leave_scoped();
                while self.ctx.len() > depth {
                    self.leave_instance();
                }
                self.rec_defs.insert(
                    name.clone(),
                    crate::kera::RecDef {
                        name: Name::from(name),
                        params,
                        body: body?,
                        closed: true,
                    },
                );
                continue;
            }
            // The body is lowered in the scope of the module that defines the
            // operator: the root's own, or – for one a module the root
            // extends – under that module's context, as its other
            // definitions are lowered (`lower_extended`), so a name in it
            // means there what it means in the module.
            let home = self.root.and_then(|root| {
                if self
                    .module_defs
                    .get(&root.name.name)
                    .is_some_and(|own| own.contains_key(&name))
                {
                    Some(root)
                } else {
                    self.extends_definer(root, &name)
                }
            });
            let under_home = match home {
                Some(home) if self.root.is_some_and(|r| !std::ptr::eq(r, home)) => Some(home),
                _ => None,
            };
            let stack: Vec<Frame<'a>> = match under_home {
                None => vec![
                    Frame::PopScope,
                    Frame::Expand(def.body),
                    Frame::PushScope { scope, env: None },
                ],
                Some(home) => {
                    let inst = Instantiation {
                        module: home,
                        source: Some(home),
                        with: Vec::new(),
                        params: Vec::new(),
                        builtin: false,
                    };
                    let mut stack = vec![
                        Frame::PopInstanceCtx,
                        Frame::PopScope,
                        Frame::Expand(def.body),
                        Frame::PushScope { scope, env: None },
                    ];
                    let (names, ops, sources) =
                        self.instance_substitutions(&inst, def.body.span)?;
                    // No member to name: a recursive definition's body is no
                    // step of `Next`.
                    self.push_instance_context(
                        &inst,
                        names,
                        ops,
                        sources,
                        Arc::from([]),
                        Member::Inline,
                        &[],
                        &mut stack,
                    )?;
                    stack
                }
            };
            let body = self.run_frames(stack, def.body.span)?;
            self.rec_defs.insert(
                name.clone(),
                crate::kera::RecDef {
                    name: Name::from(name),
                    params,
                    body,
                    closed: true,
                },
            );
        }
        Ok(self.rec_defs.clone())
    }

    /// Override the inlining depth budget.
    #[must_use]
    pub fn with_max_inline_depth(mut self, n: usize) -> Self {
        self.max_inline_depth = n;
        self
    }

    /// Lower one expression.
    ///
    /// # Errors
    ///
    /// Returns the first [`LowerError`] encountered.
    pub fn lower(&mut self, expr: &'a Expr) -> Result<KeraRef> {
        nixie_base::stack_guard!(Err(crate::error::LowerError::stack_budget_exhausted()));
        let stack: Vec<Frame<'a>> = vec![Frame::Expand(expr)];
        self.run_frames(stack, expr.span)
    }
}

impl Default for Lowerer<'_> {
    fn default() -> Self {
        Self::new()
    }
}

/// Sort record fields so two records written in different orders compare equal.
fn sort_fields(mut fs: Vec<(String, KeraRef)>) -> Vec<(Name, KeraRef)> {
    fs.sort_by(|a, b| a.0.cmp(&b.0));
    fs.into_iter().map(|(k, v)| (Name::from(k), v)).collect()
}

/// Convert a based numeral to decimal digits.
fn digits_to_decimal(base: nixie_tla_syntax::NumBase, digits: &str) -> Option<String> {
    use nixie_tla_syntax::NumBase;
    let radix = match base {
        NumBase::Decimal => return Some(digits.to_string()),
        NumBase::Binary => 2,
        NumBase::Octal => 8,
        NumBase::Hex => 16,
    };
    // Accumulate in decimal by hand so that a wide literal is exact rather
    // than truncated through `u64` – `spec/system/term-language.md` §3.7:
    // widths beyond a machine word are exact.
    let mut acc: Vec<u8> = vec![0];
    for c in digits.chars() {
        let d = c.to_digit(radix)? as u8;
        let mut carry = u32::from(d);
        for slot in acc.iter_mut() {
            let v = u32::from(*slot) * radix + carry;
            *slot = (v % 10) as u8;
            carry = v / 10;
        }
        while carry > 0 {
            acc.push((carry % 10) as u8);
            carry /= 10;
        }
    }
    let s: String = acc.iter().rev().map(|d| (b'0' + d) as char).collect();
    Some(s.trim_start_matches('0').to_string()).map(|t| if t.is_empty() { "0".into() } else { t })
}

impl<'a> Lowerer<'a> {
    /// The environment in force now: an operator body's lexical environment
    /// is the one at its definition, which for a `LET` definition or a
    /// `LAMBDA` is where it is written. The definitions the `LET`s in force
    /// have installed are part of it: a nullary `LET` name resolves through
    /// `defs`, not through a scope frame.
    pub(crate) fn snapshot(&self) -> Env<'a> {
        let mut defs = HashMap::default();
        for frame in &self.let_env_saves {
            for (name, _) in frame {
                if let Some(d) = self.defs.get(name) {
                    defs.insert(name.clone(), d.clone());
                }
            }
        }
        Arc::new(EnvData {
            scopes: self.scopes.clone(),
            defs,
        })
    }

    /// Install an operator body's environment and push its parameters'
    /// scope on top, setting the use site's own scopes aside until
    /// [`Self::leave_scoped`]. With no environment (a top-level definition)
    /// the body sees only its own scope: it can name nothing local.
    pub(crate) fn enter_scoped(
        &mut self,
        env: &Option<Env<'a>>,
        scope: HashMap<String, Binding<'a>>,
    ) {
        match env {
            Some(e) => {
                let mut defs = Vec::new();
                for (name, d) in &e.defs {
                    defs.push((name.clone(), self.defs.insert(name.clone(), d.clone())));
                }
                let saved = SavedScopes {
                    scopes: core::mem::take(&mut self.scopes),
                    defs,
                };
                self.scopes = e.scopes.clone();
                self.scopes.push(scope);
                self.scope_saves.push(Some(saved));
            }
            // No environment to install: an ordinary scope frame, pushed on
            // the stack in force (a binder's, or a top-level definition's
            // parameters).
            None => {
                self.scopes.push(scope);
                self.scope_saves.push(None);
            }
        }
    }

    /// Restore the scopes [`Self::enter_scoped`] set aside, or pop the frame
    /// it pushed.
    /// The context every use of this content shares, this one made if there
    /// is none ([`InstanceCtx::same`]): what is kept under it is kept for
    /// all of them, and a chain of contexts is an application's by identity.
    pub(crate) fn context(&mut self, ctx: InstanceCtx<'a>) -> Arc<InstanceCtx<'a>> {
        let hash = InstanceCtx::hash_of(ctx.module, ctx.identity, &ctx.subst, &ctx.ops);
        let same =
            |c: &Arc<InstanceCtx<'a>>| c.same(ctx.module, ctx.identity, &ctx.subst, &ctx.ops);
        if let Some(c) = self.contexts.find(hash, same) {
            return Arc::clone(c);
        }
        let ctx = Arc::new(InstanceCtx { hash, ..ctx });
        if self.contexts.len() < MOST_CONTEXTS {
            self.contexts
                .insert_unique(hash, Arc::clone(&ctx), |c| c.hash);
        }
        ctx
    }

    /// The key an application of `body` has under the values `bound` binds:
    /// the contexts in force, and each name of the scopes in force bound to
    /// a lowered value. `None` where the application cannot be kept by its
    /// values: no shared terms (an encoder types a node by where it stands),
    /// a context substituting an operator, or a name in scope bound to one;
    /// or a body whose lowering has not been seen to be worth it
    /// ([`LEAST_STEPS`]). A name bound as a `LET` argument is taken by the
    /// value the `LET` binds it to where that is known (`lets`), and by its
    /// own name otherwise: two entries of one `LET` bind two names, and are
    /// two applications.
    pub(crate) fn app_key<'s>(
        &'s self,
        body: &'s Expr,
        bound: impl Iterator<Item = (&'s String, &'s Binding<'a>)>,
        lets: &[(Name, KeraRef)],
    ) -> Option<(AppKey, Box<[String]>)> {
        use std::hash::BuildHasher as _;
        if self.shared.is_none()
            || !self
                .body_steps
                .get(&std::ptr::from_ref(body).addr())
                .is_some_and(|s| *s >= LEAST_STEPS)
        {
            return None;
        }
        let mut key: Vec<(u64, usize, &str)> = Vec::new();
        for (n, b) in bound {
            let at = match b {
                Binding::Value(v) => Arc::as_ptr(v) as usize,
                Binding::Bound(fresh) => match lets.iter().find(|(f, _)| f == fresh) {
                    Some((_, v)) => Arc::as_ptr(v) as usize,
                    None => fresh.index() as usize,
                },
                Binding::Op { .. } | Binding::BuiltinOp(_) => return None,
            };
            key.push((BuildHasher::default().hash_one(n.as_str()), at, n.as_str()));
        }
        key.sort_unstable();
        let names: Box<[String]> = key.iter().map(|(_, _, n)| (*n).to_string()).collect();
        let of = std::ptr::from_ref(body).addr();
        Some((
            (
                of,
                self.ctx
                    .iter()
                    .map(|c| Arc::as_ptr(c) as usize)
                    .collect::<Box<[usize]>>(),
                key.into_iter()
                    .map(|(h, at, _)| (h, at))
                    .collect::<Box<[(u64, usize)]>>(),
            ),
            names,
        ))
    }

    /// What the application of `key` came to, where that is kept and its
    /// names are `names`: what it came to, and the mark its body's root
    /// carried before the application's own. The steps it took are charged
    /// to the budget, as if the application were lowered again.
    pub(crate) fn app_hit(
        &mut self,
        key: &AppKey,
        names: &[String],
    ) -> Option<(KeraRef, Option<ActionMark<'a>>)> {
        let kept = self.apps.get(key)?;
        if kept.names.iter().ne(names.iter()) {
            return None;
        }
        self.app_charge += usize::try_from(kept.steps).unwrap_or(usize::MAX);
        Some((Arc::clone(&kept.value), kept.mark.clone()))
    }

    /// A copy of what an application came to: its body's root made again
    /// over the same children, so that it is a node of this application's
    /// own for the marks read by identity, carrying `mark` as the lowering
    /// left it before the application's own.
    pub(crate) fn applied_again(
        &mut self,
        value: &KeraRef,
        mark: Option<ActionMark<'a>>,
    ) -> KeraRef {
        let root: KeraRef = Arc::new(Kera::clone(value));
        if let Some(mark) = mark
            && let Some(marks) = self.action_marks.as_mut()
        {
            marks.insert(Arc::as_ptr(&root), (Arc::clone(&root), mark));
        }
        root
    }

    /// Keep that the application of `body`, whose key is `key` and names
    /// `names`, came to `value` in `steps` frames: what the next application
    /// under these values takes, with the mark the root carries now, before
    /// the application's own is written over it.
    pub(crate) fn keep_app(
        &mut self,
        key: Option<(AppKey, Box<[String]>)>,
        body: &'a Expr,
        value: &KeraRef,
        steps: u64,
    ) {
        let of = std::ptr::from_ref(body).addr();
        let known = self.body_steps.get(&of).copied().unwrap_or(0);
        self.body_steps.insert(of, known.max(steps));
        let Some((key, names)) = key else {
            return;
        };
        if self.apps.contains_key(&key) || self.apps_kept >= MOST_APPS {
            return;
        }
        let mark = self
            .action_marks
            .as_ref()
            .and_then(|m| m.get(&Arc::as_ptr(value)).map(|(_, mark)| mark.clone()));
        self.apps_kept += 1;
        self.apps.insert(
            key,
            AppMemo {
                names,
                value: Arc::clone(value),
                mark,
                steps,
            },
        );
    }

    /// The frames every walk of this lowerer has run.
    pub(crate) fn frames(&self) -> u64 {
        self.frames
    }

    /// What TLC's walk of `Next` makes of the lowered body of an application
    /// of `name`'s definition `body`, written `applied`: for the mark the
    /// body's root carries as an application ([`Self::mark_inlined`]).
    pub(crate) fn application_mark(
        &mut self,
        name: &str,
        body: &'a Expr,
        applied: &(&'a [Expr], Option<&'a Module>),
    ) -> Option<ActionInlined<'a>> {
        self.action_marks.as_ref()?;
        let replaced = self.replacing.get(&std::ptr::from_ref(body)).cloned();
        applied.1.map(|module| ActionInlined::Applied {
            name: Name::from(replaced.as_deref().unwrap_or(name)),
            args: applied.0.iter().collect(),
            module,
            bound: if applied.0.is_empty() {
                Arc::from([])
            } else {
                self.bound_surface_names()
            },
            body: self
                .current_module()
                .map(|home| (body, actions::Written::inside(home, body))),
            at: None,
        })
    }

    pub(crate) fn leave_scoped(&mut self) {
        match self.scope_saves.pop() {
            Some(Some(saved)) => {
                for (name, prev) in saved.defs {
                    match prev {
                        Some(d) => {
                            self.defs.insert(name, d);
                        }
                        None => {
                            self.defs.remove(&name);
                        }
                    }
                }
                self.scopes = saved.scopes;
            }
            Some(None) => {
                self.scopes.pop();
            }
            None => {}
        }
    }

    /// Resolve a bare name through the instance being looked through, if any.
    fn ctx_resolve(&self, name: &str) -> Option<CtxResolution<'a>> {
        let ctx = self.ctx.last()?;
        if let Some(v) = ctx.subst.get(name) {
            return Some(CtxResolution::Value(Arc::clone(v)));
        }
        if let Some(op) = ctx.ops.get(name) {
            return Some(CtxResolution::Op(op.clone()));
        }
        if let Some(def) = self
            .module_defs
            .get(&ctx.module.name.name)
            .and_then(|d| d.get(name))
        {
            return Some(CtxResolution::Def(def.clone()));
        }
        // Under an identity context the module is one the root extends, and
        // the flat view the caller turns to holds what it sees. An instanced
        // module sees names the root may define otherwise – what it extends,
        // its functions, the members of its unnamed instances – and they
        // are looked for in it first: `Y!H`, with `H == Ext` and `Ext` of a
        // module `Y`'s extends, read the root's own `Ext`.
        if ctx.identity {
            return None;
        }
        match self.definition_in(ctx.module, name)? {
            // A definition the configuration pinned a value for (`CONSTANT N
            // = 3`), as the root sees it: the caller reads the value.
            Defined::Op(def)
                if self.constants.contains_key(name)
                    && self
                        .defs
                        .get(name)
                        .is_some_and(|d| std::ptr::eq(d.body, def.body)) =>
            {
                None
            }
            Defined::Op(def) => Some(CtxResolution::Def(def)),
            Defined::Fun(bounds, body) => Some(CtxResolution::Fun(bounds, body)),
            Defined::Open(inst) => Some(CtxResolution::Open(inst)),
        }
    }

    /// `FoldFunction(op, base, fun)` / `FoldFunctionOnSet(op, base, fun,
    /// indices)` – the community `Functions` module's folds over a
    /// function's *values*, per Apalache's `__rewire_functions`: a set fold
    /// over the indices whose body reads `op(fun[x], acc)`. The mapping
    /// argument is lowered once; the scope frame that binds the operator's
    /// parameters keeps that value for the body's reads and, for the
    /// three-argument form, builds the collection as `DOMAIN` of it.
    fn expand_mapped_fold(
        &mut self,
        e: &'a Expr,
        op: &'a Expr,
        base: &'a Expr,
        fun: &'a Expr,
        indices: Option<&'a Expr>,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        let Some(Binding::Op { params, body, .. }) = self.as_operator(op) else {
            return Err(LowerError::unsupported(
                "this fold",
                "its first argument must be an operator: pass a defined \
                 two-parameter operator or a `LAMBDA`",
                op.span,
            ));
        };
        if params.len() != 2 {
            return Err(LowerError::new(
                LowerErrorKind::Arity {
                    name: "the folding operator".into(),
                    expected: 2,
                    found: params.len(),
                },
                op.span,
            ));
        }
        if params.iter().any(|(_, arity)| *arity > 0) {
            return Err(LowerError::unsupported(
                "this fold",
                "its operator takes an operator of its own, which the kernel \
                 has no way to carry",
                op.span,
            ));
        }
        // The accumulator is `op`'s second parameter – these folds
        // accumulate on the right – and the element its first, bound to
        // `fun[x]`.
        let acc = self.fresh_name(&params[1].0);
        let elem = self.fresh_name(&params[0].0);
        self.binder_names
            .insert(e.span.start.offset, vec![acc.clone(), elem.clone()]);
        // Run order: base, the function, the collection (from the function's
        // `DOMAIN`, or the surface indices), the scope binding `op`'s
        // parameters, the body, the fold.
        stack.push(Frame::BuildFold {
            over: FoldOver::Set,
            acc: acc.clone(),
            elem: elem.clone(),
        });
        stack.push(Frame::PopScope);
        stack.push(Frame::Expand(body));
        stack.push(Frame::BindMappedFold {
            p0: params[0].0.clone(),
            p1: params[1].0.clone(),
            elem,
            acc,
            indices,
        });
        stack.push(Frame::Expand(fun));
        stack.push(Frame::Expand(base));
        Ok(())
    }
}

/// What a bare name means inside an instance.
enum CtxResolution<'a> {
    /// A declared name of the instantiated module, replaced by `WITH`.
    Value(KeraRef),
    /// A definition of the instantiated module, to be looked through as well.
    Def(Def<'a>),
    /// A declared operator constant of it, replaced by an operator.
    Op(OpSubst<'a>),
    /// A function definition of it.
    Fun(&'a [Bound], &'a Expr),
    /// A member of an unnamed instance of it.
    Open(Instantiation<'a>),
}

/// What a module sees a name defined as ([`Lowerer::definition_in`]).
pub(crate) enum Defined<'a> {
    /// `Op(x) == e`.
    Op(Def<'a>),
    /// `f[x \in S] == e`.
    Fun(&'a [Bound], &'a Expr),
    /// A member of an unnamed `INSTANCE`.
    Open(Instantiation<'a>),
}

/// The children `Frame::Build` will find on the value stack, in order, for the
/// nodes handled by the generic path.
fn surface_children(e: &Expr) -> Vec<&Expr> {
    let mut out: Vec<&Expr> = Vec::new();
    match &e.kind {
        ExprKind::Prefix { operand, .. } | ExprKind::Postfix { operand, .. } => out.push(operand),
        ExprKind::Infix { lhs, rhs, .. } => {
            out.push(lhs);
            out.push(rhs);
        }
        ExprKind::Junction { items, .. } | ExprKind::SetEnum(items) | ExprKind::Tuple(items) => {
            out.extend(items);
        }
        ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } => out.push(inner),
        ExprKind::Field { record, .. } => out.push(record),
        ExprKind::FnApply { func, args } => {
            out.push(func);
            out.extend(args);
        }
        ExprKind::FnSet { domain, codomain } => {
            out.push(domain);
            out.push(codomain);
        }
        ExprKind::RecordLit(fs) | ExprKind::RecordSet(fs) => {
            out.extend(fs.iter().map(|(_, v)| v));
        }
        ExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push(cond);
            out.push(then_branch);
            out.push(else_branch);
        }
        ExprKind::Case { arms, other } => {
            for a in arms {
                out.push(&a.guard);
                out.push(&a.value);
            }
            out.extend(other.iter().map(AsRef::as_ref));
        }
        ExprKind::Apply { args, .. } => out.extend(args),
        _ => {}
    }
    out
}

impl<'a> Lowerer<'a> {
    /// Build one kernel node from the `n` values its children left on the stack.
    fn build(&mut self, e: &'a Expr, values: &mut Vec<KeraRef>, n: usize) -> Result<KeraRef> {
        let span = e.span;
        let at = values.len().checked_sub(n).ok_or_else(|| {
            LowerError::unsupported("this expression", "internal: value stack underflow", span)
        })?;
        let kids: Vec<KeraRef> = values.split_off(at);
        let take = |i: usize| -> Result<KeraRef> {
            kids.get(i).cloned().ok_or_else(|| {
                LowerError::unsupported("this expression", "internal: missing child", span)
            })
        };

        let built = match &e.kind {
            ExprKind::Paren(_) | ExprKind::Label { .. } => take(0)?,
            ExprKind::Junction { kind, .. } => match kind {
                nixie_tla_syntax::ast::Junct::And => Kera::And(kids).rc(),
                nixie_tla_syntax::ast::Junct::Or => Kera::Or(kids).rc(),
            },
            ExprKind::SetEnum(_) => Kera::SetEnum(kids).rc(),
            ExprKind::Tuple(_) => Kera::Tuple(kids).rc(),
            ExprKind::Field { field, .. } => {
                Kera::FunApp(take(0)?, Kera::Str(Name::from(&field.name)).rc()).rc()
            }
            ExprKind::FnApply { .. } => {
                let f = take(0)?;
                let args: Vec<KeraRef> = kids.iter().skip(1).cloned().collect();
                match args.len() {
                    // `f[a, b]` is `f[<<a, b>>]` in TLA+.
                    0 => {
                        return Err(LowerError::unsupported(
                            "a function application with no argument",
                            "internal",
                            span,
                        ));
                    }
                    1 => Kera::FunApp(f, take(1)?).rc(),
                    _ => Kera::FunApp(f, Kera::Tuple(args).rc()).rc(),
                }
            }
            ExprKind::FnSet { .. } => Kera::FunSet {
                set: take(0)?,
                cod: take(1)?,
            }
            .rc(),
            ExprKind::RecordLit(fs) => {
                let fields = fs
                    .iter()
                    .zip(kids.iter())
                    .map(|((name, _), v)| (name.name.clone(), Arc::clone(v)))
                    .collect();
                Kera::Record(sort_fields(fields)).rc()
            }
            ExprKind::RecordSet(fs) => {
                let fields = fs
                    .iter()
                    .zip(kids.iter())
                    .map(|((name, _), v)| (name.name.clone(), Arc::clone(v)))
                    .collect();
                Kera::RecordSet(sort_fields(fields)).rc()
            }
            ExprKind::If { .. } => Kera::Ite(take(0)?, take(1)?, take(2)?).rc(),
            ExprKind::Case { arms, other } => build_case(arms, other.is_some(), &kids, span)?,
            ExprKind::Apply { head, .. } => {
                let Some(id) = head.base() else {
                    return Err(LowerError::unsupported("an empty name", "internal", span));
                };
                // The Apalache standard-library operators, in Apalache's own
                // order: `StandardLibrary` maps (module, name) to built-ins
                // *before* user definitions are consulted, but a user's own
                // definition of the same name still wins – checked by the
                // caller's `lookup`/`defs` resolution having failed to reach
                // here, and by `apalache_op` refusing shadowed names below
                // at the sites that need it.
                if let Some(k) = self.apalache_op(&id.name, &kids, e.span)? {
                    k
                }
                // The `Bags` standard-module vocabulary desugars to the
                // module's own definitions before anything else sees it.
                else if let Some(k) = self.bag_desugar(&id.name, &kids) {
                    k
                } else {
                    Kera::Opaque(Name::from(id.name.clone()), kids.into()).rc()
                }
            }
            // `A \X B \X C` is a *ternary* product in TLA+ – a set of
            // 3-tuples – not `(A \X B) \X C`, which is a set of pairs whose
            // first component is a pair. The parser makes `\X` associative so
            // the chain parses; flattening it is this step's job, and not
            // doing it produced `{<<<<1, 2>>, 3>>}` where TLC gives
            // `{<<1, 2, 3>>}`.
            //
            // Only associativity-derived nesting is flattened. Explicit
            // parentheses mean the nested reading, and TLA+ distinguishes the
            // two, so a parenthesised left operand is left alone.
            ExprKind::Infix { op, lhs, .. } if op == "\\X" => {
                let a = take(0)?;
                let b = take(1)?;
                let from_assoc = matches!(&lhs.kind, ExprKind::Infix { op: l, .. } if l == "\\X");
                match (from_assoc, a.as_ref()) {
                    (true, Kera::Times(parts)) => {
                        let mut v = parts.clone();
                        v.push(b);
                        Kera::Times(v).rc()
                    }
                    _ => Kera::Times(vec![a, b]).rc(),
                }
            }
            ExprKind::Prefix { op, .. } if op == "ENABLED" && self.enabled_nodes => {
                Kera::Enabled(take(0)?).rc()
            }
            ExprKind::Prefix { op, .. } => build_prefix(op, take(0)?, span)?,
            ExprKind::Postfix { op, .. } => match op.as_str() {
                "'" => Kera::Prime(take(0)?).rc(),
                other => Kera::Opaque(Name::from(other.to_string()), vec![take(0)?].into()).rc(),
            },
            ExprKind::Infix { op, .. } => {
                let (a, b) = (take(0)?, take(1)?);
                if let Some(k) = self.bag_desugar(op, &[Arc::clone(&a), Arc::clone(&b)]) {
                    k
                } else {
                    build_infix(op, a, b, span, &mut self.fresh)?
                }
            }
            ExprKind::Quant { kind, .. } => {
                let names = self.take_binder_names(span);
                let body = kids.last().cloned().ok_or_else(|| {
                    LowerError::unsupported("a quantifier", "internal: no body", span)
                })?;
                let mut acc = body;
                for (i, var) in names.iter().enumerate().rev() {
                    let set = take(i)?;
                    if self.unroll_field_quantifiers
                        && let Some(fields) = field_names_indexed_by(&set, &acc, var)
                    {
                        // `\A f \in {"a", "b"} : P(f)` is `P("a") /\ P("b")`,
                        // and `\E` the disjunction. Each instance is a copy of
                        // the body, so its binders get names of their own.
                        let mut parts = Vec::with_capacity(fields.len());
                        for field in &fields {
                            let instance = subst_term(&acc, var, field);
                            parts.push(self.refresh_binders(&instance));
                        }
                        acc = match kind {
                            QuantKind::Forall => Kera::And(parts),
                            _ => Kera::Or(parts),
                        }
                        .rc();
                        continue;
                    }
                    acc = match kind {
                        QuantKind::Forall => Kera::Forall {
                            var: var.clone(),
                            set,
                            body: acc,
                        },
                        _ => Kera::Exists {
                            var: var.clone(),
                            set,
                            body: acc,
                        },
                    }
                    .rc();
                }
                acc
            }
            ExprKind::SetMap { bounds, .. } => {
                let names = self.take_binder_names(span);
                let expr = kids.last().cloned().ok_or_else(|| {
                    LowerError::unsupported("a set map", "internal: no body", span)
                })?;
                let total: usize = bounds.iter().map(|b| b.patterns.len()).sum();
                if total > 1 {
                    // One binder over the product; see `expand_product_binder`.
                    let Some(var) = names.first().cloned() else {
                        return Err(LowerError::unsupported("a set map", "internal", span));
                    };
                    let doms: Vec<KeraRef> = kids.iter().take(total).cloned().collect();
                    Kera::Map {
                        var,
                        set: Kera::Times(doms).rc(),
                        expr,
                    }
                    .rc()
                } else {
                    let mut acc = expr;
                    for (i, var) in names.iter().enumerate().rev() {
                        acc = Kera::Map {
                            var: var.clone(),
                            set: take(i)?,
                            expr: acc,
                        }
                        .rc();
                    }
                    acc
                }
            }
            ExprKind::FnConstruct { .. } => {
                let names = self.take_binder_names(span);
                let Some(var) = names.first().cloned() else {
                    return Err(LowerError::unsupported("a function", "internal", span));
                };
                let body = kids.last().cloned().ok_or_else(|| {
                    LowerError::unsupported("a function", "internal: no body", span)
                })?;
                // One domain, or a product of them for a multi-variable form.
                let ndomains = kids.len().saturating_sub(1);
                let set = if ndomains <= 1 {
                    take(0)?
                } else {
                    let doms: Vec<KeraRef> = kids.iter().take(ndomains).cloned().collect();
                    Kera::Times(doms).rc()
                };
                Kera::FunDef { var, set, body }.rc()
            }
            ExprKind::Choose { domain, .. } => {
                let names = self.take_binder_names(span);
                let Some(var) = names.first().cloned() else {
                    return Err(LowerError::unsupported("a `CHOOSE`", "internal", span));
                };
                if domain.is_some() {
                    Kera::Choose {
                        var,
                        set: take(0)?,
                        body: take(1)?,
                    }
                    .rc()
                } else {
                    Kera::ChooseUnbounded {
                        var,
                        body: take(0)?,
                    }
                    .rc()
                }
            }
            ExprKind::SetFilter { .. } => {
                let names = self.take_binder_names(span);
                let Some(var) = names.first().cloned() else {
                    return Err(LowerError::unsupported("a set filter", "internal", span));
                };
                Kera::Filter {
                    var,
                    set: take(0)?,
                    pred: take(1)?,
                }
                .rc()
            }
            ExprKind::Except { updates, .. } => build_except(updates, &kids, span)?,
            ExprKind::Action { kind, .. } if self.action_leaves => {
                // `[A]_v` is `A \/ UNCHANGED v` and `<<A>>_v` is `A /\
                // v' # v`, the change read componentwise for a tuple
                // subscript, as `UNCHANGED` reads it. A step term: its
                // unprimed reads are the step's source, its primed ones the
                // step's target – which is what the tableau's step equations
                // give it, as Apalache's `TableauEncoder` give the actions
                // it finds under `[]`/`<>`.
                let action = take(0)?;
                let subscript = take(1)?;
                match kind {
                    nixie_tla_syntax::ast::ActionKind::Stuttering => {
                        Kera::Or(vec![action, Self::step_unchanged(&subscript)]).rc()
                    }
                    nixie_tla_syntax::ast::ActionKind::NonStuttering => {
                        Kera::And(vec![action, Self::step_changed(&subscript)]).rc()
                    }
                }
            }
            other => {
                return Err(LowerError::unsupported(
                    &format!("{}", DescribeKind(other)),
                    "it has no kernel form",
                    span,
                ));
            }
        };
        // A disjunction as written, `A \/ B`, which TLC's walk of `Next`
        // splits into one action per disjunct; `P => Q` is lowered to
        // `~P \/ Q` but is one action to TLC, and `CASE` likewise, so only
        // the junction and the infix are marked.
        let written_disjunction = match &e.kind {
            ExprKind::Junction {
                kind: nixie_tla_syntax::ast::Junct::Or,
                ..
            } => true,
            ExprKind::Infix { op, .. } => op == "\\/",
            _ => false,
        };
        if written_disjunction && self.action_marks.is_some() {
            self.mark_disjunction(&built);
            let operands: Vec<&Expr> = match &e.kind {
                ExprKind::Junction { items, .. } => items.iter().collect(),
                ExprKind::Infix { lhs, rhs, .. } => vec![lhs.as_ref(), rhs.as_ref()],
                _ => Vec::new(),
            };
            if let (Some(module), Kera::Or(kids)) = (self.current_module(), built.as_ref())
                && kids.len() == operands.len()
            {
                for (kid, operand) in kids.iter().zip(operands) {
                    self.mark_operand(kid, actions::Written::inside(module, operand));
                }
            }
        }
        Ok(built)
    }

    fn take_binder_names(&mut self, span: Span) -> Vec<Name> {
        self.binder_names
            .remove(&span.start.offset)
            .unwrap_or_default()
    }
}

/// `CASE p -> a [] q -> b [] OTHER -> c` becomes nested `IF`s.
fn build_case(arms: &[CaseArm], has_other: bool, kids: &[KeraRef], span: Span) -> Result<KeraRef> {
    // Children are guard, value, guard, value, …, then the `OTHER` value.
    let mut acc = if has_other {
        kids.last().cloned().ok_or_else(|| {
            LowerError::unsupported("a `CASE`", "internal: missing `OTHER` value", span)
        })?
    } else {
        // TLA+ leaves `CASE` with no matching arm undefined. Marking it
        // explicitly is the honest lowering: a silent default here would be a
        // fabricated value, which `spec/system/verification.md` §2.4 forbids
        // outright.
        Kera::Opaque(Name::from("$CaseNoMatch".to_string()), Vec::new().into()).rc()
    };
    for i in (0..arms.len()).rev() {
        let guard = kids
            .get(2 * i)
            .cloned()
            .ok_or_else(|| LowerError::unsupported("a `CASE`", "internal: missing guard", span))?;
        let value = kids.get(2 * i + 1).cloned().ok_or_else(|| {
            LowerError::unsupported("a `CASE`", "internal: missing arm value", span)
        })?;
        acc = Kera::Ite(guard, value, acc).rc();
    }
    Ok(acc)
}

/// `[f EXCEPT !p1 = v1, !p2 = v2]` becomes nested single-step updates.
fn build_except(
    updates: &[nixie_tla_syntax::ast::ExceptUpdate],
    kids: &[KeraRef],
    span: Span,
) -> Result<KeraRef> {
    let mut acc = kids
        .first()
        .cloned()
        .ok_or_else(|| LowerError::unsupported("an `EXCEPT`", "internal: no base", span))?;
    let mut at = 1usize;
    for u in updates {
        let path_len: usize = u.path.len();
        let path: Vec<KeraRef> = kids
            .get(at..at + path_len)
            .map(<[KeraRef]>::to_vec)
            .ok_or_else(|| {
                LowerError::unsupported("an `EXCEPT`", "internal: missing path", span)
            })?;
        let value = kids.get(at + path_len).cloned().ok_or_else(|| {
            LowerError::unsupported("an `EXCEPT`", "internal: missing value", span)
        })?;
        at += path_len + 1;
        acc = nest_except(acc, &path, value, span)?;
    }
    Ok(acc)
}

/// `[f EXCEPT !p1 = v1, !p2 = v2]` with its accumulators bound:
/// `LET a0 == f IN LET a1 == [a0 EXCEPT !p1 = v1] IN [a1 EXCEPT !p2 = v2]`,
/// the `@` of the `k`-th update reading `a_k`, what the updates before it
/// left ([`Frame::BindExceptAt::acc`]). The nested form [`build_except`]
/// makes evaluates those updates again at each read of an `@`; bound, each
/// is evaluated once, on its first read. The values are on the stack as
/// `build_except` finds them; `accs` has one name per update.
fn build_except_lets(
    updates: &[nixie_tla_syntax::ast::ExceptUpdate],
    kids: &[KeraRef],
    accs: &[Name],
    span: Span,
) -> Result<KeraRef> {
    let internal = |what: &str| LowerError::unsupported("an `EXCEPT`", what, span);
    if accs.len() != updates.len() {
        return Err(internal("internal: a name per update"));
    }
    let base = kids
        .first()
        .cloned()
        .ok_or_else(|| internal("internal: no base"))?;
    let mut at = 1usize;
    // The `k`-th update on the accumulator before it: `[a_k EXCEPT !pk = vk]`.
    let mut steps: Vec<KeraRef> = Vec::with_capacity(updates.len());
    for (k, u) in updates.iter().enumerate() {
        let path_len: usize = u.path.len();
        let path: Vec<KeraRef> = kids
            .get(at..at + path_len)
            .map(<[KeraRef]>::to_vec)
            .ok_or_else(|| internal("internal: missing path"))?;
        let value = kids
            .get(at + path_len)
            .cloned()
            .ok_or_else(|| internal("internal: missing value"))?;
        at += path_len + 1;
        steps.push(nest_except(
            Kera::Var(accs[k].clone()).rc(),
            &path,
            value,
            span,
        )?);
    }
    // The last update's result is the expression; the others' are bound,
    // `a_{k+1}` to the `k`-th's, innermost the first update's; and `a_0` to
    // the base.
    let Some(mut out) = steps.pop() else {
        return Err(internal("internal: no update"));
    };
    for (k, step) in steps.into_iter().enumerate().rev() {
        out = Kera::Let {
            var: accs[k + 1].clone(),
            value: step,
            body: out,
        }
        .rc();
    }
    Ok(Kera::Let {
        var: accs[0].clone(),
        value: base,
        body: out,
    }
    .rc())
}
fn nest_except(fun: KeraRef, path: &[KeraRef], value: KeraRef, span: Span) -> Result<KeraRef> {
    nixie_base::stack_guard!(Err(crate::error::LowerError::stack_budget_exhausted()));
    let Some((head, rest)) = path.split_first() else {
        return Err(LowerError::unsupported(
            "an `EXCEPT` with an empty path",
            "internal",
            span,
        ));
    };
    if rest.is_empty() {
        return Ok(Kera::Except {
            fun,
            index: Arc::clone(head),
            value,
        }
        .rc());
    }
    let inner_base = Kera::FunApp(Arc::clone(&fun), Arc::clone(head)).rc();
    let inner = nest_except(inner_base, rest, value, span)?;
    Ok(Kera::Except {
        fun,
        index: Arc::clone(head),
        value: inner,
    }
    .rc())
}

/// Whether a lowered argument is a read, or a computation over reads that
/// allocates nothing and branches nowhere: a name, a literal, a value
/// computed ahead of time, a state variable's successor, an application of
/// those, or an arithmetic, a comparison or a connective over them. Its
/// evaluation is a handful of steps wherever it stands, and an inlined
/// body splices it in as it is. Anything else – a constructor, an `EXCEPT`,
/// an `IF`, a quantifier, a `CHOOSE`, a call, a fold – allocates, branches
/// or iterates, and is bound to a name the body forces on its first read
/// ([`Frame::WrapLets`]).
pub(crate) fn is_a_read(t: &KeraRef) -> bool {
    // Explicit stack: the argument is user-controlled, and a lowered term
    // is deep. Shared nodes are visited once.
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![t];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        match t.as_ref() {
            Kera::Var(_) | Kera::Int(_) | Kera::Str(_) | Kera::Bool(_) | Kera::Value(_) => {}
            Kera::Prime(inner) | Kera::Neg(inner) | Kera::Not(inner) => stack.push(inner),
            Kera::FunApp(f, a) | Kera::Eq(f, a) | Kera::In(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            Kera::Arith(_, a, b) | Kera::Cmp(_, a, b) => {
                stack.push(a);
                stack.push(b);
            }
            Kera::And(xs) | Kera::Or(xs) => stack.extend(xs),
            _ => return false,
        }
    }
    true
}

/// Whether a lowered argument is a value for certain: its root is not one
/// of the kinds a formula has. A formula that mentions `'` is an action, or
/// part of one: the successor enumeration walks an action's conjuncts,
/// disjuncts, quantifiers and equations by their shape to find what assigns
/// what, and a bound one would be read as a single guard before the
/// variables it assigns are assigned. An `IF` or a `LET` is either, and is
/// taken to be a formula when it mentions `'`.
pub(crate) fn is_a_value(t: &KeraRef) -> bool {
    // A loop, not a recursion: through the `Memo`s a plan wraps a node in.
    let mut t = t;
    loop {
        match t.as_ref() {
            Kera::Bool(_)
            | Kera::Not(_)
            | Kera::And(_)
            | Kera::Or(_)
            | Kera::Eq(..)
            | Kera::In(..)
            | Kera::Cmp(..)
            | Kera::Forall { .. }
            | Kera::Exists { .. }
            | Kera::Enabled(_)
            | Kera::Ite(..)
            | Kera::Let { .. } => return false,
            Kera::Memo { body, .. } => t = body,
            _ => return true,
        }
    }
}

/// Whether a surface expression reads `@` anywhere below it.
pub(crate) fn mentions_at(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if matches!(e.kind, ExprKind::At) {
            return true;
        }
        stack.extend(e.subexprs());
    }
    false
}

fn build_prefix(op: &str, operand: KeraRef, span: Span) -> Result<KeraRef> {
    let k = match op {
        "~" => Kera::Not(operand),
        "-." => Kera::Neg(operand),
        "SUBSET" => Kera::Powerset(operand),
        "UNION" => Kera::BigUnion(operand),
        "DOMAIN" => Kera::Domain(operand),
        "UNCHANGED" => return Ok(unchanged(operand)),
        "[]" | "<>" => {
            return Err(LowerError::unsupported(
                &format!("the temporal operator `{op}`"),
                "temporal operators describe behaviours, not states; they belong to the \
                 spec's structure rather than to a kernel expression",
                span,
            ));
        }
        "ENABLED" => {
            return Err(LowerError::unsupported(
                "`ENABLED`",
                "it quantifies over successor states and needs the transition relation, \
                 which the kernel does not carry",
                span,
            ));
        }
        // A prefix operator from a standard module with no kernel node of its
        // own. Recorded by name rather than rejected: it is a *primitive* the
        // encoder must implement or decline, not something to expand here.
        // This is not a silent default -- nothing is dropped and nothing is
        // invented, the operator is carried through under its own name.
        other => Kera::Opaque(Name::from(other.to_string()), vec![operand].into()),
    };
    Ok(k.rc())
}

/// `UNCHANGED e` is `e' = e`, componentwise for a tuple, however deep.
fn unchanged(e: KeraRef) -> KeraRef {
    let same = |x: &KeraRef| Kera::Eq(Kera::Prime(Arc::clone(x)).rc(), Arc::clone(x)).rc();
    match tuple_leaves(&e) {
        Some(leaves) => Kera::And(leaves.into_iter().map(same).collect()).rc(),
        None => same(&e),
    }
}

/// The components of a tuple, those of a tuple in it in its place, in
/// order; `None` for a term that is no tuple.
///
/// Two tuples of one shape are equal exactly when these are, pairwise. One
/// level is not enough for `UNCHANGED <<kept, x>>` with `kept == <<a, b>>`:
/// through an instance that replaces `b` by an expression, `<<a, e>>' = <<a,
/// e>>` assigns `a'` to no reader that looks for a variable or a tuple of
/// them, while TLC takes the tuple apart. A tuple met again is not walked
/// again: what is asked of the components is a conjunction or a disjunction,
/// and a shared one may be reached by exponentially many paths.
fn tuple_leaves(e: &KeraRef) -> Option<Vec<&KeraRef>> {
    let Kera::Tuple(items) = e.as_ref() else {
        return None;
    };
    let mut leaves = Vec::with_capacity(items.len());
    let mut walked = std::collections::HashSet::new();
    let mut stack: Vec<&KeraRef> = items.iter().rev().collect();
    while let Some(x) = stack.pop() {
        match x.as_ref() {
            Kera::Tuple(inner) => {
                if walked.insert(Arc::as_ptr(x)) {
                    stack.extend(inner.iter().rev());
                }
            }
            _ => leaves.push(x),
        }
    }
    Some(leaves)
}

fn mk_fresh(counter: &mut usize, base: &str) -> Name {
    *counter += 1;
    Name::from(format!("{base}#{counter}"))
}

fn build_infix(op: &str, a: KeraRef, b: KeraRef, span: Span, fresh: &mut usize) -> Result<KeraRef> {
    let k = match op {
        "=" => Kera::Eq(a, b),
        "/=" => Kera::Not(Kera::Eq(a, b).rc()),
        "\\in" => Kera::In(a, b),
        "\\notin" => Kera::Not(Kera::In(a, b).rc()),
        "/\\" => Kera::And(vec![a, b]),
        "\\/" => Kera::Or(vec![a, b]),
        "=>" => Kera::Or(vec![Kera::Not(a).rc(), b]),
        "<=>" => Kera::Eq(a, b),
        "\\cup" => Kera::SetBin(SetOp::Union, a, b),
        "\\cap" => Kera::SetBin(SetOp::Intersect, a, b),
        "\\" => Kera::SetBin(SetOp::Difference, a, b),
        "\\subseteq" => {
            // The one set relation without a kernel node: it is a quantifier
            // in every encoding, so expanding it here loses nothing. The
            // binder is fresh per expansion, from the lowerer's own counter:
            // a fixed name made every `\subseteq` in a formula share one
            // variable, and the binder-uniqueness invariant then declined
            // the whole specification (`a \subseteq b /\ c \subseteq d`).
            let v = mk_fresh(fresh, "sub");
            Kera::Forall {
                var: v.clone(),
                set: a,
                body: Kera::In(Kera::Var(v).rc(), b).rc(),
            }
        }
        ".." => Kera::Range(a, b),
        "\\X" => Kera::Times(vec![a, b]),
        "+" => Kera::Arith(ArithOp::Add, a, b),
        "-" => Kera::Arith(ArithOp::Sub, a, b),
        "*" => Kera::Arith(ArithOp::Mul, a, b),
        "\\div" => Kera::Arith(ArithOp::Div, a, b),
        "%" => Kera::Arith(ArithOp::Mod, a, b),
        "^" => Kera::Arith(ArithOp::Exp, a, b),
        "<" => Kera::Cmp(CmpOp::Lt, a, b),
        "<=" => Kera::Cmp(CmpOp::Le, a, b),
        ">" => Kera::Cmp(CmpOp::Gt, a, b),
        ">=" => Kera::Cmp(CmpOp::Ge, a, b),
        "~>" | "-+->" | "\\cdot" => {
            return Err(LowerError::unsupported(
                &format!("the operator `{op}`"),
                "it relates behaviours or actions, which is spec structure rather than a \
                 kernel expression",
                span,
            ));
        }
        // Apalache's function constructors, exact at the kernel: `:>` builds
        // a one-entry function and `@@` merges with the right side winning.
        // Both are value-level, so the already-lowered operands are exactly
        // what the constructors want. A local definition of the same name
        // cannot exist (these are operators, not names a module can rebind
        // in scope). `:=`, Apalache's assignment, is equality – see
        // `apalache_op`.
        ":>" => Kera::FunDef {
            var: mk_fresh(fresh, "apa_dom"),
            set: Kera::SetEnum(vec![a]).rc(),
            body: b,
        },
        ":=" => Kera::Eq(a, b),
        "@@" => {
            let var = mk_fresh(fresh, "apa_e");
            let e = Kera::Var(var.clone()).rc();
            let dom = Kera::SetBin(
                SetOp::Union,
                Kera::Domain(a.clone()).rc(),
                Kera::Domain(b.clone()).rc(),
            )
            .rc();
            // LEFT wins on a shared key: Apalache's own rewire tests
            // `x \in DOMAIN f1` first (`__rewire_tlc_in_apalache.tla:38`),
            // and TLC's module agrees – the first test of this change had
            // it backwards.
            let in_f = Kera::In(Arc::clone(&e), Kera::Domain(a.clone()).rc()).rc();
            let read_f = Kera::FunApp(a, Arc::clone(&e)).rc();
            let read_g = Kera::FunApp(b, Arc::clone(&e)).rc();
            let body = Kera::Ite(in_f, read_f, read_g).rc();
            Kera::FunDef {
                var,
                set: dom,
                body,
            }
        }
        // An infix operator from a standard module -- `\o` from `Sequences`,
        // `\oplus` from a user's own module. Carried through by name for
        // the encoder to implement or decline. See the note in
        // `build_prefix`.
        other => Kera::Opaque(Name::from(other.to_string()), vec![a, b].into()),
    };
    Ok(k.rc())
}

/// Names a surface node for a diagnostic.
struct DescribeKind<'a>(&'a ExprKind);

impl core::fmt::Display for DescribeKind<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let s = match self.0 {
            ExprKind::Action { .. } => "a subscripted action (`[A]_v` / `<<A>>_v`)",
            ExprKind::Fairness { .. } => "a fairness condition (`WF_` / `SF_`)",
            ExprKind::Lambda { .. } => "a bare `LAMBDA`",
            ExprKind::AssumeProve { .. } => "an `ASSUME` … `PROVE` sequent",
            ExprKind::Qualified { .. } => "an instance-qualified expression",
            ExprKind::UnboundedQuant { .. } => "an unbounded quantifier",
            _ => "this construct",
        };
        f.write_str(s)
    }
}

/// The fold an operator name denotes, if it is one of Apalache's.
///
/// Only the two whose signatures `Apalache.tla` pins down, under either name:
/// `ApaFoldSet` is what a specification writes, and `__ApalacheFoldSet` is
/// what Apalache's rewired community modules (`SequencesExt`, `Functions`,
/// `FiniteSetsExt`, `Bags`) call – their text on the search path carries a
/// dummy body for it (`__v`), which inlined would fold to nothing. The
/// community modules' `FoldSet` / `FoldLeft` take their operator differently,
/// and reading one signature as another would fold the wrong argument
/// silently, so they are deliberately not guessed at here.
fn fold_kind(name: &str, argc: usize) -> Option<FoldOver> {
    match (name, argc) {
        ("ApaFoldSet" | "__ApalacheFoldSet", 3) => Some(FoldOver::Set),
        ("ApaFoldSeqLeft" | "__ApalacheFoldSeq", 3) => Some(FoldOver::SeqLeft),
        _ => None,
    }
}

/// Whether `e` mentions `name` anywhere.
///
/// A definition that refers to itself is recursive, and must not be inlined
/// into itself. Walked with an explicit stack: the expression is user input.
/// The field names a bound variable ranges over, when it indexes something
/// ([`Lowerer::with_field_unrolling`]): the set must be a literal of strings,
/// and the body must apply something to the variable.
fn field_names_indexed_by(set: &KeraRef, body: &KeraRef, var: &Name) -> Option<Vec<KeraRef>> {
    let Kera::SetEnum(elems) = set.as_ref() else {
        return None;
    };
    if elems.is_empty() || !elems.iter().all(|e| matches!(e.as_ref(), Kera::Str(_))) {
        return None;
    }
    let mut seen: crate::eval::Set<*const Kera> = crate::eval::Set::default();
    let mut stack = vec![body];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        if let Kera::FunApp(_, index) = t.as_ref()
            && matches!(index.as_ref(), Kera::Var(n) if n == var)
        {
            return Some(elems.clone());
        }
        stack.extend(t.children());
    }
    None
}

/// Whether `e` names `name`, as a bare name or the head of an application.
///
/// A **qualified** name does not count: `P!HoldReq(l)` in `HoldReq(l) ==
/// Drives(l) /\ ExOnly(P!HoldReq(l))` is Provider's operator through an
/// instance, not this definition's own call. Counted, it marked `HoldReq`
/// recursive, and the explicit engine called it rather than inlined it: an
/// action-level body read as a guard, which reads `flight'` before the
/// action assigns it.
fn mentions_name(e: &Expr, name: &str) -> bool {
    let mut stack = vec![e];
    let mut budget = 1_000_000usize;
    while let Some(t) = stack.pop() {
        match budget.checked_sub(1) {
            Some(b) => budget = b,
            // Past the budget, assume it does: keeping a recursion that is not
            // there costs a declined specification, inlining one that is costs
            // the lowering budget and a far worse diagnostic.
            None => return true,
        }
        let bare = |q: &nixie_tla_syntax::ast::QualName| {
            !q.is_qualified() && q.base().is_some_and(|i| i.name == name)
        };
        match &t.kind {
            ExprKind::Name(q) if bare(q) => return true,
            ExprKind::Apply { head, .. } if bare(head) => return true,
            _ => {}
        }
        stack.extend(surface_children(t));
    }
    false
}
