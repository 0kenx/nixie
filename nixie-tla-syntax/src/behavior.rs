//! Reading the behaviour formula a TLC configuration names (issue #46).
//!
//! A `.cfg` says how the system moves in one of two ways: `INIT Init` with
//! `NEXT Next`, or `SPECIFICATION Spec`, where `Spec` is nearly always
//!
//! ```text
//! Spec == Init /\ [][Next]_vars
//! ```
//!
//! and is often followed by fairness conjuncts (`/\ WF_vars(Next)`). This
//! module reads such a formula for what a bounded check needs – the names of
//! the initial predicate and of the next-state action – and **names every
//! conjunct it cannot preserve**, instead of silently keeping the two it can.
//!
//! # What the two reference tools do
//!
//! * TLC (`tlc2.tool.impl.SpecProcessor.processConfigSpec`) walks the
//!   conjuncts. Each constant- or state-level one becomes an initial
//!   predicate, the single `[A]_v` contributes `A` – the action *inside* the
//!   brackets – as the next-state predicate, any other temporal conjunct is
//!   kept for liveness checking, and an action-level conjunct is an error.
//! * Apalache (`ConfigurationPassImpl.extractFromSpec`) flattens nested
//!   conjunctions, requires exactly one `Init` and one `[][Next]_vars`, both
//!   bare definition names, in either order – and warns while **ignoring**
//!   fairness.
//!
//! # Why `[][Next]_vars` reduces to `Next`
//!
//! `[Next]_vars` is `Next \/ UNCHANGED vars`. A stuttering step leaves the
//! state as it was, so the states a behaviour of `Init /\ [][Next]_vars`
//! visits are exactly the states a behaviour of `Init /\ [][Next]` visits:
//! the same sequence minus the repeats. A state invariant therefore holds of
//! one iff it holds of the other, and so does the deadlock question as both
//! reference tools pose it – a state with no `Next`-successor is reported as
//! a deadlock under `SPECIFICATION Spec` exactly as under `INIT`/`NEXT`
//! (TLC's well-known behaviour for a spec that permits stuttering; Apalache's
//! `--deadlock` default). Checking the two configurations the same way is
//! parity, not an approximation.
//!
//! # What is kept out of the check, and what is said about it
//!
//! A **fairness** conjunct (`WF_vars(Next)`, `\A p \in P : SF_vars(A(p))`)
//! restricts behaviours by their infinite tails. It removes no state from
//! any finite prefix a bounded check examines, so for a state invariant –
//! and for the deadlock question as both reference tools pose it – the
//! safety fragment gives the same answer. That is why TLC checks invariants
//! on the states `Init`/`Next` reach whatever fairness the specification
//! states, and why Apalache *warns and ignores* fairness in a
//! `SPECIFICATION`. The decomposition therefore **reports** the fairness
//! clauses it found ([`SafetyForm::fairness`]) and still returns the two
//! roles; the caller decides what a check may assume them away for. For a
//! **liveness** property it may not: an unfair lasso is not a behaviour of
//! the specification, and a lasso search that ignored the clause would
//! report it as a counterexample. The lasso checker therefore **assumes**
//! each clause there (issue #47), from the syntax the clause carries
//! ([`FairnessClause::expr`]); what it cannot assume faithfully, it declines
//! by name.
//!
//! Any other temporal conjunct is different in kind. `[]P` excludes states,
//! `[]A` excludes steps, `<>P` and `P ~> Q` say things no bounded unrolling
//! reproduces: ignoring one changes the question, so each is **refused by
//! name** – with its text and its place in the module – never dropped. So
//! is an action-level conjunct, a second `[][A]_v` (TLC refuses that too),
//! and a formula with no transition or no initial predicate at all.
//!
//! # Roles written inline
//!
//! TLC does not insist that the two roles be definitions' names: whatever
//! stands inside the brackets is the next-state predicate (`[Next \/
//! Terminate]_v`, the dag-consensus specs' shape) and every state-level
//! conjunct is an initial predicate (`PrintT(R) /\ Spec`, or `x = TRUE /\
//! Init`). Both are returned as [`RoleSource::Expr`], read in the module
//! the conjunct was written in like a name; Apalache's canonical form wants
//! one name for each and refuses the rest.

use crate::ast::{ActionKind, Expr, ExprKind, FairnessKind, Junct, QuantKind, UnitKind};
use crate::span::Span;
use crate::{Level, LevelReport, LoadedSpec, Module};

/// The safety fragment of a behaviour specification, as the roles a bounded
/// check needs them.
///
/// The roles are **not** resolved here: each means what it means in the
/// module its conjunct was written in. A model file that extends the
/// specification and redefines `Init` does not change what `Spec` says, and
/// a checker that resolved the names at its own root would check the model's
/// `Init` against the specification's `Next`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SafetyForm<'m> {
    /// The initial predicate: every state-level conjunct of the formula,
    /// conjoined – as TLC reads them. Usually one, a name.
    pub init: Vec<RoleSource<'m>>,
    /// The next-state action: whatever stands inside the `[][A]_v` brackets.
    pub next: RoleSource<'m>,
    /// The fairness conjuncts the formula also carries, in source order.
    ///
    /// A bounded check does not assume them. For a state invariant that costs
    /// nothing (see the module docs); for a liveness property it is the
    /// difference between a counterexample and an unfair behaviour, so the
    /// checker assumes them there (issue #47) – which needs each clause's
    /// syntax, hence [`FairnessClause::expr`].
    pub fairness: Vec<FairnessClause<'m>>,
    /// The subscript of the `[][Next]_vars` conjunct, as written: the state
    /// function a stuttering step leaves unchanged. A bounded safety check
    /// has no use for it (the module docs); a liveness check has – a lasso
    /// of `Init /\ [][Next]_vars` may stutter, and it stutters on **these**
    /// variables (issue #51). Read through the instance the roles are, when
    /// they are ([`SafetyForm::through`]).
    pub subscript: Option<&'m Expr>,
    /// The conjuncts guarded by a constant (`Fair => WF_vars(A)`, `IF Fair
    /// THEN … ELSE …`) whose guard the configuration's constants settled,
    /// in source order: what was assumed and what was dropped, for the
    /// checker to say out loud. Empty for [`safety_form`], which is given no
    /// constants.
    pub settled: Vec<SettledGuard>,
}

/// A conjunct of the behaviour formula guarded by a constant-level formula
/// that the configuration's constants decide.
///
/// `C => F` with `C` true is `F`, and with `C` false it is `TRUE`: a
/// conjunct that adds nothing. `IF C THEN F ELSE G` is the branch `C`
/// selects. Both readings are the formula's meaning once its constants are
/// fixed, which is all TLC does when it reads the same specification under
/// the same configuration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SettledGuard {
    /// The guarded conjunct, briefly rendered.
    pub rendered: String,
    /// Where it is.
    pub span: Span,
    /// What the guard evaluated to.
    pub holds: bool,
}

impl<'m> SafetyForm<'m> {
    /// The module the formula's roles are read in: that of the next-state
    /// action, which is where the canonical `Init /\ [][Next]_vars` is
    /// written even through a chain of abbreviations.
    #[must_use]
    pub fn home(&self) -> &'m Module {
        self.next.home()
    }

    /// The initial predicate's one name, when it is a single definition.
    #[must_use]
    pub fn init_name(&self) -> Option<&str> {
        match self.init.as_slice() {
            [RoleSource::Name { name, .. }] => Some(name),
            _ => None,
        }
    }

    /// The next-state action's name, when it is a definition.
    #[must_use]
    pub fn next_name(&self) -> Option<&str> {
        match &self.next {
            RoleSource::Name { name, .. } => Some(name),
            RoleSource::Expr { .. } => None,
        }
    }

    /// The named instances the roles are read through, outermost first, when
    /// the behaviour formula is a member of one (`Spec == Y!Spec`): the
    /// subscript is read through them too. Empty at the root.
    #[must_use]
    pub fn through(&self) -> &[String] {
        self.next.through()
    }
}

/// One role of the safety fragment: a definition's name, or a formula the
/// specification writes inline.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RoleSource<'m> {
    /// A zero-argument definition, read in `home`'s scope.
    Name {
        /// The definition's name.
        name: String,
        /// The module whose scope the name is read in.
        home: &'m Module,
        /// The named instances the name is read through, outermost first,
        /// when the behaviour formula is a member of one (`Spec == Y!Spec`,
        /// whose own `Spec` may be another's member): the role is then
        /// `Y!Init`, `Y!Next`, lowered under their substitutions. Empty at
        /// the root.
        through: Vec<String>,
    },
    /// A formula written in the specification itself (`[Next \/ Terminate]_v`
    /// has `Next \/ Terminate` for its action), read in `home`'s scope.
    Expr {
        /// The formula.
        expr: &'m Expr,
        /// The module whose scope its names are read in.
        home: &'m Module,
        /// The named instances the formula is read through ([`Self::Name`]'s
        /// `through`); empty at the root.
        through: Vec<String>,
    },
}

impl<'m> RoleSource<'m> {
    /// The module the role is read in.
    #[must_use]
    pub fn home(&self) -> &'m Module {
        match self {
            Self::Name { home, .. } | Self::Expr { home, .. } => home,
        }
    }

    /// The instances the role is read through, outermost first: a named one
    /// by its name, an unnamed one as [`unnamed_instance`] has it.
    #[must_use]
    pub fn through(&self) -> &[String] {
        match self {
            Self::Name { through, .. } | Self::Expr { through, .. } => through,
        }
    }

    /// The role as a line names it: the definition's name, or the formula
    /// rendered briefly and marked as written inline.
    #[must_use]
    pub fn describe(&self) -> String {
        match self {
            Self::Name { name, through, .. } => {
                let mut path = written(through);
                path.push(name);
                path.join("!")
            }
            Self::Expr { expr, through, .. } => {
                let mut path = written(through);
                match bare_name(expr) {
                    // A name the instanced module sees and does not define.
                    Some(name) => {
                        path.push(name);
                        path.join("!")
                    }
                    None if path.is_empty() => format!("{} (written inline)", brief(expr)),
                    None => format!(
                        "{} (written inline, read through `{}`)",
                        brief(expr),
                        path.join("!")
                    ),
                }
            }
        }
    }
}

/// One fairness conjunct of a behaviour specification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FairnessClause<'m> {
    /// Whether every fairness operator in the clause is `WF` (`SF` mixes in
    /// otherwise).
    pub weak: bool,
    /// Whether the clause is quantified over a set – `\A p \in P :
    /// WF_vars(A(p))`, the per-process idiom.
    pub quantified: bool,
    /// The clause, briefly rendered – `WF_x(Next2)`, `\A … : WF_vars(A(…))`.
    pub rendered: String,
    /// Where it is.
    pub span: Span,
    /// The conjunct's own syntax: the `WF`/`SF` node, or the `\A` that
    /// quantifies one (or a conjunction of several). What a checker that
    /// **assumes** the clause lowers (issue #47).
    pub expr: &'m Expr,
    /// The module the conjunct was written in, where its names resolve.
    pub home: &'m Module,
    /// The named instances the clause is read through, outermost first,
    /// when the behaviour formula is a member of one (`Spec == Y!Spec`, with
    /// `Fairness` a conjunct of `Y!Spec`'s body): each `WF`/`SF` node is
    /// lowered through them, under their substitutions. Empty at the root.
    /// A clause that is itself a member (`K!Fairness`) does not count its
    /// own instance here: `expr` names it.
    pub through: Vec<String>,
}

/// A definition visible by bare name in a module, and where it lives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VisibleDef<'m> {
    /// The module that defines it – the scope its body's names resolve in.
    pub module: &'m Module,
    /// Its parameters. Empty for the definitions a role can name.
    pub params: &'m [crate::ast::OpDecl],
    /// Its body.
    pub body: &'m Expr,
    /// The **unnamed** instance it is visible through, with the module that
    /// writes the instance, when it is a member of one: its body means what
    /// it does under that instance's substitution, and a reader that takes
    /// the body takes [`Self::through`] with it.
    pub instance: Option<(&'m Module, &'m crate::ast::Instance)>,
}

impl VisibleDef<'_> {
    /// The instances the body is read through, as [`RoleSource::through`]
    /// names them: the unnamed one, or none.
    #[must_use]
    pub fn through(&self) -> Vec<String> {
        self.instance
            .map(|(_, i)| unnamed_instance(&i.module.name))
            .into_iter()
            .collect()
    }
}

/// How a path of instances (`through`) names the unnamed `INSTANCE module`:
/// by what no identifier is. A module instantiated twice without a name in
/// one scope would define every name twice, which TLA+ forbids.
#[must_use]
pub fn unnamed_instance(module: &str) -> String {
    format!("{UNNAMED}{module}")
}

/// The module of an unnamed instance, where `step` of a path is one.
#[must_use]
pub fn unnamed_instance_module(step: &str) -> Option<&str> {
    step.strip_prefix(UNNAMED)
}

const UNNAMED: &str = "INSTANCE ";

/// A path as the specification writes it: an unnamed instance adds nothing
/// to a member's name.
fn written(through: &[String]) -> Vec<&str> {
    through
        .iter()
        .map(String::as_str)
        .filter(|s| unnamed_instance_module(s).is_none())
        .collect()
}

/// The modules whose definitions `module` sees by bare name, **dependency
/// first**: a module appears after everything it transitively extends and
/// `module` itself is last, so a later entry shadows an earlier one.
///
/// `EXTENDS` re-exports, so the closure is transitive. `module` is included
/// even when nothing it extends was loaded (a single parsed file): its own
/// definitions are its.
#[must_use]
pub fn extends_closure<'m>(spec: &'m LoadedSpec, module: &'m Module) -> Vec<&'m Module> {
    // Breadth-first from `module`, then reversed: every module a module
    // extends is discovered after it, so reversing leaves each one after
    // all of its own imports.
    let mut order: Vec<&Module> = Vec::new();
    let mut queue: std::collections::VecDeque<&Module> = Default::default();
    queue.push_back(module);
    let mut seen: std::collections::HashSet<&str> = std::collections::HashSet::new();
    while let Some(cur) = queue.pop_front() {
        if !seen.insert(cur.name.name.as_str()) {
            continue;
        }
        for e in cur.extends() {
            if let Some((_, m)) = spec.modules.iter().find(|(n, _)| n == &e.name) {
                queue.push_back(m);
            }
        }
        order.push(cur);
    }
    order.reverse();
    order
}

/// The definition `name` resolves to in `module`'s scope, when a role may
/// name it: a zero-argument operator definition of the module itself, of an
/// **unnamed** instance, or of a module it transitively extends – an
/// unnamed instance of one of those included, as `EXTENDS` re-exports what
/// an instance defines, unless it is `LOCAL`.
///
/// An unnamed `INSTANCE M WITH …` makes `M`'s members visible without a
/// prefix, which is how model files are written (`MC.tla`: `INSTANCE
/// ChangRoberts`, then `MC.cfg`: `SPECIFICATION Spec`). A member of a
/// *named* instance is not found, deliberately: it is written `I!Spec`, and
/// the roles derived from it would have to resolve through the same
/// substitution. That path this lookup does not take, so the caller declines
/// by name rather than half-resolving.
///
/// The definition's own parameters are returned unchecked: a caller that
/// needs a zero-argument one looks at [`VisibleDef::params`].
#[must_use]
pub fn visible_definition<'m>(
    spec: &'m LoadedSpec,
    module: &'m Module,
    name: &str,
) -> Option<VisibleDef<'m>> {
    let own = |m: &'m Module| -> Option<VisibleDef<'m>> {
        m.units.iter().find_map(|u| match &u.kind {
            UnitKind::OpDef {
                name: n,
                params,
                body,
                ..
            } if n.name == name => Some(VisibleDef {
                module: m,
                params,
                body,
                instance: None,
            }),
            _ => None,
        })
    };
    let instanced = |m: &'m Module| -> Option<VisibleDef<'m>> {
        m.units.iter().find_map(|u| match &u.kind {
            UnitKind::Instance { local, instance } if !local || std::ptr::eq(m, module) => {
                let (_, target) = spec
                    .modules
                    .iter()
                    .find(|(n, _)| *n == instance.module.name)?;
                Some(VisibleDef {
                    instance: Some((m, instance)),
                    ..own(target)?
                })
            }
            _ => None,
        })
    };
    // Nearest first: `module`, then what it extends in source order, then
    // what those extend. TLA+ forbids one name in two extended modules, so
    // the order decides only which is reported, and decides it the same way
    // every time.
    extends_closure(spec, module)
        .iter()
        .rev()
        .find_map(|m| own(m).or_else(|| instanced(m)))
}

/// Why a `SPECIFICATION` formula could not be reduced to its safety fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BehaviorFormError {
    /// No visible definition carries the name the configuration gave.
    NoSuchDefinition(String),
    /// The definition takes parameters; a behaviour specification has none.
    HasParameters {
        /// The definition's name.
        name: String,
        /// How many parameters it takes.
        arity: usize,
    },
    /// There is no `[][Next]_vars` conjunct, so there is no transition to
    /// unroll (`Spec == Init`), or no state-level one, so there is no initial
    /// predicate (`Spec == [][Next]_vars` alone).
    NoSafetyPair {
        /// What is missing.
        missing: &'static str,
        /// The formula, briefly rendered.
        rendered: String,
        /// Where the formula is.
        span: Span,
    },
    /// A conjunct a bounded check cannot preserve.
    Unsupported(UnsupportedClause),
}

/// A conjunct of the behaviour formula that an `Init`/`Next` unrolling
/// cannot reproduce.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnsupportedClause {
    /// A second `[][A]_v`. TLC refuses this too: two next-state relations
    /// do not say which one the other's states come from.
    TwoNextState {
        /// The first one's action, as a diagnostic names it.
        first: String,
        /// Where the second is.
        span: Span,
    },
    /// Any other conjunct: temporal (`[]P`, `<>P`, `P ~> Q`, `\AA x : …`)
    /// or action-level (`x' # x`, which TLC refuses too), or a name this
    /// lookup does not resolve.
    Other {
        /// The conjunct, briefly rendered.
        rendered: String,
        /// Where it is.
        span: Span,
    },
}

impl core::fmt::Display for BehaviorFormError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for BehaviorFormError {}

impl BehaviorFormError {
    /// The diagnostic, naming the offending clause and where it is.
    #[must_use]
    pub fn message(&self) -> String {
        match self {
            Self::NoSuchDefinition(name) => {
                format!("the module has no zero-argument definition named `{name}`")
            }
            Self::HasParameters { name, arity } => {
                format!("`{name}` takes {arity} argument(s); a behaviour specification takes none")
            }
            Self::NoSafetyPair {
                missing,
                rendered,
                span,
            } => format!(
                "no {missing} in `{rendered}` ({span}); the supported form is \
                 `Init /\\ [][Next]_vars`"
            ),
            Self::Unsupported(u) => match u {
                UnsupportedClause::TwoNextState { first, span } => format!(
                    "a second `[][Next]_vars` conjunct ({span}): `{first}` is already the \
                     next-state action"
                ),
                UnsupportedClause::Other { rendered, span } => {
                    format!("the conjunct `{rendered}` ({span})")
                }
            },
        }
    }
}

/// Decompose the behaviour formula `name` into its safety fragment.
///
/// `levels` are the per-module level reports ([`crate::check_spec`]). They
/// are consulted for one distinction only: a bare name that *is* an initial
/// predicate (`Init`) from one that abbreviates a temporal conjunct
/// (`Spec == Init /\ Safety`, with `Safety == [][Next]_vars`). The latter is
/// descended into, as TLC does.
///
/// # Errors
///
/// [`BehaviorFormError::NoSuchDefinition`] when nothing visible carries the
/// name, [`BehaviorFormError::HasParameters`] when it is parametrized;
/// otherwise the first conjunct, in source order, that cannot be preserved –
/// a temporal clause other than fairness, an action-level one – or a formula
/// with no safety pair in it at all. Fairness is not an error: it is
/// reported in [`SafetyForm::fairness`]. A state-level conjunct that is not
/// a name and an action inside the brackets that is not a name are roles
/// too ([`RoleSource::Expr`]), as they are for TLC.
pub fn safety_form<'m>(
    spec: &'m LoadedSpec,
    module: &'m Module,
    levels: &[(String, LevelReport)],
    name: &str,
) -> Result<SafetyForm<'m>, BehaviorFormError> {
    safety_form_under(spec, module, levels, name, &|_| None)
}

/// [`safety_form`], with the configuration's constants: `constant(name)` is
/// the boolean value the configuration gives the `CONSTANT` `name`, if it
/// gives it one. A `CONSTANT x <- Def` replacement is not seen here; a guard
/// that names `x` is read as the module defines it, which is not what the
/// checker will lower – [`safety_form_configured`] reads it as replaced.
///
/// # Errors
///
/// As [`safety_form`].
pub fn safety_form_under<'m>(
    spec: &'m LoadedSpec,
    module: &'m Module,
    levels: &[(String, LevelReport)],
    name: &str,
    constant: &dyn Fn(&str) -> Option<bool>,
) -> Result<SafetyForm<'m>, BehaviorFormError> {
    safety_form_configured(spec, module, levels, name, constant, &|_| None)
}

/// [`safety_form_under`], with the configuration's replacements too:
/// `replaced(name)` is the definition a `CONSTANT name <- Def` line of the
/// configuration puts in `name`'s place, as the root sees it.
///
/// A conjunct guarded by a formula of the configuration's constants – `Fair
/// => WF_vars(A)`, `IF Fair THEN … ELSE …`, with `~`, `/\`, `\/`, `=>`,
/// `<=>`, `TRUE` and `FALSE` around them, and a zero-argument definition
/// standing for one (`Owed == Returns`, as `BuiltServices` writes its
/// guarded fairness) – is settled before it is classified: the conjunct it
/// stands for when the guard holds is classified in its place, and one
/// whose guard fails is dropped (`FALSE => F` is `TRUE`). Each is recorded
/// in [`SafetyForm::settled`]. A definition the guard names is read as the
/// configuration has it: replaced first, as the lowering will have it
/// (`RestartIsOwed <- Mut_NoRestart` makes `BuiltServices`' guard `FALSE`,
/// and the fairness it guarded is none – read as the module's own `Returns`,
/// it was assumed, and a property the mutant breaks was proved). A guard
/// that does not fold, because it names a constant the configuration leaves
/// open or anything else, is refused by name exactly as [`safety_form`]
/// refuses it.
///
/// # Errors
///
/// As [`safety_form`].
pub fn safety_form_configured<'m>(
    spec: &'m LoadedSpec,
    module: &'m Module,
    levels: &[(String, LevelReport)],
    name: &str,
    constant: &dyn Fn(&str) -> Option<bool>,
    replaced: &dyn Fn(&str) -> Option<VisibleDef<'m>>,
) -> Result<SafetyForm<'m>, BehaviorFormError> {
    let def = visible_definition(spec, module, name)
        .ok_or_else(|| BehaviorFormError::NoSuchDefinition(name.to_string()))?;
    if !def.params.is_empty() {
        return Err(BehaviorFormError::HasParameters {
            name: name.to_string(),
            arity: def.params.len(),
        });
    }
    // A name's level is read in the report of the module that **defines**
    // it: a module's report lists its own definitions only, and the ones it
    // extends are visible by bare name too. Computed, not only trusted: a
    // level is a lower bound, which is all the walk needs (see `classify`).
    let level_of = |m: &Module, n: &str| -> Option<Level> {
        let def = visible_definition(spec, m, n)?;
        levels
            .iter()
            .find(|(mn, _)| mn == &def.module.name.name)
            .and_then(|(_, r)| r.level_of(n))
    };
    let mut walk = Walk {
        spec,
        level_of: &level_of,
        constant,
        replaced,
        descended: 0,
    };
    let mut parts = Parts::default();
    walk.conjuncts(&def, &mut parts)?;
    parts.finish(def.body)
}

/// The classification of the conjuncts seen so far.
#[derive(Default)]
struct Parts<'m> {
    /// The state-level conjuncts, each with the module it was written in.
    init: Vec<RoleSource<'m>>,
    /// The `[][A]_v` conjunct's action, likewise, when one was seen – and
    /// the subscript `_v`, which a liveness check reads.
    next: Option<(RoleSource<'m>, &'m Expr)>,
    /// The fairness conjuncts seen, in source order.
    fairness: Vec<FairnessClause<'m>>,
    /// The constant guards settled, in source order.
    settled: Vec<SettledGuard>,
}

impl<'m> Parts<'m> {
    fn finish(self, root: &Expr) -> Result<SafetyForm<'m>, BehaviorFormError> {
        let Self {
            init,
            next,
            fairness,
            settled,
        } = self;
        // Each role is read where **its** conjunct was written: through a
        // chain of abbreviations (`MC.tla`: `spec_… == Spec`) that is the
        // module holding the canonical formula, not the one naming it – and
        // that module's own `Init` is what the formula means there.
        match (init, next) {
            (init, Some((next, subscript))) if !init.is_empty() => Ok(SafetyForm {
                init,
                next,
                fairness,
                subscript: Some(subscript),
                settled,
            }),
            (init, Some(_)) => {
                let _ = init;
                Err(BehaviorFormError::NoSafetyPair {
                    missing: "state-level conjunct to unroll from",
                    rendered: brief(root),
                    span: root.span,
                })
            }
            // No transition: `Spec == Init` on its own is a set of states,
            // not something a bounded check can step.
            (_, None) => Err(BehaviorFormError::NoSafetyPair {
                missing: "`[][Next]_vars` conjunct",
                rendered: brief(root),
                span: root.span,
            }),
        }
    }
}

/// One decomposition pass. `descended` counts the abbreviations
/// (`Safety == [][Next]_v`) walked through: bodies are visited iteratively,
/// but a module whose definition names itself (`Spec == Spec`) must not loop.
struct Walk<'s, 'f> {
    spec: &'s LoadedSpec,
    level_of: &'f dyn Fn(&'s Module, &str) -> Option<Level>,
    /// The configuration's boolean constants ([`safety_form_under`]).
    constant: &'f dyn Fn(&str) -> Option<bool>,
    /// The configuration's `<-` replacements ([`safety_form_configured`]).
    replaced: &'f dyn Fn(&str) -> Option<VisibleDef<'s>>,
    descended: usize,
}

/// How many abbreviations one formula may pass through before the walk
/// calls it a cycle and reports the name.
const MAX_ABBREVIATIONS: usize = 32;

/// How many definitions a guard may stand behind before the walk stops
/// folding it (`Owed == Returns`, `Returns == Owed` is no formula).
const MAX_GUARD_DEFINITIONS: usize = 32;

/// An instance a conjunct is read through: how a path names it, the module
/// that writes the `INSTANCE`, and the clause.
#[derive(Clone)]
struct Step<'s> {
    name: String,
    source: &'s Module,
    instance: &'s crate::ast::Instance,
}

/// The path `steps` make, for the lowering ([`RoleSource::through`]).
fn names_of(steps: &[Step<'_>]) -> Vec<String> {
    steps.iter().map(|s| s.name.clone()).collect()
}

/// `steps`, and the unnamed instance `def` is visible through, if any.
fn into_definition<'s>(steps: &[Step<'s>], def: &VisibleDef<'s>) -> Vec<Step<'s>> {
    let mut out = steps.to_vec();
    out.extend(def.instance.map(|(source, instance)| Step {
        name: unnamed_instance(&instance.module.name),
        source,
        instance,
    }));
    out
}

/// A conjunct still to classify: the module it is written in, and the
/// instances it is read through, outermost first.
type Conjunct<'s> = (&'s Module, &'s Expr, Vec<Step<'s>>);

impl<'s, 'f> Walk<'s, 'f> {
    /// Whether `q`, a member of a named instance `module` declares, is a
    /// temporal-level definition. A level report resolves no name of another
    /// module, so it reads a definition made of such members (`Spec ==
    /// K!Spec`, `K!Safe /\ K!Fairness`) as constant-level: its conjuncts are
    /// followed to the members they stand for, [`MAX_ABBREVIATIONS`] of them
    /// at most.
    fn member_is_temporal(&self, module: &'s Module, q: &'s crate::ast::QualName) -> bool {
        let mut pending = vec![(module, q)];
        for _ in 0..MAX_ABBREVIATIONS {
            let Some((module, q)) = pending.pop() else {
                return false;
            };
            let found = if q.is_qualified() {
                named_instance_member(self.spec, module, q).map(|m| (m.target, m.def, m.name))
            } else {
                q.base().and_then(|id| {
                    let d = visible_definition(self.spec, module, &id.name)
                        .filter(|d| d.params.is_empty())?;
                    Some((d.module, d, id.name.as_str()))
                })
            };
            let Some((target, d, member)) = found else {
                continue;
            };
            if (self.level_of)(target, member) == Some(Level::Temporal) {
                return true;
            }
            let mut conjuncts = vec![d.body];
            while let Some(e) = conjuncts.pop() {
                match &e.kind {
                    ExprKind::Paren(inner) => conjuncts.push(inner),
                    ExprKind::Junction {
                        kind: Junct::And,
                        items,
                    } => conjuncts.extend(items),
                    ExprKind::Infix { op, lhs, rhs, .. } if op == "/\\" => {
                        conjuncts.push(lhs);
                        conjuncts.push(rhs);
                    }
                    ExprKind::Name(q) => pending.push((d.module, q)),
                    _ => {}
                }
            }
        }
        false
    }

    /// Flatten the formula `def` names into conjuncts, descending
    /// through `/\` lists, parentheses and temporal-level abbreviations, and
    /// classify each. The first unpreservable one, in source order, is the
    /// error.
    fn conjuncts(
        &mut self,
        def: &VisibleDef<'s>,
        parts: &mut Parts<'s>,
    ) -> Result<(), BehaviorFormError> {
        // With each conjunct, the instances it is read through: a behaviour
        // formula that is a member of one (`Spec == Y!Spec`, or `Spec`
        // itself with `INSTANCE M WITH …` unnamed) has its conjuncts read
        // through it.
        let mut stack: Vec<Conjunct<'s>> = vec![(def.module, def.body, into_definition(&[], def))];
        while let Some((m, e, through)) = stack.pop() {
            match &e.kind {
                ExprKind::Paren(inner) => stack.push((m, inner, through)),
                ExprKind::Junction {
                    kind: Junct::And,
                    items,
                } => stack.extend(items.iter().rev().map(|i| (m, i, through.clone()))),
                ExprKind::Infix { op, lhs, rhs, .. } if op == "/\\" => {
                    // Right then left, so the left is popped first: source
                    // order, for a diagnostic that does not move about.
                    stack.push((m, rhs, through.clone()));
                    stack.push((m, lhs, through));
                }
                _ => self.classify(m, e, through, parts, &mut stack)?,
            }
        }
        Ok(())
    }

    fn classify(
        &mut self,
        module: &'s Module,
        e: &'s Expr,
        steps: Vec<Step<'s>>,
        parts: &mut Parts<'s>,
        stack: &mut Vec<Conjunct<'s>>,
    ) -> Result<(), BehaviorFormError> {
        let through = names_of(&steps);
        let path = written(&through).join("!");
        let other = || UnsupportedClause::Other {
            rendered: if path.is_empty() {
                brief(e)
            } else {
                format!("{} (read through `{path}`)", brief(e))
            },
            span: e.span,
        };
        // A conjunct guarded by the configuration's constants: the guard is
        // settled and what it leaves is classified in the conjunct's place.
        if let Some((holds, rest)) = self.settle(module, &steps, e) {
            parts.settled.push(SettledGuard {
                rendered: brief(e),
                span: e.span,
                holds,
            });
            if let Some(rest) = rest {
                stack.push((module, rest, steps));
            }
            return Ok(());
        }
        match &e.kind {
            // `[][Next]_vars`: whatever stands inside the brackets is the
            // next-state action – a definition's name, or a formula the
            // specification writes there (`[Next \/ Terminate]_v`), as TLC
            // takes it. The subscript is kept beside it for a liveness
            // check, which reads it; a bounded safety check does not – see
            // the module docs: a stuttering step adds no state, so it
            // changes nothing a bounded check asks, which is why TLC and
            // Apalache both ignore it there too.
            ExprKind::Prefix { op, operand, .. } if op == "[]" => match &operand.kind {
                ExprKind::Action {
                    kind: ActionKind::Stuttering,
                    body,
                    subscript,
                    ..
                } => {
                    if let Some((first, _)) = &parts.next {
                        return Err(BehaviorFormError::Unsupported(
                            UnsupportedClause::TwoNextState {
                                first: format!("`{}`", first.describe()),
                                span: e.span,
                            },
                        ));
                    }
                    parts.next = Some((self.role_of(body, module, &steps), subscript.as_ref()));
                    Ok(())
                }
                // `[]` of an action-level formula that is not `[A]_v`:
                // non-stuttering `<<A>>_v`, or an inline `[]A` with no
                // subscript. Both forbid stuttering where `Init /\ [][Next]`
                // permits it, so they are not the same specification.
                _ => Err(BehaviorFormError::Unsupported(other())),
            },
            // Fairness, plain or over a set of processes. Reported, not
            // refused: the caller decides what a check may assume away.
            ExprKind::Fairness { kind, .. } => {
                parts.fairness.push(FairnessClause {
                    weak: *kind == FairnessKind::Weak,
                    quantified: false,
                    rendered: brief(e),
                    span: e.span,
                    expr: e,
                    home: module,
                    through,
                });
                Ok(())
            }
            ExprKind::Quant {
                kind: QuantKind::Forall,
                ..
            }
            | ExprKind::UnboundedQuant {
                kind: QuantKind::Forall,
                ..
            } => match fairness_only(self.spec, module, self.level_of, e) {
                Some(weak) => {
                    parts.fairness.push(FairnessClause {
                        weak,
                        quantified: true,
                        rendered: brief(e),
                        span: e.span,
                        expr: e,
                        home: module,
                        through,
                    });
                    Ok(())
                }
                None => Err(BehaviorFormError::Unsupported(other())),
            },
            // Fairness behind a constant, written as a disjunction –
            // `~On \/ (WF … /\ SF …)`, `Flaky \/ WF_v(A)`: `~c => F`, with
            // the condition decided per instance as the other shapes' are
            // (`fairness_only`). The left side is a formula of the
            // constants; one with a fairness operator in it is a
            // disjunction of fairness conditions, which no instance stands
            // for, and is refused as anything else is.
            ExprKind::Infix { op, lhs, rhs, .. }
                if op == "\\/" && constant_formula(self.spec, module, self.level_of, lhs) =>
            {
                match fairness_only(self.spec, module, self.level_of, rhs) {
                    Some(weak) => {
                        parts.fairness.push(FairnessClause {
                            weak,
                            quantified: false,
                            rendered: brief(e),
                            span: e.span,
                            expr: e,
                            home: module,
                            through,
                        });
                        Ok(())
                    }
                    None => Err(BehaviorFormError::Unsupported(other())),
                }
            }
            // A bare name. At state level it is an initial predicate. Above
            // that it abbreviates a temporal conjunct (`Safety == [][Next]_v`,
            // `Fairness == \A p \in P : WF_vars(A(p))`), which TLC descends
            // into – and so does this, when the name resolves. The level is
            // taken as computed even where it depends on an unresolved name:
            // it is a lower bound, and a temporal operator the definition
            // visibly contains lifts it however the unresolved names turn
            // out. A level that stays at or below state level unresolved is
            // not grounds for refusal: the name is taken as an initial
            // predicate, and the role's own lowering refuses a temporal
            // formula by name.
            //
            // One bound the report cannot lift: a definition whose body is a
            // member reached through a named instance (`Fairness ==
            // K!Fairness`) reads as constant-level there, since the report of
            // the instantiating module cannot resolve `K!Fairness`. Such a
            // body is classified in the name's place, and the member's own
            // level, read where it is defined, decides.
            ExprKind::Name(q) if !q.is_qualified() => {
                let Some(id) = q.base() else {
                    return Err(BehaviorFormError::Unsupported(other()));
                };
                // A definition the configuration replaces (`Fairness <-
                // Mut_Fairness`: a mutant that drops a conjunct) is read as
                // the lowering will read it, as TLC reads a definition
                // override: the replacement's body, in the module that
                // writes it.
                let replaced = (self.replaced)(&id.name);
                let definition = replaced
                    .or_else(|| visible_definition(self.spec, module, &id.name))
                    .filter(|d| d.params.is_empty());
                let through_member =
                    definition
                        .as_ref()
                        .is_some_and(|d| match &unwrap_parens(d.body).kind {
                            ExprKind::Name(q) if q.is_qualified() => {
                                self.member_is_temporal(d.module, q)
                            }
                            _ => false,
                        });
                // A replacement's body is classified by what it visibly
                // contains too: the report knows the name it replaces, not
                // the definition put in its place, and `Fairness <-
                // Mut_Fairness` with `Mut_Fairness == WF_y(Next)` read as
                // constant-level – an initial predicate, lowered into the
                // `WF` node it is not.
                let replaced_level = replaced.is_some().then(|| {
                    syntactic_level(
                        definition.as_ref().map_or(e, |d| d.body),
                        module,
                        &self.level_of,
                    )
                });
                let descend = matches!(
                    (self.level_of)(module, &id.name),
                    Some(Level::Temporal) | Some(Level::Action)
                ) || through_member
                    || matches!(replaced_level, Some(Level::Temporal) | Some(Level::Action));
                if descend {
                    return match definition {
                        Some(d) if self.descended < MAX_ABBREVIATIONS => {
                            self.descended += 1;
                            // A replacement is the root's definition, whatever
                            // the name was read through.
                            let from = if replaced.is_some() { &[][..] } else { &steps };
                            stack.push((d.module, d.body, into_definition(from, &d)));
                            Ok(())
                        }
                        _ => Err(BehaviorFormError::Unsupported(other())),
                    };
                }
                parts.init.push(self.role_of(e, module, &steps));
                Ok(())
            }
            // A member of a **named** instance of no parameters (`I!Spec`,
            // `K!Fairness`; `IM(y)!Spec` is declined, a parameterised
            // instance being no member to read). Three readings.
            //
            // A temporal-level member whose body is nothing but fairness
            // (`K!Fairness`) is a fairness conjunct of the formula as it
            // stands: reported as the node `K!Fairness` itself, and assumed
            // by a checker that lowers it **through** the instance, under
            // the substitution (`nixie_tla_check::fairness`), inside any
            // instance the formula is already read through.
            //
            // Any other temporal-level member is the behaviour formula
            // itself, read through the instance (`Spec == Y!Spec`, for
            // a composition's `Y == INSTANCE M WITH k <- y_k, …`): its
            // conjuncts are classified in the instanced module, each read
            // through `Y` – the roles as `Y!Init`, `Y!Next`, the fairness
            // through the same instance.
            //
            // A state-level member is an initial predicate. A parameterised
            // instance's member and an unresolvable one are declined by
            // name.
            ExprKind::Name(q) if q.is_qualified() => {
                let Some(member) = named_instance_member(self.spec, module, q) else {
                    return Err(BehaviorFormError::Unsupported(other()));
                };
                let d = member.def;
                if self.member_is_temporal(module, q) {
                    let own = d.instance.is_none() && std::ptr::eq(d.module, member.target);
                    // A fairness the instanced module sees and does not
                    // define is no member to lower as the node it is: its
                    // conditions are classified one by one, below.
                    if own
                        && let Some(weak) =
                            fairness_only(self.spec, member.target, self.level_of, d.body)
                    {
                        parts.fairness.push(FairnessClause {
                            weak,
                            quantified: quantified(d.body),
                            rendered: brief(e),
                            span: e.span,
                            expr: e,
                            home: module,
                            through,
                        });
                        return Ok(());
                    }
                    if self.descended >= MAX_ABBREVIATIONS {
                        return Err(BehaviorFormError::Unsupported(other()));
                    }
                    self.descended += 1;
                    let mut inner = steps;
                    inner.push(member.step);
                    stack.push((d.module, d.body, into_definition(&inner, &d)));
                    return Ok(());
                }
                // A state-level member (`Spec == I!Init /\ [][I!Next]_v`) is
                // an initial predicate like any other, written here: the
                // lowering reads the name where it stands, under the
                // instance.
                match (self.level_of)(member.target, member.name) {
                    Some(Level::Constant | Level::State) => {
                        parts.init.push(self.role_of(e, module, &steps));
                        Ok(())
                    }
                    _ => Err(BehaviorFormError::Unsupported(other())),
                }
            }
            ExprKind::Name(_) | ExprKind::Qualified { .. } => {
                Err(BehaviorFormError::Unsupported(other()))
            }
            // Anything else. At state level it is an initial predicate like
            // any other (TLC's `processConfigSpec` conjoins every state-level
            // conjunct: `Spec == x = TRUE /\ Init /\ [][Next]_x`); at
            // action level TLC refuses it, and so does this; above that it
            // was already classified above.
            _ => match syntactic_level(e, module, self.level_of) {
                Level::Constant | Level::State => {
                    parts.init.push(self.role_of(e, module, &steps));
                    Ok(())
                }
                Level::Action | Level::Temporal => Err(BehaviorFormError::Unsupported(other())),
            },
        }
    }
}

impl<'s> Walk<'s, '_> {
    /// `C => F` or `IF C THEN F ELSE G` whose guard `C` the configuration's
    /// constants decide: what the guard evaluates to, and the conjunct left
    /// in the formula's place (none where `C => F` is `TRUE`).
    fn settle(
        &self,
        module: &'s Module,
        steps: &[Step<'s>],
        e: &'s Expr,
    ) -> Option<(bool, Option<&'s Expr>)> {
        match &e.kind {
            ExprKind::Infix { op, lhs, rhs, .. } if op == "=>" => {
                let holds = self.fold_at(module, steps, lhs, 0)?;
                Some((holds, holds.then_some(&**rhs)))
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let holds = self.fold_at(module, steps, cond, 0)?;
                Some((
                    holds,
                    Some(if holds {
                        &**then_branch
                    } else {
                        &**else_branch
                    }),
                ))
            }
            _ => None,
        }
    }

    /// The value of a formula of the configuration's boolean constants and
    /// the literals, written in `module` and read through `steps`, or `None`
    /// where it is anything else; `depth` definitions in: a name that stands
    /// for such a formula (`RestartIsOwed == Returns`) is its body, read
    /// where the definition was written, up to [`MAX_GUARD_DEFINITIONS`] of
    /// them – a cycle is no formula.
    fn fold_at(
        &self,
        module: &'s Module,
        steps: &[Step<'s>],
        e: &'s Expr,
        depth: usize,
    ) -> Option<bool> {
        nixie_base::stack_guard!(None);
        match &e.kind {
            ExprKind::Paren(inner) => self.fold_at(module, steps, inner, depth),
            ExprKind::Name(q) if !q.is_qualified() => match q.base()?.name.as_str() {
                "TRUE" => Some(true),
                "FALSE" => Some(false),
                n => self.fold_name(module, steps, n, depth),
            },
            ExprKind::Prefix { op, operand, .. } if op == "~" => {
                self.fold_at(module, steps, operand, depth).map(|b| !b)
            }
            ExprKind::Infix { op, lhs, rhs, .. } => {
                let (a, b) = (
                    self.fold_at(module, steps, lhs, depth)?,
                    self.fold_at(module, steps, rhs, depth)?,
                );
                match op.as_str() {
                    "/\\" => Some(a && b),
                    "\\/" => Some(a || b),
                    "=>" => Some(!a || b),
                    "<=>" | "=" => Some(a == b),
                    "/=" => Some(a != b),
                    _ => None,
                }
            }
            ExprKind::Junction { kind, items } => {
                let mut vals = items.iter().map(|i| self.fold_at(module, steps, i, depth));
                match kind {
                    Junct::And => vals.try_fold(true, |acc, v| Some(acc && v?)),
                    Junct::Or => vals.try_fold(false, |acc, v| Some(acc || v?)),
                }
            }
            _ => None,
        }
    }

    /// What the name `n` in a guard stands for ([`Self::fold_at`]).
    fn fold_name(
        &self,
        module: &'s Module,
        steps: &[Step<'s>],
        n: &str,
        depth: usize,
    ) -> Option<bool> {
        nixie_base::stack_guard!(None);
        if depth >= MAX_GUARD_DEFINITIONS {
            return None;
        }
        // A constant this module or one it extends declares, read through an
        // instance, is what the instance puts in its place – the `WITH`, or
        // the same name where the instance is written: only the root's
        // constants are the configuration's. `G == INSTANCE M WITH Fair <-
        // ~Fair` had `G!Spec` assume the fairness that `Fair` guards by the
        // root's `Fair`, and a property was proved that fails.
        let constant = extends_closure(self.spec, module).iter().any(|m| {
            m.constants()
                .iter()
                .any(|d| d.arity == 0 && d.name.name == n)
        });
        if constant && let Some((step, outer)) = steps.split_last() {
            let mut given = step.instance.substitutions.iter();
            return match given.find(|(of, _)| of.name == n) {
                Some((_, by)) => self.fold_at(step.source, outer, by, depth + 1),
                None => self.fold_name(step.source, outer, n, depth + 1),
            };
        }
        // A definition the configuration puts in the name's place comes
        // next, as the lowering will read it: the root's.
        if let Some(d) = (self.replaced)(n) {
            return d
                .params
                .is_empty()
                .then(|| self.fold_at(d.module, &into_definition(&[], &d), d.body, depth + 1))?;
        }
        // Then the root's constant, as the lowering reads it (`CONSTANT`
        // before a definition of the same name, where TLA+ forbids the
        // clash).
        if constant {
            return (self.constant)(n);
        }
        // A definition, and only a zero-argument one: what it stands for,
        // where it was written. An undeclared, undefined name is a free one,
        // not a value the configuration could give.
        let d = visible_definition(self.spec, module, n)?;
        d.params
            .is_empty()
            .then(|| self.fold_at(d.module, &into_definition(steps, &d), d.body, depth + 1))?
    }

    /// The role a conjunct names: its name when it is a single unqualified
    /// identifier, otherwise the formula itself. A name read through an
    /// instance whose module sees it and does not define it – by its own
    /// `EXTENDS` or unnamed instance – is no member to ask the instance for,
    /// and is lowered as the formula it is, in that module's scope.
    fn role_of(&self, e: &'s Expr, module: &'s Module, steps: &[Step<'s>]) -> RoleSource<'s> {
        let through = names_of(steps);
        let member = |name: &str| {
            steps.last().is_none_or(|step| {
                step.instance.module.name == module.name.name
                    && visible_definition(self.spec, module, name)
                        .is_none_or(|d| d.instance.is_none() && std::ptr::eq(d.module, module))
            })
        };
        match bare_name(e) {
            // `TRUE` and `FALSE` are names to the parser and definitions of
            // no module: formulas, as `Fairness <- MutTrue` with `MutTrue ==
            // TRUE` leaves one.
            Some(name) if !matches!(name, "TRUE" | "FALSE") && member(name) => RoleSource::Name {
                name: name.to_string(),
                home: module,
                through,
            },
            _ => RoleSource::Expr {
                expr: unwrap_parens(e),
                home: module,
                through,
            },
        }
    }
}

/// The expression without its outermost parentheses.
fn unwrap_parens(mut e: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &e.kind {
        e = inner;
    }
    e
}

/// The level of an expression that is neither a name nor one of the shapes
/// the walk classifies itself: the maximum over what it visibly contains,
/// with names read through `level_of`. `Constant` and `State` are told
/// apart only through names; a formula that is neither is reported at the
/// level its operators impose.
fn syntactic_level<'s>(
    e: &Expr,
    module: &'s Module,
    level_of: &dyn Fn(&'s Module, &str) -> Option<Level>,
) -> Level {
    let mut level = Level::Constant;
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Postfix { op, .. } if op == "'" => level = level.max(Level::Action),
            ExprKind::Prefix { op, .. } => {
                level = match op.as_str() {
                    "[]" | "<>" => level.max(Level::Temporal),
                    "ENABLED" => level.max(Level::State),
                    "UNCHANGED" => level.max(Level::Action),
                    _ => level,
                };
            }
            ExprKind::Infix { op, .. } => {
                if matches!(op.as_str(), "~>" | "-+->") {
                    level = level.max(Level::Temporal);
                } else if op == "\\cdot" {
                    level = level.max(Level::Action);
                }
            }
            ExprKind::Action { .. } | ExprKind::Fairness { .. } => {
                level = level.max(Level::Action);
            }
            ExprKind::Quant { kind, .. } | ExprKind::UnboundedQuant { kind, .. } => {
                if matches!(kind, QuantKind::TemporalForall | QuantKind::TemporalExists) {
                    level = level.max(Level::Temporal);
                }
            }
            ExprKind::Name(q) if !q.is_qualified() && level < Level::Temporal => {
                if let Some(id) = q.base()
                    && let Some(l) = level_of(module, &id.name)
                {
                    level = level.max(l);
                }
            }
            _ => {}
        }
        stack.extend(cur.subexprs());
    }
    level
}

/// Whether `e` is a formula of the constants alone: at constant level by
/// its operators, and naming no state variable declared where it is
/// written or in a module that one extends, and nothing primed. The
/// levels do not tell a variable's name from a constant's (`syntactic_level`
/// reads a name it cannot place as no level at all), so `x > 0` would pass
/// for one without the look at the declarations.
fn constant_formula<'s>(
    spec: &LoadedSpec,
    module: &'s Module,
    level_of: &dyn Fn(&'s Module, &str) -> Option<Level>,
    e: &Expr,
) -> bool {
    if syntactic_level(e, module, level_of) != Level::Constant {
        return false;
    }
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        match &cur.kind {
            ExprKind::Postfix { op, .. } if op == "'" => return false,
            ExprKind::Name(q) if !q.is_qualified() => {
                if let Some(id) = q.base()
                    && visible_definition(spec, module, &id.name).is_none()
                    && extends_closure(spec, module)
                        .iter()
                        .chain(core::iter::once(&module))
                        .any(|m| m.variables().iter().any(|v| v.name == id.name))
                {
                    return false;
                }
            }
            _ => {}
        }
        stack.extend(cur.subexprs());
    }
    true
}

/// Whether a formula is nothing but fairness – `\A p \in P :
/// WF_vars(A(p))`, a conjunction of such, fairness behind a condition (`IF
/// c THEN …`, `c => …`) or behind a constant written as a disjunction
/// (`~c \/ …`, which is `c => …`) – and whether every fairness operator
/// in it is weak.
///
/// Quantified fairness is the per-process idiom (`Spec == Init /\
/// [][Next]_vars /\ \A self \in Node : WF_vars(node(self))`) and TLC
/// treats it exactly as a fairness conjunct. Flattened iteratively; `None`
/// as soon as one conjunct is anything else. A disjunction's left side is
/// a condition only where it is a formula of the constants: one with a
/// fairness operator in it is a disjunction of fairness conditions.
pub fn fairness_only<'s>(
    spec: &LoadedSpec,
    module: &'s Module,
    level_of: &dyn Fn(&'s Module, &str) -> Option<Level>,
    quant: &Expr,
) -> Option<bool> {
    let mut all_weak = true;
    let mut stack = vec![quant];
    let mut seen = 0usize;
    while let Some(e) = stack.pop() {
        match &e.kind {
            ExprKind::Paren(inner) => stack.push(inner),
            ExprKind::Junction {
                kind: Junct::And,
                items,
            } => stack.extend(items),
            ExprKind::Infix { op, lhs, rhs, .. } if op == "/\\" => {
                stack.push(lhs);
                stack.push(rhs);
            }
            ExprKind::Quant {
                kind: QuantKind::Forall,
                body,
                ..
            }
            | ExprKind::UnboundedQuant {
                kind: QuantKind::Forall,
                body,
                ..
            } => {
                seen += 1;
                stack.push(body);
            }
            ExprKind::Fairness { kind, .. } => {
                seen += 1;
                all_weak &= *kind == FairnessKind::Weak;
            }
            // Per-process conditional fairness – `IF p \in Leaders THEN
            // WF_v(A(p)) ELSE WF_v(B(p))`, `c => WF_v(A(p))` – where the
            // condition is decided per instance, from the bound values and
            // the constants (the fairness lowering refuses one that reads
            // the state).
            ExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(then_branch);
                stack.push(else_branch);
            }
            ExprKind::Infix { op, rhs, .. } if op == "=>" => stack.push(rhs),
            ExprKind::Infix { op, lhs, rhs, .. }
                if op == "\\/" && constant_formula(spec, module, level_of, lhs) =>
            {
                stack.push(rhs)
            }
            _ => return None,
        }
    }
    (seen > 0).then_some(all_weak)
}

/// A member of a named instance ([`named_instance_member`]).
struct Member<'m, 'q> {
    /// The instance, as a step of a path.
    step: Step<'m>,
    /// The instanced module.
    target: &'m Module,
    /// What the member is defined as, and where.
    def: VisibleDef<'m>,
    /// Its name, read in `target` for its level.
    name: &'q str,
}

/// `I!X` through a named instance `I` of no parameters that `module`
/// declares, or one it extends – `LOCAL` in its own module only – where the
/// instantiated module is loaded and sees `X` as a zero-argument operator.
/// `None` for anything else: a path of another length, an instance that
/// takes parameters or was never resolved, a member that is no nullary
/// definition.
fn named_instance_member<'m, 'q>(
    spec: &'m LoadedSpec,
    module: &'m Module,
    q: &'q crate::ast::QualName,
) -> Option<Member<'m, 'q>> {
    let [inst, member] = q.path.as_slice() else {
        return None;
    };
    let named = |m: &'m Module| {
        m.units.iter().find_map(|u| match &u.kind {
            UnitKind::ModuleDef {
                local,
                name,
                params,
                instance,
            } if name.name == inst.name
                && params.is_empty()
                && (!local || std::ptr::eq(m, module)) =>
            {
                Some((m, instance))
            }
            _ => None,
        })
    };
    let (source, instance) = extends_closure(spec, module)
        .into_iter()
        .rev()
        .find_map(named)?;
    let (_, target) = spec
        .modules
        .iter()
        .find(|(n, _)| *n == instance.module.name)?;
    let def = visible_definition(spec, target, &member.name).filter(|d| d.params.is_empty())?;
    Some(Member {
        step: Step {
            name: inst.name.clone(),
            source,
            instance,
        },
        target,
        def,
        name: member.name.as_str(),
    })
}

/// Whether a formula has a bounded `\A` in it, for a clause's `quantified`.
fn quantified(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(cur) = stack.pop() {
        if let ExprKind::Quant {
            kind: QuantKind::Forall,
            ..
        }
        | ExprKind::UnboundedQuant {
            kind: QuantKind::Forall,
            ..
        } = &cur.kind
        {
            return true;
        }
        stack.extend(cur.subexprs());
    }
    false
}

/// The single unqualified identifier an expression is, if it is one.
fn bare_name(e: &Expr) -> Option<&str> {
    nixie_base::stack_guard!(None);
    match &e.kind {
        ExprKind::Name(q) if !q.is_qualified() => q.base().map(|i| i.name.as_str()),
        ExprKind::Paren(inner) => bare_name(inner),
        _ => None,
    }
}

/// A formula rendered briefly, for diagnostics.
///
/// Not a pretty-printer: it covers the shapes a behaviour specification's
/// conjuncts take – names, `/\`, `[]`, `[A]_v`, `WF_v(A)`, literals – and
/// writes `…` for anything else. The span beside it is the exact place to
/// look; this is what a reader recognises at a glance.
#[must_use]
pub fn brief(e: &Expr) -> String {
    nixie_base::stack_guard!(String::new());
    let names = |q: &crate::ast::QualName| {
        q.path
            .iter()
            .map(|i| i.name.as_str())
            .collect::<Vec<_>>()
            .join("!")
    };
    match &e.kind {
        ExprKind::Name(q) => names(q),
        ExprKind::Qualified {
            base,
            selector,
            args,
            ..
        } => {
            let sel = &selector.name;
            let args_s = if args.is_empty() {
                String::new()
            } else {
                format!(
                    "({})",
                    args.iter().map(brief).collect::<Vec<_>>().join(", ")
                )
            };
            format!("{}!{sel}{args_s}", brief(base))
        }
        ExprKind::Int { digits, .. } => digits.clone(),
        ExprKind::Str(t) => format!("{t:?}"),
        ExprKind::Paren(inner) => format!("({})", brief(inner)),
        ExprKind::Junction { kind, items } => {
            let op = match kind {
                Junct::And => "/\\",
                Junct::Or => "\\/",
            };
            format!(
                "({})",
                items
                    .iter()
                    .map(brief)
                    .collect::<Vec<_>>()
                    .join(&format!(" {op} "))
            )
        }
        ExprKind::Infix { op, lhs, rhs, .. } => match crate::op::infix_info(op) {
            Some(info) => format!(
                "{} {op} {}",
                operand_in(lhs, &info, true),
                operand_in(rhs, &info, false)
            ),
            None => format!("({} {op} {})", brief(lhs), brief(rhs)),
        },
        ExprKind::Prefix { op, operand, .. } => {
            format!("{op}{}", self::operand(operand))
        }
        ExprKind::Postfix { op, operand, .. } => format!("{}{op}", brief(operand)),
        ExprKind::Action {
            kind,
            body,
            subscript,
        } => match kind {
            ActionKind::Stuttering => format!("[{}]_{}", brief(body), brief(subscript)),
            ActionKind::NonStuttering => format!("<<{}>>_{}", brief(body), brief(subscript)),
        },
        ExprKind::Fairness {
            kind,
            subscript,
            body,
        } => format!(
            "{}_{}({})",
            match kind {
                FairnessKind::Weak => "WF",
                FairnessKind::Strong => "SF",
            },
            brief(subscript),
            brief(body)
        ),
        ExprKind::Tuple(items) => format!(
            "<<{}>>",
            items.iter().map(brief).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::Apply { head, args } if !args.is_empty() => format!(
            "{}({})",
            names(head),
            args.iter().map(brief).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::Quant { kind, body, .. } | ExprKind::UnboundedQuant { kind, body, .. } => {
            let q = match kind {
                QuantKind::Forall => "\\A",
                QuantKind::Exists => "\\E",
                QuantKind::TemporalForall => "\\AA",
                QuantKind::TemporalExists => "\\EE",
            };
            format!("{q} … : {}", brief(body))
        }
        _ => "…".to_string(),
    }
}

/// A prefix operator's operand, parenthesized whenever it is itself an
/// infix expression or a junction: over-parenthesizing costs a reader a
/// pair of brackets, under-parenthesizing changes the formula.
fn operand(e: &Expr) -> String {
    nixie_base::stack_guard!(String::new());
    match &e.kind {
        ExprKind::Infix { .. } | ExprKind::Junction { .. } => format!("({})", brief(e)),
        _ => brief(e),
    }
}

/// One operand of the infix operator `outer`, parenthesized unless it binds
/// at least as tightly on its own.
///
/// A tighter operator (`x + 1` under `=`) needs nothing. A looser or equal
/// one does, with the single exception TLA+ makes: the same operator chained
/// on its associative side (`a + b + c`, parsed left to right).
fn operand_in(e: &Expr, outer: &crate::op::OpInfo, left: bool) -> String {
    nixie_base::stack_guard!(String::new());
    match &e.kind {
        ExprKind::Infix { op, .. } => match crate::op::infix_info(op) {
            Some(inner) if inner.lo > outer.lo => brief(e),
            Some(inner) if inner.canonical == outer.canonical && outer.assoc && left => brief(e),
            _ => format!("({})", brief(e)),
        },
        _ => brief(e),
    }
}
