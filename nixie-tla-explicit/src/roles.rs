//! What a check is asked: which definitions play which role, read from the
//! modules and the configuration, and why a specification cannot be prepared.
//! Shared by the state search and by the checks that ask the solver.

use std::sync::Arc;

use nixie_tla::{Kera, KeraRef, Lowerer, Name};
use nixie_tla_syntax::{ConfigValue, LoadedSpec, Module, UnitKind};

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
pub struct Times(Option<Clocks>);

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
        let resident = crate::memory::resident()? / 1024;
        return Some((
            std::time::Duration::from_millis((user + system) * 10),
            resident,
        ));
    }
    #[cfg(not(target_os = "linux"))]
    None
}

impl Times {
    pub fn start() -> Self {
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
    pub fn lap(&mut self, what: &str) {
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

/// What kind of invariant a name is, by its trusted level.
///
/// State invariants are checked in each state; **action** invariants
/// (Apalache's `maybeActionInvariants`) mention `'` and constrain a step
/// pair, so they are checked over `(s_j, s_{j+1})`; **temporal** ones are a
/// different kind of question entirely (a lasso, not a state property) and
/// are refused – Apalache's own exit code for `--inv=<temporal>` is 255.
pub fn invariant_kind(level: Option<nixie_tla_syntax::Level>) -> InvariantKind {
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
pub fn role_level(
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
pub enum InvariantKind {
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
pub fn lower_one<'a>(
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
pub fn lower_role<'a>(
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
pub enum Missing {
    /// Nothing visible carries the name.
    NoSuch,
    /// Something does, with parameters.
    Parametrized {
        /// How many.
        arity: usize,
    },
}

impl Missing {
    pub fn message(&self) -> String {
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
pub fn visible_zero_arg<'m>(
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
pub fn all_state_variables(spec: &LoadedSpec) -> Vec<String> {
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
        if !seen.insert(Arc::as_ptr(t)) {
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
pub fn config_value_to_kera(v: &ConfigValue) -> Option<KeraRef> {
    nixie_base::stack_guard!(None);
    Some(match v {
        ConfigValue::Int(digits) => Arc::new(Kera::Int(digits.clone())),
        ConfigValue::Bool(b) => Arc::new(Kera::Bool(*b)),
        ConfigValue::Str(text) => Arc::new(Kera::Str(Name::from(text))),
        ConfigValue::ModelValue(name) => {
            Arc::new(Kera::Str(format!("{MODEL_VALUE_PREFIX}{name}").into()))
        }
        ConfigValue::Set(items) => {
            let mut out = Vec::with_capacity(items.len());
            for i in items {
                out.push(config_value_to_kera(i)?);
            }
            Arc::new(Kera::SetEnum(out))
        }
        ConfigValue::ModuleQualified { .. } => return None,
    })
}

pub use nixie_tla::MODEL_VALUE_PREFIX;

/// The `CONSTANT`-declared names of a module.
pub fn constant_names(module: &Module) -> std::collections::HashSet<&str> {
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
pub fn ground_bindings(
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
