//! The name TLC writes on a step, and the state graph as TLC dumps it.
//!
//! `tlc -dump dot,actionlabels FILE` writes every state reached and every
//! step generated, each step labelled with the name of the action that took
//! it. A machine a model is held to is read through those names
//! (`crates/*/tests/*.digest`), so `--dump` writes the same file, with the
//! same names.
//!
//! # The name of a step
//!
//! TLC names a step after the action its walk of `Next` split it into, before
//! any state existed (`Tool.getActionsAppl` in tla2tools). Lowering inlines
//! every definition, so the lowerer marks what the walk reads – the body of
//! each definition it inlines, and each disjunction as written
//! ([`nixie_tla::lower::ActionMark`]) – and [`Actions`] resolves the marks
//! into one role per node the enumeration walks through:
//!
//! * [`Role::Split`]: the walk goes on below, under the name in force or the
//!   definition's if it entered one. A definition is entered when every
//!   argument has the constant level ([`nixie_tla_syntax::ExprLevels`]); a
//!   bound variable has it whatever set it ranges over, as SANY never raises
//!   a parameter's level.
//! * [`Role::Leaf`]: one action from there down, whatever the marks below
//!   say. A conjunction, an `IF`, a `P => Q`, an application with an argument
//!   that reads the state.
//! * [`Role::Binder`]: an `\E` whose bound reads a binder. TLC enumerates
//!   such a bound with no state under each binding of the enclosing ones, and
//!   splits the body only where it could; so the decision is per binding, at
//!   run time, by evaluating the bound with the state's variables taken out
//!   of the environment – exactly TLC's `contexts(…, TLCState.Empty, …)`. A
//!   bound that reads nothing but constants is decided here, once.
//!
//! The enumeration carries the name in force on each pending conjunct
//! ([`super::successors`]), so the one in force at a successor's emission is
//! the leaf's.

use crate::trace::State;
use nixie_tla::kera::{Kera, KeraRef, Name};
use nixie_tla::lower::ActionInlined;
use nixie_tla::{Env, Evaluator, Set, Value};
use nixie_tla_syntax::Level;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

type Marks<'a> = nixie_tla::Map<*const Kera, nixie_tla::lower::ActionMark<'a>>;

/// How a node the enumeration walks through figures in TLC's split of `Next`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Role {
    /// The walk goes on below: under the definition's name when it entered
    /// one, else under the name in force.
    Split(Option<Name>),
    /// One action from here down, named so.
    Leaf(Name),
    /// An `\E` whose bound reads `binders`: split under `name` where the
    /// bound can be enumerated with no state, one action named `name` where
    /// it cannot (see the module docs).
    Binder {
        /// The free names of the bound that are not state variables.
        binders: Rc<[Name]>,
        /// The name in force.
        name: Name,
    },
}

/// The roles of one lowered `Next`, by the identity of its nodes.
pub(crate) struct Actions {
    roles: HashMap<*const Kera, Role>,
    /// The state variables, which a bound is read without.
    vars: Rc<Set<Name>>,
    /// Whether the `\E` at a node has a bound TLC can enumerate with no
    /// state, by the values of the binders it reads: asked once per binding.
    enumerable: RefCell<HashMap<(*const Kera, Vec<Value>), bool>>,
}

impl Actions {
    /// Resolve the marks of `next` into roles, a leaf that names no
    /// definition of its own under the name `root`: the role's name, or
    /// TLC's `UnnamedAction` for an action written inline in the
    /// specification.
    /// The evaluator that reads a constant bound needs the recursive
    /// operators in scope ([`nixie_tla::RecursiveScope`]), as the search
    /// will have them.
    pub(crate) fn build(
        next: &KeraRef,
        marks: &Marks<'_>,
        levels: &mut [(String, nixie_tla_syntax::ExprLevels)],
        vars: &Rc<Set<Name>>,
        root: Name,
    ) -> Self {
        let mut roles: HashMap<*const Kera, Role> = HashMap::default();
        let mut ev = Evaluator::new();
        // Pre-order, each node's role decided by its own mark and the name in
        // force: a stack of (node, name, environment), with nothing to
        // combine on the way up. The environment carries a `LET`'s binding
        // down to a bound that reads it. A node is visited once per path
        // that reaches it through splits, and a second visit of a shared node
        // finds the role it was given.
        let mut stack: Vec<(KeraRef, Option<Name>, Env)> =
            vec![(Rc::clone(next), None, Env::default())];
        while let Some((t, current, env)) = stack.pop() {
            let key = Rc::as_ptr(&t);
            if roles.contains_key(&key) {
                continue;
            }
            let mark = marks.get(&key);
            // The definition whose body this is: entered under its name when
            // every argument is constant-level, else one action of its own.
            let current = match mark.and_then(|m| m.inlined.as_ref()) {
                Some(ActionInlined::Whole(name)) => {
                    roles.insert(key, Role::Leaf(name.clone()));
                    continue;
                }
                Some(ActionInlined::Applied {
                    name,
                    args,
                    module,
                    bound,
                }) => {
                    let constant = levels
                        .iter_mut()
                        .find(|(m, _)| m == &module.name.name)
                        .is_some_and(|(_, l)| {
                            args.iter()
                                .all(|a| l.level_in(a, bound).level == Level::Constant)
                        });
                    if !constant {
                        roles.insert(key, Role::Leaf(name.clone()));
                        continue;
                    }
                    Some(name.clone())
                }
                None => current,
            };
            let here = current.clone().unwrap_or_else(|| root.clone());
            let role = match t.as_ref() {
                Kera::Or(_) if mark.is_some_and(|m| m.disjunction) => {
                    stack.extend(
                        t.children()
                            .map(|x| (Rc::clone(x), current.clone(), env.clone())),
                    );
                    Role::Split(current)
                }
                Kera::Exists { set, body, .. } => {
                    let binders: Vec<Name> = free_names(set)
                        .into_iter()
                        .filter(|n| !vars.contains(n))
                        .collect();
                    if binders.is_empty() {
                        // TLC enumerates the bound once, with no state: it
                        // can, or the whole `\E` is one action.
                        let mut bound = env.clone();
                        match ev.eval_in(set, &mut bound, None, vars) {
                            Ok(Value::Set(_)) => {
                                stack.push((Rc::clone(body), current.clone(), env));
                                Role::Split(current)
                            }
                            Ok(_) | Err(_) => Role::Leaf(here),
                        }
                    } else {
                        stack.push((Rc::clone(body), current.clone(), env));
                        Role::Binder {
                            binders: binders.into(),
                            name: here,
                        }
                    }
                }
                Kera::Let { var, value, body } => {
                    let mut inner = env;
                    ev.bind_lazy(var, value, &mut inner, true);
                    stack.push((Rc::clone(body), current.clone(), inner));
                    Role::Split(current)
                }
                _ => Role::Leaf(here),
            };
            roles.insert(key, role);
        }
        Self {
            roles,
            vars: Rc::clone(vars),
            enumerable: RefCell::new(HashMap::default()),
        }
    }

    /// The role of the node, if the walk reached it: `None` for a node below
    /// a leaf, or one the enumeration synthesises (an `IF` whose condition
    /// reads an unassigned variable becomes a disjunction of its own).
    /// The roles of a packed specification's copy, each by the index of
    /// its node in the copy's terms: the roles the calling thread resolved,
    /// keyed by the copy's own nodes.
    pub(crate) fn unpacked(
        roles: &[(u32, super::packed::PackedRole)],
        terms: &nixie_tla::flat::Decoded,
        vars: Rc<Set<Name>>,
    ) -> Result<Self, String> {
        let mut map: HashMap<*const Kera, Role> = HashMap::with_capacity(roles.len());
        for (at, role) in roles {
            // The node lives in the copy's terms as long as the search runs.
            let node = terms.get(*at)?;
            map.insert(
                Rc::as_ptr(&node),
                match role {
                    super::packed::PackedRole::Split(n) => Role::Split(n.clone()),
                    super::packed::PackedRole::Leaf(n) => Role::Leaf(n.clone()),
                    super::packed::PackedRole::Binder { binders, name } => Role::Binder {
                        binders: Rc::from(binders.clone()),
                        name: name.clone(),
                    },
                },
            );
        }
        Ok(Self {
            roles: map,
            vars,
            enumerable: RefCell::new(HashMap::default()),
        })
    }

    /// How many nodes of `Next` have a role: for the tests, which compare
    /// a copy's roles with the lowering's.
    #[cfg(test)]
    pub(crate) fn len(&self) -> usize {
        self.roles.len()
    }

    /// The nodes that have a role, by their identity.
    pub(crate) fn nodes(&self) -> Set<*const Kera> {
        self.roles.keys().copied().collect()
    }

    pub(crate) fn role(&self, t: &KeraRef) -> Option<&Role> {
        self.roles.get(&Rc::as_ptr(t))
    }

    /// Whether TLC can enumerate the bound `set` of the `\E` at `t` with no
    /// state, under the binders' values in `env`: the bound read without the
    /// state's variables, as TLC's `contexts(…, TLCState.Empty, …)` reads it.
    /// Asked once per binding; a binder not in `env` reads as not enumerable.
    pub(crate) fn enumerable(&self, t: &KeraRef, set: &KeraRef, env: &Env) -> bool {
        let binders = match self.role(t) {
            Some(Role::Binder { binders, .. }) => binders,
            _ => return true,
        };
        let Some(values) = binders
            .iter()
            .map(|b| env.get(b).cloned())
            .collect::<Option<Vec<_>>>()
        else {
            return false;
        };
        let key = (Rc::as_ptr(t), values);
        if let Some(b) = self.enumerable.borrow().get(&key) {
            return *b;
        }
        let without_state: Env = env
            .iter()
            .filter(|(n, _)| !self.vars.contains(*n))
            .map(|(n, v)| (n.clone(), v.clone()))
            .collect();
        let mut bound = without_state;
        let can = matches!(
            Evaluator::new().eval_in(set, &mut bound, None, &self.vars),
            Ok(Value::Set(_))
        );
        self.enumerable.borrow_mut().insert(key, can);
        can
    }
}

/// The free names of `t`: its variables, less every binder's own.
fn free_names(t: &KeraRef) -> Set<Name> {
    let mut out: Set<Name> = Set::default();
    let mut binders: Set<Name> = Set::default();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        match x.as_ref() {
            Kera::Var(n) => {
                out.insert(n.clone());
            }
            other => {
                for b in other.binders() {
                    binders.insert(b.clone());
                }
            }
        }
        stack.extend(x.children());
    }
    out.retain(|n| !binders.contains(n));
    out
}

/// A state graph as TLC's `-dump dot,actionlabels` writes it
/// (`DotStateWriter` in tla2tools): a strict digraph whose nodes are the
/// states, labelled with their variables, and whose edges are the steps,
/// labelled with the action's name. Node identifiers are TLC's fingerprints;
/// here they are the search's numbers for the states – anything unique
/// serves, a reader takes them as keys.
pub(crate) struct Dot {
    out: std::io::BufWriter<std::fs::File>,
    /// The states of each depth of the search, the initial states at 1: one
    /// `{rank = same; …}` line each at the end, as TLC writes them.
    ranks: Vec<Vec<u32>>,
    /// The depth of each state, by number; a state's is its parent's + 1.
    depth: Vec<u16>,
    /// The steps written, duplicates included, as TLC counts them.
    steps: usize,
}

impl Dot {
    /// The file at `path`, with the graph's head written.
    pub(crate) fn open(path: &std::path::Path) -> std::io::Result<Self> {
        use std::io::Write;
        let mut out = std::io::BufWriter::new(std::fs::File::create(path)?);
        out.write_all(
            b"strict digraph DiskGraph {\nnodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n",
        )?;
        Ok(Self {
            out,
            ranks: Vec::new(),
            depth: Vec::new(),
            steps: 0,
        })
    }

    /// The state `id`, reached from `parent` (its depth is the parent's + 1),
    /// or an initial one when `parent` is `None`. TLC writes an initial state
    /// with a filled node, and a reached one with a bare label.
    pub(crate) fn state(
        &mut self,
        id: u32,
        parent: Option<u32>,
        vars: &[Name],
        values: &State,
    ) -> std::io::Result<()> {
        use std::io::Write;
        let depth = match parent {
            Some(p) => self.depth[p as usize].saturating_add(1),
            None => 1,
        };
        self.depth.push(depth);
        let at = depth as usize - 1;
        if self.ranks.len() <= at {
            self.ranks.resize(at + 1, Vec::new());
        }
        self.ranks[at].push(id);
        let label = label(vars, values);
        if parent.is_none() {
            writeln!(self.out, "{id} [label=\"{label}\",style = filled]")?;
        } else {
            writeln!(self.out, "{id} [label=\"{label}\"]")?;
        }
        Ok(())
    }

    /// A step from `from` to `to`, under the action's name: an edge, which
    /// TLC writes whether or not the successor is new.
    pub(crate) fn edge(
        &mut self,
        from: u32,
        to: u32,
        action: Option<&Name>,
    ) -> std::io::Result<()> {
        use std::io::Write;
        self.steps += 1;
        writeln!(
            self.out,
            "{from} -> {to} [label=\"{}\",color=\"black\",fontcolor=\"black\"];",
            action.map_or("", Name::as_str)
        )
    }

    /// The ranks, and the graph's close: what TLC's `close()` appends. The
    /// states and the steps written.
    pub(crate) fn finish(mut self) -> std::io::Result<(usize, usize)> {
        use std::io::Write;
        for rank in &self.ranks {
            write!(self.out, "{{rank = same; ")?;
            for id in rank {
                write!(self.out, "{id};")?;
            }
            writeln!(self.out, "}}")?;
        }
        write!(self.out, "}}\n}}")?;
        self.out.flush()?;
        Ok((self.depth.len(), self.steps))
    }
}

/// A state's label as TLC writes it (`TLCStateMut.toString`, then
/// `DotStateWriter.states2dot`): each variable as `/\ x = v`, one per line
/// with the line ends escaped into `\n`; one variable alone with no `/\`.
/// A value is in TLC's syntax ([`Value`]'s display); a quote and a backslash
/// are escaped, a line end of a value's own becomes `\n`.
pub(crate) fn label(vars: &[Name], values: &State) -> String {
    let mut text = String::new();
    for v in vars {
        let Some(value) = values.get(v) else {
            continue;
        };
        if vars.len() > 1 {
            text.push_str("/\\ ");
        }
        text.push_str(v.as_str());
        text.push_str(" = ");
        text.push_str(&value.to_string());
        text.push('\n');
    }
    text.replace('\\', "\\\\")
        .replace('"', "\\\"")
        .trim()
        .replace('\n', "\\n")
}
