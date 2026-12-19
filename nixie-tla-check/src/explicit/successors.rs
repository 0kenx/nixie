//! The states an action allows: TLC's way of enumerating them.
//!
//! An action is read left to right as a conjunction over a **partial**
//! successor. A conjunct that names an unassigned variable on one side of
//! `=` – `x' = e` in `Next`, `x = e` in `Init` – assigns it; `x' \in S`
//! assigns each member of `S` in turn; `\/`, `\E` and an `IF` whose
//! condition reads what is not yet assigned branch; anything else is a
//! guard, evaluated on what is assigned so far. A guard that reads an
//! unassigned variable is an error naming it, as it is in TLC: the action
//! does not determine the successor in the order it is written.
//!
//! The search is exhaustive by construction, which is what a proof needs:
//! every branch of every disjunction and every member of every quantified
//! set is taken, and a successor is emitted only when every variable is
//! assigned and every guard on the way held.

use nixie_tla::{EvalErrorKind, Evaluator, Kera, KeraRef, Name, Value};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// An assignment of the state variables, complete or not.
pub(crate) type Assignment = HashMap<String, Value>;

/// Whether the action is read as `Init` (unprimed variables are the ones
/// assigned) or as an action (primed ones are).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Mode {
    /// `Init`: a state predicate whose unprimed variables are assigned.
    Init,
    /// `Next` (or a fairness step, or `ENABLED`'s operand): primed
    /// variables are assigned, unprimed ones read the current state.
    Action,
}

/// Why an action could not be enumerated.
#[derive(Debug, Clone)]
pub(crate) struct Stuck(pub(crate) String);

impl From<EvalErrorKind> for Stuck {
    fn from(e: EvalErrorKind) -> Self {
        Self(e.to_string())
    }
}

/// How deep the walk of one action's structure may go: a guard against a
/// term nested past reason, as the evaluator has one.
const MAX_NESTING: usize = 10_000;

/// Enumerates the assignments an action allows.
pub(crate) struct Gen {
    ev: Evaluator,
    /// The state variables, by name.
    vars: Rc<HashSet<String>>,
    nesting: usize,
    /// The variables assigned on the current branch, in the order they
    /// were: a branch point remembers the length and, when the branch is
    /// done, unassigns what was added after it – a SAT solver's trail.
    trail: Vec<String>,
    /// Whether a (shared, immutable) node mentions `'` anywhere below it.
    primes: HashMap<*const Kera, bool>,
    /// Whether the walk stops at the first branch instead of taking it:
    /// enabledness only, no successor built. Set by [`Gen::enabled`].
    probe: bool,
}

/// One pending piece of the conjunction: a term, and the binders that were
/// in scope where it was reached (bound in the environment already – the
/// list is what to unbind when the branch is done).
type Todo = Vec<KeraRef>;

impl Gen {
    pub(crate) fn new(vars: Rc<HashSet<String>>) -> Self {
        Self {
            ev: Evaluator::new().with_max_depth(100_000),
            vars,
            nesting: 0,
            trail: Vec::new(),
            primes: HashMap::new(),
            probe: false,
        }
    }

    /// Whether the action allows a successor from `env`, without building
    /// one.
    ///
    /// The walk is the enumeration's own, conjunct by conjunct and
    /// assignment by assignment, and it stops where the enumeration would
    /// branch: every conjunct before that point held, so a successor may
    /// exist (`Some(true)`, which the enumeration then settles). A guard
    /// that is false, or a choice with no member, ends the walk with
    /// nothing reached: `Some(false)`, and no successor exists.
    ///
    /// `Err` is the enumeration's own refusal – a guard reading a variable
    /// the action has not assigned, a domain that is not a set – and the
    /// caller decides by enumerating, which raises it again.
    ///
    /// # Errors
    ///
    /// [`Stuck`] for every reason [`Self::enumerate`] returns it.
    pub(crate) fn enabled(
        &mut self,
        action: &KeraRef,
        env: &mut HashMap<String, Value>,
    ) -> Result<Option<bool>, Stuck> {
        self.probe = true;
        let out = self.enumerate(Mode::Action, action, env, &mut |_| false);
        self.probe = false;
        Ok(match out {
            // The walk reached its end and asked for the successor: enabled.
            Ok(false) => Some(true),
            Ok(true) => Some(false),
            Err(e) => return Err(e),
        })
    }

    /// Whether `t` mentions `'`: cached per node, the terms being shared
    /// and fixed for the run.
    fn has_prime(&mut self, t: &KeraRef) -> bool {
        if let Some(&b) = self.primes.get(&Rc::as_ptr(t)) {
            return b;
        }
        // Post-order with an explicit stack: a lowered term is
        // user-controlled, and its depth is not this function's to bound.
        let mut stack: Vec<(&KeraRef, bool)> = vec![(t, false)];
        while let Some((x, expanded)) = stack.pop() {
            let key = Rc::as_ptr(x);
            if self.primes.contains_key(&key) {
                continue;
            }
            if matches!(x.as_ref(), Kera::Prime(_)) {
                self.primes.insert(key, true);
                continue;
            }
            let kids = x.as_ref().children();
            if expanded {
                let b = kids
                    .iter()
                    .any(|c| self.primes.get(&Rc::as_ptr(c)).copied().unwrap_or(false));
                self.primes.insert(key, b);
            } else {
                stack.push((x, true));
                for c in kids {
                    if !self.primes.contains_key(&Rc::as_ptr(c)) {
                        stack.push((c, false));
                    }
                }
            }
        }
        self.primes.get(&Rc::as_ptr(t)).copied().unwrap_or(false)
    }

    /// Whether a disjunction or an existential is first read as a guard:
    /// in an action, when it mentions no `'` – then the reading is exact
    /// and never stops at an unassigned variable; in `Init`, always, as
    /// what it reads cannot be known from the term alone.
    fn guard_first(&mut self, mode: Mode, t: &KeraRef) -> bool {
        mode == Mode::Init || !self.has_prime(t)
    }

    /// Every assignment `action` allows from `current` (empty for `Init`),
    /// handed to `emit` as it is found. `emit` returns `false` to stop the
    /// enumeration early (`ENABLED` needs one witness, not all).
    ///
    /// `env` holds the current state's variables (in [`Mode::Action`]) and
    /// any binders the caller has in scope, such as a fairness instance's.
    pub(crate) fn enumerate(
        &mut self,
        mode: Mode,
        action: &KeraRef,
        env: &mut HashMap<String, Value>,
        emit: &mut dyn FnMut(&Assignment) -> bool,
    ) -> Result<bool, Stuck> {
        let mut next = Assignment::new();
        let todo: Todo = vec![Rc::clone(action)];
        self.nesting = 0;
        self.trail.clear();
        // A recursive call's value is kept for the state being expanded –
        // never in `Init`, whose partial state changes under it.
        self.ev.set_call_memo(mode == Mode::Action);
        let out = self.walk(mode, todo, env, &mut next, emit);
        // `Init` assigns into the caller's environment: leave it as found.
        self.restore(mode, env, &mut next, 0);
        out
    }

    /// Process the conjunction `todo` (its last element first) over the
    /// partial assignment `next`. Returns `false` when `emit` asked to stop.
    fn walk(
        &mut self,
        mode: Mode,
        mut todo: Todo,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
        emit: &mut dyn FnMut(&Assignment) -> bool,
    ) -> Result<bool, Stuck> {
        self.nesting += 1;
        if self.nesting > MAX_NESTING {
            return Err(Stuck(format!(
                "the action nests deeper than {MAX_NESTING} conjuncts and branches"
            )));
        }
        let out = self.walk_inner(mode, &mut todo, env, next, emit);
        self.nesting -= 1;
        out
    }

    fn walk_inner(
        &mut self,
        mode: Mode,
        todo: &mut Todo,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
        emit: &mut dyn FnMut(&Assignment) -> bool,
    ) -> Result<bool, Stuck> {
        // Conjuncts that only shape the work (`/\`, `TRUE`) are consumed in
        // a loop; the first that branches or assigns recurses.
        loop {
            let Some(t) = todo.pop() else {
                // Every conjunct held. A probe reports the action enabled
                // and asks nothing of the assignment.
                if self.probe {
                    return Ok(emit(next));
                }
                // A successor, if it is complete.
                if let Some(missing) = self.unassigned(mode, env, next) {
                    return Err(Stuck(format!(
                        "the action does not determine `{missing}`{}: every variable must \
                         be assigned on every branch, as TLC requires",
                        if mode == Mode::Action { "'" } else { "" }
                    )));
                }
                let full = match mode {
                    Mode::Action => next.clone(),
                    Mode::Init => self
                        .vars
                        .iter()
                        .filter_map(|v| env.get(v).map(|x| (v.clone(), x.clone())))
                        .collect(),
                };
                return Ok(emit(&full));
            };
            match t.as_ref() {
                Kera::And(xs) => {
                    // Source order: the first conjunct is processed first, so
                    // it goes on top.
                    todo.extend(xs.iter().rev().cloned());
                }
                Kera::Bool(true) => {}
                Kera::Bool(false) => return Ok(true),
                // A disjunction or an existential is first read as a
                // **guard**, left to right with short-circuit, as TLC reads
                // `P => Q` (lowered to `~P \/ Q`): `o # "none" => Valid(<<t,
                // o>>)` must not evaluate `Valid` where `o` is "none". Only
                // when that reading needs a variable the action has not
                // assigned yet is it a choice of branches – and then each
                // branch assigns. A guard that decides without reading one
                // allows exactly the successors its branches would.
                Kera::Or(xs) => {
                    if self.guard_first(mode, &t) {
                        match self.decided(mode, &t, env, next)? {
                            Some(true) => continue,
                            Some(false) => return Ok(true),
                            None => {}
                        }
                    }
                    if self.probe {
                        return Ok(emit(next));
                    }
                    for x in xs {
                        let mut branch = todo.clone();
                        branch.push(Rc::clone(x));
                        let saved = self.snapshot(mode, env, next);
                        let go_on = self.walk(mode, branch, env, next, emit);
                        self.restore(mode, env, next, saved);
                        if !go_on? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                // `LET var == value IN body`, kept: the binding entered, its
                // value forced where the body first reads it, and the body
                // walked like any other conjunct.
                Kera::Let { var, value, body } => {
                    self.ev.bind_lazy(var, value, env, mode == Mode::Action);
                    todo.push(Rc::clone(body));
                }
                Kera::Exists { var, set, body } => {
                    if self.guard_first(mode, &t) {
                        match self.decided(mode, &t, env, next)? {
                            Some(true) => continue,
                            Some(false) => return Ok(true),
                            None => {}
                        }
                    }
                    let members = match self.eval(mode, set, env, next)? {
                        Some(Value::Set(s)) => s,
                        Some(other) => {
                            return Err(Stuck(format!(
                                "`\\E {var} \\in …`: the domain is {}, not a set",
                                other.kind()
                            )));
                        }
                        None => {
                            return Err(Stuck(format!(
                                "`\\E {var} \\in …`: the domain reads a variable the action \
                                 has not assigned yet"
                            )));
                        }
                    };
                    if self.probe {
                        // A choice with no member has no successor; one with
                        // a member may.
                        return if members.is_empty() {
                            Ok(true)
                        } else {
                            Ok(emit(next))
                        };
                    }
                    for m in members {
                        let mut branch = todo.clone();
                        branch.push(Rc::clone(body));
                        let prev = env.insert(var.0.clone(), m);
                        let saved = self.snapshot(mode, env, next);
                        let go_on = self.walk(mode, branch, env, next, emit);
                        self.restore(mode, env, next, saved);
                        match prev {
                            Some(p) => env.insert(var.0.clone(), p),
                            None => env.remove(var.as_str()),
                        };
                        if !go_on? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                Kera::Ite(c, a, b) => match self.eval(mode, c, env, next)? {
                    Some(Value::Bool(true)) => todo.push(Rc::clone(a)),
                    Some(Value::Bool(false)) => todo.push(Rc::clone(b)),
                    Some(other) => {
                        return Err(Stuck(format!(
                            "an `IF` condition is {}, not a boolean",
                            other.kind()
                        )));
                    }
                    // The condition reads what is not assigned yet: both
                    // branches, each under its condition – `(c /\ a) \/ (~c
                    // /\ b)`, which is what `IF` means at action level.
                    None => {
                        if self.probe {
                            return Ok(emit(next));
                        }
                        let left = Kera::And(vec![Rc::clone(c), Rc::clone(a)]).rc();
                        let right =
                            Kera::And(vec![Kera::Not(Rc::clone(c)).rc(), Rc::clone(b)]).rc();
                        todo.push(Kera::Or(vec![left, right]).rc());
                    }
                },
                Kera::Eq(l, r) => {
                    // `x' = e` (or `e = x'`): an assignment when `x'` is not
                    // yet assigned; otherwise a guard.
                    if let Some(done) = self.try_assign(mode, l, r, todo, env, next, emit)? {
                        return Ok(done);
                    }
                    if let Some(done) = self.try_assign(mode, r, l, todo, env, next, emit)? {
                        return Ok(done);
                    }
                    if !self.guard(mode, &t, env, next)? {
                        return Ok(true);
                    }
                }
                Kera::In(x, s) if self.assignable(mode, x, env, next).is_some() => {
                    let Some(name) = self.assignable(mode, x, env, next) else {
                        return Ok(true);
                    };
                    let members = match self.eval(mode, s, env, next)? {
                        Some(Value::Set(m)) => m,
                        Some(other) => {
                            return Err(Stuck(format!(
                                "`{name} \\in …`: the right side is {}, not a set",
                                other.kind()
                            )));
                        }
                        None => {
                            return Err(Stuck(format!(
                                "`{name} \\in …`: the set reads a variable the action has not \
                                 assigned yet"
                            )));
                        }
                    };
                    if self.probe {
                        return if members.is_empty() {
                            Ok(true)
                        } else {
                            Ok(emit(next))
                        };
                    }
                    for m in members {
                        let saved = self.snapshot(mode, env, next);
                        self.set(mode, &name, m, env, next);
                        let go_on = self.walk(mode, todo.clone(), env, next, emit);
                        self.restore(mode, env, next, saved);
                        if !go_on? {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                _ => {
                    if !self.guard(mode, &t, env, next)? {
                        return Ok(true);
                    }
                }
            }
        }
    }

    /// `pattern = value_term` as an assignment: `pattern` is an unassigned
    /// variable (primed in an action), or a tuple of such (`UNCHANGED
    /// <<x, <<y, z>>>>` lowers to `<<y, z>>' = <<y, z>>`). `None` when it is
    /// not one, and the conjunct is to be read as a guard.
    #[allow(clippy::too_many_arguments)]
    fn try_assign(
        &mut self,
        mode: Mode,
        pattern: &KeraRef,
        value_term: &KeraRef,
        todo: &mut Todo,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
        emit: &mut dyn FnMut(&Assignment) -> bool,
    ) -> Result<Option<bool>, Stuck> {
        let targets = self.targets(mode, pattern, env, next);
        let Some(targets) = targets else {
            return Ok(None);
        };
        if targets.iter().all(Option::is_none) {
            // Every component already assigned: a guard.
            return Ok(None);
        }
        let Some(value) = self.eval(mode, value_term, env, next)? else {
            // The value reads an unassigned variable; perhaps the other
            // side is the assignable one (the caller tries it), else the
            // guard reports the read.
            return Ok(None);
        };
        let saved = self.snapshot(mode, env, next);
        let ok = self.bind_pattern(mode, pattern, &value, env, next)?;
        if !ok {
            self.restore(mode, env, next, saved);
            return Ok(Some(true));
        }
        let go_on = self.walk(mode, std::mem::take(todo), env, next, emit);
        self.restore(mode, env, next, saved);
        Ok(Some(go_on?))
    }

    /// The variables a pattern assigns, `None` per component already
    /// assigned; `None` overall when the pattern is not an assignable shape.
    fn targets(
        &self,
        mode: Mode,
        pattern: &KeraRef,
        env: &HashMap<String, Value>,
        next: &Assignment,
    ) -> Option<Vec<Option<String>>> {
        match (mode, pattern.as_ref()) {
            (Mode::Action, Kera::Prime(inner)) => {
                self.plain_targets(inner, |n| (!next.contains_key(n)).then(|| n.to_string()))
            }
            (Mode::Init, _) => {
                self.plain_targets(pattern, |n| (!env.contains_key(n)).then(|| n.to_string()))
            }
            _ => None,
        }
    }

    /// A variable, or a tuple of variables and tuples, under a prime:
    /// `free(n)` says whether `n` is still to be assigned.
    fn plain_targets(
        &self,
        t: &KeraRef,
        free: impl Fn(&str) -> Option<String> + Copy,
    ) -> Option<Vec<Option<String>>> {
        match t.as_ref() {
            Kera::Var(Name(n)) if self.vars.contains(n) => Some(vec![free(n)]),
            Kera::Tuple(xs) => {
                let mut out = Vec::new();
                for x in xs {
                    out.extend(self.plain_targets(x, free)?);
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// Bind `pattern` to `value`, component-wise; an already assigned
    /// component is compared instead. `false` when a comparison fails or
    /// the shapes differ (the conjunct is false on this branch).
    fn bind_pattern(
        &mut self,
        mode: Mode,
        pattern: &KeraRef,
        value: &Value,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
    ) -> Result<bool, Stuck> {
        let inner = match (mode, pattern.as_ref()) {
            (Mode::Action, Kera::Prime(inner)) => inner,
            _ => pattern,
        };
        self.bind_plain(mode, inner, value, env, next)
    }

    fn bind_plain(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        value: &Value,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
    ) -> Result<bool, Stuck> {
        match t.as_ref() {
            Kera::Var(Name(n)) => {
                let have = match mode {
                    Mode::Action => next.get(n),
                    Mode::Init => env.get(n),
                };
                match have {
                    Some(v) => Ok(v == value),
                    None => {
                        self.set(mode, n, value.clone(), env, next);
                        Ok(true)
                    }
                }
            }
            Kera::Tuple(xs) => {
                let parts: Vec<Value> = match value {
                    Value::Tuple(vs) => vs.clone(),
                    _ => return Ok(false),
                };
                if parts.len() != xs.len() {
                    return Ok(false);
                }
                for (x, v) in xs.iter().zip(parts.iter()) {
                    if !self.bind_plain(mode, x, v, env, next)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// `x \in S`'s `x` when it is an unassigned variable (primed in an
    /// action).
    fn assignable(
        &self,
        mode: Mode,
        x: &KeraRef,
        env: &HashMap<String, Value>,
        next: &Assignment,
    ) -> Option<String> {
        match (mode, x.as_ref()) {
            (Mode::Action, Kera::Prime(inner)) => match inner.as_ref() {
                Kera::Var(Name(n)) if self.vars.contains(n) && !next.contains_key(n) => {
                    Some(n.clone())
                }
                _ => None,
            },
            (Mode::Init, Kera::Var(Name(n))) if self.vars.contains(n) && !env.contains_key(n) => {
                Some(n.clone())
            }
            _ => None,
        }
    }

    fn set(
        &mut self,
        mode: Mode,
        name: &str,
        v: Value,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
    ) {
        self.trail.push(name.to_string());
        match mode {
            Mode::Action => {
                next.insert(name.to_string(), v);
            }
            Mode::Init => {
                env.insert(name.to_string(), v);
            }
        }
    }

    /// Where the trail stands: what a branch restores to.
    fn snapshot(&self, _mode: Mode, _env: &HashMap<String, Value>, _next: &Assignment) -> usize {
        self.trail.len()
    }

    /// Unassign everything assigned since `mark`.
    fn restore(
        &mut self,
        mode: Mode,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
        mark: usize,
    ) {
        while self.trail.len() > mark {
            let Some(name) = self.trail.pop() else {
                break;
            };
            match mode {
                Mode::Action => {
                    next.remove(&name);
                }
                Mode::Init => {
                    env.remove(&name);
                }
            }
        }
    }

    /// The first variable not assigned, if any.
    fn unassigned(
        &self,
        mode: Mode,
        env: &HashMap<String, Value>,
        next: &Assignment,
    ) -> Option<String> {
        let mut missing: Vec<&String> = self
            .vars
            .iter()
            .filter(|v| match mode {
                Mode::Action => !next.contains_key(v.as_str()),
                Mode::Init => !env.contains_key(v.as_str()),
            })
            .collect();
        missing.sort();
        missing.first().map(|s| (*s).clone())
    }

    /// Evaluate a term over what is assigned. `None` when it reads a
    /// variable the action has not assigned yet.
    fn eval(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
    ) -> Result<Option<Value>, Stuck> {
        let out = match mode {
            Mode::Action => self.ev.eval_in(t, env, Some(next), &self.vars),
            Mode::Init => self.ev.eval_in(t, env, None, &self.vars),
        };
        match out {
            Ok(v) => Ok(Some(v)),
            Err(EvalErrorKind::Unassigned(_)) => Ok(None),
            // In `Init`, an unassigned variable is a free name.
            Err(EvalErrorKind::FreeName(n)) if mode == Mode::Init && self.vars.contains(&n) => {
                Ok(None)
            }
            Err(e) => Err(e.into()),
        }
    }

    /// A conjunct's truth over what is assigned, or `None` when deciding it
    /// reads a variable the action has not assigned.
    fn decided(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
    ) -> Result<Option<bool>, Stuck> {
        match self.eval(mode, t, env, next)? {
            Some(Value::Bool(b)) => Ok(Some(b)),
            Some(other) => Err(Stuck(format!(
                "a conjunct of the action is {}, not a boolean",
                other.kind()
            ))),
            None => Ok(None),
        }
    }

    /// A conjunct read as a guard: its truth over what is assigned.
    fn guard(
        &mut self,
        mode: Mode,
        t: &KeraRef,
        env: &mut HashMap<String, Value>,
        next: &mut Assignment,
    ) -> Result<bool, Stuck> {
        match self.eval(mode, t, env, next)? {
            Some(Value::Bool(b)) => Ok(b),
            Some(other) => Err(Stuck(format!(
                "a conjunct of the action is {}, not a boolean",
                other.kind()
            ))),
            None => {
                let which = self.unassigned(mode, env, next).unwrap_or_default();
                Err(Stuck(format!(
                    "a conjunct reads `{which}{}` before the action assigns it; TLC requires \
                     each variable to be assigned (`x' = e`, `x' \\in S`) before it is read",
                    if mode == Mode::Action { "'" } else { "" }
                )))
            }
        }
    }
}
