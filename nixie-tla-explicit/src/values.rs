//! The values the variables can take: a state invariant proved without a
//! state (unless `--no-values`).
//!
//! # What it is for
//!
//! A constant can turn a step off, and a state only that step reaches is
//! then reached by no behaviour. The search finds that out by exhausting
//! what is left, and the solver by an induction the invariant alone seldom
//! carries: a kernel model's `Entries` asks that no entry is for the object `"q"`,
//! which one step makes, and the step begins with a constant that is
//! `FALSE`. Twenty gigabytes and fifty million states said nothing of it.
//! That no entry's `obj` is ever `"q"` is read off the specification.
//!
//! # How
//!
//! Value-set analysis, as a compiler does it: an abstract interpretation of
//! `Init` and `Next` over a non-relational domain ([`Abs`]). Each variable
//! has the set of the values it may take – a few of them listed, and past
//! that the shape: a record by its fields, a function by its domain and the
//! values it takes, a set by its members, or anything at all. The state is
//! `Init`'s, joined with what `Next` makes of it until nothing is added; an
//! invariant that is `TRUE` of the result is true of every reachable state.
//!
//! # What makes it sound
//!
//! Every answer contains the values the term may have, so what is not
//! modelled is [`Abs::Top`] and costs a proof, never a wrong one. Three
//! places need more care than that:
//!
//! * An action **assigns**. A step the walk does not take apart may assign
//!   what it mentions, so each variable not yet assigned is anything after
//!   it ([`Walk::poison`]); and a variable no branch assigned is anything
//!   in the successor.
//! * An evaluation may **fail**, and the search reports one that does. An
//!   invariant is proved only where its evaluation reads nothing that could
//!   fail on the way: [`Walk::may_fail`].
//! * The walk may be **ended**, by its budget or the stack's. Nothing is
//!   proved then.

use super::Spec;
use nixie_base::stack::StackBudget;
use nixie_tla::kera::{ArithOp, CmpOp, Name, SetOp};
use nixie_tla::{Kera, KeraRef, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// The most values listed one by one.
const LISTED: usize = 64;
/// The deepest shape kept: past it, anything.
const DEEPEST: usize = 8;
/// The most nodes the walk reads: a fraction of a second, every run paying
/// for it.
const BUDGET: usize = 500_000;

/// The values a term may have.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Abs {
    /// One of these; none of them: the term has no value.
    Vals(BTreeSet<Value>),
    /// A set, each of whose members is one of these. It may be empty.
    Set(Box<Abs>),
    /// A tuple of exactly these components.
    Tuple(Vec<Abs>),
    /// A record of exactly these fields.
    Record(BTreeMap<Name, Abs>),
    /// A function whose domain is this set, or `None` where which set it is
    /// is not known, and whose values are of these.
    Fun(Option<Value>, Box<Abs>),
    /// Anything.
    Top,
}

impl Abs {
    fn none() -> Self {
        Self::Vals(BTreeSet::new())
    }

    fn one(v: Value) -> Self {
        Self::Vals(BTreeSet::from([v]))
    }

    fn truth(b: Option<bool>) -> Self {
        match b {
            Some(b) => Self::one(Value::Bool(b)),
            None => Self::Vals([false, true].map(Value::Bool).into()),
        }
    }

    fn is_none(&self) -> bool {
        matches!(self, Self::Vals(vs) if vs.is_empty())
    }

    /// The one value it is, where it is one.
    fn only(&self) -> Option<&Value> {
        match self {
            Self::Vals(vs) if vs.len() == 1 => vs.first(),
            _ => None,
        }
    }

    /// The shape of one value: what holds of it when it is no longer listed.
    fn shape(v: &Value) -> Self {
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Variant(..) => {
                Self::one(v.clone())
            }
            Value::Set(xs) => Self::Set(Box::new(Self::listed(xs.iter().cloned()))),
            Value::Tuple(xs) => Self::Tuple(xs.iter().cloned().map(Self::one).collect()),
            Value::Record(_) => Value::function_entries(v)
                .and_then(|fs| {
                    fs.into_iter()
                        .map(|(k, x)| match k {
                            Value::Str(k) => Some((k, Self::one(x))),
                            _ => None,
                        })
                        .collect::<Option<_>>()
                })
                .map_or(Self::Top, Self::Record),
            Value::Fun(ps) => Self::Fun(
                Some(Value::set(ps.keys().cloned())),
                Box::new(Self::listed(ps.values().cloned())),
            ),
        }
    }

    /// Any of these.
    fn listed(vs: impl IntoIterator<Item = Value>) -> Self {
        let mut listed = BTreeSet::new();
        let mut rest: Option<Self> = None;
        for v in vs {
            if let Some(all) = rest.take() {
                rest = Some(all.join(&Self::one(v), 0));
                continue;
            }
            listed.insert(v);
            if listed.len() > LISTED {
                rest = Some(Self::Vals(std::mem::take(&mut listed)).unlisted(0));
            }
        }
        rest.unwrap_or(Self::Vals(listed))
    }

    /// The same, by the shape its values share; anything where they share
    /// none.
    fn unlisted(self, depth: usize) -> Self {
        // As deep as the values nest: `shape` lists a set's members again.
        nixie_base::stack_guard!(Self::Top);
        let Self::Vals(vs) = &self else { return self };
        let mut shapes = vs.iter().map(Self::shape);
        let Some(first) = shapes.next() else {
            return self;
        };
        // A scalar has no shape but itself.
        if matches!(first, Self::Vals(_)) {
            return Self::Top;
        }
        shapes.fold(first, |all, s| all.join(&s, depth))
    }

    /// A tuple or a record as the function it is, over `1..n` or over its
    /// fields' names: the table `Init` lists is one, and what `Next` makes
    /// of it is written as the other.
    fn function(&self, depth: usize) -> Option<(Option<Value>, Self)> {
        let any = |xs: &mut dyn Iterator<Item = &Self>| {
            xs.fold(Self::none(), |all, x| all.join(x, depth))
        };
        match self {
            Self::Fun(d, values) => Some((d.clone(), (**values).clone())),
            Self::Tuple(xs) => {
                let n = i128::try_from(xs.len()).ok()?;
                let domain = Value::set((1..=n).map(Value::Int));
                Some((Some(domain), any(&mut xs.iter())))
            }
            Self::Record(fs) => {
                let domain = Value::set(fs.keys().cloned().map(Value::Str));
                Some((Some(domain), any(&mut fs.values())))
            }
            _ => None,
        }
    }

    /// What is one or the other.
    fn join(&self, other: &Self, depth: usize) -> Self {
        nixie_base::stack_guard!(Self::Top);
        if depth > DEEPEST {
            return Self::Top;
        }
        let d = depth + 1;
        match (self, other) {
            (Self::Top, _) | (_, Self::Top) => Self::Top,
            (a, b) if b.is_none() => a.clone(),
            (a, b) if a.is_none() => b.clone(),
            (Self::Vals(a), Self::Vals(b)) => {
                let all: BTreeSet<Value> = a.union(b).cloned().collect();
                if all.len() <= LISTED {
                    Self::Vals(all)
                } else {
                    Self::Vals(all).unlisted(d)
                }
            }
            // Listed scalars share no shape with a structure: `unlisted`
            // makes anything of them.
            (Self::Vals(_), _) => self.clone().unlisted(d).join(other, d),
            (_, Self::Vals(_)) => self.join(&other.clone().unlisted(d), d),
            (Self::Set(a), Self::Set(b)) => Self::Set(Box::new(a.join(b, d))),
            (Self::Tuple(a), Self::Tuple(b)) if a.len() == b.len() => {
                Self::Tuple(a.iter().zip(b).map(|(a, b)| a.join(b, d)).collect())
            }
            (Self::Record(a), Self::Record(b)) if a.keys().eq(b.keys()) => Self::Record(
                a.iter()
                    .zip(b.values())
                    .map(|((k, a), b)| (k.clone(), a.join(b, d)))
                    .collect(),
            ),
            // Not of one shape: functions still, where both are.
            _ => match (self.function(d), other.function(d)) {
                (Some((s, a)), Some((t, b))) => {
                    Self::Fun(s.filter(|s| t.as_ref() == Some(s)), Box::new(a.join(&b, d)))
                }
                _ => Self::Top,
            },
        }
    }

    /// What a member of it may be, where it is a set.
    fn members(&self) -> Self {
        match self {
            Self::Set(m) => (**m).clone(),
            Self::Vals(vs) => vs.iter().fold(Self::none(), |all, v| match v {
                Value::Set(xs) => all.join(&Self::listed(xs.iter().cloned()), 0),
                _ => Self::Top,
            }),
            _ => Self::Top,
        }
    }

    /// Whether no value is one of both.
    fn disjoint(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Vals(a), Self::Vals(b)) => a.is_disjoint(b),
            _ => false,
        }
    }

    /// Whether it is certainly a Boolean: a connective of one cannot fail.
    fn is_bool(&self) -> bool {
        matches!(self, Self::Vals(vs)
            if !vs.is_empty() && vs.iter().all(|v| matches!(v, Value::Bool(_))))
    }

    fn as_bool(&self) -> Option<bool> {
        match self.only() {
            Some(Value::Bool(b)) => Some(*b),
            _ => None,
        }
    }

    /// The integers it may be, where it is one of a few.
    fn ints(&self) -> Option<Vec<i128>> {
        let Self::Vals(vs) = self else { return None };
        vs.iter()
            .map(|v| match v {
                Value::Int(i) => Some(*i),
                _ => None,
            })
            .collect()
    }
}

type State = BTreeMap<Name, Abs>;

/// Where a term is read, and what is bound there.
#[derive(Clone)]
struct Scope {
    /// The bound names, and for a `LET`'s whether it was read under a `'`:
    /// `None` for a quantifier's, whose value no `'` changes.
    bound: BTreeMap<Name, (Abs, Option<bool>)>,
    /// The successor as far as it is assigned.
    next: State,
}

struct Walk<'s> {
    spec: &'s Spec,
    state: State,
    /// Whether `Init` is read: its unprimed variables are the assigned ones.
    init: bool,
    left: usize,
    /// Something was read whose evaluation may fail.
    may_fail: bool,
}

/// The state invariants of `spec` that hold whatever values its variables
/// take together: true of every reachable state, by the module's analysis.
#[must_use]
pub fn proved_by_values(spec: &Spec) -> Vec<String> {
    if spec.invariants.is_empty() {
        return Vec::new();
    }
    // A refusal left by something before is not this walk's.
    let _ = StackBudget::take_exhausted();
    let mut walk = Walk {
        spec,
        state: State::new(),
        init: true,
        left: BUDGET,
        may_fail: false,
    };
    let proved = walk.prove();
    // A walk that was cut short says nothing.
    if StackBudget::take_exhausted() {
        return Vec::new();
    }
    proved.unwrap_or_default()
}

impl Walk<'_> {
    /// The proved invariants; `None` where the budget ended the walk.
    fn prove(&mut self) -> Option<Vec<String>> {
        let scope = Scope {
            bound: BTreeMap::new(),
            next: State::new(),
        };
        let first = self.act(&self.spec.init.clone(), scope.clone());
        let Some(first) = self.whole(first) else {
            // No initial state: the search says so.
            return (self.left > 0).then(Vec::new);
        };
        self.state = first;
        self.init = false;
        loop {
            let after = self.act(&self.spec.next.clone(), scope.clone());
            if self.left == 0 {
                return None;
            }
            let Some(after) = self.whole(after) else {
                break;
            };
            let joined: State = self
                .state
                .iter()
                .map(|(v, a)| (v.clone(), a.join(&after[v], 0)))
                .collect();
            // The domain has no endless ascent: a list grows to its cap, a
            // shape to its depth.
            if joined == self.state {
                break;
            }
            self.state = joined;
        }
        let mut proved = Vec::new();
        for (name, inv) in &self.spec.invariants {
            self.may_fail = false;
            let holds = self.eval(inv, &scope, false).as_bool() == Some(true);
            if self.left == 0 {
                return None;
            }
            if holds && !self.may_fail {
                proved.push(name.clone());
            }
        }
        Some(proved)
    }

    /// The successor, a variable nothing assigned being anything.
    fn whole(&self, scope: Option<Scope>) -> Option<State> {
        let mut next = scope?.next;
        for v in &self.spec.vars {
            next.entry(v.clone()).or_insert(Abs::Top);
        }
        Some(next)
    }

    /// Count a node; whether the budget has one left.
    fn step(&mut self) -> bool {
        self.left = self.left.saturating_sub(1);
        self.left > 0
    }

    // ======== actions ========

    /// Every variable not assigned yet may be, to anything.
    fn poison(&self, mut scope: Scope) -> Scope {
        for v in &self.spec.vars {
            scope.next.entry(v.clone()).or_insert(Abs::Top);
        }
        scope
    }

    /// What `t`, read as an action, makes of `scope`; `None` where it allows
    /// no step.
    fn act(&mut self, t: &KeraRef, scope: Scope) -> Option<Scope> {
        nixie_base::stack_guard!(Some(self.poison(scope)));
        if !self.step() {
            return Some(self.poison(scope));
        }
        match t.as_ref() {
            Kera::And(xs) => xs.iter().try_fold(scope, |scope, x| self.act(x, scope)),
            Kera::Or(xs) => {
                let mut out = None;
                for x in xs {
                    let one = self.act(x, scope.clone());
                    out = Self::either(out, one);
                }
                out
            }
            Kera::Exists { var, set, body } => {
                let members = self.eval(set, &scope, false).members();
                if members.is_none() {
                    return None;
                }
                let mut inner = scope;
                inner.bound.insert(var.clone(), (members, None));
                self.act(body, inner)
            }
            Kera::Ite(c, a, b) => {
                let truth = self.eval(c, &scope, false).as_bool();
                // The condition may assign, where it reads what is not yet
                // assigned.
                let scope = self.guard(c, scope);
                let a = (truth != Some(false)).then(|| self.act(a, scope.clone()));
                let b = (truth != Some(true)).then(|| self.act(b, scope));
                Self::either(a.flatten(), b.flatten())
            }
            Kera::Let { var, value, body } => {
                let mut inner = scope;
                let v = self.eval(value, &inner, false);
                inner.bound.insert(var.clone(), (v, Some(false)));
                self.act(body, inner)
            }
            Kera::Memo { body, .. } => self.act(body, scope),
            Kera::Eq(l, r) => self.assign(l, r, scope),
            Kera::In(l, r) => match self.assigned(l) {
                Some(v) => {
                    let members = self.eval(r, &scope, false).members();
                    if members.is_none() {
                        return None;
                    }
                    let mut scope = scope;
                    scope.next.insert(v, members);
                    Some(scope)
                }
                None => self.test(t, scope),
            },
            _ => self.test(t, scope),
        }
    }

    /// A step that is one or the other. A variable one of them left
    /// unassigned is anything: a later conjunct assigns it there, and what is
    /// read of it before that – a `LET`'s value, read on its first use – is
    /// not what the other says.
    fn either(a: Option<Scope>, b: Option<Scope>) -> Option<Scope> {
        let (Some(mut a), Some(b)) = (a.clone(), b.clone()) else {
            return a.or(b);
        };
        for (v, x) in &mut a.next {
            *x = b.next.get(v).map_or(Abs::Top, |y| x.join(y, 0));
        }
        for v in b.next.into_keys() {
            a.next.entry(v).or_insert(Abs::Top);
        }
        Some(a)
    }

    /// The variable `t` names where an action assigns it.
    fn assigned(&self, t: &KeraRef) -> Option<Name> {
        let v = match t.as_ref() {
            Kera::Prime(x) if !self.init => match x.as_ref() {
                Kera::Var(v) => v,
                _ => return None,
            },
            Kera::Var(v) if self.init => v,
            _ => return None,
        };
        self.spec.var_set.contains(v).then(|| v.clone())
    }

    /// `l = r`: an assignment, a tuple of them (`UNCHANGED <<x, y>>`), or a
    /// test.
    fn assign(&mut self, l: &KeraRef, r: &KeraRef, mut scope: Scope) -> Option<Scope> {
        let pairs: Vec<(KeraRef, KeraRef)> = match (l.as_ref(), r.as_ref()) {
            (Kera::Tuple(a), Kera::Tuple(b)) if a.len() == b.len() => {
                a.iter().cloned().zip(b.iter().cloned()).collect()
            }
            (Kera::Prime(a), Kera::Tuple(b)) => match a.as_ref() {
                Kera::Tuple(a) if a.len() == b.len() => a
                    .iter()
                    .map(|x| Kera::Prime(Arc::clone(x)).rc())
                    .zip(b.iter().cloned())
                    .collect(),
                _ => vec![(Arc::clone(l), Arc::clone(r))],
            },
            _ => vec![(Arc::clone(l), Arc::clone(r))],
        };
        for (l, r) in pairs {
            // Assigned already, the equation is a test and the value is both
            // sides': either is an answer.
            let (v, value) = match (self.assigned(&l), self.assigned(&r)) {
                (Some(v), _) => (v, self.eval(&r, &scope, false)),
                (None, Some(v)) => (v, self.eval(&l, &scope, false)),
                (None, None) => {
                    let t = Kera::Eq(l, r).rc();
                    scope = self.test(&t, scope)?;
                    continue;
                }
            };
            if value.is_none() {
                return None;
            }
            // `x' = y'` with neither side known assigns nothing here that a
            // later conjunct may not: both are anything.
            if value == Abs::Top {
                scope = self.guard(&l, self.guard(&r, scope));
            }
            scope.next.insert(v, value);
        }
        Some(scope)
    }

    /// `t` as a test: no step where it is false. What it may assign on the
    /// way is anything.
    fn test(&mut self, t: &KeraRef, scope: Scope) -> Option<Scope> {
        if self.eval(t, &scope, false).as_bool() == Some(false) {
            return None;
        }
        Some(self.guard(t, scope))
    }

    /// The scope after a term the walk does not take apart: poisoned where
    /// the term could assign – it mentions a variable an action assigns, or
    /// a name that may stand for one that does.
    fn guard(&self, t: &KeraRef, scope: Scope) -> Scope {
        let mut stack = vec![t];
        let mut seen = BTreeSet::new();
        while let Some(x) = stack.pop() {
            if !seen.insert(Arc::as_ptr(x)) {
                continue;
            }
            let may = match x.as_ref() {
                Kera::Prime(_) | Kera::RecCall { .. } | Kera::Opaque(..) => true,
                Kera::Var(v) => {
                    self.init && self.spec.var_set.contains(v)
                        || matches!(scope.bound.get(v), Some((_, Some(_))))
                }
                _ => false,
            };
            if may {
                return self.poison(scope);
            }
            stack.extend(x.children());
        }
        scope
    }

    // ======== values ========

    /// What may fail, may be anything.
    fn fail(&mut self) -> Abs {
        self.may_fail = true;
        Abs::Top
    }

    /// The members of `set` as a binder's variable, and whether there may be
    /// any.
    fn bind(&mut self, var: &Name, set: &KeraRef, scope: &Scope, primed: bool) -> Option<Scope> {
        let set = self.eval(set, scope, primed);
        if !matches!(&set, Abs::Set(_))
            && !matches!(&set, Abs::Vals(vs) if vs.iter().all(|v| matches!(v, Value::Set(_))))
        {
            self.may_fail = true;
        }
        let members = set.members();
        if members.is_none() {
            return None;
        }
        let mut inner = scope.clone();
        inner.bound.insert(var.clone(), (members, None));
        Some(inner)
    }

    /// A conjunction, or with `is` a disjunction, read as the evaluator
    /// reads it: up to the first that decides it.
    fn junction(&mut self, xs: &[KeraRef], is: bool, scope: &Scope, primed: bool) -> Abs {
        let mut all = true;
        for x in xs {
            let b = self.eval(x, scope, primed);
            self.may_fail |= !b.is_bool();
            match b.as_bool() {
                Some(b) if b == is => return Abs::truth(Some(is)),
                Some(_) => {}
                None => all = false,
            }
        }
        Abs::truth(all.then_some(!is))
    }

    fn eval(&mut self, t: &KeraRef, scope: &Scope, primed: bool) -> Abs {
        nixie_base::stack_guard!(self.fail());
        if !self.step() {
            return self.fail();
        }
        match t.as_ref() {
            // ======== names and literals ========
            Kera::Var(v) => {
                if let Some((a, at)) = scope.bound.get(v) {
                    // A `LET`'s value is of the state it was read in.
                    if at.is_some_and(|at| at != primed) {
                        return self.fail();
                    }
                    return a.clone();
                }
                let from = if primed || self.init {
                    &scope.next
                } else {
                    &self.state
                };
                match from.get(v) {
                    Some(a) => a.clone(),
                    None => self.fail(),
                }
            }
            Kera::Prime(x) => self.eval(x, scope, true),
            Kera::Int(i) => match i.parse() {
                Ok(i) => Abs::one(Value::Int(i)),
                Err(_) => self.fail(),
            },
            Kera::Str(s) => Abs::one(Value::Str(s.clone())),
            Kera::Bool(b) => Abs::truth(Some(*b)),
            Kera::Value(v) => Abs::one((**v).clone()),
            Kera::Memo { body, .. } => self.eval(body, scope, primed),
            Kera::Let { var, value, body } => {
                let v = self.eval(value, scope, primed);
                let mut inner = scope.clone();
                inner.bound.insert(var.clone(), (v, Some(primed)));
                self.eval(body, &inner, primed)
            }
            // ======== propositional ========
            Kera::Not(x) => {
                let b = self.eval(x, scope, primed);
                self.may_fail |= !b.is_bool();
                Abs::truth(b.as_bool().map(|b| !b))
            }
            Kera::And(xs) => self.junction(xs, false, scope, primed),
            Kera::Or(xs) => self.junction(xs, true, scope, primed),
            Kera::Ite(c, a, b) => {
                let c = self.eval(c, scope, primed);
                self.may_fail |= !c.is_bool();
                match c.as_bool() {
                    Some(true) => self.eval(a, scope, primed),
                    Some(false) => self.eval(b, scope, primed),
                    None => {
                        let a = self.eval(a, scope, primed);
                        a.join(&self.eval(b, scope, primed), 0)
                    }
                }
            }
            // ======== binders ========
            Kera::Forall { var, set, body } | Kera::Exists { var, set, body } => {
                // What an empty set makes of it.
                let empty = matches!(t.as_ref(), Kera::Forall { .. });
                let Some(inner) = self.bind(var, set, scope, primed) else {
                    return Abs::truth(Some(empty));
                };
                let b = self.eval(body, &inner, primed);
                self.may_fail |= !b.is_bool();
                // The set may be empty, so only the empty set's answer is
                // ever certain.
                Abs::truth((b.as_bool() == Some(empty)).then_some(empty))
            }
            Kera::Choose { set, .. } => {
                self.may_fail = true;
                self.eval(set, scope, primed).members()
            }
            // ======== equality and membership ========
            Kera::Eq(a, b) => {
                let (a, b) = (self.eval(a, scope, primed), self.eval(b, scope, primed));
                if a.disjoint(&b) {
                    return Abs::truth(Some(false));
                }
                let same = a.only().is_some() && a.only() == b.only();
                Abs::truth(same.then_some(true))
            }
            Kera::In(a, s) => {
                let (a, s) = (self.eval(a, scope, primed), self.eval(s, scope, primed));
                let members = s.members();
                // `x \in Nat` is the evaluator's to answer, by kinds.
                self.may_fail |= members == Abs::Top;
                if a.disjoint(&members) {
                    return Abs::truth(Some(false));
                }
                let inside = match (&a, s.only()) {
                    (Abs::Vals(vs), Some(Value::Set(xs))) => vs.iter().all(|v| xs.contains(v)),
                    _ => false,
                };
                Abs::truth(inside.then_some(true))
            }
            // ======== sets ========
            Kera::SetEnum(xs) => {
                let xs: Vec<Abs> = xs.iter().map(|x| self.eval(x, scope, primed)).collect();
                match xs
                    .iter()
                    .map(|x| x.only().cloned())
                    .collect::<Option<Vec<_>>>()
                {
                    Some(vs) => Abs::one(Value::set(vs)),
                    None => {
                        let all = xs.iter().fold(Abs::none(), |all, x| all.join(x, 0));
                        Abs::Set(Box::new(all))
                    }
                }
            }
            Kera::Filter { var, set, pred } => {
                let Some(inner) = self.bind(var, set, scope, primed) else {
                    return Abs::one(Value::set([]));
                };
                let b = self.eval(pred, &inner, primed);
                self.may_fail |= !b.is_bool();
                if b.as_bool() == Some(false) {
                    return Abs::one(Value::set([]));
                }
                let (members, _) = inner.bound[var].clone();
                Abs::Set(Box::new(members))
            }
            Kera::Map { var, set, expr } => {
                let Some(inner) = self.bind(var, set, scope, primed) else {
                    return Abs::one(Value::set([]));
                };
                Abs::Set(Box::new(self.eval(expr, &inner, primed)))
            }
            Kera::SetBin(op, a, b) => {
                let (a, b) = (self.eval(a, scope, primed), self.eval(b, scope, primed));
                // Two sets known whole make one known whole.
                if let (Some(Value::Set(a)), Some(Value::Set(b))) = (a.only(), b.only()) {
                    let other = |x: &&Value| b.contains(x);
                    return Abs::one(match op {
                        SetOp::Union => Value::set(a.iter().chain(b.iter()).cloned()),
                        SetOp::Intersect => Value::set(a.iter().filter(other).cloned()),
                        SetOp::Difference => Value::set(a.iter().filter(|x| !other(x)).cloned()),
                    });
                }
                let (a, b) = (a.members(), b.members());
                if a == Abs::Top || b == Abs::Top {
                    self.may_fail = true;
                }
                Abs::Set(Box::new(match op {
                    SetOp::Union => a.join(&b, 0),
                    SetOp::Intersect if a.disjoint(&b) => Abs::none(),
                    SetOp::Intersect | SetOp::Difference => a,
                }))
            }
            Kera::Powerset(s) => {
                let s = self.eval(s, scope, primed).members();
                // Refused where it is too large to build.
                self.may_fail = true;
                Abs::Set(Box::new(Abs::Set(Box::new(s))))
            }
            Kera::BigUnion(s) => {
                let s = self.eval(s, scope, primed).members();
                if s.is_none() {
                    return Abs::one(Value::set([]));
                }
                let s = s.members();
                self.may_fail |= s == Abs::Top;
                Abs::Set(Box::new(s))
            }
            Kera::Range(a, b) => {
                let (a, b) = (self.eval(a, scope, primed), self.eval(b, scope, primed));
                // Known whole where its ends are: a function's domain is
                // most often one.
                if let (Some(Value::Int(lo)), Some(Value::Int(hi))) = (a.only(), b.only())
                    && hi.saturating_sub(*lo) < LISTED as i128
                {
                    return Abs::one(Value::set((*lo..=*hi).map(Value::Int)));
                }
                let ends = a.ints().zip(b.ints());
                let ends = ends.and_then(|(a, b)| Some((*a.first()?, *b.last()?)));
                match ends {
                    Some((lo, hi)) if hi.saturating_sub(lo) < LISTED as i128 => {
                        Abs::Set(Box::new(Abs::listed((lo..=hi).map(Value::Int))))
                    }
                    Some(_) => Abs::Set(Box::new(Abs::Top)),
                    None => {
                        self.may_fail = true;
                        Abs::Set(Box::new(Abs::Top))
                    }
                }
            }
            Kera::Times(xs) => {
                let xs = xs
                    .iter()
                    .map(|x| self.eval(x, scope, primed).members())
                    .collect();
                self.may_fail = true;
                Abs::Set(Box::new(Abs::Tuple(xs)))
            }
            // ======== functions ========
            Kera::FunDef { var, set, body } => {
                let domain = self.eval(set, scope, primed).only().cloned();
                let Some(inner) = self.bind(var, set, scope, primed) else {
                    return Abs::Fun(Some(Value::set([])), Box::new(Abs::none()));
                };
                // One over `1..n` is a tuple, one over strings a record: read
                // by an application alike, and compared by none that answers
                // here. What an index not known to be in it reads, fails or
                // is one of the values.
                let values = self.eval(body, &inner, primed);
                Abs::Fun(domain, Box::new(values))
            }
            Kera::FunApp(f, x) => {
                let (f, x) = (self.eval(f, scope, primed), self.eval(x, scope, primed));
                self.apply(&f, &x)
            }
            Kera::Domain(f) => {
                let f = self.eval(f, scope, primed);
                if f.is_none() {
                    return f;
                }
                match f.unlisted(0).function(0) {
                    Some((Some(d), _)) => Abs::one(d),
                    _ => self.fail(),
                }
            }
            Kera::Except { fun, index, value } => {
                let f = self.eval(fun, scope, primed);
                let i = self.eval(index, scope, primed);
                let v = self.eval(value, scope, primed);
                self.except(f, &i, &v)
            }
            Kera::FunSet { set, cod } => {
                let domain = self.eval(set, scope, primed).only().cloned();
                let cod = self.eval(cod, scope, primed).members();
                self.may_fail = true;
                Abs::Set(Box::new(Abs::Fun(domain, Box::new(cod))))
            }
            // ======== tuples and records ========
            Kera::Tuple(xs) => Abs::Tuple(xs.iter().map(|x| self.eval(x, scope, primed)).collect()),
            Kera::Record(fs) => Abs::Record(
                fs.iter()
                    .map(|(k, x)| (k.clone(), self.eval(x, scope, primed)))
                    .collect(),
            ),
            Kera::RecordSet(fs) => {
                self.may_fail = true;
                Abs::Set(Box::new(Abs::Record(
                    fs.iter()
                        .map(|(k, x)| (k.clone(), self.eval(x, scope, primed).members()))
                        .collect(),
                )))
            }
            // ======== arithmetic ========
            Kera::Arith(op, a, b) => {
                let (a, b) = (self.eval(a, scope, primed), self.eval(b, scope, primed));
                let done = a.ints().zip(b.ints()).and_then(|(a, b)| {
                    a.iter()
                        .flat_map(|a| b.iter().map(move |b| (*a, *b)))
                        .map(|(a, b)| match op {
                            ArithOp::Add => a.checked_add(b),
                            ArithOp::Sub => a.checked_sub(b),
                            ArithOp::Mul => a.checked_mul(b),
                            // Rounding and the refusals are the evaluator's.
                            ArithOp::Div | ArithOp::Mod | ArithOp::Exp => None,
                        })
                        .map(|i| i.map(Value::Int))
                        .collect::<Option<BTreeSet<_>>>()
                });
                match done {
                    Some(vs) => Abs::listed(vs),
                    None => self.fail(),
                }
            }
            Kera::Neg(a) => {
                let a = self.eval(a, scope, primed).ints();
                match a.and_then(|a| {
                    a.into_iter()
                        .map(i128::checked_neg)
                        .collect::<Option<Vec<_>>>()
                }) {
                    Some(vs) => Abs::listed(vs.into_iter().map(Value::Int)),
                    None => self.fail(),
                }
            }
            Kera::Cmp(op, a, b) => {
                let (a, b) = (self.eval(a, scope, primed), self.eval(b, scope, primed));
                let Some((a, b)) = a.ints().zip(b.ints()) else {
                    self.may_fail = true;
                    return Abs::truth(None);
                };
                let mut said = a.iter().flat_map(|a| {
                    b.iter().map(move |b| match op {
                        CmpOp::Lt => a < b,
                        CmpOp::Le => a <= b,
                        CmpOp::Gt => a > b,
                        CmpOp::Ge => a >= b,
                    })
                });
                let Some(first) = said.next() else {
                    return Abs::none();
                };
                Abs::truth(said.all(|b| b == first).then_some(first))
            }
            Kera::Enabled(_) => {
                self.may_fail = true;
                Abs::truth(None)
            }
            // ======== not modelled ========
            Kera::ChooseUnbounded { .. }
            | Kera::RecFun(_)
            | Kera::Variant { .. }
            | Kera::VariantTag(_)
            | Kera::VariantGet { .. }
            | Kera::VariantFilter { .. }
            | Kera::Fold(_)
            | Kera::Opaque(..)
            | Kera::RecCall { .. } => self.fail(),
        }
    }

    /// `f[x]`.
    fn apply(&mut self, f: &Abs, x: &Abs) -> Abs {
        if f.is_none() || x.is_none() {
            return Abs::none();
        }
        match f {
            Abs::Vals(_) => match f.clone().unlisted(0) {
                Abs::Vals(_) | Abs::Top => self.fail(),
                shape => self.apply(&shape, x),
            },
            Abs::Fun(d, values) => {
                let inside = matches!((d, x), (Some(Value::Set(d)), Abs::Vals(xs))
                    if xs.iter().all(|x| d.contains(x)));
                self.may_fail |= !inside;
                (**values).clone()
            }
            Abs::Record(fs) => {
                let Abs::Vals(xs) = x else { return self.fail() };
                let mut all = Abs::none();
                for x in xs {
                    match x {
                        Value::Str(k) if fs.contains_key(k) => all = all.join(&fs[k], 0),
                        _ => self.may_fail = true,
                    }
                }
                all
            }
            Abs::Tuple(ts) => {
                let Some(xs) = x.ints() else {
                    return self.fail();
                };
                let mut all = Abs::none();
                for x in xs {
                    match usize::try_from(x)
                        .ok()
                        .and_then(|x| ts.get(x.checked_sub(1)?))
                    {
                        Some(t) => all = all.join(t, 0),
                        None => self.may_fail = true,
                    }
                }
                all
            }
            Abs::Set(_) | Abs::Top => self.fail(),
        }
    }

    /// `[f EXCEPT ![i] = v]`: an index outside the domain changes nothing,
    /// and one of several may be left as it was.
    fn except(&mut self, f: Abs, i: &Abs, v: &Abs) -> Abs {
        // Its values are the evaluator's to refuse.
        self.may_fail = true;
        match f.unlisted(0) {
            Abs::Fun(d, values) => Abs::Fun(d, Box::new(values.join(v, 0))),
            Abs::Record(mut fs) => {
                let only = i.only().is_some();
                for (k, x) in &mut fs {
                    let here = Abs::one(Value::Str(k.clone()));
                    if matches!(i, Abs::Vals(_)) && here.disjoint(i) {
                        continue;
                    }
                    *x = if only { v.clone() } else { x.join(v, 0) };
                }
                Abs::Record(fs)
            }
            Abs::Tuple(ts) => Abs::Tuple(ts.iter().map(|t| t.join(v, 0)).collect()),
            _ => Abs::Top,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::roles::SpecRoles;
    use crate::{Options, Spec, Stats, Verdict, check, proved_by_values};
    use nixie_tla_syntax::{LoadedSpec, parse_config, parse_file};

    /// Which of `invs` the values prove of `body`, with what is proved held
    /// against the search: nothing proved is violated.
    fn proved(body: &str, constants: &str, invs: &[&str]) -> Vec<String> {
        let src = format!("---- MODULE T ----\nEXTENDS Integers, FiniteSets\n{body}\n====\n");
        let spec = LoadedSpec::single(parse_file(&src).expect("parses"));
        let module = spec.root_module().expect("a root module");
        let config = parse_config(&format!("{constants}\nINIT Init\nNEXT Next\n")).expect("parses");
        let roles = SpecRoles::named(
            "Init",
            "Next",
            module,
            crate::roles::Roles {
                init: "Init",
                next: "Next",
                inv: &[],
                constraints: &[],
            },
        );
        let names: Vec<String> = invs.iter().map(ToString::to_string).collect();
        let prepare = |names: &[String]| {
            Spec::prepare(&spec, module, &roles, names, &[], &[], &config)
                .unwrap_or_else(|e| panic!("prepares: {e}"))
        };
        let proved = proved_by_values(&prepare(&names));
        if !proved.is_empty() {
            let opts = Options {
                check_deadlock: false,
                ..Options::default()
            };
            let said = check(&prepare(&proved), &opts, &mut Stats::default());
            assert!(
                matches!(said, Verdict::NoError { .. }),
                "{proved:?} proved, and the search says {said:?}"
            );
        }
        proved
    }

    /// The shape of a kernel model's `Entries`: a table of records, and an object only
    /// one step makes an entry for, which a constant turns off.
    const TABLE: &str = r#"CONSTANTS Sends
VARIABLES cap, now
Ids == 1..4
None == [st |-> "none", obj |-> "none", by |-> "none"]
Init == /\ cap = [i \in Ids |-> IF i = 1 THEN [st |-> "held", obj |-> "n", by |-> "kernel"] ELSE None]
        /\ now = 0
New(e) == \E i \in Ids : /\ cap[i].st = "none"
                          /\ cap' = [cap EXCEPT ![i] = e]
Copy(i) == cap[i].st = "held" /\ New([st |-> "held", obj |-> cap[i].obj, by |-> "task"])
Sent == Sends /\ New([st |-> "held", obj |-> "q", by |-> "kernel"])
Close(i) == cap' = [j \in Ids |-> IF j = i THEN [cap[j] EXCEPT !.st = "closed"] ELSE cap[j]]
Next == \/ (\/ \E i \in Ids : Copy(i) \/ Close(i)
            \/ Sent) /\ UNCHANGED now
        \/ now < 3 /\ now' = now + 1 /\ UNCHANGED cap
Unsent == ~(\E i \in Ids : cap[i].obj = "q" /\ cap[i].by = "kernel")
Unclosed == \A i \in Ids : cap[i].st # "closed"
Kinds == \A i \in Ids : cap[i].by \in {"none", "kernel", "task"}"#;

    #[test]
    fn a_state_behind_a_false_constant_is_reached_by_none() {
        let all = ["Unsent", "Unclosed", "Kinds"];
        assert_eq!(
            proved(TABLE, "CONSTANTS Sends = FALSE", &all),
            ["Unsent", "Kinds"]
        );
        assert_eq!(proved(TABLE, "CONSTANTS Sends = TRUE", &all), ["Kinds"]);
    }

    /// The same table as `Entries` writes it: what is new is a function of
    /// the first free place, a domain of one member that is not known.
    #[test]
    fn a_function_of_an_index_not_known_keeps_its_values() {
        let body = TABLE.replace(
            r#"New(e) == \E i \in Ids : /\ cap[i].st = "none"
                          /\ cap' = [cap EXCEPT ![i] = e]"#,
            r#"Free == {i \in Ids : cap[i].st = "none"}
Grant(news) == cap' = [i \in Ids |-> IF i \in DOMAIN news THEN news[i] ELSE cap[i]]
New(e) == Free # {} /\ Grant([i \in {CHOOSE i \in Free : \A j \in Free : i <= j} |-> e])"#,
        );
        assert!(
            body.contains("Grant(news)"),
            "the table's step is rewritten"
        );
        let all = ["Unsent", "Unclosed", "Kinds"];
        assert_eq!(
            proved(&body, "CONSTANTS Sends = FALSE", &all),
            ["Unsent", "Kinds"]
        );
        assert_eq!(proved(&body, "CONSTANTS Sends = TRUE", &all), ["Kinds"]);
    }

    /// What an analysis that keeps the variables' values apart could get
    /// wrong: each invariant is violated, or was read past what could fail,
    /// and none may be proved.
    #[test]
    fn what_is_not_known_is_not_proved() {
        for (what, body) in [
            (
                "a LET read after a disjunction one side of which assigns",
                r"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ (x' = 1 \/ TRUE)
        /\ LET v == x' IN x' \in {1, 2} /\ y' = v
Inv == y # 2",
            ),
            (
                "an action behind a LET",
                r"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == LET A == x' = 7 IN (A \/ x' = 1) /\ y' = 0
Inv == x # 7",
            ),
            (
                "a value a later step makes of an earlier one",
                r"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = (IF x < 5 THEN x + 1 ELSE x) /\ y' = x
Inv == y # 5",
            ),
            (
                "more values than are listed",
                r"VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = (IF x < 90 THEN x + 1 ELSE x) /\ y' = 0
Inv == x # 90",
            ),
            (
                "a function updated at an index not known",
                r"VARIABLES x, y
Init == x = [i \in 0..2 |-> 0] /\ y = 0
Next == y' = (y + 1) % 3 /\ x' = [x EXCEPT ![y] = 9]
Inv == x[2] # 9",
            ),
            (
                "a function whose domain is not known",
                r"VARIABLES x, y
Init == x = 0 /\ y = [i \in {0} |-> 0]
Next == x' = 1 - x /\ y' = [i \in {x, 2} |-> i]
Inv == y[0] = 0 \/ y[2] # 2",
            ),
            (
                "a sequence of one length or another",
                r"VARIABLES x, y
Init == x = <<0>> /\ y = 0
Next == x' = (IF y = 0 THEN <<0, 7>> ELSE [i \in 1..1 |-> 0]) /\ y' = 1 - y
Inv == \A i \in DOMAIN x : x[i] # 7",
            ),
            (
                "a tuple assigned at once",
                r"VARIABLES x, y
Init == <<x, y>> = <<0, 0>>
Next == <<x', y'>> = <<1, x>>
Inv == y = 0",
            ),
            (
                "an evaluation that fails",
                r"VARIABLES x, y
Init == x = <<1>> /\ y = 0
Next == UNCHANGED <<x, y>>
Inv == x[2] = 0 \/ TRUE",
            ),
            (
                "a recursive operator",
                r"VARIABLES x, y
RECURSIVE Up(_)
Up(n) == IF n = 0 THEN 0 ELSE 1 + Up(n - 1)
Init == x = 0 /\ y = 0
Next == x' = Up(3) /\ y' = 0
Inv == x # 3",
            ),
        ] {
            assert_eq!(proved(body, "", &["Inv"]), [""; 0], "{what}");
        }
    }

    /// Not every shape is lost: a set's members, a tuple's places and a
    /// bounded count are read.
    #[test]
    fn what_the_values_say_is_proved() {
        let body = r"VARIABLES x, y
Init == x = {} /\ y = <<0, 1>>
Next == /\ \E i \in 1..3 : x' = x \cup {i}
        /\ y' = <<y[1], y[2]>>
Members == \A i \in x : i <= 3
Second == y[2] = 1
Full == x # {1, 2, 3}";
        assert_eq!(
            proved(body, "", &["Members", "Second", "Full"]),
            ["Members", "Second"]
        );
    }
}
