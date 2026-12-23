//! The actions of `Next`, and what each reads and writes of the state.
//!
//! # Leaf actions
//!
//! The successor enumeration reads `Next` as one formula and branches
//! wherever a `\/`, an `\E` or an `IF` stands. A reduction that works per
//! action needs the actions named: `Next` is split into the branches the
//! enumeration takes one at a time – each top-level disjunct, under every
//! binder that wraps a disjunction. `Next == \E self \in P : \/ A(self) \/
//! B(self)` gives the leaves `A(self)` and `B(self)`, each with `self` free.
//! A binder whose body holds no disjunction is a data choice inside one
//! action (`\E m \in M : Send(m)` is one leaf), as the enumeration takes it.
//!
//! A leaf under binders is instantiated once per member of each bound set,
//! the sets read left to right under the members before them: as many
//! actions as there are processes. A binder whose set is a set-valued state
//! variable is instantiated over the variable's **frame** (`crate::frames`):
//! the finite universe its values come from, `Corr = 1..N` in `Init`. The
//! membership is kept as a guard of every instance (`self \in Corr /\ …`),
//! so an instance is enabled exactly where the binder had it; and the search
//! checks on every state that the frame covers the variable's value, since
//! the split rests on it. A binder whose set is neither, or that would make
//! too many instances, is not crossed: it stays inside the action as the
//! action's own choice.
//!
//! # Footprints
//!
//! Each instance reads and writes **cells** of the state: a whole variable,
//! or one location of one – `(pc, n1)`. An application `pc[self]` and a
//! membership `self \in active` read one cell. The written cells come from
//! the shapes the enumeration itself assigns: `x' = e`, `x' = [x EXCEPT ![i] = v]`, `x' =
//! x \cup S`, `x' = x \ S`, `x' \in S`, `UNCHANGED`. A read is every
//! unprimed occurrence of a state variable outside those shapes, and a
//! read of a successor: `x'[i]` reads that cell when the action assigns
//! `x'` – a successor nothing assigns is free, any value, a whole write –
//! and any other successor value reads the whole variable. An assignment
//! determines the successor only where the action asserts it, its own
//! conjunction or an existential's body: under a negation `~(x' = x)` is a
//! whole write. A membership of an element the analysis cannot name, in
//! direct positive position – `m \subseteq sent`, which lowers to `\A v
//! \in m : v \in sent` – is a **monotone read**: it conflicts with no
//! addition to the set and with every removal or whole write. Under a
//! negation, in the condition of an `IF`, kept as a value or ranging over
//! the set, it is a read of the whole variable. A shape the analysis does
//! not know is the whole variable; an operator it cannot see into
//! (`Opaque`, a `RECURSIVE` call it cannot expand) is the whole state.
//!
//! Two instances are **independent** when neither writes a cell the other
//! reads or writes, nor a set the other reads only through memberships in
//! a way that is not an addition. That is the read/write criterion of partial order
//! reduction at cell granularity: at variable granularity every action of
//! every process writes `pc`, and nothing is ever independent. A footprint
//! over-approximates, so an independence it reports is a fact about every
//! state; a dependence it reports may be an artefact, and costs reduction
//! only.
//!
//! Independence is not enough. An action postponed at a state is commuted
//! past the ones taken until it is taken itself, and what it reaches then
//! is their image of what it would have reached: the same state only when
//! they change nothing the checked predicates read. So an action is put in
//! a proper ample set only when it is **invisible** to them: it writes no
//! variable they read. An invariant that reads what every action writes – a
//! type invariant, in TLA+ – leaves nothing to reduce by.

type HashMap<K, V> = nixie_tla::Map<K, V>;
type HashSet<T> = nixie_tla::Set<T>;
use std::sync::Arc;

use nixie_tla::kera::{RecDef, SetOp};
use nixie_tla::{Evaluator, Kera, KeraRef, Name, Value};

/// The most instances a table holds; a larger `Next` is not split.
const MAX_INSTANCES: usize = 512;
/// The most members an evaluated set contributes as cells before the write
/// is the whole variable.
const MAX_CELLS: usize = 64;
/// The most recursive calls one footprint expands; past it the footprint is
/// the whole state.
const MAX_EXPANSIONS: usize = 256;
/// The deepest a footprint's walk goes before it is the whole state.
const MAX_DEPTH: usize = 2_000;

/// One cell of the state: a whole variable, or one location of one.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Key {
    /// The variable as a whole.
    Whole(Name),
    /// One location of a function-, record- or set-valued variable.
    Cell(Name, Arc<Value>),
}

impl Key {
    /// Whether the key lies on `var`.
    fn on(&self, var: &Name) -> bool {
        match self {
            Self::Whole(v) | Self::Cell(v, _) => v == var,
        }
    }

    /// The variable the key is on.
    fn on_name(&self) -> Name {
        match self {
            Self::Whole(v) | Self::Cell(v, _) => v.clone(),
        }
    }

    /// Whether a write of `self` changes what `other` reads or writes.
    fn conflicts(&self, other: &Key) -> bool {
        match (self, other) {
            (Self::Whole(a), other) | (other, Self::Whole(a)) => other.on(a),
            (Self::Cell(a, x), Self::Cell(b, y)) => a == b && x == y,
        }
    }
}

/// What an action reads and writes.
#[derive(Debug, Default, Clone)]
pub(crate) struct Footprint {
    reads: Vec<Key>,
    writes: Vec<Key>,
    /// The writes that only add members to a set, `x' = x \cup S` cell by
    /// cell. Nothing an action only reads through memberships can lose by
    /// them.
    adds: Vec<Key>,
    /// The sets read only through a membership of an element the analysis
    /// cannot name, at direct positive position: `\A v \in m : v \in x`,
    /// which is what `m \subseteq x` lowers to. Such a read is true of a
    /// set and stays true of everything the set grows into, so it conflicts
    /// with a removal or a whole write and with no addition.
    mono: Vec<Name>,
    /// An operator the analysis could not see into: every variable read and
    /// written.
    unknown: bool,
}

impl Footprint {
    fn read(&mut self, k: Key) {
        if !self.reads.contains(&k) {
            self.reads.push(k);
        }
    }

    fn write(&mut self, k: Key) {
        if !self.writes.contains(&k) {
            self.writes.push(k);
        }
    }

    fn add(&mut self, k: Key) {
        self.write(k.clone());
        if !self.adds.contains(&k) {
            self.adds.push(k);
        }
    }

    fn mono(&mut self, var: &Name) {
        if !self.mono.iter().any(|v| v == var) {
            self.mono.push(var.clone());
        }
    }

    /// Whether this footprint's writes touch a cell the other reads or
    /// writes, or a set the other reads only through memberships in a way
    /// that is not an addition.
    fn interferes_with(&self, other: &Footprint) -> bool {
        self.writes.iter().any(|w| {
            other
                .reads
                .iter()
                .chain(&other.writes)
                .any(|k| w.conflicts(k))
        }) || self
            .writes
            .iter()
            .any(|w| other.mono.iter().any(|x| w.on(x)) && !self.adds.iter().any(|a| a == w))
    }

    /// The variables the footprint names.
    fn variables(&self) -> HashSet<Name> {
        self.reads
            .iter()
            .chain(&self.writes)
            .map(|k| match k {
                Key::Whole(v) | Key::Cell(v, _) => v.clone(),
            })
            .chain(self.mono.iter().cloned())
            .collect()
    }
}

/// One concrete action: a leaf under one binding of its binders.
pub(crate) struct Action {
    /// The leaf's term, its binder names free.
    term: KeraRef,
    /// The binder values, in binding order.
    binding: Vec<(Name, Value)>,
    /// The leaf this is an instance of.
    leaf: usize,
    /// The process group: every instance sharing the first binder's value.
    group: usize,
    footprint: Footprint,
    variables: HashSet<Name>,
}

impl Action {
    /// The leaf's term; its binder names are read from the environment by
    /// the enumeration, as a fairness instance's are.
    pub(crate) fn term(&self) -> &KeraRef {
        &self.term
    }

    /// The binder values, in binding order.
    pub(crate) fn binding(&self) -> &[(Name, Value)] {
        &self.binding
    }

    /// The name of this action for a message.
    pub(crate) fn describe(&self) -> String {
        let binders = self
            .binding
            .iter()
            .map(|(n, v)| format!("{} = {}", n, v))
            .collect::<Vec<_>>()
            .join(", ");
        if binders.is_empty() {
            format!("action #{}", self.leaf)
        } else {
            format!("action #{} under {}", self.leaf, binders)
        }
    }
}

/// The actions of `Next`, and which pairs are independent.
pub(crate) struct Actions {
    actions: Vec<Action>,
    /// `matrix[i * n + j]`: whether actions `i` and `j` are independent.
    matrix: Vec<bool>,
    /// Whether any pair is independent: nothing to reduce otherwise.
    reducible: bool,
    /// The distinct leaves.
    leaves: usize,
    /// The set-valued variables a binder was instantiated over by frame,
    /// with the frame's values: the search checks every state's value of
    /// the variable against them.
    framed: Vec<(Name, HashSet<Arc<Value>>)>,
    /// Whether each action writes a variable the checked predicates read:
    /// such an action is never in a proper ample set. All `false` until
    /// [`Self::under`] names the predicates.
    visible: Vec<bool>,
    /// The recursive operators, for reading a predicate's footprint.
    recursive: Arc<HashMap<String, RecDef>>,
}

impl Actions {
    /// Split `next` into its concrete actions with their footprints, or
    /// `None` when its shape leaves no table: a leaf with no `'`. A binder
    /// whose set does not evaluate without a state, or that would make too
    /// many instances, stays inside the action as its own choice.
    pub(crate) fn build(
        next: &KeraRef,
        init: &KeraRef,
        vars: &Arc<HashSet<Name>>,
        recursive: &Arc<HashMap<String, RecDef>>,
    ) -> Option<Self> {
        let _scope = nixie_tla::RecursiveScope::enter(Arc::clone(recursive));
        let alts = alternatives(next)?;
        let mut ev = Evaluator::new();
        // The frames of the set-valued variables a binder ranges over: a
        // finite universe per variable, where the assignments give one.
        let set_vars: Vec<Name> = alts
            .iter()
            .flat_map(|a| a.binders.iter())
            .filter_map(|(_, set)| match set.as_ref() {
                Kera::Var(n) if vars.contains(n) => Some(n.clone()),
                _ => None,
            })
            .collect();
        let mut framed: Vec<(Name, HashSet<Arc<Value>>)> = Vec::new();
        if !set_vars.is_empty() {
            let frames = crate::frames::analyze(&crate::frames::Input {
                init,
                next,
                set_vars: set_vars.iter().map(ToString::to_string).collect(),
                fun_vars: Vec::new(),
                range_vars: Vec::new(),
                max_candidates: MAX_INSTANCES,
            });
            for (name, universe) in &frames.universe {
                let mut values: HashSet<Arc<Value>> = HashSet::default();
                for e in universe {
                    // A member the frame names by a state read is no value
                    // to instantiate over: the variable is left unframed.
                    let Ok(v) = ev.eval(e) else {
                        values.clear();
                        break;
                    };
                    values.insert(Arc::new(v));
                }
                if !values.is_empty() {
                    framed.push((Name::from(name), values));
                }
            }
            framed.sort_by(|a, b| a.0.cmp(&b.0));
        }
        let mut actions: Vec<Action> = Vec::new();
        for (leaf, alt) in alts.iter().enumerate() {
            let body = match alt.conjuncts.len() {
                1 => Arc::clone(&alt.conjuncts[0]),
                _ => Kera::And(alt.conjuncts.clone()).rc(),
            };
            // A leaf that assigns nothing is a guard the enumeration refuses
            // on its own; it is not an action to expand.
            if !crate::roles::mentions_prime(&body) {
                return None;
            }
            // The binders are crossed left to right, each set read under the
            // members before it, until the instances would be too many.
            let mut partial: Vec<Vec<(Name, Value)>> = vec![Vec::new()];
            let mut crossed = 0usize;
            // The binders crossed by frame: their membership is a guard of
            // every instance.
            let mut guards: Vec<Option<KeraRef>> = Vec::new();
            for (name, set) in &alt.binders {
                let guard = match set.as_ref() {
                    Kera::Var(n) if framed.iter().any(|(v, _)| *v == *n) => {
                        Some(Kera::In(Kera::Var(name.clone()).rc(), Arc::clone(set)).rc())
                    }
                    _ => None,
                };
                guards.push(guard);
            }
            for (k, (name, set)) in alt.binders.iter().enumerate() {
                let mut next_partial: Vec<Vec<(Name, Value)>> = Vec::new();
                // A set that does not evaluate without a state, or that
                // makes too many instances, ends the crossing here: the
                // binder stays in the term as the action's own choice.
                let mut stop = false;
                for p in &partial {
                    let mut env: nixie_tla::Env =
                        p.iter().map(|(n, v)| (n.clone(), v.clone())).collect();
                    let Some(members) = members_of(set, &mut env, vars, &mut ev, &framed) else {
                        stop = true;
                        break;
                    };
                    if partial.len().saturating_mul(members.len()) > MAX_INSTANCES {
                        stop = true;
                        break;
                    }
                    for m in members {
                        let mut p2 = p.clone();
                        p2.push((name.clone(), m));
                        next_partial.push(p2);
                    }
                }
                if stop {
                    break;
                }
                partial = next_partial;
                crossed = k + 1;
            }
            // The binders not crossed stay around the leaf, as they stood,
            // and the guards of the ones crossed by frame come first.
            let mut term = body;
            for (name, set) in alt.binders[crossed..].iter().rev() {
                term = Kera::Exists {
                    var: name.clone(),
                    set: Arc::clone(set),
                    body: term,
                }
                .rc();
            }
            let guards: Vec<KeraRef> = guards.into_iter().take(crossed).flatten().collect();
            if !guards.is_empty() {
                let mut conjuncts = guards;
                conjuncts.push(term);
                term = Kera::And(conjuncts).rc();
            }
            for p in partial {
                if actions.len() >= MAX_INSTANCES {
                    return None;
                }
                let footprint = Analyzer::run(&term, &p, vars, recursive, &mut ev);
                let variables = footprint.variables();
                actions.push(Action {
                    term: Arc::clone(&term),
                    binding: p,
                    leaf,
                    group: 0,
                    footprint,
                    variables,
                });
            }
        }
        let leaves = alts.len();
        // The process groups, in order of first appearance. A leaf without a
        // binder is a group of its own.
        let mut groups: Vec<Option<Value>> = Vec::new();
        for a in &mut actions {
            let key = a.binding.first().map(|(_, v)| v.clone());
            let g = match groups.iter().position(|g| *g == key) {
                Some(i) => i,
                None => {
                    groups.push(key);
                    groups.len() - 1
                }
            };
            a.group = g;
        }
        let n = actions.len();
        let mut matrix = vec![false; n * n];
        let mut reducible = false;
        for i in 0..n {
            for j in (i + 1)..n {
                let ind = independent(&actions[i], &actions[j]);
                matrix[i * n + j] = ind;
                matrix[j * n + i] = ind;
                reducible |= ind;
            }
        }
        let visible = vec![false; actions.len()];
        Some(Self {
            actions,
            matrix,
            reducible,
            leaves,
            framed,
            visible,
            recursive: Arc::clone(recursive),
        })
    }

    /// Name the state predicates the search checks – the invariants and the
    /// `[]P` conjuncts of its properties. An action that writes a variable
    /// they read is visible, and a visible action is never in a proper
    /// ample set; whether any pair can still be reduced is decided again.
    pub(crate) fn under(&mut self, predicates: &[KeraRef], vars: &Arc<HashSet<Name>>) {
        let mut read: HashSet<Name> = HashSet::default();
        for p in predicates {
            // A predicate the analysis cannot read in full reads everything.
            match reads_of(p, vars, &self.recursive) {
                Some(vs) => read.extend(vs),
                None => read.extend(vars.iter().cloned()),
            }
        }
        self.visible = self
            .actions
            .iter()
            .map(|a| {
                a.footprint.writes.iter().any(|k| match k {
                    Key::Whole(v) | Key::Cell(v, _) => read.contains(v),
                })
            })
            .collect();
        let n = self.actions.len();
        self.reducible =
            (0..n).any(|i| !self.visible[i] && (0..n).any(|j| j != i && self.matrix[i * n + j]));
    }

    /// Whether an action writes a variable the checked predicates read.
    pub(crate) fn visible(&self, i: usize) -> bool {
        self.visible[i]
    }

    /// The set-valued variables the split rests on the frames of, with the
    /// frames' values.
    pub(crate) fn framed(&self) -> &[(Name, HashSet<Arc<Value>>)] {
        &self.framed
    }

    /// For a test of the audit: call two actions independent whatever their
    /// footprints say.
    #[cfg(test)]
    pub(crate) fn pretend_independent(&mut self, i: usize, j: usize) {
        let n = self.actions.len();
        self.matrix[i * n + j] = true;
        self.matrix[j * n + i] = true;
        self.reducible = true;
    }

    /// The number of concrete actions.
    pub(crate) fn len(&self) -> usize {
        self.actions.len()
    }

    /// Whether any pair of actions is independent.
    pub(crate) fn reducible(&self) -> bool {
        self.reducible
    }

    pub(crate) fn get(&self, i: usize) -> &Action {
        &self.actions[i]
    }

    /// Whether two actions are independent: neither writes a cell the other
    /// reads or writes.
    pub(crate) fn independent(&self, i: usize, j: usize) -> bool {
        self.matrix[i * self.actions.len() + j]
    }

    /// Whether two actions belong to one process: the same value of the
    /// first binder, or the same action without one.
    pub(crate) fn same_group(&self, i: usize, j: usize) -> bool {
        self.actions[i].group == self.actions[j].group
    }

    /// The distinct leaves the instances come from.
    pub(crate) fn leaves(&self) -> usize {
        self.leaves
    }

    #[cfg(test)]
    pub(crate) fn reads(&self, i: usize) -> &[Key] {
        &self.actions[i].footprint.reads
    }

    #[cfg(test)]
    pub(crate) fn writes(&self, i: usize) -> &[Key] {
        &self.actions[i].footprint.writes
    }

    #[cfg(test)]
    pub(crate) fn monotone(&self, i: usize) -> Vec<String> {
        self.actions[i]
            .footprint
            .mono
            .iter()
            .map(|n| n.as_str().to_string())
            .collect()
    }
}

/// The state variables a term reads, or `None` when the analysis cannot
/// read it in full – an operator it cannot see into, a walk too deep – and
/// the term may read anything.
///
/// For a **checked predicate** – an invariant, a `[]P` conjunct, a step
/// conjunct – a monotone read is a read like any other ([`Footprint::mono`]):
/// `\A v \in m : v \in sent` changes with every removal from `sent`, so a
/// verdict kept by the values of what the predicate reads must be kept by
/// `sent`'s, and an action that writes `sent` is visible to the reduction.
/// The monotone reading is for one action against another, where an
/// addition is what the other does ([`Footprint::interferes_with`]).
///
/// Nor is `x' = e` a write there, or `UNCHANGED x` nothing at all: a step
/// conjunct reads both states' `x`. So every state variable the term names
/// is read as well, and those the recursive operators it calls name, but for
/// what is under `ENABLED`, where `x'` is chosen and not read. One too many
/// keeps a verdict for fewer states, and one missing keeps a wrong one: a
/// step that broke `[](g => x' = c)` was passed over for an earlier step with
/// the same `g`.
pub(crate) fn reads_of(
    term: &KeraRef,
    vars: &Arc<HashSet<Name>>,
    recursive: &HashMap<String, RecDef>,
) -> Option<HashSet<Name>> {
    let fp = Analyzer::run(term, &[], vars, recursive, &mut Evaluator::new());
    if fp.unknown {
        return None;
    }
    let mut read: HashSet<Name> = fp
        .reads
        .iter()
        .map(|k| match k {
            Key::Whole(v) | Key::Cell(v, _) => v.clone(),
        })
        .chain(fp.mono.iter().cloned())
        .collect();
    let mut called: HashSet<&Name> = HashSet::default();
    let mut seen: HashSet<*const Kera> = HashSet::default();
    let mut stack = vec![term];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(t)) {
            continue;
        }
        match t.as_ref() {
            Kera::Var(n) if vars.contains(n) => {
                read.insert(n.clone());
            }
            Kera::RecCall { name, .. } if called.insert(name) => {
                stack.push(&recursive.get(name.as_str())?.body);
            }
            Kera::Enabled(_) => continue,
            _ => {}
        }
        stack.extend(t.children());
    }
    Some(read)
}

/// The members a binder ranges over, under the binders before it: the
/// set's own value where it evaluates without a state, else the frame of
/// the set-valued variable it names. `None` where neither: the binder is
/// not crossed.
fn members_of(
    set: &KeraRef,
    env: &mut nixie_tla::Env,
    vars: &Arc<HashSet<Name>>,
    ev: &mut Evaluator,
    framed: &[(Name, HashSet<Arc<Value>>)],
) -> Option<Vec<Value>> {
    if let Ok(Value::Set(members)) = ev.eval_in(set, env, None, vars) {
        return Some(members.iter().cloned().collect());
    }
    let Kera::Var(n) = set.as_ref() else {
        return None;
    };
    let values = framed.iter().find(|(v, _)| *v == *n).map(|(_, u)| u)?;
    let mut out: Vec<Value> = values.iter().map(|v| Value::clone(v)).collect();
    out.sort();
    Some(out)
}

/// Two actions are independent when neither writes a cell the other reads
/// or writes.
fn independent(a: &Action, b: &Action) -> bool {
    if a.footprint.unknown || b.footprint.unknown {
        return false;
    }
    // Actions on disjoint variables are decided without the cells.
    if a.variables.is_disjoint(&b.variables) {
        return true;
    }
    !a.footprint.interferes_with(&b.footprint) && !b.footprint.interferes_with(&a.footprint)
}

/// One way a term can go as an action: the binders crossed to reach it, in
/// binding order, and the conjuncts of its branch, in source order.
#[derive(Default, Clone)]
struct Alt {
    binders: Vec<(Name, KeraRef)>,
    conjuncts: Vec<KeraRef>,
}

/// The ways `term` can go as an action, or `None` for a shape the split
/// does not read.
fn alternatives(term: &KeraRef) -> Option<Vec<Alt>> {
    nixie_base::stack_guard!(None);
    match term.as_ref() {
        Kera::Bool(true) => Some(vec![Alt::default()]),
        Kera::Bool(false) => Some(Vec::new()),
        Kera::Or(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend(alternatives(x)?);
            }
            Some(out)
        }
        // An `IF` on what is not yet assigned is read as the disjunction it
        // means at action level, as the enumeration reads it.
        Kera::Ite(c, a, b) => {
            let left = Kera::And(vec![Arc::clone(c), Arc::clone(a)]).rc();
            let right = Kera::And(vec![Kera::Not(Arc::clone(c)).rc(), Arc::clone(b)]).rc();
            let mut out = alternatives(&left)?;
            out.extend(alternatives(&right)?);
            Some(out)
        }
        Kera::And(xs) => {
            let mut product: Vec<Alt> = vec![Alt::default()];
            for (k, x) in xs.iter().enumerate() {
                let alts = alternatives(x)?;
                // A binder of this conjunct scopes this conjunct alone. A
                // leaf would bind it while reading the others, so they may
                // not name it.
                for (name, _) in alts.iter().flat_map(|a| a.binders.iter()) {
                    if xs
                        .iter()
                        .enumerate()
                        .any(|(j, other)| j != k && mentions_name(other, name))
                    {
                        return None;
                    }
                }
                let mut next = Vec::with_capacity(product.len() * alts.len());
                for p in &product {
                    for a in &alts {
                        let mut p2 = p.clone();
                        p2.binders.extend(a.binders.iter().cloned());
                        p2.conjuncts.extend(a.conjuncts.iter().cloned());
                        next.push(p2);
                    }
                }
                product = next;
            }
            Some(product)
        }
        // A binder around the action is crossed: each member is an instance.
        // The instantiation decides how many to cross; the rest are wrapped
        // back around the leaf there.
        Kera::Exists { var, set, body } => {
            let mut alts = alternatives(body)?;
            for a in &mut alts {
                a.binders.insert(0, (var.clone(), Arc::clone(set)));
            }
            Some(alts)
        }
        _ => Some(vec![Alt {
            binders: Vec::new(),
            conjuncts: vec![Arc::clone(term)],
        }]),
    }
}

/// Whether a term names `name` anywhere.
fn mentions_name(t: &KeraRef, name: &Name) -> bool {
    let mut seen: HashSet<*const Kera> = HashSet::default();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        if !seen.insert(Arc::as_ptr(x)) {
            continue;
        }
        if let Kera::Var(n) = x.as_ref()
            && n == name
        {
            return true;
        }
        stack.extend(x.as_ref().children());
    }
    false
}

/// Walks one instance's term and collects its footprint.
struct Analyzer<'a> {
    vars: &'a Arc<HashSet<Name>>,
    recursive: &'a HashMap<String, RecDef>,
    binding: &'a [(Name, Value)],
    fp: Footprint,
    /// Whether the term is in direct positive boolean position: reached
    /// from the action through conjunctions, disjunctions, the body of an
    /// existential or of a universal, and the branches of an `IF` – never
    /// under a negation, in the condition of an `IF`, or where a value is
    /// built. A membership there is a monotone read.
    direct: bool,
    /// Whether an assignment here determines its variable's successor: the
    /// action's own conjunctions, and the body of an existential. Under a
    /// negation, a disjunction, an `IF` or a universal it constrains the
    /// successor and leaves it free.
    assigning: bool,
    /// The variables an assignment in such a position determines.
    assigned: HashSet<Name>,
    /// Reads of a successor, resolved once the walk knows whether the
    /// action assigns the variable: `(variable, cell, under ENABLED)`.
    pending: Vec<(Name, Key, bool)>,
    /// The binders in scope, which shadow state variables of the same name.
    bound: Vec<Name>,
    /// The recursive definitions being expanded, which end a cycle.
    expanding: Vec<Name>,
    /// The recursive calls expanded so far.
    expansions: usize,
    depth: usize,
    /// Inside `ENABLED`: the successor is a shadow copy, and nothing of the
    /// state is written.
    shadow: usize,
}

impl<'a> Analyzer<'a> {
    fn run(
        term: &KeraRef,
        binding: &'a [(Name, Value)],
        vars: &'a Arc<HashSet<Name>>,
        recursive: &'a HashMap<String, RecDef>,
        ev: &mut Evaluator,
    ) -> Footprint {
        let mut this = Self {
            vars,
            recursive,
            binding,
            fp: Footprint::default(),
            direct: true,
            assigning: true,
            assigned: HashSet::default(),
            pending: Vec::new(),
            bound: Vec::new(),
            expanding: Vec::new(),
            expansions: 0,
            depth: 0,
            shadow: 0,
        };
        this.term(term, ev);
        // A read of a successor cell reads that cell when the action
        // assigns the variable – `rcvd'[self] # {}` beside `rcvd' = […]`
        // constrains the action's own choice. A successor the action never
        // assigns is free: any value at all, a whole write, and the read of
        // it a read of the whole variable.
        let pending = std::mem::take(&mut this.pending);
        for (v, key, shadowed) in pending {
            if this.assigned.contains(&v) {
                this.fp.read(key);
            } else {
                this.fp.read(Key::Whole(v.clone()));
                if !shadowed {
                    this.fp.write(Key::Whole(v));
                }
            }
        }
        this.fp
    }

    /// Walk `t` from the position `(direct, assigning)`.
    fn walk(&mut self, t: &KeraRef, ev: &mut Evaluator, direct: bool, assigning: bool) {
        nixie_base::stack_guard!();
        let (d, a) = (self.direct, self.assigning);
        self.direct = direct;
        self.assigning = assigning;
        self.term(t, ev);
        self.direct = d;
        self.assigning = a;
    }

    fn is_state(&self, n: &Name) -> bool {
        self.vars.contains(n) && !self.bound.iter().any(|b| b == n)
    }

    /// The value of an instance's binder.
    fn binder_value(&self, n: &Name) -> Option<Value> {
        self.binding
            .iter()
            .find(|(b, _)| b == n)
            .map(|(_, v)| v.clone())
    }

    fn read(&mut self, k: Key) {
        self.fp.read(k);
    }

    fn write(&mut self, k: Key) {
        if self.shadow == 0 {
            self.fp.write(k);
        }
    }

    /// The value of a term that reads no state variable, under the binding.
    fn ground(&self, t: &KeraRef, ev: &mut Evaluator) -> Option<Arc<Value>> {
        if mentions_var(t, self.vars.as_ref()) {
            return None;
        }
        let mut env: nixie_tla::Env = self
            .binding
            .iter()
            .map(|(n, v)| (n.clone(), v.clone()))
            .collect();
        let v = ev.eval_in(t, &mut env, None, self.vars).ok()?;
        Some(Arc::new(v))
    }

    /// The key of an index term: its value when it reads no state, else the
    /// whole variable.
    fn index_key(&self, var: &Name, index: &KeraRef, ev: &mut Evaluator) -> Key {
        self.ground(index, ev)
            .map_or_else(|| Key::Whole(var.clone()), |v| Key::Cell(var.clone(), v))
    }

    /// The cells an update of `var` by `set` writes: `set`'s members when
    /// they are known and few, else the whole variable. An addition is kept
    /// apart from a removal: a membership read survives the one.
    fn cells(&mut self, var: &Name, set: &KeraRef, ev: &mut Evaluator, add: bool) {
        let whole = Key::Whole(var.clone());

        let members: Option<Vec<Value>> = match set.as_ref() {
            Kera::Var(n) => self.binder_value(n).map(|v| vec![v]),
            _ => match self.ground(set, ev) {
                Some(v) => match v.as_ref() {
                    Value::Set(m) if m.len() <= MAX_CELLS => Some(m.iter().cloned().collect()),
                    _ => None,
                },
                None => None,
            },
        };
        match members {
            // An empty set changes nothing.
            Some(m) if m.is_empty() => {}
            Some(m) => {
                for v in m {
                    let key = Key::Cell(var.clone(), Arc::new(v));
                    if add {
                        self.fp.add(key);
                    } else {
                        self.write(key);
                    }
                }
            }
            None => self.write(whole),
        }
    }

    fn bind<R>(&mut self, name: &Name, f: impl FnOnce(&mut Self) -> R) -> R {
        self.bound.push(name.clone());
        let out = f(self);
        self.bound.pop();
        out
    }

    fn term(&mut self, t: &KeraRef, ev: &mut Evaluator) {
        nixie_base::stack_guard!();
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.fp.unknown = true;
            self.depth -= 1;
            return;
        }
        self.step(t, ev);
        self.depth -= 1;
    }

    fn step(&mut self, t: &KeraRef, ev: &mut Evaluator) {
        nixie_base::stack_guard!();
        match t.as_ref() {
            Kera::Var(n) => {
                if self.is_state(n) {
                    self.read(Key::Whole(n.clone()));
                }
            }
            // A read of the successor: resolved when the walk is done, once
            // it is known whether the action assigns the variable.
            Kera::Prime(inner) => {
                // `x'[i]`: the cell of the successor, by its index where the
                // index is a value. What the index reads is read.
                let cell = match inner.as_ref() {
                    Kera::FunApp(f, i) => match f.as_ref() {
                        Kera::Var(n) if self.is_state(n) => {
                            Some((n.clone(), self.index_key(n, i, ev), i.clone()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                match cell {
                    Some((n, key, index)) => {
                        self.pending.push((n.clone(), key, self.shadow > 0));
                        self.walk(&index, ev, false, false);
                    }
                    // Any other successor value is computed from the whole
                    // variable it is assigned from: `x'` itself, `x' \cup
                    // e`, `[x EXCEPT …]`.
                    None => {
                        for v in vars_in(inner, &self.bound, self.vars.as_ref()) {
                            self.pending
                                .push((v.clone(), Key::Whole(v), self.shadow > 0));
                        }
                    }
                }
            }
            Kera::Eq(l, r) => {
                if !self.update(l, r, ev) && !self.update(r, l, ev) {
                    self.walk(l, ev, false, false);
                    self.walk(r, ev, false, false);
                }
            }
            Kera::In(x, s) => {
                // `x' \in S`: the whole variable, by a choice.
                if let Kera::Prime(inner) = x.as_ref() {
                    for v in vars_in(inner, &self.bound, self.vars.as_ref()) {
                        self.write(Key::Whole(v.clone()));
                        if self.assigning {
                            self.assigned.insert(v);
                        }
                    }
                    self.walk(s, ev, false, false);
                } else if let Kera::Var(n) = s.as_ref()
                    && self.is_state(n)
                {
                    // A membership test of a set-valued variable. An element
                    // the term can value reads one cell: whether the element
                    // is in it, and nothing else. One it cannot – a bound
                    // choice – reads the whole set, unless it stands in
                    // direct positive position: there what it reads is only
                    // that the set holds its members, which no addition
                    // undoes, a monotone read.
                    match self.ground(x, ev) {
                        Some(v) => self.read(Key::Cell(n.clone(), v)),
                        None if self.direct => self.fp.mono(n),
                        None => self.read(Key::Whole(n.clone())),
                    }
                    self.walk(x, ev, false, false);
                } else {
                    self.walk(x, ev, false, false);
                    self.walk(s, ev, false, false);
                }
            }
            Kera::FunApp(f, i) => {
                // An application reads one cell; the index reads what it
                // reads. `x'[i]` lowers as the application of `x'`: a read
                // of the successor's cell, resolved like any other.
                let (key, succ) = match f.as_ref() {
                    Kera::Var(n) if self.is_state(n) => (Some(self.index_key(n, i, ev)), false),
                    Kera::Prime(g) => match g.as_ref() {
                        Kera::Var(n) if self.is_state(n) => (Some(self.index_key(n, i, ev)), true),
                        _ => (None, false),
                    },
                    _ => (None, false),
                };
                match (key, succ) {
                    (Some(key), false) => self.read(key),
                    (Some(key), true) => self.pending.push((key.on_name(), key, self.shadow > 0)),
                    (None, _) => self.walk(f, ev, false, false),
                }
                self.walk(i, ev, false, false);
            }
            Kera::Not(x) => self.walk(x, ev, false, false),
            Kera::And(xs) => {
                for c in xs {
                    self.term(c, ev);
                }
            }
            Kera::Or(xs) => {
                // Each disjunct leaves the other's variables free.
                let d = self.direct;
                for c in xs {
                    self.walk(c, ev, d, false);
                }
            }
            Kera::Ite(c, a, b) => {
                self.walk(c, ev, false, false);
                let d = self.direct;
                self.walk(a, ev, d, false);
                self.walk(b, ev, d, false);
            }
            // A call of a recursive operator reads what its body reads under
            // its arguments.
            Kera::RecCall { name, args } => {
                for a in args {
                    self.walk(a, ev, false, false);
                }
                let Some(def) = self.recursive.get(name.as_str()) else {
                    self.fp.unknown = true;
                    return;
                };
                if self.expanding.iter().any(|n| n == name) {
                    return;
                }
                if self.expansions >= MAX_EXPANSIONS || def.params.len() != args.len() {
                    self.fp.unknown = true;
                    return;
                }
                let map: std::collections::HashMap<Name, KeraRef> = def
                    .params
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                let body = nixie_tla::lower::pin_unprimed(&def.body, &map);
                self.expansions += 1;
                self.expanding.push(name.clone());
                let d = self.direct;
                self.walk(&body, ev, d, false);
                self.expanding.pop();
            }
            Kera::Opaque(..) => self.fp.unknown = true,
            Kera::Enabled(a) => {
                self.shadow += 1;
                self.walk(a, ev, false, false);
                self.shadow -= 1;
            }
            // A universal's body is a conjunction and keeps its position;
            // its bound set grows the conjunction, so a read there is never
            // monotone.
            Kera::Forall { var, set, body } => {
                self.walk(set, ev, false, false);
                let d = self.direct;
                self.bind(var, |s| s.walk(body, ev, d, false));
            }
            // An existential's body is the action's own choice: it keeps
            // the position, and an assignment in it determines the
            // successor.
            Kera::Exists { var, set, body } => {
                self.walk(set, ev, false, false);
                let (d, a) = (self.direct, self.assigning);
                self.bind(var, |s| s.walk(body, ev, d, a));
            }
            Kera::Choose { var, set, body } => {
                self.walk(set, ev, false, false);
                self.bind(var, |s| s.walk(body, ev, false, false));
            }
            Kera::Map {
                var,
                set,
                expr: body,
            }
            | Kera::FunDef { var, set, body } => {
                self.walk(set, ev, false, false);
                self.bind(var, |s| s.walk(body, ev, false, false));
            }
            Kera::RecFun(f) => {
                self.walk(&f.set, ev, false, false);
                self.bind(&f.var, |s| s.walk(&f.body, ev, false, false));
            }
            Kera::Filter { var, set, pred } => {
                self.walk(set, ev, false, false);
                self.bind(var, |s| s.walk(pred, ev, false, false));
            }
            Kera::ChooseUnbounded { var, body } => {
                self.bind(var, |s| s.walk(body, ev, false, false))
            }
            // A `LET`'s value may be read wherever its name is used, as a
            // value; its body is where it is used.
            Kera::Let { var, value, body } => {
                self.walk(value, ev, false, false);
                let (d, a) = (self.direct, self.assigning);
                self.bind(var, |s| s.walk(body, ev, d, a));
            }
            Kera::Fold(it) => {
                let nixie_tla::kera::Fold {
                    acc,
                    elem,
                    base,
                    collection,
                    body,
                    ..
                } = &**it;
                self.walk(base, ev, false, false);
                self.walk(collection, ev, false, false);
                self.bound.push(acc.clone());
                self.bound.push(elem.clone());
                self.walk(body, ev, false, false);
                self.bound.pop();
                self.bound.pop();
            }
            other => {
                for c in other.children() {
                    self.walk(c, ev, false, false);
                }
            }
        }
    }

    /// `target = rhs` as an assignment, when `target` is a successor
    /// variable or a tuple of them. `true` when it was, and nothing more of
    /// the two terms is to be read. In a position that assigns – the
    /// action's own conjunction, an existential's body – it determines the
    /// variable's successor; elsewhere it only constrains a free one.
    fn update(&mut self, target: &KeraRef, rhs: &KeraRef, ev: &mut Evaluator) -> bool {
        nixie_base::stack_guard!(false);
        let Kera::Prime(inner) = target.as_ref() else {
            return false;
        };
        match inner.as_ref() {
            Kera::Var(n) if self.is_state(n) => {
                let var = n.clone();
                let same = |t: &KeraRef| matches!(t.as_ref(), Kera::Var(m) if m == n);
                if same(rhs) {
                    // `UNCHANGED`: no read and no write. Under a negation –
                    // `~(x' = x)` – the successor is any other value: a
                    // whole write.
                    if self.assigning {
                        self.assigned.insert(n.clone());
                    } else {
                        self.write(Key::Whole(n.clone()));
                    }
                    return true;
                }
                if self.assigning {
                    self.assigned.insert(n.clone());
                }
                match rhs.as_ref() {
                    Kera::Except { fun, index, value } if same(fun) => {
                        let key = self.index_key(&var, index, ev);
                        self.write(key);
                        self.walk(index, ev, false, false);
                        self.walk(value, ev, false, false);
                    }
                    Kera::SetBin(SetOp::Union, a, s) | Kera::SetBin(SetOp::Union, s, a)
                        if same(a) =>
                    {
                        self.cells(&var, s, ev, true);
                        self.walk(s, ev, false, false);
                    }
                    Kera::SetBin(SetOp::Difference, a, s) if same(a) => {
                        self.cells(&var, s, ev, false);
                        self.walk(s, ev, false, false);
                    }
                    _ => {
                        self.write(Key::Whole(n.clone()));
                        self.walk(rhs, ev, false, false);
                    }
                }
                true
            }
            Kera::Tuple(xs) => {
                let vars: Vec<&Name> = xs
                    .iter()
                    .filter_map(|x| match x.as_ref() {
                        Kera::Var(n) => Some(n),
                        _ => None,
                    })
                    .collect();
                if vars.len() != xs.len() || vars.iter().any(|n| !self.is_state(n)) {
                    return false;
                }
                let unchanged = matches!(rhs.as_ref(), Kera::Tuple(ys)
                if ys.len() == xs.len()
                    && ys.iter().zip(xs.iter()).all(|(y, x)| {
                        matches!((y.as_ref(), x.as_ref()), (Kera::Var(a), Kera::Var(b)) if a == b)
                    }));
                if unchanged {
                    if self.assigning {
                        for n in vars.iter().copied() {
                            self.assigned.insert((*n).clone());
                        }
                    } else {
                        for n in vars.iter().copied() {
                            self.write(Key::Whole((*n).clone()));
                        }
                    }
                    return true;
                }
                for n in &vars {
                    if self.assigning {
                        self.assigned.insert((*n).clone());
                    }
                    self.write(Key::Whole((*n).clone()));
                }
                self.walk(rhs, ev, false, false);
                true
            }
            _ => false,
        }
    }
}

/// Whether a term names any of `vars`, anywhere and under any binder.
fn mentions_var(t: &KeraRef, vars: &HashSet<Name>) -> bool {
    let mut seen: HashSet<*const Kera> = HashSet::default();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        if !seen.insert(Arc::as_ptr(x)) {
            continue;
        }
        if let Kera::Var(n) = x.as_ref()
            && vars.contains(n)
        {
            return true;
        }
        stack.extend(x.as_ref().children());
    }
    false
}

/// The state variables a term names, outside the shadowed ones.
fn vars_in(t: &KeraRef, shadowed: &[Name], vars: &HashSet<Name>) -> Vec<Name> {
    let mut seen: HashSet<*const Kera> = HashSet::default();
    let mut out: Vec<Name> = Vec::new();
    let mut stack = vec![t];
    while let Some(x) = stack.pop() {
        if !seen.insert(Arc::as_ptr(x)) {
            continue;
        }
        if let Kera::Var(n) = x.as_ref()
            && vars.contains(n)
            && !shadowed.iter().any(|s| s == n)
            && !out.contains(n)
        {
            out.push(n.clone());
        }
        stack.extend(x.as_ref().children());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{Actions, Key};

    use nixie_tla::KeraRef;
    use std::sync::Arc;

    /// The actions of a `Next` over the state variables `vars`, as
    /// `Spec::prepare` lowers it: recursive operators called, `ENABLED` and
    /// `LET`s kept. `defs` are the definitions before it.
    fn table(defs: &str, next: &str, vars: &[&str]) -> Actions {
        build(defs, next, vars).expect("a table")
    }

    fn build(defs: &str, next: &str, vars: &[&str]) -> Option<Actions> {
        let src = format!(
            "---- MODULE T ----\nCONSTANT Unknown(_)\nVARIABLE {}\nn1 == 1\nn2 == 2\n{defs}\nNext == {next}\n====\n",
            vars.join(", "),
        );
        let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
        let mut low = nixie_tla::Lowerer::new()
            .with_recursive_calls()
            .with_enabled()
            .with_let_bindings();
        low.add_module(&parsed.module);
        let term: KeraRef = low.lower_named(&parsed.module, "Next").expect("lowers");
        let vars: Arc<nixie_tla::Set<nixie_tla::Name>> =
            Arc::new(vars.iter().map(|v| nixie_tla::Name::from(*v)).collect());
        let recursive = Arc::new(
            low.recursive_definitions()
                .expect("defs")
                .into_iter()
                .collect(),
        );
        Actions::build(&term, &term, &vars, &recursive)
    }

    fn shown(fp: &[Key]) -> Vec<String> {
        let mut out: Vec<String> = fp
            .iter()
            .map(|k| match k {
                Key::Whole(v) => v.to_string(),
                Key::Cell(v, x) => match x.as_ref() {
                    nixie_tla::Value::Int(i) => format!("{v}[{i}]"),
                    nixie_tla::Value::Str(s) => format!("{v}[\"{s}\"]"),
                    other => format!("{v}[{other:?}]"),
                },
            })
            .collect();
        out.sort();
        out
    }

    #[test]
    fn process_actions_are_instantiated_and_independent_across_processes() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} :
                \/ pc[self] = "a" /\ pc' = [pc EXCEPT ![self] = "b"] /\ x' = [x EXCEPT ![self] = 0]
                \/ pc[self] = "b" /\ pc' = pc /\ x' = [x EXCEPT ![self] = x[self] + 1]"#,
            &["pc", "x"],
        );
        assert_eq!(a.len(), 4, "two leaves under two processes");
        assert_eq!(a.leaves, 2);
        // Action i is leaf i / 2 under process i % 2.
        for i in 0..4 {
            for j in 0..4 {
                if i != j {
                    assert_eq!(a.independent(i, j), i % 2 != j % 2, "{i} vs {j}");
                    assert_eq!(a.same_group(i, j), i % 2 == j % 2, "{i} vs {j}");
                }
            }
        }
        assert_eq!(shown(a.reads(0)), vec!["pc[1]"]);
        assert_eq!(shown(a.writes(0)), vec!["pc[1]", "x[1]"]);
    }

    #[test]
    fn a_shared_variable_written_whole_is_a_dependence() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : pc[self] = "a" /\ pc' = [pc EXCEPT ![self] = "b"] /\ n' = n + 1"#,
            &["pc", "n"],
        );
        assert!(!a.independent(0, 1), "both write n");
        assert_eq!(shown(a.writes(0)), vec!["n", "pc[1]"]);
    }

    #[test]
    fn a_set_union_writes_the_added_members_only() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : sent' = sent \cup {self} /\ pc' = pc"#,
            &["pc", "sent"],
        );
        assert!(a.independent(0, 1));
        assert_eq!(shown(a.reads(0)), Vec::<String>::new());
        assert_eq!(shown(a.writes(0)), vec!["sent[1]"]);
    }

    #[test]
    fn a_membership_read_is_one_cell() {
        let a = table(
            "",
            r"\E self \in {n1, n2} : self \notin sent /\ sent' = sent \cup {self}",
            &["sent"],
        );
        // Each reads its own cell and writes it; the other's is untouched.
        assert!(a.independent(0, 1));
        assert_eq!(shown(a.reads(0)), vec!["sent[1]"]);
        assert_eq!(shown(a.writes(0)), vec!["sent[1]"]);
    }

    #[test]
    fn a_membership_read_of_another_actions_cell_is_a_dependence() {
        let a = table(
            "",
            r"\E self \in {n1, n2} : n1 \notin sent /\ sent' = sent \cup {self}",
            &["sent"],
        );
        // Both read the cell `n1`, and the first writes it.
        assert!(!a.independent(0, 1));
    }

    #[test]
    fn a_membership_in_a_set_the_term_cannot_value_is_the_whole_variable() {
        let a = table(
            "",
            r"\E self \in {n1, n2} : self \notin (sent \cup {n1}) /\ pc' = [pc EXCEPT ![self] = 1]",
            &["pc", "sent"],
        );
        assert_eq!(shown(a.reads(0)), vec!["sent"]);
    }

    /// A process receives – a set `m` chosen under one reading of `sent`,
    /// given by `read` – against a process that writes `sent` by `rhs`. The
    /// choice set is too large for `m` to be instantiated: it stays a bound
    /// choice inside the action.
    fn receive_against_a_write(read: &str, rhs: &str) -> Actions {
        table(
            "",
            &format!(
                r#"\E self \in {{n1, n2}} :
                    \/ \E m \in SUBSET (1..10) : ({read}) /\ rcvd' = [rcvd EXCEPT ![self] = m] /\ sent' = sent
                    \/ sent' = {rhs} /\ rcvd' = rcvd"#
            ),
            &["sent", "rcvd"],
        )
    }

    #[test]
    fn a_subset_choice_survives_the_unions_of_other_processes() {
        // `m \subseteq sent` lowers to `\A v \in m : v \in sent`.
        let a = receive_against_a_write(r"m \subseteq sent", r"sent \cup {self}");
        assert_eq!(a.len(), 4);
        // The receive writes a cell of `rcvd` and the union adds a cell of
        // `sent`: every pair is independent, within a process too.
        for i in 0..4 {
            for j in 0..4 {
                if i != j {
                    assert!(a.independent(i, j), "{i} vs {j}");
                }
            }
        }
        // The receive reads no cell of `sent` by name: only that it holds
        // `m`, which the other process's addition keeps true.
        assert_eq!(shown(a.reads(0)), Vec::<String>::new());
        assert_eq!(a.monotone(0), vec!["sent"]);
        assert!(
            a.monotone(2).is_empty(),
            "the union reads nothing of `sent`"
        );
    }

    #[test]
    fn a_removal_breaks_a_subset_choice() {
        // `sent' = sent \ {self}` can take a member of `m` away.
        let a = receive_against_a_write(r"m \subseteq sent", r"sent \ {self}");
        assert!(!a.independent(0, 2));
        assert_eq!(a.monotone(0), vec!["sent"], "still a monotone read");
        assert_eq!(
            shown(a.writes(2)),
            vec!["sent[1]"],
            "and a removal, not an addition"
        );
    }

    #[test]
    fn the_same_subset_in_a_negation_is_a_whole_read() {
        // `~(m \subseteq sent)`: an addition can make it false.
        let a = receive_against_a_write(r"~(m \subseteq sent)", r"sent \cup {self}");
        assert!(!a.independent(0, 2));
        assert_eq!(shown(a.reads(0)), vec!["sent"]);
        assert!(a.monotone(0).is_empty());
    }

    #[test]
    fn a_subset_in_the_condition_of_an_if_is_a_whole_read() {
        // `c => a \/ b` is read both ways: the subset stands in a condition.
        let a = receive_against_a_write(r"(m \subseteq sent) => m # {}", r"sent \cup {self}");
        assert!(!a.independent(0, 2));
        assert_eq!(shown(a.reads(0)), vec!["sent"]);
    }

    #[test]
    fn a_membership_kept_as_a_value_is_a_whole_read() {
        // The truth of the subset is written into the state: an addition
        // changes the successor.
        let a = table(
            "",
            r#"\E self \in {n1, n2} :
                \/ \E m \in SUBSET (1..10) : pc' = [pc EXCEPT ![self] = (m \subseteq sent)] /\ sent' = sent
                \/ sent' = sent \cup {self} /\ pc' = pc"#,
            &["pc", "sent"],
        );
        assert!(!a.independent(0, 2));
        assert_eq!(shown(a.reads(0)), vec!["sent"]);
    }

    #[test]
    fn ranging_over_the_set_is_a_whole_read() {
        // `\A v \in sent : P(v)`: an addition adds an obligation.
        let a = table(
            "",
            r#"\E self \in {n1, n2} :
                \/ (\A v \in sent : v # self) /\ pc' = [pc EXCEPT ![self] = 1] /\ sent' = sent
                \/ sent' = sent \cup {self} /\ pc' = pc"#,
            &["pc", "sent"],
        );
        assert!(!a.independent(0, 2));
        assert_eq!(shown(a.reads(0)), vec!["sent"]);
    }

    #[test]
    fn an_if_on_a_subset_splits_into_a_half_that_survives_and_a_half_that_does_not() {
        // `IF m \subseteq sent THEN pc[self] := 1 ELSE pc[self] := 2` is two
        // leaves: `m \subseteq sent /\ …` and `~(m \subseteq sent) /\ …`. An
        // addition keeps the first enabled and can end the second.
        let a = table(
            "",
            r#"\E self \in {n1, n2} :
                \/ \E m \in SUBSET (1..10) : (IF m \subseteq sent THEN pc' = [pc EXCEPT ![self] = 1] ELSE pc' = [pc EXCEPT ![self] = 2]) /\ sent' = sent
                \/ sent' = sent \cup {self} /\ pc' = pc"#,
            &["pc", "sent"],
        );
        assert_eq!(a.len(), 6);
        assert_eq!(a.monotone(0), vec!["sent"], "the positive half");
        assert!(a.independent(0, 4), "the positive half survives the union");
        assert_eq!(shown(a.reads(2)), vec!["sent"], "the negative half");
        assert!(!a.independent(2, 4), "the negative half is bound to it");
    }

    #[test]
    fn a_read_of_a_successor_cell_reads_that_cell() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : pc' = [pc EXCEPT ![self] = "b"] /\ pc'[self] = "b" /\ sent' = sent \cup {self}"#,
            &["pc", "sent"],
        );
        // `pc'[self]` constrains the action's own choice of its own cell:
        // `rcvd'[self] # {}` beside `rcvd' = [rcvd EXCEPT ![self] = …]`. Each
        // action reads the cell it writes, and the other's is untouched.
        for i in 1..=2 {
            assert_eq!(shown(a.reads(i - 1)), vec![format!("pc[{i}]")]);
            assert_eq!(
                shown(a.writes(i - 1)),
                vec![format!("pc[{i}]"), format!("sent[{i}]")]
            );
        }
        assert!(a.independent(0, 1));
    }

    #[test]
    fn a_read_of_another_actions_successor_cell_is_a_dependence() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : pc' = [pc EXCEPT ![self] = "b"] /\ pc'[n1] = "b""#,
            &["pc"],
        );
        // The second reads the cell the first writes.
        assert!(!a.independent(0, 1));
        assert_eq!(shown(a.reads(1)), vec!["pc[1]"]);
    }

    #[test]
    fn a_successor_read_where_nothing_assigns_it_leaves_it_free() {
        // `pc'[n1] = "b"` alone does not assign `pc'`: every other location
        // takes any value, which is a whole write.
        let a = table("", r#"pc'[n1] = "b" /\ x' = x"#, &["pc", "x"]);
        assert_eq!(shown(a.writes(0)), vec!["pc"]);
        assert_eq!(shown(a.reads(0)), vec!["pc"]);
    }

    #[test]
    fn a_negated_unchanged_is_a_whole_write() {
        // `~(x' = x)`: the successor is any other value.
        let a = table("", r#"~(x' = x) /\ pc' = pc"#, &["pc", "x"]);
        assert_eq!(shown(a.writes(0)), vec!["x"]);
        assert_eq!(shown(a.reads(0)), Vec::<String>::new());
    }

    #[test]
    fn a_guard_on_another_process_makes_the_pair_dependent() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : \A q \in {n1, n2} : pc[q] # "cs" /\ pc' = [pc EXCEPT ![self] = "b"]"#,
            &["pc"],
        );
        assert!(!a.independent(0, 1), "each reads the cell the other writes");
    }

    #[test]
    fn a_recursive_operators_reads_are_the_actions_reads() {
        let a = table(
            r#"RECURSIVE IsLast(_)
IsLast(p) == \A q \in {n1, n2} : q = p \/ pc[q] = "done""#,
            r#"\E self \in {n1, n2} : IsLast(self) /\ pc' = [pc EXCEPT ![self] = "b"] /\ sent' = sent \cup {self}"#,
            &["pc", "sent"],
        );
        assert_eq!(a.len(), 2);
        assert!(!a.independent(0, 1), "IsLast reads the whole pc");
    }

    #[test]
    fn an_opaque_operator_is_the_whole_state() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : Unknown(self) /\ pc' = [pc EXCEPT ![self] = "b"]"#,
            &["pc"],
        );
        assert_eq!(a.len(), 2);
        assert!(!a.reducible(), "nothing is independent of an opaque read");
    }

    #[test]
    fn a_state_dependent_choice_stays_inside_the_action() {
        let a = table(
            "",
            r"\E self \in {n1, n2} : \E m \in sent : pc' = [pc EXCEPT ![self] = m]",
            &["pc", "sent"],
        );
        assert_eq!(
            a.len(),
            2,
            "one leaf, two processes; the choice of m is the action's own"
        );
        assert_eq!(a.leaves, 1);
        // The cell is the index, whatever value m takes.
        assert!(a.independent(0, 1));
    }

    #[test]
    fn nested_binders_are_all_instantiated_under_their_predecessors() {
        let a = table(
            r"Nbrs(n) == {m \in {n1, n2} : m # n}",
            r"\E n \in {n1, n2} : \E m \in Nbrs(n) : dist' = [dist EXCEPT ![n] = dist[m]] /\ mom' = [mom EXCEPT ![n] = m]",
            &["dist", "mom"],
        );
        assert_eq!(a.len(), 2, "n1 → n2 and n2 → n1");
        assert_eq!(a.leaves, 1);
        assert!(!a.same_group(0, 1));
        // Each reads the cell the other writes: `dist[m]`.
        assert!(!a.independent(0, 1));
        assert_eq!(shown(a.reads(0)), vec!["dist[2]"]);
        assert_eq!(shown(a.writes(0)), vec!["dist[1]", "mom[1]"]);
    }

    #[test]
    fn a_nested_binder_without_a_read_of_the_other_cell_is_independent() {
        let a = table(
            r"Nbrs(n) == {m \in {n1, n2} : m # n}",
            r"\E n \in {n1, n2} : \E m \in Nbrs(n) : mom' = [mom EXCEPT ![n] = m] /\ dist' = [dist EXCEPT ![n] = 1]",
            &["dist", "mom"],
        );
        assert_eq!(a.len(), 2);
        assert!(a.independent(0, 1));
    }

    #[test]
    fn an_if_on_an_unassigned_variable_splits_into_two_leaves() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : IF pc[self] = "a" THEN x' = [x EXCEPT ![self] = 1] ELSE x' = x"#,
            &["pc", "x"],
        );
        assert_eq!(a.leaves, 2);
        assert_eq!(a.len(), 4);
    }

    #[test]
    fn enabled_reads_what_the_action_reads_and_writes_nothing() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : pc[self] = "a" /\ ENABLED (pc' = [pc EXCEPT ![self] = "b"]) /\ x' = [x EXCEPT ![self] = x[self] + 1]"#,
            &["pc", "x"],
        );
        assert!(a.independent(0, 1));
        assert_eq!(shown(a.writes(0)), vec!["x[1]"]);
    }

    #[test]
    fn a_binder_past_the_instance_cap_is_wrapped_back_around_the_leaf() {
        // Two processes times 300 members is past the cap of 512, so `m`
        // stays inside the action and only `self` is crossed.
        let a = table(
            "Big == 1..300",
            r"\E self \in {n1, n2} : \E m \in Big : pc' = [pc EXCEPT ![self] = m]",
            &["pc"],
        );
        assert_eq!(a.len(), 2, "self crossed, m kept inside");
        assert!(
            a.independent(0, 1),
            "the cell is the index; the value is m's"
        );
    }

    #[test]
    fn a_leaf_with_no_successor_variable_leaves_no_table() {
        assert!(build("", r#"\E self \in {n1, n2} : pc[self] = "a""#, &["pc"]).is_none());
    }

    #[test]
    fn a_bound_set_that_reads_the_state_is_not_crossed() {
        let a = build("", r"\E self \in pc : x' = x + 1", &["pc", "x"]).expect("a table");
        assert_eq!(a.len(), 1, "the binder stays inside: one action");
        assert!(!a.reducible());
    }

    /// What a checked predicate reads, by [`reads_of`]: the names of the
    /// state variables, sorted, or `None` where the analysis cannot read it.
    fn predicate_reads(defs: &str, name: &str, vars: &[&str]) -> Option<Vec<String>> {
        let src = format!(
            "---- MODULE T ----\nCONSTANT Unknown(_)\nVARIABLE {}\nn1 == 1\nn2 == 2\n{defs}\n====\n",
            vars.join(", ")
        );
        let parsed = nixie_tla_syntax::parse_file(&src).expect("parses");
        let mut low = nixie_tla::Lowerer::new()
            .with_recursive_calls()
            .with_enabled()
            .with_let_bindings();
        low.add_module(&parsed.module);
        let term: KeraRef = low.lower_named(&parsed.module, name).expect("lowers");
        let vars: Arc<nixie_tla::Set<nixie_tla::Name>> =
            Arc::new(vars.iter().map(|v| nixie_tla::Name::from(*v)).collect());
        let recursive = Arc::new(
            low.recursive_definitions()
                .expect("defs")
                .into_iter()
                .collect(),
        );
        let mut read: Vec<String> = super::reads_of(&term, &vars, &recursive)?
            .into_iter()
            .map(|n| n.to_string())
            .collect();
        read.sort();
        Some(read)
    }

    /// Both states of a step are read: `x' = e` is no write of a predicate's,
    /// and `UNCHANGED x` not nothing.
    #[test]
    fn a_step_conjunct_reads_what_it_primes() {
        let all = ["a", "b", "s"];
        for def in [
            "s = n1 => a' = n2",
            "s = n1 => a' # n2",
            "s = n1 => a' \\in {n1, n2}",
            "s = n1 => UNCHANGED a",
        ] {
            assert_eq!(
                predicate_reads(&format!("Act == {def}"), "Act", &all),
                Some(vec!["a".to_string(), "s".to_string()]),
                "{def}"
            );
        }
    }

    #[test]
    fn a_checked_predicate_reads_a_set_it_ranges_over_and_a_set_it_is_a_subset_of() {
        // The shapes of the corpus: `\A t \in died : t \in told`, and the
        // subset it is written as. Both `died` and `told` are read: the
        // predicate's truth changes with a removal from `told`, which the
        // monotone reading of an action's footprint does not see, and a
        // verdict kept by what the predicate reads must see.
        assert_eq!(
            predicate_reads(
                "Inv == \\A t \\in died : t \\in told",
                "Inv",
                &["died", "told", "other"]
            ),
            Some(vec!["died".into(), "told".into()])
        );
        assert_eq!(
            predicate_reads(
                "Inv == died \\subseteq told",
                "Inv",
                &["died", "told", "other"]
            ),
            Some(vec!["died".into(), "told".into()])
        );
        // Over a constant set: the set alone.
        assert_eq!(
            predicate_reads(
                "Inv == \\A t \\in {n1, n2} : t \\in told",
                "Inv",
                &["died", "told", "other"]
            ),
            Some(vec!["told".into()])
        );
        // A membership of a value the analysis can name reads that variable
        // too, and nothing else.
        assert_eq!(
            predicate_reads("Inv == n1 \\in told", "Inv", &["died", "told", "other"]),
            Some(vec!["told".into()])
        );
        // An operator the analysis cannot see into reads everything.
        assert_eq!(
            predicate_reads("Inv == Unknown(1)", "Inv", &["died", "told", "other"]),
            None
        );
    }

    #[test]
    fn a_top_level_let_is_one_action() {
        let a = table(
            "",
            r#"LET f == {1} IN \E self \in f : x' = x + self"#,
            &["x"],
        );
        assert_eq!(a.len(), 1);
    }

    #[test]
    fn unchanged_leaves_no_read_and_no_write() {
        let a = table(
            "",
            r#"x' = x /\ y' = y + 1 /\ <<x, y>>' = <<x, y>> /\ y' > 0"#,
            &["x", "y"],
        );
        assert_eq!(a.len(), 1);
        assert_eq!(shown(a.reads(0)), vec!["y"]);
        assert_eq!(shown(a.writes(0)), vec!["y"]);
    }

    #[test]
    fn a_function_update_at_a_state_index_is_the_whole_variable() {
        let a = table(
            "",
            r#"\E self \in {n1, n2} : pc' = [pc EXCEPT ![pc[self]] = self] /\ x' = x"#,
            &["pc", "x"],
        );
        assert!(!a.independent(0, 1));
        assert_eq!(shown(a.writes(0)), vec!["pc"]);
    }
}
