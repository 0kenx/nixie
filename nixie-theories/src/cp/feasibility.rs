use super::*;
use core::cell::{OnceCell, RefCell};
use std::rc::Rc;

type Bounds<'a> = Option<(&'a BigInt, &'a BigInt)>;

// One immutable callback snapshot. Both cache levels are lazy: callbacks with
// no active cumulative task, and non-cumulative globals, allocate nothing here.
// The borrowed domains cannot change while their extrema are retained. Trials
// bypass these cells, and the entire object is dropped at the callback boundary.
pub(super) struct Feasibility<'a> {
    domains: &'a [Vec<BigInt>],
    bounds: OnceCell<Vec<OnceCell<Bounds<'a>>>>,
    // The table supports of the snapshot, per table statement (keyed by its
    // data's address, stable for the callback), built at the first candidate
    // the statement is asked about and read by every later one.  Interior-
    // mutable because the per-candidate checks take `&self`.
    table_supports: RefCell<FxHashMap<*const TableData, Rc<TableSupport>>>,
    // The regular supports of the snapshot, per regular constraint (keyed
    // by the constraint's address, stable for the callback).
    regular_supports: RefCell<FxHashMap<*const Constraint, Rc<RegularSupport>>>,
}

/// Which symbols of each position of one regular constraint with distinct
/// positions some accepting run through the snapshot's domains takes.
///
/// Built once per callback from two layers: `F[i]`, the states a prefix over
/// the snapshot domains of positions `0..i` can reach, and `B[i]`, the
/// states from which a suffix over the snapshot domains of positions `i..`
/// reaches an accepting state.  A symbol `a` of position `i` is supported
/// exactly when some transition `(q, a, r)` has `q ∈ F[i]` and `r ∈ B[i+1]`
/// – and since neither layer reads position `i`'s own domain, that is the
/// answer for EVERY symbol the candidate loop may pin there, including one
/// whose indicator the snapshot no longer lists because another value is
/// fixed (the loop asks and excludes it on the fixed premise).  It is what
/// the per-candidate check computed when it pinned position `i` to the
/// value and re-walked the automaton over clones of every domain.  The
/// equivalence needs distinct positions: with a repeated one, pinning a
/// candidate restricts every occurrence, so the caller keeps the walk.
struct RegularSupport {
    /// Per position, the symbols some accepting run reads there.
    supported: Vec<FxHashSet<BigInt>>,
}

/// Which values of each variable of one table statement some row compatible
/// with the snapshot's domains of the OTHER variables takes: a candidate
/// pinning `x` to `v` keeps a row compatible exactly when every column of
/// `x` reads `v` and every other column's value is in its variable's
/// snapshot domain.  Keyed by variable (not by column) and holding the
/// values themselves (not indices into a domain), so the answer is exact
/// for every value the candidate loop may pin – including one whose
/// indicator the snapshot no longer lists because another value of the
/// variable is fixed, which the loop asks about and excludes on the fixed
/// premise.
///
/// The per-candidate check used to clone every domain, pin the candidate's
/// variable to one value and rescan the rows for a compatible tuple – for
/// `2n` candidates over a diagonal table of `n` rows, `2(1 + … + n)` row
/// visits where one pass over the rows answers every candidate.  Row order
/// is not kept: the support is a set of values, and the explanations and
/// the certificate read the statement's own rows.
struct TableSupport {
    /// The statement's variables, in column order, without repeats.
    variables: Vec<CpVar>,
    /// Per entry of `variables`, the values some compatible row reads on it.
    supported: Vec<FxHashSet<BigInt>>,
}

impl<'a> Feasibility<'a> {
    pub(super) fn new(domains: &'a [Vec<BigInt>]) -> Self {
        Self {
            domains,
            bounds: OnceCell::new(),
            table_supports: RefCell::new(FxHashMap::default()),
            regular_supports: RefCell::new(FxHashMap::default()),
        }
    }

    /// The regular supports of a constraint with distinct positions, for
    /// this snapshot; `None` when a position's variable has no domain here.
    fn regular_support(
        &self,
        vars: &[CpVar],
        initial: usize,
        accepting: &[usize],
        transitions: &[Transition],
    ) -> Option<Rc<RegularSupport>> {
        for v in vars {
            self.domains.get(v.0)?;
        }
        let n = vars.len();
        // Forward layer: `forward[i]` is reached over positions `0..i`.
        let mut forward: Vec<FxHashSet<usize>> = Vec::with_capacity(n + 1);
        let mut current: FxHashSet<usize> = FxHashSet::default();
        current.insert(initial);
        forward.push(current.clone());
        for var in vars {
            let mut next: FxHashSet<usize> = FxHashSet::default();
            for edge in transitions {
                REGULAR_EDGE_VISITS.with(|counter| counter.set(counter.get() + 1));
                if current.contains(&edge.source) && self.domains[var.0].contains(&edge.symbol) {
                    next.insert(edge.destination);
                }
            }
            current = next;
            forward.push(current.clone());
        }
        // Backward layer: `backward[i]` reaches an accepting state over
        // positions `i..`.
        let mut backward: Vec<FxHashSet<usize>> = vec![FxHashSet::default(); n + 1];
        for &q in accepting {
            backward[n].insert(q);
        }
        for i in (0..n).rev() {
            let domain = &self.domains[vars[i].0];
            let mut reachable: FxHashSet<usize> = FxHashSet::default();
            for edge in transitions {
                REGULAR_EDGE_VISITS.with(|counter| counter.set(counter.get() + 1));
                if backward[i + 1].contains(&edge.destination) && domain.contains(&edge.symbol) {
                    reachable.insert(edge.source);
                }
            }
            backward[i] = reachable;
        }
        let mut supported: Vec<FxHashSet<BigInt>> = vec![FxHashSet::default(); n];
        for (i, _) in vars.iter().enumerate() {
            for edge in transitions {
                REGULAR_EDGE_VISITS.with(|counter| counter.set(counter.get() + 1));
                if forward[i].contains(&edge.source) && backward[i + 1].contains(&edge.destination)
                {
                    supported[i].insert(edge.symbol.clone());
                }
            }
        }
        Some(Rc::new(RegularSupport { supported }))
    }

    /// The table supports of `statement` for this snapshot, built on first use
    /// in one pass over its rows.
    fn table_support(&self, statement: &TableStatement) -> Option<Rc<TableSupport>> {
        let key = Arc::as_ptr(&statement.0);
        let cached = self.table_supports.borrow().get(&key).cloned();
        let built = match cached {
            Some(support) => support,
            None => {
                let support = self.build_table_support(statement)?;
                self.table_supports
                    .borrow_mut()
                    .insert(key, support.clone());
                support
            }
        };
        Some(built)
    }

    /// One pass over the rows: a row supports, at each of its variables,
    /// the value its columns read there when they agree and every column of
    /// another variable is in that variable's snapshot domain.
    fn build_table_support(&self, statement: &TableStatement) -> Option<Rc<TableSupport>> {
        let vars = statement.variables();
        for &v in vars {
            self.domains.get(v.0)?;
        }
        let mut variables: Vec<CpVar> = Vec::new();
        for &v in vars {
            if !variables.contains(&v) {
                variables.push(v);
            }
        }
        let column_var: Vec<usize> = vars
            .iter()
            .map(|v| variables.iter().position(|w| w == v))
            .collect::<Option<_>>()?;
        let mut supported: Vec<FxHashSet<BigInt>> = vec![FxHashSet::default(); variables.len()];
        for tuple in statement.rows() {
            TABLE_ROW_VISITS.with(|counter| counter.set(counter.get() + 1));
            // The columns whose value is outside their variable's domain.
            let mut incompatible = Vec::new();
            // Per variable, the value its first column reads, to check that
            // its columns agree – a row whose repeated variable disagrees
            // never fits under any assignment.
            let mut reads: Vec<Option<&BigInt>> = vec![None; variables.len()];
            let mut all_agree = true;
            for (i, &v) in vars.iter().enumerate() {
                if !self.domains[v.0].contains(&tuple[i]) {
                    incompatible.push(i);
                }
                match reads[column_var[i]] {
                    None => reads[column_var[i]] = Some(&tuple[i]),
                    Some(value) => all_agree &= *value == tuple[i],
                }
            }
            if !all_agree {
                continue;
            }
            for (x, value) in reads.iter().enumerate() {
                // Every column of another variable must be in its domain.
                if incompatible.iter().any(|&i| column_var[i] != x) {
                    continue;
                }
                if let Some(value) = value {
                    supported[x].insert((*value).clone());
                }
            }
        }
        Some(Rc::new(TableSupport {
            variables,
            supported,
        }))
    }

    fn bounds(&self, var: CpVar) -> Option<Bounds<'a>> {
        let domain = self.domains.get(var.0)?;
        let cells = self
            .bounds
            .get_or_init(|| self.domains.iter().map(|_| OnceCell::new()).collect());
        let cell = cells.get(var.0)?;
        // Outer None is an invalid variable; cached inner None is an empty
        // domain. Keep the distinction between Unknown and infeasibility.
        Some(*cell.get_or_init(|| Some((domain.iter().min()?, domain.iter().max()?))))
    }

    // Borrow the singleton override for cumulative trials. Every occurrence of
    // this start variable sees the same value, including tasks with different
    // presence conditions. Other globals retain their existing implementation.
    pub(super) fn feasible_at(
        &self,
        constraint: &Constraint,
        presences: &[Option<bool>],
        var: CpVar,
        value: &BigInt,
    ) -> Option<bool> {
        match constraint {
            Constraint::Cumulative {
                tasks, capacity, ..
            } => cumulative_feasible(tasks, capacity, self, presences, Some((var, value))),
            Constraint::Table(statement) => {
                // The support of the snapshot answers the candidate: no
                // domain clone, no row rescan.
                let support = self.table_support(statement)?;
                let x = support.variables.iter().position(|&v| v == var)?;
                Some(support.supported[x].contains(value))
            }
            Constraint::Regular(vars, initial, accepting, transitions) => {
                // The supports of the snapshot answer the candidate when the
                // positions are distinct variables (built here at the first
                // candidate, read by every later one); a repeated position
                // keeps the walk over cloned domains, since pinning a
                // candidate restricts every occurrence.
                let mut distinct = FxHashSet::default();
                if vars.iter().all(|v| distinct.insert(*v)) {
                    let key = constraint as *const Constraint;
                    // The borrow ends before the arms: the `None` arm borrows
                    // mutably to insert.
                    let cached = self.regular_supports.borrow().get(&key).cloned();
                    let built = match cached {
                        Some(support) => Some(support),
                        None => {
                            let support =
                                self.regular_support(vars, *initial, accepting, transitions)?;
                            self.regular_supports
                                .borrow_mut()
                                .insert(key, support.clone());
                            Some(support)
                        }
                    };
                    let support = built?;
                    let position = vars.iter().position(|&v| v == var)?;
                    return Some(support.supported[position].contains(value));
                }
                DOMAIN_CLONES.with(|counter| counter.set(counter.get() + 1));
                let mut candidate = self.domains.to_vec();
                *candidate.get_mut(var.0)? = vec![value.clone()];
                Feasibility::new(&candidate).feasible(constraint, presences)
            }
            Constraint::AllDifferent(_) | Constraint::Circuit(_) => {
                DOMAIN_CLONES.with(|counter| counter.set(counter.get() + 1));
                let mut candidate = self.domains.to_vec();
                *candidate.get_mut(var.0)? = vec![value.clone()];
                Feasibility::new(&candidate).feasible(constraint, presences)
            }
        }
    }

    // Discharge a trial presence after testing every start of each present
    // task against the timetable. No supported start for any one task proves
    // the trial impossible, even when that task has an empty mandatory part.
    pub(super) fn presence_feasible(
        &self,
        constraint: &Constraint,
        presences: &[Option<bool>],
    ) -> Option<bool> {
        if constraint.redundant() {
            return Some(true);
        }
        if !self.feasible(constraint, presences)? {
            return Some(false);
        }
        if let Constraint::Cumulative { tasks, .. } = constraint {
            for scheduled in tasks {
                if let Some((index, positive)) = scheduled.presence
                    && *presences.get(index)? != Some(positive)
                {
                    continue;
                }
                let var = scheduled.task.start;
                let mut supported = false;
                for start in &self.domains[var.0] {
                    if self.feasible_at(constraint, presences, var, start)? {
                        supported = true;
                        break;
                    }
                }
                if !supported {
                    return Some(false);
                }
            }
        }
        Some(true)
    }

    // Necessary conditions on partial domains; exact predicates on singletons.
    // Testing a candidate singleton yields an explained value deletion.
    pub(super) fn feasible(
        &self,
        constraint: &Constraint,
        presences: &[Option<bool>],
    ) -> Option<bool> {
        let domains = self.domains;
        Some(match constraint {
            Constraint::AllDifferent(vars) => matching(vars, domains)?,
            Constraint::Table(statement) => statement.rows().iter().any(|tuple| {
                TABLE_ROW_VISITS.with(|counter| counter.set(counter.get() + 1));
                let vars = statement.variables();
                vars.iter().enumerate().all(|(i, v)| {
                    domains[v.0].contains(&tuple[i])
                        && vars[..i]
                            .iter()
                            .enumerate()
                            .all(|(j, w)| v != w || tuple[i] == tuple[j])
                })
            }),
            Constraint::Regular(vars, initial, accepting, transitions) => {
                let mut reachable = HashSet::new();
                reachable.insert(*initial);
                for var in vars {
                    let mut next = HashSet::new();
                    for edge in transitions {
                        REGULAR_EDGE_VISITS.with(|counter| counter.set(counter.get() + 1));
                        if reachable.contains(&edge.source) && domains[var.0].contains(&edge.symbol)
                        {
                            next.insert(edge.destination);
                        }
                    }
                    reachable = next;
                }
                accepting.iter().any(|q| reachable.contains(q))
            }
            Constraint::Circuit(vars) => {
                let n = vars.len();
                if n == 0 {
                    return Some(true);
                }
                let mut restricted = domains.to_vec();
                for (i, v) in vars.iter().enumerate() {
                    restricted[v.0]
                        .retain(|x| x.to_usize().is_some_and(|j| j < n && (n == 1 || i != j)));
                }
                if !matching(vars, &restricted)? {
                    return Some(false);
                }
                // Every cycle already forced by singleton successors must
                // cover all nodes. Iterative traversal, bounded by node count.
                for start in 0..n {
                    let mut seen = HashMap::new();
                    let mut node = start;
                    while restricted[vars[node].0].len() == 1 {
                        let step = seen.len();
                        if let Some(first) = seen.insert(node, step) {
                            if step - first < n {
                                return Some(false);
                            }
                            break;
                        }
                        let Some(next) = restricted[vars[node].0][0].to_usize() else {
                            return Some(false);
                        };
                        node = next;
                    }
                }
                true
            }
            Constraint::Cumulative {
                tasks, capacity, ..
            } => cumulative_feasible(tasks, capacity, self, presences, None)?,
        })
    }
}

thread_local! {
    // stateless: a diagnostic counter of timetable sweeps, read by the tests
    // that pin a redundant resource to zero invocations.
    static TIMETABLE_SWEEPS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    // stateless: diagnostic counters of the table rows a callback's
    // feasibility checks visited and of the whole-domain clones the
    // per-candidate checks made.
    static TABLE_ROW_VISITS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    static REGULAR_EDGE_VISITS: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    static DOMAIN_CLONES: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// The automaton edges the regular feasibility checks (the whole-constraint
/// walks and the layer passes) have visited on this thread since the counter
/// was last reset.  Diagnostic only.
pub fn regular_edge_visits() -> usize {
    REGULAR_EDGE_VISITS.with(core::cell::Cell::get)
}

/// Reset [`regular_edge_visits`] to zero.
pub fn reset_regular_edge_visits() {
    REGULAR_EDGE_VISITS.with(|counter| counter.set(0));
}

/// The table rows the feasibility checks have visited on this thread since
/// the counter was last reset (the whole-constraint scans and the support
/// passes).  Diagnostic only.
pub fn table_row_visits() -> usize {
    TABLE_ROW_VISITS.with(core::cell::Cell::get)
}

/// Reset [`table_row_visits`] to zero.
pub fn reset_table_row_visits() {
    TABLE_ROW_VISITS.with(|counter| counter.set(0));
}

/// The whole-domain clones the per-candidate feasibility checks (every
/// constraint but the table and the cumulative) have made on this thread
/// since the counter was last reset.  Diagnostic only.
pub fn domain_clones() -> usize {
    DOMAIN_CLONES.with(core::cell::Cell::get)
}

/// Reset [`domain_clones`] to zero.
pub fn reset_domain_clones() {
    DOMAIN_CLONES.with(|counter| counter.set(0));
}

/// The timetable sweeps [`cumulative_feasible`] has run on this thread since
/// the process started or the counter was last reset.  Diagnostic only.
pub fn timetable_sweeps() -> usize {
    TIMETABLE_SWEEPS.with(core::cell::Cell::get)
}

/// Reset [`timetable_sweeps`] to zero.
pub fn reset_timetable_sweeps() {
    TIMETABLE_SWEEPS.with(|counter| counter.set(0));
}

// Exact half-open mandatory-part sweep. A borrowed trial is an overlay, not a
// domain mutation: no candidate state or reduction can leak into another test.
fn cumulative_feasible(
    tasks: &[ScheduledTask],
    capacity: &BigInt,
    state: &Feasibility<'_>,
    presences: &[Option<bool>],
    trial: Option<(CpVar, &BigInt)>,
) -> Option<bool> {
    TIMETABLE_SWEEPS.with(|counter| counter.set(counter.get() + 1));
    if *capacity < BigInt::zero() {
        return Some(false);
    }
    let mut events: BTreeMap<BigInt, BigInt> = BTreeMap::new();
    for scheduled in tasks {
        if let Some((index, positive)) = scheduled.presence
            && *presences.get(index)? != Some(positive)
        {
            continue;
        }
        let task = &scheduled.task;
        if task.duration.is_zero() || task.demand.is_zero() {
            continue;
        }
        if task.demand > *capacity {
            return Some(false);
        }
        let bounds = match trial {
            Some((var, value)) if var == task.start => Some((value, value)),
            _ => state.bounds(task.start)?,
        };
        let Some((earliest, latest)) = bounds else {
            return Some(false);
        };
        let end = earliest + &task.duration;
        // Mandatory part [latest start, earliest end).
        if *latest < end {
            *events.entry(latest.clone()).or_default() += &task.demand;
            *events.entry(end).or_default() -= &task.demand;
        }
    }
    let mut load = BigInt::zero();
    for delta in events.values() {
        load += delta;
        if load > *capacity {
            return Some(false);
        }
    }
    Some(true)
}

// Bipartite maximum matching by iterative augmenting paths. Forcing each
// candidate edge in the caller gives domain consistency (including Hall sets).
fn matching(vars: &[CpVar], domains: &[Vec<BigInt>]) -> Option<bool> {
    let mut unique = HashSet::new();
    if vars.iter().any(|v| !unique.insert(*v)) {
        return Some(false);
    }
    let mut owner: HashMap<BigInt, usize> = HashMap::new();
    let mut assigned: Vec<Option<BigInt>> = vec![None; vars.len()];
    for root in 0..vars.len() {
        let mut queue = VecDeque::from([root]);
        let mut reached = vec![false; vars.len()];
        reached[root] = true;
        let mut via: HashMap<BigInt, usize> = HashMap::new();
        let mut free = None;
        while let Some(v) = queue.pop_front() {
            for value in &domains[vars[v].0] {
                if via.contains_key(value) {
                    continue;
                }
                via.insert(value.clone(), v);
                if let Some(&w) = owner.get(value) {
                    if !reached[w] {
                        reached[w] = true;
                        queue.push_back(w);
                    }
                } else {
                    free = Some(value.clone());
                    break;
                }
            }
            if free.is_some() {
                break;
            }
        }
        let Some(mut value) = free else {
            return Some(false);
        };
        loop {
            // A missing predecessor would be corrupted bookkeeping, not
            // proof that the matching problem is infeasible.
            let &v = via.get(&value)?;
            owner.insert(value.clone(), v);
            match assigned[v].replace(value) {
                Some(previous) => value = previous,
                None => break,
            }
        }
    }
    Some(true)
}
