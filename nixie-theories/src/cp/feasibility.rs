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
}

/// Which start values of each column of one table statement some row
/// compatible with the snapshot's domains takes: `supported[i][j]` says
/// whether column `i` can be the `j`-th value of its variable's domain.
///
/// The per-candidate check used to clone every domain, pin the candidate's
/// variable to one value and rescan the rows for a compatible tuple – for
/// `2n` candidates over a diagonal table of `n` rows, `2(1 + … + n)` row
/// visits where one pass over the rows answers every candidate.  A row is
/// compatible with the snapshot when every column's value is in its
/// variable's domain and the columns of a repeated variable agree; each
/// compatible row supports, at every column, the value it has there (its
/// repeated columns agree, so a candidate pinning that variable to that
/// value keeps the row compatible).  Row order is not kept: the support is
/// a set of bits, and the explanations and the certificate read the
/// statement's own rows.
struct TableSupport {
    supported: Vec<Vec<bool>>,
    /// Per column, the index of a value in the column variable's domain.
    index_of: Vec<FxHashMap<BigInt, usize>>,
}

impl<'a> Feasibility<'a> {
    pub(super) fn new(domains: &'a [Vec<BigInt>]) -> Self {
        Self {
            domains,
            bounds: OnceCell::new(),
            table_supports: RefCell::new(FxHashMap::default()),
        }
    }

    /// The table supports of `statement` for this snapshot, built on first use
    /// in one pass over its rows.
    fn table_support(&self, statement: &TableStatement) -> Option<Rc<TableSupport>> {
        let key = Arc::as_ptr(&statement.0);
        if let Some(support) = self.table_supports.borrow().get(&key) {
            return Some(support.clone());
        }
        let vars = statement.variables();
        let index_of: Vec<FxHashMap<BigInt, usize>> = vars
            .iter()
            .map(|&v| {
                let domain = self.domains.get(v.0)?;
                Some(
                    domain
                        .iter()
                        .enumerate()
                        .map(|(j, value)| (value.clone(), j))
                        .collect(),
                )
            })
            .collect::<Option<_>>()?;
        let mut supported: Vec<Vec<bool>> = vars
            .iter()
            .map(|&v| vec![false; self.domains[v.0].len()])
            .collect();
        for tuple in statement.rows() {
            TABLE_ROW_VISITS.with(|counter| counter.set(counter.get() + 1));
            let mut compatible = true;
            for (i, &v) in vars.iter().enumerate() {
                if !index_of[i].contains_key(&tuple[i])
                    || vars[..i]
                        .iter()
                        .enumerate()
                        .any(|(j, &w)| v == w && tuple[i] != tuple[j])
                {
                    compatible = false;
                    break;
                }
            }
            if !compatible {
                continue;
            }
            for (i, value) in tuple.iter().enumerate() {
                if let Some(&j) = index_of[i].get(value) {
                    supported[i][j] = true;
                }
            }
        }
        let support = Rc::new(TableSupport {
            supported,
            index_of,
        });
        self.table_supports
            .borrow_mut()
            .insert(key, support.clone());
        Some(support)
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
                let vars = statement.variables();
                let column = vars.iter().position(|&v| v == var)?;
                let j = *support.index_of[column].get(value)?;
                Some(support.supported[column][j])
            }
            Constraint::AllDifferent(_) | Constraint::Regular(..) | Constraint::Circuit(_) => {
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
    static DOMAIN_CLONES: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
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
