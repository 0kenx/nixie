//! The registry seam (issue #59): a theory that integrates through
//! `nixie_theories::Theory` alone is heard, scoped and checked by
//! `TheoryManager` with nothing in `theory_manager.rs` written for it.

use super::super::types::Statistics;
use super::registry::TheoryRegistry;
use super::*;
use nixie_sat::TheoryCallback;
use nixie_theories::arithmetic::ArithSolver;
use nixie_theories::bv::BvSolver;
use nixie_theories::euf::EufSolver;
use nixie_theories::{Theory, TheoryCheckResult as TraitResult, TheoryId};

/// Scratch state a bare [`TheoryManager`] borrows, with the registered
/// theories a `Solver` would own.
#[derive(Default)]
struct Scratch {
    euf: EufSolver,
    arith: ArithSolver,
    bv: BvSolver,
    diff: nixie_theories::DiffLogicSolver,
    registered: Vec<Box<dyn Theory>>,
    array_theory: super::super::array_theory::ArrayTheory,
    bv_terms: FxHashSet<TermId>,
    ite_result_terms: FxHashSet<TermId>,
    var_to_constraint: FxHashMap<Var, Constraint>,
    var_to_parsed_arith: FxHashMap<Var, ParsedArithConstraint>,
    aprop_reason_to_var: std::cell::RefCell<(usize, FxHashMap<TermId, Var>)>,
    term_to_var: FxHashMap<TermId, Var>,
    var_to_term: Vec<TermId>,
    numarg_proxies: FxHashMap<TermId, TermId>,
    interface_const_pins: FxHashMap<TermId, num_rational::Rational64>,
    derived_reasons: DerivedReasons,
    statistics: Statistics,
}

impl Scratch {
    fn manager<'a>(&'a mut self, tm: &'a TermManager, zero_term: TermId) -> TheoryManager<'a> {
        TheoryManager::new(
            tm,
            TheoryHandles {
                euf: &mut self.euf,
                arith: &mut self.arith,
                bv: &mut self.bv,
                diff: &mut self.diff,
                registered_theories: &mut self.registered,
                array_theory: &mut self.array_theory,
            },
            AtomTables {
                bv_terms: &self.bv_terms,
                var_to_constraint: &self.var_to_constraint,
                var_to_parsed_arith: &self.var_to_parsed_arith,
                aprop_reason_to_var: &self.aprop_reason_to_var,
                term_to_var: &self.term_to_var,
                var_to_term: &self.var_to_term,
                numarg_proxies: &self.numarg_proxies,
                interface_const_pins: &self.interface_const_pins,
                zero_term,
                ite_result_terms: &self.ite_result_terms,
                boolean_encodings: None,
                has_injective_distinct: false,
                injective_specs: &[],
            },
            Round {
                theory_mode: TheoryMode::Lazy,
                knobs: crate::knobs::SolverKnobs::default(),
                max_conflicts: 0,
                max_bv_embedded_checks: 0,
                has_array_ops: false,
                limits: None,
                logic: Some("QF_UF"),
                pure_dl: false,
                sparse_dl: true,
                // No set or bag terms: the issue-#50 propagations unarmed.
                has_set_or_bag_terms: false,
                record_lemmas: false,
            },
            Accounting {
                statistics: &mut self.statistics,
                derived_reasons: &mut self.derived_reasons,
            },
        )
    }
}

/// What a [`Probe`] was told, readable from the test while the probe sits
/// behind `Box<dyn Theory>` (which cannot be downcast).
#[derive(Debug, Default)]
struct Log {
    asserted: Vec<(TermId, bool)>,
    pushes: usize,
    pops: usize,
    resets: usize,
    checks: usize,
}

/// A theory through the trait alone: records what it is told, answers
/// `check` with a fixed verdict.
#[derive(Debug)]
struct Probe {
    id: TheoryId,
    verdict: TraitResult,
    log: Arc<Mutex<Log>>,
}

impl Probe {
    fn spawn(id: TheoryId, verdict: TraitResult) -> (Box<dyn Theory>, Arc<Mutex<Log>>) {
        let log = Arc::new(Mutex::new(Log::default()));
        (
            Box::new(Self {
                id,
                verdict,
                log: Arc::clone(&log),
            }),
            log,
        )
    }
}

impl Theory for Probe {
    fn id(&self) -> TheoryId {
        self.id
    }

    fn name(&self) -> &str {
        "probe"
    }

    fn can_handle(&self, _term: TermId) -> bool {
        true
    }

    fn assert_true(&mut self, term: TermId) -> nixie_core::error::Result<TraitResult> {
        self.log
            .lock()
            .expect("probe log")
            .asserted
            .push((term, true));
        Ok(TraitResult::Sat)
    }

    fn assert_false(&mut self, term: TermId) -> nixie_core::error::Result<TraitResult> {
        self.log
            .lock()
            .expect("probe log")
            .asserted
            .push((term, false));
        Ok(TraitResult::Sat)
    }

    fn check(&mut self) -> nixie_core::error::Result<TraitResult> {
        self.log.lock().expect("probe log").checks += 1;
        Ok(self.verdict.clone())
    }

    fn push(&mut self) {
        self.log.lock().expect("probe log").pushes += 1;
    }

    fn pop(&mut self) {
        self.log.lock().expect("probe log").pops += 1;
    }

    fn reset(&mut self) {
        self.log.lock().expect("probe log").resets += 1;
    }
}

/// A term manager with one Boolean atom `p`, a scratch whose SAT variable 1
/// carries `p` the way the encoder wires a `BoolApp` constraint, the probe
/// registered on it, and the probe's log.
fn parts(
    verdict: impl FnOnce(TermId) -> TraitResult,
) -> (TermManager, Scratch, TermId, Var, Arc<Mutex<Log>>) {
    let mut tm = TermManager::new();
    let p = tm.mk_var("p", tm.sorts.bool_sort);
    let verdict = verdict(p);
    let var = Var::new(1);
    let mut scratch = Scratch::default();
    scratch
        .var_to_constraint
        .insert(var, Constraint::BoolApp(p));
    scratch.term_to_var.insert(p, var);
    scratch.var_to_term = vec![tm.mk_true(); 2];
    scratch.var_to_term[1] = p;
    let (probe, log) = Probe::spawn(TheoryId::Bool, verdict);
    scratch.registered.push(probe);
    (tm, scratch, p, var, log)
}

#[test]
fn the_registry_reaches_the_builtin_slots_and_the_registered_theories_through_the_trait() {
    let mut euf = EufSolver::new();
    let mut arith = ArithSolver::lra();
    let mut bv = BvSolver::new();
    let mut diff = nixie_theories::DiffLogicSolver::new(true);
    let mut registered: Vec<Box<dyn Theory>> = Vec::new();
    registered.push(Probe::spawn(TheoryId::Strings, TraitResult::Sat).0);
    registered.push(Probe::spawn(TheoryId::FP, TraitResult::Sat).0);
    let mut registry =
        TheoryRegistry::new(&mut euf, &mut arith, &mut bv, &mut diff, &mut registered);
    let ids: Vec<TheoryId> = registry.iter_mut().map(|t| t.id()).collect();
    assert_eq!(
        ids,
        vec![
            TheoryId::EUF,
            TheoryId::LRA,
            TheoryId::BV,
            TheoryId::LRA,
            TheoryId::Strings,
            TheoryId::FP,
        ],
        "the four built-in slots, in push/pop order, then the registered ones"
    );
    assert_eq!(registry.registered_count(), 2);
    assert!(registry.has_registered());
    // The built-in slots are reachable by concrete type, for the combination.
    let _ = registry.euf();
    let _ = registry.arith();
    let _ = registry.bv();
    let _ = registry.diff();
}

#[test]
fn a_registered_theory_is_heard_on_every_assignment_with_its_polarity() {
    let (mut tm, mut scratch, p, var, log) = parts(|_| TraitResult::Sat);
    let zero_term = tm.mk_int(0);
    let mut manager = scratch.manager(&tm, zero_term);
    assert!(
        matches!(manager.on_assignment(Lit::pos(var)), TheoryCheckResult::Sat),
        "a plain Boolean atom's assignment is not a theory conflict"
    );
    assert!(matches!(
        manager.on_assignment(Lit::neg(var)),
        TheoryCheckResult::Sat
    ));
    assert_eq!(
        log.lock().expect("probe log").asserted,
        vec![(p, true), (p, false)],
        "the theory heard both polarities of the atom"
    );
}

#[test]
fn a_registered_theorys_conflict_is_a_conflict_clause_over_its_terms() {
    let (mut tm, mut scratch, _p, var, log) = parts(|p| TraitResult::Unsat(vec![p]));
    let zero_term = tm.mk_int(0);
    let conflicts_before = scratch.statistics.theory_conflicts;
    let mut manager = scratch.manager(&tm, zero_term);
    manager.on_assignment(Lit::pos(var));
    let result = manager.final_check();
    let TheoryCheckResult::Conflict(lits) = &result else {
        panic!("the probe's `Unsat` must surface as a conflict, got {result:?}");
    };
    assert_eq!(
        lits.as_slice(),
        &[Lit::neg(var)],
        "the clause is the negation of the literal the probe refuted"
    );
    assert!(!manager.unjustified_conflict());
    drop(manager);
    assert_eq!(scratch.statistics.theory_conflicts, conflicts_before + 1);
    assert_eq!(log.lock().expect("probe log").checks, 1);
}

#[test]
fn a_registered_theorys_unknown_is_never_a_sat() {
    let (mut tm, mut scratch, _p, _var, _log) = parts(|_| TraitResult::Unknown);
    let zero_term = tm.mk_int(0);
    let mut manager = scratch.manager(&tm, zero_term);
    assert!(!manager.resource_exhausted());
    let result = manager.final_check();
    assert!(
        matches!(result, TheoryCheckResult::Sat),
        "the manager reports Sat and flags exhaustion, so the solver answers Unknown: {result:?}"
    );
    assert!(manager.resource_exhausted());
}

#[test]
fn a_registered_theory_follows_the_searchs_scopes() {
    let (mut tm, mut scratch, _p, _var, log) = parts(|_| TraitResult::Sat);
    let zero_term = tm.mk_int(0);
    let mut manager = scratch.manager(&tm, zero_term);
    manager.on_new_level(1);
    manager.on_new_level(2);
    manager.on_backtrack(0);
    let log = log.lock().expect("probe log");
    assert!(log.pushes >= 2, "pushed with each level: {}", log.pushes);
    assert!(log.pops >= 1, "popped on backtrack: {}", log.pops);
}
