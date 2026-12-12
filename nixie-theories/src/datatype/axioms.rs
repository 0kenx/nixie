//! Ground axiomatisation of algebraic datatypes.
//!
//! The CDCL(T) core has no dedicated datatype theory: the encoder maps
//! `DtConstructor` / `DtSelector` / `DtTester` terms to plain SAT variables,
//! and [`super::ground_check`] only detects a fixed set of *definite* tester
//! conflicts. Left at that, every structural property of a datatype is
//! invisible to the solver.
//!
//! This module restores the missing meaning by asserting the *defining
//! axioms* of every datatype term reachable from the assertion set through
//! [`LemmaSink`](crate::goal::LemmaSink):
//!
//! | axiom | lemma |
//! |---|---|
//! | exhaustiveness | `is_C1(t) ∨ … ∨ is_Cn(t)` |
//! | mutual exclusivity | `¬is_Ci(t) ∨ ¬is_Cj(t)` for `i < j` |
//! | reconstruction | `is_Ci(t) ⇒ t = Ci(sel_i1(t), …, sel_ik(t))` |
//! | tester correctness | `is_Ci(u)`, and `¬is_Cj(u)` for `j ≠ i` |
//! | selector over constructor | `sel_ij(u) = aj` |
//! | congruence | `x = y ⇒ sel(x) = sel(y)`, `x = y ⇒ (is_C(x) ⇔ is_C(y))`, `⋀ aj = bj ⇒ Ci(a⃗) = Ci(b⃗)` |
//! | acyclicity | size-measure inequalities reflected into linear arithmetic |
//!
//! Reference: Z3's `smt/theory_datatype.cpp`.

use crate::goal::{LemmaSink, LemmaTrailEntry};
use crate::prelude::*;
use nixie_core::ast::traversal::structural_children as collect_structural_children;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::SortId;

/// Name prefix of the internal well-founded size measure; the term id of the
/// datatype term being measured is appended.
///
/// Shares the reserved namespace with Skolem symbols. Both the mint and
/// model reconstruction use this constant; source text cannot spell it.
pub const DT_SIZE_MEASURE: &str = "\\nixie.dtsize!";

/// Cap on the number of distinct ground datatype lemmas one solver run may
/// assert. Congruence is expanded Ackermann-style, so the count grows with the
/// square of the number of datatype terms of a single sort; the cap keeps a
/// pathological input from exhausting memory. Passing it sets
/// [`DatatypeAxiomState::dt_axioms_incomplete`], which downgrades a subsequent
/// `Sat` to `Unknown`.
const MAX_DT_AXIOM_LEMMAS: usize = 200_000;

/// Ledger and budget state for ground datatype axiom instantiation.
#[derive(Debug, Default)]
pub struct DatatypeAxiomState {
    /// Ground datatype-axiom instances (exhaustiveness, exclusivity,
    /// reconstruction, selector-over-constructor, congruence, acyclicity)
    /// already added to the SAT core as lemmas, keyed by the interned lemma
    /// term id.
    pub dt_axiom_instances: FxHashSet<TermId>,
    /// Set to `true` when the datatype axiom budget ran out before every
    /// instance had been asserted. The remaining axiomatisation is then a
    /// strict subset of the theory, so `Unsat` is still trustworthy but a
    /// `Sat` must be reported as `Unknown`.
    pub dt_axioms_incomplete: bool,
}

impl DatatypeAxiomState {
    /// An empty datatype axiom ledger.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Clear the ledger and incomplete flag on solver reset.
    pub fn reset(&mut self) {
        self.dt_axiom_instances.clear();
        self.dt_axioms_incomplete = false;
    }

    /// Assert the defining axioms of every datatype term reachable from
    /// `roots` through `sink`.
    ///
    /// Scope: the lemmas enter the SAT core at the *current* assertion level
    /// and each one's dedup entry is journalled via [`LemmaSink::record_trail`],
    /// so a `pop` retracts the clause and the "already asserted" mark together.
    /// Idempotent – re-running it inside a refinement loop adds nothing new.
    pub fn instantiate_dt_axioms(
        &mut self,
        roots: &[TermId],
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        if !manager.sorts.has_datatypes() {
            return;
        }
        let Some(scan) = scan_datatype_terms(roots, manager) else {
            return;
        };

        for (sort, terms) in &scan.members {
            let Some(decl) = scan.decls.get(sort) else {
                continue;
            };
            // Applications of each constructor, indexed as in `decl`. Holds
            // both the applications found in the assertions and the ones the
            // reconstruction axiom introduces, so that the "equal fields build
            // equal values" direction relates the two.
            let mut pool: Vec<Vec<TermId>> = vec![Vec::new(); decl.constructors.len()];
            for &term in terms {
                self.assert_term_axioms(term, *sort, decl, &mut pool, sink, manager);
                if self.dt_axioms_incomplete {
                    return;
                }
            }
            self.assert_congruence_axioms(terms, decl, sink, manager);
            if self.dt_axioms_incomplete {
                return;
            }
            self.assert_constructor_congruence(&pool, sink, manager);
            if self.dt_axioms_incomplete {
                return;
            }
        }
    }

    /// The structural axioms of a single datatype term.
    fn assert_term_axioms(
        &mut self,
        term: TermId,
        sort: SortId,
        decl: &DeclInfo,
        pool: &mut [Vec<TermId>],
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        // Every datatype value is a finite tree, so its node count is a natural
        // number. Needed even for a nullary constructor, which the strict
        // orderings below never bound from underneath.
        self.assert_size_nonneg(term, sink, manager);

        match applied_constructor(term, decl, manager) {
            Some(index) => {
                pool[index].push(term);
                self.assert_constructor_axioms(term, index, decl, sink, manager);
            }
            None => self.assert_opaque_term_axioms(term, sort, decl, pool, sink, manager),
        }
    }

    /// `is_Ci(u)`, `¬is_Cj(u)` for `j ≠ i`, `sel_ij(u) = aj`, and the size
    /// ordering, for an applied constructor `u = Ci(a1..ak)`.
    fn assert_constructor_axioms(
        &mut self,
        term: TermId,
        index: usize,
        decl: &DeclInfo,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        let Some(args) = constructor_args(term, manager) else {
            return;
        };
        for (position, constructor) in decl.constructors.iter().enumerate() {
            let tester = manager.mk_dt_tester(&constructor.name, term);
            let lemma = if position == index {
                tester
            } else {
                manager.mk_not(tester)
            };
            self.assert_dt_lemma(lemma, sink, manager);
        }

        let fields: Vec<(String, SortId, bool)> = decl.constructors[index]
            .fields
            .iter()
            .map(|field| (field.selector.clone(), field.sort, field.is_datatype))
            .collect();
        // An arity mismatch means the term was built against a different
        // declaration than the one in scope; leaving it unaxiomatised is sound.
        if fields.len() != args.len() {
            return;
        }
        for (position, (selector, field_sort, is_datatype)) in fields.into_iter().enumerate() {
            let arg = args[position];
            let applied = manager.mk_dt_selector(&selector, term, field_sort);
            let lemma = manager.mk_eq(applied, arg);
            self.assert_dt_lemma(lemma, sink, manager);
            if is_datatype {
                // A constructor node is strictly larger than each of its
                // datatype-sorted children – the ordering acyclicity rests on.
                self.assert_size_nonneg(arg, sink, manager);
                self.assert_size_nonneg(applied, sink, manager);
                let outer = dt_size(term, manager);
                let inner = dt_size(arg, manager);
                let lemma = manager.mk_gt(outer, inner);
                self.assert_dt_lemma(lemma, sink, manager);
            }
        }
    }

    /// Exhaustiveness, mutual exclusivity, reconstruction and the guarded size
    /// ordering, for a datatype term that is *not* a constructor application.
    fn assert_opaque_term_axioms(
        &mut self,
        term: TermId,
        sort: SortId,
        decl: &DeclInfo,
        pool: &mut [Vec<TermId>],
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        // Exhaustiveness: the value was built by *some* constructor.
        let testers: Vec<TermId> = decl
            .constructors
            .iter()
            .map(|constructor| manager.mk_dt_tester(&constructor.name, term))
            .collect();
        let exhaustive = manager.mk_or(testers.iter().copied());
        self.assert_dt_lemma(exhaustive, sink, manager);

        // Mutual exclusivity: and by no more than one.
        for i in 0..testers.len() {
            for j in (i + 1)..testers.len() {
                let left = manager.mk_not(testers[i]);
                let right = manager.mk_not(testers[j]);
                let lemma = manager.mk_or([left, right]);
                self.assert_dt_lemma(lemma, sink, manager);
            }
        }

        // Reconstruction: under its own tester the term *is* the constructor
        // applied to its own accessors.
        for (index, constructor) in decl.constructors.iter().enumerate() {
            let fields: Vec<(String, SortId, bool)> = constructor
                .fields
                .iter()
                .map(|field| (field.selector.clone(), field.sort, field.is_datatype))
                .collect();
            let mut accessors: Vec<TermId> = Vec::with_capacity(fields.len());
            for (selector, field_sort, _) in &fields {
                accessors.push(manager.mk_dt_selector(selector, term, *field_sort));
            }
            let rebuilt = manager.mk_dt_constructor(&constructor.name, accessors.clone(), sort);
            let equality = manager.mk_eq(term, rebuilt);
            let lemma = manager.mk_implies(testers[index], equality);
            self.assert_dt_lemma(lemma, sink, manager);

            self.assert_constructor_axioms(rebuilt, index, decl, sink, manager);
            pool[index].push(rebuilt);

            for (position, (_, _, is_datatype)) in fields.iter().enumerate() {
                if !*is_datatype {
                    continue;
                }
                let accessor = accessors[position];
                self.assert_size_nonneg(accessor, sink, manager);
                let outer = dt_size(term, manager);
                let inner = dt_size(accessor, manager);
                let ordering = manager.mk_gt(outer, inner);
                let lemma = manager.mk_implies(testers[index], ordering);
                self.assert_dt_lemma(lemma, sink, manager);
            }
        }
    }

    /// Ackermann-style congruence over the datatype terms of one sort.
    fn assert_congruence_axioms(
        &mut self,
        terms: &[TermId],
        decl: &DeclInfo,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        for i in 0..terms.len() {
            for j in (i + 1)..terms.len() {
                let (left, right) = (terms[i], terms[j]);
                if let (Some(a), Some(b)) = (
                    applied_constructor(left, decl, manager),
                    applied_constructor(right, decl, manager),
                ) && a != b
                {
                    continue;
                }

                let premise = manager.mk_eq(left, right);
                self.assert_congruence_consequents(premise, left, right, decl, sink, manager);

                if self.dt_axioms_incomplete {
                    return;
                }
            }
        }
    }

    /// `premise ⇒ f(left) = f(right)` for every datatype function `f` of the
    /// sort: the size measure, each tester, and each selector.
    fn assert_congruence_consequents(
        &mut self,
        premise: TermId,
        left: TermId,
        right: TermId,
        decl: &DeclInfo,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        let left_size = dt_size(left, manager);
        let right_size = dt_size(right, manager);
        let size_equal = manager.mk_eq(left_size, right_size);
        let lemma = manager.mk_implies(premise, size_equal);
        self.assert_dt_lemma(lemma, sink, manager);

        for constructor in &decl.constructors {
            let left_tester = manager.mk_dt_tester(&constructor.name, left);
            let right_tester = manager.mk_dt_tester(&constructor.name, right);
            let equal = manager.mk_eq(left_tester, right_tester);
            let lemma = manager.mk_implies(premise, equal);
            self.assert_dt_lemma(lemma, sink, manager);

            let fields: Vec<(String, SortId, bool)> = constructor
                .fields
                .iter()
                .map(|field| (field.selector.clone(), field.sort, field.is_datatype))
                .collect();
            for (selector, field_sort, is_datatype) in fields {
                let left_field = manager.mk_dt_selector(&selector, left, field_sort);
                let right_field = manager.mk_dt_selector(&selector, right, field_sort);
                let equal = manager.mk_eq(left_field, right_field);
                let lemma = manager.mk_implies(premise, equal);
                self.assert_dt_lemma(lemma, sink, manager);
                if is_datatype {
                    self.assert_size_nonneg(left_field, sink, manager);
                    self.assert_size_nonneg(right_field, sink, manager);
                }
            }
        }
    }

    /// `⋀ aj = bj ⇒ Ci(a⃗) = Ci(b⃗)` over every pair of applications of the same
    /// constructor: equal arguments build equal values.
    fn assert_constructor_congruence(
        &mut self,
        pool: &[Vec<TermId>],
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        for applications in pool {
            for i in 0..applications.len() {
                for j in (i + 1)..applications.len() {
                    let (left, right) = (applications[i], applications[j]);
                    if left == right {
                        continue;
                    }
                    self.assert_constructor_congruence_pair(left, right, sink, manager);
                    if self.dt_axioms_incomplete {
                        return;
                    }
                }
            }
        }
    }

    /// One instance of the "equal arguments build equal values" rule.
    fn assert_constructor_congruence_pair(
        &mut self,
        left: TermId,
        right: TermId,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        let (Some(left_args), Some(right_args)) = (
            constructor_args(left, manager),
            constructor_args(right, manager),
        ) else {
            return;
        };
        if left_args.len() != right_args.len() {
            return;
        }
        let premises: Vec<TermId> = left_args
            .iter()
            .zip(right_args.iter())
            .filter(|(a, b)| a != b)
            .map(|(&a, &b)| manager.mk_eq(a, b))
            .collect();
        let conclusion = manager.mk_eq_atom(left, right);
        let lemma = if premises.is_empty() {
            conclusion
        } else {
            let premise = manager.mk_and(premises);
            manager.mk_implies(premise, conclusion)
        };
        self.assert_dt_lemma(lemma, sink, manager);
    }

    /// `size(term) >= 0`.
    fn assert_size_nonneg(
        &mut self,
        term: TermId,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        let size = dt_size(term, manager);
        let zero = manager.mk_int(0);
        let lemma = manager.mk_ge(size, zero);
        self.assert_dt_lemma(lemma, sink, manager);
    }

    /// Encode `lemma` and force it true with a unit clause at the current
    /// assertion level, at most once per distinct lemma term.
    pub fn assert_dt_lemma(
        &mut self,
        lemma: TermId,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        if manager
            .get(lemma)
            .is_some_and(|node| matches!(node.kind, TermKind::True))
        {
            return;
        }
        if self.dt_axiom_instances.contains(&lemma) {
            return;
        }
        if self.dt_axiom_instances.len() >= MAX_DT_AXIOM_LEMMAS {
            self.dt_axioms_incomplete = true;
            return;
        }
        self.dt_axiom_instances.insert(lemma);
        sink.record_trail(LemmaTrailEntry::DtAxiomInstance(lemma));
        sink.assert_ground_lemma(lemma, manager);
    }
}

/// One field of a constructor, resolved to owned data so that the emission
/// phase can borrow the [`TermManager`] mutably.
pub struct FieldInfo {
    /// Selector (accessor) name.
    pub selector: String,
    /// Sort of the field.
    pub sort: SortId,
    /// Whether the field's sort is itself a datatype – the fields that can
    /// close a structural cycle and therefore need the size ordering.
    pub is_datatype: bool,
}

/// One constructor of a datatype.
pub struct ConstructorInfo {
    /// Constructor name.
    pub name: String,
    /// Constructor fields in declaration order.
    pub fields: Vec<FieldInfo>,
}

/// A datatype declaration, resolved to owned data.
pub struct DeclInfo {
    /// Constructors in declaration order.
    pub constructors: Vec<ConstructorInfo>,
}

/// Everything the emission phase needs, harvested in one immutable pass over
/// the assertion set.
pub struct DtScan {
    /// Datatype-sorted terms reachable from the assertions, grouped by sort and
    /// ordered by term id so that lemma emission is deterministic.
    pub members: Vec<(SortId, Vec<TermId>)>,
    /// Declarations of every datatype sort that occurs in `members`.
    pub decls: FxHashMap<SortId, DeclInfo>,
}

/// Harvest every datatype-sorted term reachable from `assertions`, together
/// with the declarations of the sorts involved.
pub fn scan_datatype_terms(assertions: &[TermId], manager: &TermManager) -> Option<DtScan> {
    use nixie_core::interner::Spur;
    enum Frame {
        Visit(TermId, usize),
        Bind(Vec<Spur>, TermId),
        Unbind(Vec<Spur>),
    }
    let mut visited = FxHashSet::default();
    let mut stack: Vec<_> = assertions.iter().map(|&t| Frame::Visit(t, 0)).collect();
    let mut bound: FxHashMap<Spur, usize> = FxHashMap::default();
    let mut free_names: FxHashMap<TermId, Vec<Spur>> = FxHashMap::default();
    let mut scope = 0usize;
    let mut by_sort: FxHashMap<SortId, Vec<TermId>> = FxHashMap::default();
    let mut children: Vec<TermId> = Vec::new();

    while let Some(frame) = stack.pop() {
        let (term, context) = match frame {
            Frame::Bind(names, body) => {
                for &name in &names {
                    *bound.entry(name).or_default() += 1;
                }
                scope += 1;
                stack.push(Frame::Unbind(names));
                stack.push(Frame::Visit(body, scope));
                continue;
            }
            Frame::Unbind(names) => {
                for name in names {
                    if let Some(count) = bound.get_mut(&name) {
                        *count -= 1;
                        if *count == 0 {
                            bound.remove(&name);
                        }
                    }
                }
                continue;
            }
            Frame::Visit(term, context) => (term, context),
        };
        if !visited.insert((term, context)) {
            continue;
        }
        let Some(node) = manager.get(term) else {
            continue;
        };
        if manager.sorts.is_datatype(node.sort) {
            let ground = bound.is_empty()
                || free_names
                    .entry(term)
                    .or_insert_with(|| {
                        manager
                            .free_vars(term)
                            .iter()
                            .filter_map(|&v| match manager.get(v).map(|n| &n.kind) {
                                Some(TermKind::Var(name)) => Some(*name),
                                _ => None,
                            })
                            .collect()
                    })
                    .iter()
                    .all(|name| !bound.contains_key(name));
            if ground {
                by_sort.entry(node.sort).or_default().push(term);
            }
        }
        match &node.kind {
            TermKind::Forall { vars, body, .. } | TermKind::Exists { vars, body, .. } => {
                stack.push(Frame::Bind(
                    vars.iter().map(|(name, _)| *name).collect(),
                    *body,
                ));
            }
            TermKind::Let { bindings, body } => {
                stack.push(Frame::Bind(
                    bindings.iter().map(|(name, _)| *name).collect(),
                    *body,
                ));
                for &(_, value) in bindings {
                    stack.push(Frame::Visit(value, context));
                }
            }
            TermKind::Match { scrutinee, cases } => {
                for case in cases {
                    stack.push(Frame::Bind(case.bindings.to_vec(), case.body));
                }
                stack.push(Frame::Visit(*scrutinee, context));
            }
            kind => {
                children.clear();
                collect_structural_children(kind, &mut children);
                stack.extend(children.iter().map(|&t| Frame::Visit(t, context)));
            }
        }
    }

    if by_sort.is_empty() {
        return None;
    }

    let mut decls: FxHashMap<SortId, DeclInfo> = FxHashMap::default();
    for &sort in by_sort.keys() {
        if let Some(decl) = resolve_decl(sort, manager) {
            decls.insert(sort, decl);
        }
    }
    if decls.is_empty() {
        return None;
    }

    let mut members: Vec<(SortId, Vec<TermId>)> = by_sort
        .into_iter()
        .filter(|(sort, _)| decls.contains_key(sort))
        .map(|(sort, mut terms)| {
            terms.sort_unstable();
            terms.dedup();
            (sort, terms)
        })
        .collect();
    members.sort_unstable_by_key(|(sort, _)| sort.raw());

    Some(DtScan { members, decls })
}

/// Resolve the declaration of the datatype `sort` into owned data, or `None`
/// when the sort was never declared (a forward reference that no
/// `declare-datatype` ever completed).
pub fn resolve_decl(sort: SortId, manager: &TermManager) -> Option<DeclInfo> {
    let name = manager.sorts.datatype_name(sort)?;
    let def = manager.sorts.get_datatype(name)?;
    if def.constructors.is_empty() {
        return None;
    }
    let constructors = def
        .constructors
        .iter()
        .map(|constructor| ConstructorInfo {
            name: manager.sorts.resolve_spur(constructor.name).to_string(),
            fields: constructor
                .selectors
                .iter()
                .map(|&(selector, field_sort)| FieldInfo {
                    selector: manager.sorts.resolve_spur(selector).to_string(),
                    sort: field_sort,
                    is_datatype: manager.sorts.is_datatype(field_sort),
                })
                .collect(),
        })
        .collect();
    Some(DeclInfo { constructors })
}

/// The index into `decl.constructors` when `term` is an application of one of
/// them, `None` for any other datatype-sorted term.
fn applied_constructor(term: TermId, decl: &DeclInfo, manager: &TermManager) -> Option<usize> {
    let node = manager.get(term)?;
    let TermKind::DtConstructor { constructor, .. } = &node.kind else {
        return None;
    };
    let name = manager.resolve_str(*constructor);
    decl.constructors.iter().position(|c| c.name == name)
}

/// The arguments of an applied constructor, cloned out of the term graph so
/// that the manager can be borrowed mutably afterwards.
fn constructor_args(term: TermId, manager: &TermManager) -> Option<Vec<TermId>> {
    let node = manager.get(term)?;
    let TermKind::DtConstructor { args, .. } = &node.kind else {
        return None;
    };
    Some(args.to_vec())
}

/// The internal size measure of a datatype term.
fn dt_size(term: TermId, manager: &mut TermManager) -> TermId {
    let int_sort = manager.sorts.int_sort;
    let name = format!("{DT_SIZE_MEASURE}{}", term.raw());
    manager.mk_var(&name, int_sort)
}
