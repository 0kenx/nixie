//! CHC-COMP format parser
//!
//! Parses Constrained Horn Clauses in CHC-COMP format (SMT-LIB2 extension).
//!
//! CHC-COMP format:
//! - Predicates are declared as uninterpreted functions: `(declare-fun P (Int Bool) Bool)`
//! - Rules are asserted as Horn clauses: `(assert (forall vars (=> body head)))`,
//!   negated queries `(assert (forall vars (not body)))`, facts `(assert (forall vars (P ...)))`,
//!   or clausal disjunctions `(assert (forall vars (or (not (P ...)) ... (Q ...))))`.
//! - Queries have `false` as the head.
//!
//! Reference: <https://chc-comp.github.io>

use crate::chc::{ChcSystem, PredId, PredicateApp, RuleBody, RuleHead};
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::smtlib::{Command, parse_script};
use nixie_core::sort::SortId;
use rustc_hash::{FxHashMap, FxHashSet};
use thiserror::Error;
use tracing::{debug, warn};

/// Errors from CHC-COMP parsing
#[derive(Error, Debug)]
pub enum ChcCompError {
    /// SMT-LIB parse error
    #[error("SMT-LIB parse error: {0}")]
    ParseError(String),
    /// Invalid CHC format
    #[error("invalid CHC format: {0}")]
    InvalidFormat(String),
    /// Unsupported feature
    #[error("unsupported feature: {0}")]
    Unsupported(String),
    /// Predicate not found
    #[error("predicate not found: {0}")]
    PredicateNotFound(String),
}

/// CHC-COMP parser
pub struct ChcCompParser<'a> {
    /// Term manager
    terms: &'a mut TermManager,
    /// CHC system being built
    system: ChcSystem,
    /// Predicate name to ID mapping
    pred_map: FxHashMap<String, PredId>,
    /// Function symbol name to predicate ID mapping (including 0-arity predicates)
    func_to_pred: FxHashMap<String, PredId>,
}

impl<'a> ChcCompParser<'a> {
    /// Create a new CHC-COMP parser
    pub fn new(terms: &'a mut TermManager) -> Self {
        Self {
            terms,
            system: ChcSystem::new(),
            pred_map: FxHashMap::default(),
            func_to_pred: FxHashMap::default(),
        }
    }

    /// Parse a CHC-COMP file from a string
    pub fn parse(&mut self, input: &str) -> Result<ChcSystem, ChcCompError> {
        // Parse SMT-LIB2 commands
        let commands = match parse_script(input, self.terms) {
            Ok(cmds) => cmds,
            Err(e) => return Err(ChcCompError::ParseError(e.to_string())),
        };

        // Process commands
        for cmd in commands {
            self.process_command(cmd)?;
        }

        // Take ownership of the system
        Ok(std::mem::take(&mut self.system))
    }

    /// Process a single SMT-LIB2 command
    fn process_command(&mut self, cmd: Command) -> Result<(), ChcCompError> {
        match cmd {
            Command::SetLogic(logic) => {
                debug!("Set logic: {}", logic);
                if !logic.contains("HORN") && !logic.contains("ALL") {
                    warn!("Logic {} may not support Horn clauses", logic);
                }
                Ok(())
            }
            Command::DeclareFun(name, arg_sorts, ret_sort) => {
                self.declare_predicate(&name, arg_sorts, &ret_sort)
            }
            Command::DeclareConst(name, ret_sort) => {
                self.declare_predicate(&name, Vec::new(), &ret_sort)
            }
            Command::Assert(term) => self.process_assertion(term),
            // A recursive definition is the only thing constraining the
            // symbol it defines; dropping it here would solve a strictly
            // weaker problem. Reject honestly instead. (Upstream v0.3.3.)
            Command::DefineFunsRec(decls) => Err(ChcCompError::Unsupported(format!(
                "recursive function definitions ({} function(s), first: '{}')",
                decls.len(),
                decls.first().map(|d| d.name.as_str()).unwrap_or("?")
            ))),
            Command::CheckSat => {
                debug!("check-sat command (ignored in CHC parsing)");
                Ok(())
            }
            _ => {
                // Ignore metadata commands (`set-info`, `set-option`, `exit`, …).
                Ok(())
            }
        }
    }

    /// Declare a predicate
    fn declare_predicate(
        &mut self,
        name: &str,
        arg_sort_names: Vec<String>,
        ret_sort_name: &str,
    ) -> Result<(), ChcCompError> {
        // Parse argument sorts (reject unsupported sorts honestly).
        let mut arg_sorts = Vec::with_capacity(arg_sort_names.len());
        for s in &arg_sort_names {
            arg_sorts.push(self.parse_sort_name(s)?);
        }

        // Parse return sort
        let ret_sort = self.parse_sort_name(ret_sort_name)?;

        // CHC predicates must return Bool
        if ret_sort != self.terms.sorts.bool_sort {
            return Err(ChcCompError::InvalidFormat(format!(
                "Predicate {} must return Bool, not {}",
                name, ret_sort_name
            )));
        }

        // Declare the predicate
        let pred_id = self.system.declare_predicate(name, arg_sorts);
        self.pred_map.insert(name.to_string(), pred_id);
        self.func_to_pred.insert(name.to_string(), pred_id);

        debug!(
            "Declared predicate: {} with {} args",
            name,
            arg_sort_names.len()
        );
        Ok(())
    }

    /// Parse a sort name to SortId
    fn parse_sort_name(&mut self, name: &str) -> Result<SortId, ChcCompError> {
        match name {
            "Bool" => Ok(self.terms.sorts.bool_sort),
            "Int" => Ok(self.terms.sorts.int_sort),
            "Real" => Ok(self.terms.sorts.real_sort),
            _ => {
                // Check for BitVec
                if let Some(width_str) = name.strip_prefix("(_ BitVec ")
                    && let Some(width_str) = width_str.strip_suffix(')')
                    && let Ok(width) = width_str.trim().parse::<u32>()
                {
                    return Ok(self.terms.sorts.bitvec(width));
                }
                Err(ChcCompError::Unsupported(format!(
                    "unsupported CHC sort: {name}"
                )))
            }
        }
    }

    /// Process an assertion (Horn clause)
    fn process_assertion(&mut self, term: TermId) -> Result<(), ChcCompError> {
        debug!("Processing assertion (Horn clause)");
        let Some(term_data) = self.terms.get(term).cloned() else {
            return Err(ChcCompError::InvalidFormat(
                "Invalid term in assertion".to_string(),
            ));
        };

        match &term_data.kind {
            TermKind::Forall { vars, body, .. } => {
                let var_vec: Vec<(String, SortId)> = vars
                    .iter()
                    .map(|(name_spur, sort)| {
                        let name_str = self.terms.resolve_str(*name_spur).to_string();
                        (name_str, *sort)
                    })
                    .collect();
                let bound: FxHashSet<String> = var_vec.iter().map(|(n, _)| n.clone()).collect();
                self.process_horn_clause(*body, var_vec, &bound)
            }
            _ => {
                let bound = FxHashSet::default();
                self.process_horn_clause(term, Vec::new(), &bound)
            }
        }
    }

    /// Process a Horn clause body under universally quantified `vars`.
    fn process_horn_clause(
        &mut self,
        body: TermId,
        vars: Vec<(String, SortId)>,
        bound: &FxHashSet<String>,
    ) -> Result<(), ChcCompError> {
        nixie_core::stack_guard!(Err(ChcCompError::Unsupported(
            "stack budget exhausted".to_string()
        )));
        let Some(body_term) = self.terms.get(body).cloned() else {
            return Err(ChcCompError::InvalidFormat(
                "Invalid body in Horn clause".to_string(),
            ));
        };

        match &body_term.kind {
            TermKind::True => Ok(()),
            TermKind::False => {
                let t = self.terms.mk_true();
                self.system
                    .add_rule(vars, RuleBody::init(t), RuleHead::Query, None);
                Ok(())
            }
            TermKind::Forall {
                vars: inner_vars,
                body: inner_body,
                ..
            } => {
                let mut combined = vars;
                let mut combined_bound = bound.clone();
                for (name_spur, sort) in inner_vars {
                    let name = self.terms.resolve_str(*name_spur).to_string();
                    combined_bound.insert(name.clone());
                    combined.push((name, *sort));
                }
                self.process_horn_clause(*inner_body, combined, &combined_bound)
            }
            TermKind::Implies(lhs, rhs) => self.process_implication(*lhs, *rhs, vars, bound),
            TermKind::Not(inner) => {
                let false_term = self.terms.mk_false();
                self.process_implication(*inner, false_term, vars, bound)
            }
            TermKind::And(conjuncts) => {
                for &c in conjuncts {
                    self.process_horn_clause(c, vars.clone(), bound)?;
                }
                Ok(())
            }
            TermKind::Or(disjuncts) => self.process_clausal_or(disjuncts, vars, bound),
            _ => {
                if let Some(pred_app) = self.try_extract_predicate_app(body, bound) {
                    let rule_body = RuleBody::init(self.terms.mk_true());
                    self.system
                        .add_rule(vars, rule_body, RuleHead::Predicate(pred_app), None);
                    Ok(())
                } else if self.mentions_any_predicate(body, bound) {
                    Err(ChcCompError::Unsupported(
                        "predicate application in unsupported clause position".to_string(),
                    ))
                } else {
                    // Pure constraint `C` asserted globally is equivalent to `¬C ⇒ false`.
                    let neg = self.terms.mk_not(body);
                    let rule_body = RuleBody::init(neg);
                    self.system.add_rule(vars, rule_body, RuleHead::Query, None);
                    Ok(())
                }
            }
        }
    }

    /// Process a clausal Horn disjunction `(or l_1 ... l_k)`.
    fn process_clausal_or(
        &mut self,
        disjuncts: &[TermId],
        vars: Vec<(String, SortId)>,
        bound: &FxHashSet<String>,
    ) -> Result<(), ChcCompError> {
        let mut head_pred: Option<PredicateApp> = None;
        let mut body_preds: Vec<PredicateApp> = Vec::new();
        let mut body_constraints: Vec<TermId> = Vec::new();

        for &lit in disjuncts {
            if let Some(app) = self.try_extract_predicate_app(lit, bound) {
                if head_pred.is_some() {
                    return Err(ChcCompError::Unsupported(
                        "non-Horn clause with multiple positive predicates".to_string(),
                    ));
                }
                head_pred = Some(app);
                continue;
            }
            if let Some(node) = self.terms.get(lit).cloned()
                && let TermKind::Not(inner) = node.kind
            {
                let (preds, constr) = self.decompose_conjunction(inner, bound)?;
                body_preds.extend(preds);
                if constr != self.terms.mk_true() {
                    body_constraints.push(constr);
                }
                continue;
            }
            if self.mentions_any_predicate(lit, bound) {
                return Err(ChcCompError::Unsupported(
                    "predicate inside non-literal disjunct".to_string(),
                ));
            }
            let neg = self.terms.mk_not(lit);
            body_constraints.push(neg);
        }

        let constraint = match body_constraints.len() {
            0 => self.terms.mk_true(),
            1 => body_constraints[0],
            _ => self.terms.mk_and(body_constraints),
        };
        let rule_body = if body_preds.is_empty() {
            RuleBody::init(constraint)
        } else {
            RuleBody::new(body_preds, constraint)
        };
        let head = match head_pred {
            Some(app) => RuleHead::Predicate(app),
            None => RuleHead::Query,
        };
        self.system.add_rule(vars, rule_body, head, None);
        Ok(())
    }

    /// Process an implication (body => head)
    fn process_implication(
        &mut self,
        mut body_term: TermId,
        mut head_term: TermId,
        vars: Vec<(String, SortId)>,
        bound: &FxHashSet<String>,
    ) -> Result<(), ChcCompError> {
        nixie_core::stack_guard!(Err(ChcCompError::Unsupported(
            "stack budget exhausted".to_string()
        )));
        // Flatten curried implications: `A => (B => H)` == `(A ∧ B) => H`.
        while let Some(TermKind::Implies(inner_lhs, inner_rhs)) =
            self.terms.get(head_term).map(|t| t.kind.clone())
        {
            body_term = self.terms.mk_and([body_term, inner_lhs]);
            head_term = inner_rhs;
        }

        // Split conjunctive heads: `B => (H1 ∧ H2)` == `(B => H1) ∧ (B => H2)`.
        if let Some(TermKind::And(head_conjuncts)) =
            self.terms.get(head_term).map(|t| t.kind.clone())
        {
            for h in head_conjuncts {
                self.process_implication(body_term, h, vars.clone(), bound)?;
            }
            return Ok(());
        }

        // `B => true` is a tautology.
        if matches!(
            self.terms.get(head_term).map(|t| &t.kind),
            Some(TermKind::True)
        ) {
            return Ok(());
        }

        // `B => (not H)` == `(B ∧ H) => false`.
        if let Some(TermKind::Not(inner)) = self.terms.get(head_term).map(|t| t.kind.clone()) {
            let combined = self.terms.mk_and([body_term, inner]);
            let false_term = self.terms.mk_false();
            return self.process_implication(combined, false_term, vars, bound);
        }

        // Extract predicates and constraints from body.
        let (mut body_preds, mut body_constraint) = self.decompose_conjunction(body_term, bound)?;

        // Extract head.
        let head = if matches!(
            self.terms.get(head_term).map(|t| &t.kind),
            Some(TermKind::False)
        ) {
            RuleHead::Query
        } else if let Some(pred_app) = self.try_extract_predicate_app(head_term, bound) {
            RuleHead::Predicate(pred_app)
        } else if let Some(TermKind::Apply { func, .. }) =
            self.terms.get(head_term).map(|t| &t.kind)
        {
            let func_name = self.terms.resolve_str(*func).to_string();
            return Err(ChcCompError::PredicateNotFound(format!(
                "Unknown predicate in head: {}",
                func_name
            )));
        } else if !self.mentions_any_predicate(head_term, bound) {
            // Constraint head `B => C` is equivalent to `B ∧ ¬C => false`.
            let neg_head = self.terms.mk_not(head_term);
            body_constraint = if body_constraint == self.terms.mk_true() {
                neg_head
            } else {
                self.terms.mk_and([body_constraint, neg_head])
            };
            RuleHead::Query
        } else if let Some(TermKind::Or(disjuncts)) =
            self.terms.get(head_term).map(|t| t.kind.clone())
        {
            // `B => (or l_1 ... l_k)`: move negated literals into body.
            let mut head_pred: Option<PredicateApp> = None;
            let mut extra_constraints: Vec<TermId> = Vec::new();
            for lit in disjuncts {
                if let Some(app) = self.try_extract_predicate_app(lit, bound) {
                    if head_pred.is_some() {
                        return Err(ChcCompError::Unsupported(
                            "non-Horn head disjunction with multiple positive predicates"
                                .to_string(),
                        ));
                    }
                    head_pred = Some(app);
                } else if let Some(TermKind::Not(inner)) =
                    self.terms.get(lit).map(|t| t.kind.clone())
                {
                    let (ps, cs) = self.decompose_conjunction(inner, bound)?;
                    body_preds.extend(ps);
                    if cs != self.terms.mk_true() {
                        extra_constraints.push(cs);
                    }
                } else if !self.mentions_any_predicate(lit, bound) {
                    extra_constraints.push(self.terms.mk_not(lit));
                } else {
                    return Err(ChcCompError::Unsupported(
                        "predicate inside unsupported head disjunction".to_string(),
                    ));
                }
            }
            if !extra_constraints.is_empty() {
                let mut all = Vec::with_capacity(extra_constraints.len() + 1);
                if body_constraint != self.terms.mk_true() {
                    all.push(body_constraint);
                }
                all.extend(extra_constraints);
                body_constraint = if all.len() == 1 {
                    all[0]
                } else {
                    self.terms.mk_and(all)
                };
            }
            match head_pred {
                Some(app) => RuleHead::Predicate(app),
                None => RuleHead::Query,
            }
        } else {
            return Err(ChcCompError::Unsupported(
                "unsupported predicate occurrence in Horn clause head".to_string(),
            ));
        };

        // Build rule body
        let rule_body = if body_preds.is_empty() {
            RuleBody::init(body_constraint)
        } else {
            RuleBody::new(body_preds, body_constraint)
        };

        // Add rule to system
        self.system.add_rule(vars, rule_body, head, None);
        debug!("Added Horn clause rule");

        Ok(())
    }

    /// Decompose a conjunction into predicates and constraints.
    ///
    /// Rejects any stray predicate symbol buried inside a non-conjunctive
    /// constraint (e.g. under `or`/`not`/`ite`), which would otherwise leak
    /// into the SMT solver as an uninterpreted function.
    fn decompose_conjunction(
        &mut self,
        term: TermId,
        bound: &FxHashSet<String>,
    ) -> Result<(Vec<PredicateApp>, TermId), ChcCompError> {
        let mut predicates = Vec::new();
        let mut constraints = Vec::new();

        let conjuncts = self.collect_conjuncts(term);

        for conjunct in conjuncts {
            if let Some(pred_app) = self.try_extract_predicate_app(conjunct, bound) {
                predicates.push(pred_app);
            } else if self.mentions_any_predicate(conjunct, bound) {
                return Err(ChcCompError::Unsupported(
                    "predicate application nested inside non-conjunctive body formula".to_string(),
                ));
            } else {
                constraints.push(conjunct);
            }
        }

        let constraint = if constraints.is_empty() {
            self.terms.mk_true()
        } else if constraints.len() == 1 {
            constraints[0]
        } else {
            self.terms.mk_and(constraints)
        };

        Ok((predicates, constraint))
    }

    /// Collect conjuncts from a formula (flatten AND).
    fn collect_conjuncts(&self, term: TermId) -> Vec<TermId> {
        crate::walk::flatten_conjuncts(self.terms, term)
    }

    /// Try to extract a predicate application (including 0-arity predicates)
    /// from a term.
    fn try_extract_predicate_app(
        &self,
        term: TermId,
        bound: &FxHashSet<String>,
    ) -> Option<PredicateApp> {
        let term_data = self.terms.get(term)?;

        match &term_data.kind {
            TermKind::Apply { func, args } => {
                let func_name = self.terms.resolve_str(*func);
                let &pred_id = self.func_to_pred.get(func_name)?;
                let expected_arity = self.system.get_predicate(pred_id)?.arity();
                if args.len() == expected_arity {
                    Some(PredicateApp::new(pred_id, args.iter().copied()))
                } else {
                    None
                }
            }
            TermKind::Var(sym) => {
                let name = self.terms.resolve_str(*sym);
                if bound.contains(name) {
                    return None;
                }
                let &pred_id = self.func_to_pred.get(name)?;
                let expected_arity = self.system.get_predicate(pred_id)?.arity();
                if expected_arity == 0 {
                    Some(PredicateApp::new(pred_id, []))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Check iteratively whether any declared predicate symbol (not shadowed by
    /// `bound`) appears anywhere in `term`.
    fn mentions_any_predicate(&self, term: TermId, bound: &FxHashSet<String>) -> bool {
        if self.func_to_pred.is_empty() {
            return false;
        }
        crate::walk::any_node(self.terms, term, |_, kind| match kind {
            Some(TermKind::Apply { func, .. }) => {
                let name = self.terms.resolve_str(*func);
                self.func_to_pred.contains_key(name)
            }
            Some(TermKind::Var(sym)) => {
                let name = self.terms.resolve_str(*sym);
                !bound.contains(name) && self.func_to_pred.contains_key(name)
            }
            _ => false,
        })
    }
}

#[cfg(test)]
mod tests;
