//! `Lowerer`: the temporal half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl<'a> Lowerer<'a> {
    /// Lower a **temporal-level** formula to its structure (issue #29).
    ///
    /// The kernel has no temporal operators – by design – so this does not
    /// return a kernel term. It returns the formula's temporal skeleton
    /// ([`Temporal`]): the propositional connectives over `[]`/`<>`, with
    /// every **state-level leaf** lowered by the ordinary [`Self::lower`]
    /// (full inlining, instance substitution and typing).
    ///
    /// A name that names a temporal-level definition is expanded here, so a
    /// `[]` hidden behind a definition (`Liveness == [](…)`) is seen; a
    /// state-level name is a leaf and is lowered as one. `levels` is the
    /// module's level report; an unresolved level for a referenced name is
    /// refused, not guessed. `module` is the module the names resolve in.
    ///
    /// Refused by name: primes inside a leaf, `WF_`/`SF_`, `\AA`/`\EE`,
    /// `-+->`, `\cdot`, and `[A]_v` / `<<A>>_v` (action-level leaves).
    /// Each is a construct the lasso encoding has no tableau rule for;
    /// declining is the honest answer, where dropping one would check a
    /// different property.
    pub fn lower_temporal(
        &mut self,
        module: &'a Module,
        expr: &'a Expr,
        levels: &nixie_tla_syntax::LevelReport,
    ) -> Result<Temporal> {
        self.lower_module = Some(module);
        let before = self.step_budget;
        let out = self.temporal_walk(expr, levels, expr.span);
        self.step_budget = before;
        out
    }

    /// One node of the temporal walk. The nesting is the formula's own
    /// depth – bounded by the step budget's sibling, since a deep `[]…[]`
    /// chain is legal TLA+ – but the walk is structural and each leaf goes
    /// through the ordinary, stack-based lowering, so only the *skeleton*
    /// recurses, and its depth is the syntax's.
    pub(crate) fn temporal_walk(
        &mut self,
        expr: &'a Expr,
        levels: &nixie_tla_syntax::LevelReport,
        span: nixie_tla_syntax::Span,
    ) -> Result<Temporal> {
        use nixie_tla_syntax::ExprKind;
        let refuse = |what: &str, why: &str| Err(LowerError::unsupported(what, why, span));
        // The skeleton's recursion is the formula's own depth; a deep
        // `[]…[]` chain is legal TLA+, so it is bounded by the budget the
        // lowering loop uses, and refuses past it rather than overflowing
        // the stack.
        if self.step_budget == 0 {
            return refuse(
                "a temporal formula",
                "its temporal nesting exceeds the lowering budget",
            );
        }
        self.step_budget -= 1;
        // Parentheses and labels are transparent: `[](P => Q)`'s operand
        // is a `Paren`, and a leaf under a label is the same leaf.
        if let ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } = &expr.kind {
            return self.temporal_walk(inner, levels, span);
        }
        match &expr.kind {
            ExprKind::Prefix { op, operand, .. } if op == "[]" || op == "<>" => {
                let inner = Self::transparent(operand);
                // An **action-level** operand with no temporal operator
                // inside is one leaf, read on each step: `<>(<<x' = x + 1>>_x)`,
                // `<>[]([x' = x + 1]_x)` (`TemporalPropsOverActions.tla`).
                // The tableau states a box/diamond node's equations in
                // `Next` alone, on the current state and the next one, which
                // is exactly where an action means anything – the reading
                // Apalache's `TableauEncoder` gives the actions it finds
                // here. Deeper than that, under a propositional node, an
                // action leaf would reach an `Init` equation, where a prime
                // means nothing: refused by name below.
                let arg = if !self.is_temporal_kind(inner, levels, false)
                    && Self::has_prime_or_action(inner)
                {
                    Temporal::Node(self.lower_action_leaf(inner)?)
                } else {
                    self.temporal_walk(inner, levels, span)?
                };
                Ok(if op == "[]" {
                    Temporal::Always(Box::new(arg))
                } else {
                    Temporal::Eventually(Box::new(arg))
                })
            }
            // `A /\ B` and `A \/ B` with a temporal operand are
            // propositional tableau nodes over their operands' nodes
            // (`NestedTemporalInBool.tla`: `[](y < 1 \/ <>(y = 1))`, and
            // `x = 0 /\ []TRUE` in `NoTemporalOperatorsInTemporalProp`). The
            // parser delivers these connectives as infix operators; only a
            // bulleted list was read before.
            ExprKind::Infix { op, lhs, rhs, .. }
                if matches!(op.as_str(), "/\\" | "\\/")
                    && (self.is_temporal(lhs, levels) || self.is_temporal(rhs, levels)) =>
            {
                let l = Box::new(self.temporal_walk(lhs, levels, span)?);
                let r = Box::new(self.temporal_walk(rhs, levels, span)?);
                Ok(if op == "/\\" {
                    Temporal::And(l, r)
                } else {
                    Temporal::Or(l, r)
                })
            }
            // A `LET` around the temporal structure (`LetIn.tla` writes
            // `LET Plus(a, b) == a + b IN LET var1 == x IN []<>(…)`): its
            // definitions are in scope for the state-level leaves below, as
            // they are for an ordinary lowering. Apalache's inliner removes
            // every `LET` before its temporal pass sees the formula.
            ExprKind::Let { defs, body } => {
                let (saved, saved_insts) = self.enter_let(defs)?;
                // Which of the definitions are temporal-level themselves – a
                // zero-argument operator whose body is – so a use of it in
                // the body is expanded rather than lowered as a leaf. In
                // source order, so a definition may name an earlier one.
                let mut temporal_defs: Vec<String> = Vec::new();
                for d in defs {
                    if let nixie_tla_syntax::UnitKind::OpDef {
                        name, params, body, ..
                    } = &d.kind
                        && params.is_empty()
                        && self.is_temporal(body, levels)
                    {
                        self.let_temporal.insert(name.name.clone());
                        temporal_defs.push(name.name.clone());
                    }
                }
                let out = self.temporal_walk(body, levels, span);
                for name in temporal_defs {
                    self.let_temporal.remove(&name);
                }
                self.exit_let((saved, saved_insts));
                out
            }
            ExprKind::Prefix { op, operand, .. } if op == "~" => {
                // `~` is propositional only if its operand is temporal; a
                // state-level `~P` is a leaf.
                if self.is_temporal(operand, levels) {
                    Ok(Temporal::Not(Box::new(
                        self.temporal_walk(operand, levels, span)?,
                    )))
                } else {
                    Ok(Temporal::Node(self.lower(expr)?))
                }
            }
            ExprKind::Prefix { op, .. } if op == "ENABLED" => refuse(
                "`ENABLED`",
                "it is action-level; the lasso encoding has no tableau rule for it",
            ),
            // `F ~> G` is `[](F => <>G)` – its definition (*Specifying
            // Systems* §8.1), which the tableau encodes.
            ExprKind::Infix { op, lhs, rhs, .. } if op == "~>" => {
                let f = self.temporal_walk(lhs, levels, span)?;
                let g = self.temporal_walk(rhs, levels, span)?;
                Ok(Temporal::Always(Box::new(Temporal::Implies(
                    Box::new(f),
                    Box::new(Temporal::Eventually(Box::new(g))),
                ))))
            }
            // `\A x \in S : T` / `\E x \in S : T` around a temporal `T`,
            // over a set the constants decide: the conjunction (disjunction)
            // of its instances, which is how TLC reads it.
            ExprKind::Quant { kind, bounds, body } if self.is_temporal(body, levels) => {
                self.temporal_quantifier(*kind, bounds, body, levels, span)
            }
            ExprKind::Infix { op, lhs, rhs, .. } if matches!(op.as_str(), "-+->" | "\\cdot") => {
                let what = match op.as_str() {
                    "-+->" => "`-+->`",
                    _ => "`\\cdot`",
                };
                refuse(
                    what,
                    "it relates behaviours or actions; rewrite `F ~> G` as `[](F => <> G)`, \
                     which the tableau encodes",
                )
            }
            ExprKind::Infix { op, lhs, rhs, .. }
                if matches!(op.as_str(), "=>" | "<=>")
                    && (self.is_temporal(lhs, levels) || self.is_temporal(rhs, levels)) =>
            {
                let l = Box::new(self.temporal_walk(lhs, levels, span)?);
                let r = Box::new(self.temporal_walk(rhs, levels, span)?);
                Ok(if op == "=>" {
                    Temporal::Implies(l, r)
                } else {
                    Temporal::Equiv(l, r)
                })
            }
            ExprKind::Junction { kind, items }
                if items.iter().any(|i| self.is_temporal(i, levels)) =>
            {
                use nixie_tla_syntax::ast::Junct;
                let fold = |a: Temporal, b: Temporal, and: bool| {
                    if and {
                        Temporal::And(Box::new(a), Box::new(b))
                    } else {
                        Temporal::Or(Box::new(a), Box::new(b))
                    }
                };
                let and = matches!(kind, Junct::And);
                let mut it = items.iter();
                let first = it.next().expect("a junction has at least one item");
                let mut acc = self.temporal_walk(first, levels, span)?;
                for item in it {
                    acc = fold(acc, self.temporal_walk(item, levels, span)?, and);
                }
                Ok(acc)
            }
            ExprKind::If {
                cond,
                then_branch,
                else_branch,
            } if [cond, then_branch, else_branch]
                .iter()
                .any(|e| self.is_temporal(e, levels)) =>
            {
                Ok(Temporal::Ite(
                    Box::new(self.temporal_walk(cond, levels, span)?),
                    Box::new(self.temporal_walk(then_branch, levels, span)?),
                    Box::new(self.temporal_walk(else_branch, levels, span)?),
                ))
            }
            ExprKind::Name(_) if self.is_temporal(expr, levels) => {
                // A temporal-level definition: expand its body right here,
                // so the tableau sees the `[]`/`<>` it hides.
                let nixie_tla_syntax::ExprKind::Name(q) = &expr.kind else {
                    unreachable!("matched Name above");
                };
                let name = q.path.last().map_or(String::new(), |i| i.name.clone());
                // A `LET`-bound definition of that name is in scope first
                // (`LET T == [](…) IN T /\ P`), as it is for an ordinary
                // lowering; then the module's own.
                let scoped = self
                    .defs
                    .get(&name)
                    .filter(|d| d.params.is_empty())
                    .map(|d| d.body);
                let body = match scoped {
                    Some(body) => body,
                    None => {
                        self.lower_module
                            .ok_or_else(|| {
                                LowerError::unsupported(
                                    &format!("`{name}`"),
                                    "a temporal-level name with no module to resolve against",
                                    span,
                                )
                            })?
                            .units
                            .iter()
                            .find_map(|u| match &u.kind {
                                nixie_tla_syntax::UnitKind::OpDef { name: n, body, .. }
                                    if n.name == name =>
                                {
                                    Some(body)
                                }
                                _ => None,
                            })
                            .ok_or_else(|| {
                                LowerError::unsupported(
                                    &format!("`{name}`"),
                                    "a temporal-level name with no operator definition in this                                      module",
                                    span,
                                )
                            })?
                    }
                };
                self.temporal_walk(body, levels, span)
            }
            ExprKind::Fairness { .. } => refuse(
                "a fairness condition (`WF_` / `SF_`)",
                "the lasso encoding has no fairness rule; Apalache refuses it too. \
                 Dropping it would invent counterexamples, so it is declined",
            ),
            // `\AA x : P` / `\EE x : P` – an **unbounded** quantifier is
            // how the parser delivers the temporal kinds.
            ExprKind::UnboundedQuant { .. } => refuse(
                "a temporal quantifier (`\\AA` / `\\EE`)",
                "the lasso encoding has no tableau rule for it",
            ),
            ExprKind::Action { .. } => refuse(
                "a subscripted action (`[A]_v` / `<<A>>_v`)",
                "it is action-level; the lasso encoding has no tableau rule for it",
            ),
            ExprKind::Postfix { op, .. } if op == "'" => refuse(
                "a primed expression",
                "temporal properties here take state predicates as leaves; an action-level \
                 leaf has no tableau rule",
            ),
            _ => {
                // A state-level leaf: it must not contain a prime anywhere
                // below (an action-level leaf has no tableau rule). The
                // check is explicit-stack over the leaf's own syntax.
                if Self::has_prime_or_action(expr) {
                    return refuse(
                        "a primed or action-level expression",
                        "temporal properties here take state predicates as leaves; an \
                         action-level leaf has no tableau rule",
                    );
                }
                Ok(Temporal::Node(self.lower(expr)?))
            }
        }
    }

    /// A bounded quantifier around a temporal formula, expanded over the
    /// members of its domain: each instance is the body with the bound
    /// names bound to a member's literal, and the instances are conjoined
    /// (`\A`) or disjoined (`\E`). The domain must evaluate to a set from
    /// the constants alone; one that depends on the state is refused by
    /// name, since the quantifier would then range over a different set in
    /// each state of the behaviour.
    fn temporal_quantifier(
        &mut self,
        kind: nixie_tla_syntax::ast::QuantKind,
        bounds: &'a [nixie_tla_syntax::ast::Bound],
        body: &'a Expr,
        levels: &nixie_tla_syntax::LevelReport,
        span: nixie_tla_syntax::Span,
    ) -> Result<Temporal> {
        use nixie_tla_syntax::ast::{Pattern, QuantKind};
        // One name per bound variable, with its members.
        let mut names: Vec<(String, Vec<KeraRef>)> = Vec::new();
        for b in bounds {
            let dom = self.lower(&b.domain)?;
            let members = match crate::Evaluator::new().eval(&dom) {
                Ok(crate::Value::Set(m)) => m,
                Ok(other) => {
                    return Err(LowerError::unsupported(
                        "a quantifier around a temporal formula",
                        &format!("its domain is {}, not a set", other.kind()),
                        b.domain.span,
                    ));
                }
                Err(e) => {
                    return Err(LowerError::unsupported(
                        "a quantifier around a temporal formula",
                        &format!(
                            "its domain must be a set the constants decide, to expand the \
                             quantifier into its instances ({e})"
                        ),
                        b.domain.span,
                    ));
                }
            };
            let mut lits = Vec::with_capacity(members.len());
            for m in members.iter() {
                lits.push(crate::kera::value_literal(m).ok_or_else(|| {
                    LowerError::unsupported(
                        "a quantifier around a temporal formula",
                        "a member of its domain is a function with no literal form",
                        b.domain.span,
                    )
                })?);
            }
            for p in &b.patterns {
                match p {
                    Pattern::Name(id) => names.push((id.name.clone(), lits.clone())),
                    Pattern::Tuple(_) => {
                        return Err(LowerError::unsupported(
                            "a tuple pattern in a quantifier around a temporal formula",
                            "only plain bound names are expanded",
                            span,
                        ));
                    }
                }
            }
        }
        // Every combination of members, in order.
        let mut combos: Vec<Vec<KeraRef>> = vec![Vec::new()];
        for (_, lits) in &names {
            let mut next = Vec::with_capacity(combos.len() * lits.len());
            for c in &combos {
                for l in lits {
                    let mut c2 = c.clone();
                    c2.push(Rc::clone(l));
                    next.push(c2);
                }
            }
            combos = next;
        }
        let forall = matches!(kind, QuantKind::Forall);
        let mut acc: Option<Temporal> = None;
        for combo in combos {
            let scope: HashMap<String, Binding<'a>> = names
                .iter()
                .zip(combo)
                .map(|((n, _), lit)| (n.clone(), Binding::Value(lit)))
                .collect();
            self.enter_scoped(&None, scope);
            let inst = self.temporal_walk(body, levels, span);
            self.leave_scoped();
            let inst = inst?;
            acc = Some(match acc {
                None => inst,
                Some(a) if forall => Temporal::And(Box::new(a), Box::new(inst)),
                Some(a) => Temporal::Or(Box::new(a), Box::new(inst)),
            });
        }
        // The empty domain: `\A` is TRUE, `\E` is FALSE.
        Ok(acc.unwrap_or_else(|| Temporal::Node(Kera::Bool(forall).rc())))
    }

    /// An expression without its parentheses and labels.
    pub(crate) fn transparent(mut e: &'a Expr) -> &'a Expr {
        while let ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } = &e.kind {
            e = inner;
        }
        e
    }

    /// Lower an action-level operand of `[]`/`<>` as one leaf: the ordinary
    /// lowering, with `[A]_v` and `<<A>>_v` read as step terms for this one
    /// expression (`action_leaves`).
    pub(crate) fn lower_action_leaf(&mut self, expr: &'a Expr) -> Result<KeraRef> {
        self.action_leaves = true;
        let out = self.lower(expr);
        self.action_leaves = false;
        out
    }

    /// `UNCHANGED v` as a step term: componentwise for a tuple, as
    /// `UNCHANGED <<a, b>>` is.
    pub(crate) fn step_unchanged(subscript: &KeraRef) -> KeraRef {
        let same = |x: &KeraRef| Kera::Eq(Kera::Prime(Rc::clone(x)).rc(), Rc::clone(x)).rc();
        if let Kera::Tuple(items) = subscript.as_ref() {
            return Kera::And(items.iter().map(same).collect()).rc();
        }
        same(subscript)
    }

    /// `v' # v` as a step term: for a tuple, **some** component changes –
    /// the exact negation of [`Self::step_unchanged`], as `<<A>>_<<a, b>>`
    /// is `A /\ (a' # a \/ b' # b)`, not `A /\ a' # a /\ b' # b`.
    pub(crate) fn step_changed(subscript: &KeraRef) -> KeraRef {
        if let Kera::Tuple(items) = subscript.as_ref() {
            return Kera::Or(items.iter().map(Self::differs).collect()).rc();
        }
        Self::differs(subscript)
    }

    /// `x' # x`.
    pub(crate) fn differs(x: &KeraRef) -> KeraRef {
        Kera::Not(Kera::Eq(Kera::Prime(Rc::clone(x)).rc(), Rc::clone(x)).rc()).rc()
    }

    /// Whether a state-level leaf hides a prime, an `ENABLED`, a
    /// subscripted action or a fairness construct below an ordinary
    /// operator – `~(x' = x)`, `x' + 1 > y`, `ENABLED A`. Explicit-stack.
    pub(crate) fn has_prime_or_action(expr: &Expr) -> bool {
        let mut work = vec![expr];
        while let Some(e) = work.pop() {
            match &e.kind {
                ExprKind::Postfix { op, .. } if op == "'" => return true,
                ExprKind::Prefix { op, .. } if op == "ENABLED" => return true,
                ExprKind::Action { .. } | ExprKind::Fairness { .. } => return true,
                _ => work.extend(e.subexprs()),
            }
        }
        false
    }

    /// Whether an expression is temporal-level: by its own operator, or by
    /// the level of the (sole) name it is. A level that could not be
    /// resolved is **not** temporal – the leaf then lowers, and the lowering
    /// refuses what it cannot do, by name.
    ///
    /// [`Self::is_temporal`] is this with an **action** counted as not
    /// state-level, which is how a parent node decides that it needs a
    /// tableau node; with `actions` false an action is action-level, one
    /// level below temporal, and a box's or a diamond's action operand is a
    /// leaf of the tableau rather than a node there is no rule for.
    pub(crate) fn is_temporal(&self, expr: &Expr, levels: &nixie_tla_syntax::LevelReport) -> bool {
        self.is_temporal_kind(expr, levels, true)
    }

    /// [`Self::is_temporal`] with the action reading chosen by `actions`.
    pub(crate) fn is_temporal_kind(
        &self,
        expr: &Expr,
        levels: &nixie_tla_syntax::LevelReport,
        actions: bool,
    ) -> bool {
        use nixie_tla_syntax::{ExprKind, Level};
        let mut work = vec![expr];
        while let Some(e) = work.pop() {
            match &e.kind {
                ExprKind::Prefix { op, operand, .. } => {
                    if matches!(op.as_str(), "[]" | "<>") {
                        return true;
                    }
                    work.push(operand);
                }
                ExprKind::Infix { op, lhs, rhs, .. } => {
                    if matches!(op.as_str(), "~>" | "-+->" | "\\cdot") {
                        return true;
                    }
                    work.push(lhs);
                    work.push(rhs);
                }
                ExprKind::Action { .. } if !actions => {}
                ExprKind::Fairness { .. }
                | ExprKind::Action { .. }
                | ExprKind::UnboundedQuant { .. } => {
                    return true;
                }
                ExprKind::Name(q) => {
                    let name = q.path.last().map_or(String::new(), |i| i.name.clone());
                    if levels.level_of(&name) == Some(Level::Temporal)
                        || self.let_temporal.contains(&name)
                    {
                        return true;
                    }
                }
                ExprKind::Junction { items, .. } => work.extend(items.iter()),
                ExprKind::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    work.push(cond);
                    work.push(then_branch);
                    work.push(else_branch);
                }
                ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } => work.push(inner),
                // A bounded quantifier or a `LET` around a temporal formula is
                // temporal by its body, which the walk expands into instances
                // and enters. Read as state-level, a conjunction holding one
                // was lowered whole as a state formula, and met the `<>`.
                ExprKind::Quant { body, .. } | ExprKind::Let { body, .. } => work.push(body),
                _ => {}
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::Temporal;
    use crate::Lowerer;
    use nixie_tla_syntax::ast::UnitKind;

    /// The `[]` nodes of a lowered property.
    fn always(t: &Temporal) -> usize {
        match t {
            Temporal::Always(x) => 1 + always(x),
            Temporal::Eventually(x) => always(x),
            Temporal::Not(x) => always(x),
            Temporal::And(a, b)
            | Temporal::Or(a, b)
            | Temporal::Implies(a, b)
            | Temporal::Equiv(a, b) => always(a) + always(b),
            Temporal::Ite(c, x, y) => always(c) + always(x) + always(y),
            Temporal::Node(_) => 0,
        }
    }

    /// A conjunction holding quantified temporal formulas lowers as the
    /// conjunction of their instances. Read as state-level, a quantifier
    /// under a conjunction made the whole property one state formula, which
    /// the lowering refused: "the temporal operator `[]` has no kernel
    /// form" – a property of the corpus, with seventeen cells.
    #[test]
    fn a_quantified_temporal_formula_under_a_conjunction_is_temporal() {
        let src = "---- MODULE M ----\nEXTENDS Naturals\nD == /\\ \\A p \\in {1, 2, 3} : [](p > 0)\n     /\\ \\A p \\in {1, 2, 3} : [](p > 1)\n====\n";
        let parsed = nixie_tla_syntax::parse_file(src).expect("parses");
        let module = parsed.module;
        let levels = nixie_tla_syntax::level::check_module(&module);
        let d = module
            .units
            .iter()
            .find_map(|u| match &u.kind {
                UnitKind::OpDef { name, body, .. } if name.name == "D" => Some(body),
                _ => None,
            })
            .expect("`D` is defined");
        let mut low = Lowerer::new();
        low.add_module(&module);
        let out = low.lower_temporal(&module, d, &levels).expect("lowers");
        assert_eq!(always(&out), 6, "{out:?}");
    }
}
