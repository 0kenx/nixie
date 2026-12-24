//! `Lowerer`: the modules half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

/// An instance's substitutions ([`Lowerer::instance_substitutions`]): the
/// names replaced by values, the operators, and the values' sources.
type Substitutions<'a> = (
    Vec<String>,
    Vec<(String, OpSubst<'a>)>,
    Vec<SubstSource<'a>>,
);

/// Function definitions by their names: the bounds and the body.
type Functions<'a> = HashMap<&'a str, (&'a [Bound], &'a Expr)>;

/// What a module extends, transitively.
pub(crate) struct Reach<'a> {
    /// The module and those it extends, nearest first, but for the built-in
    /// ones.
    modules: Vec<&'a Module>,
    /// The constants and variables of `modules`, each once, in their order.
    own: Vec<&'a str>,
    /// The arity each constant of `modules` is declared with, the nearest's.
    arities: HashMap<&'a str, usize>,
    /// Per module of `modules`: the functions it defines, `f[x \in S] == e`.
    funs: Vec<Functions<'a>>,
    /// The constants and variables any of them declares, the built-in ones'
    /// included.
    declares: crate::eval::Set<&'a str>,
}

impl Reach<'_> {
    /// How many arguments the declared constant `name` takes: none for a
    /// value, and for what is no constant.
    fn arity(&self, name: &str) -> usize {
        self.arities.get(name).copied().unwrap_or(0)
    }
}

impl<'a> Lowerer<'a> {
    /// Register every operator definition in `module` for inlining.
    ///
    /// Definitions are registered in source order, so a later definition can
    /// use an earlier one – which is all TLA+ permits anyway.
    pub fn add_module(&mut self, module: &'a Module) {
        self.index_module(module);
        for unit in &module.units {
            self.add_unit(unit);
        }
    }

    /// Index a module without making its definitions visible.
    ///
    /// Visibility is the whole point of the distinction. A module reached only
    /// through `INSTANCE` must **not** contribute to the flat name space: its
    /// definitions mean something only under that instance's substitution, and
    /// letting them resolve directly would silently use the *unsubstituted*
    /// body – reading the wrong module's variables.
    pub fn index_module(&mut self, module: &'a Module) {
        nixie_base::stack_guard!();
        self.modules.insert(module.name.name.clone(), module);
        self.reaches.get_mut().clear();
        // Nested modules are registered in their own right, and FIRST:
        // `I == INSTANCE inner` names one, and an `INSTANCE` unit in this
        // module resolves its target while `add_instance_unit` walks the
        // units below. Before this they were silently invisible – the
        // instance target was never found and `add_instance_unit` returned
        // quietly, the exact silent-gap shape this codebase refuses
        // elsewhere. Registering is safe because an instance target
        // resolves *only* through the instance machinery: a nested module's
        // definitions never join the flat name space.
        for unit in &module.units {
            if let UnitKind::Submodule(sub) = &unit.kind {
                self.index_module(sub);
            }
        }
        for unit in &module.units {
            self.add_instance_unit(module, unit);
        }
        // A per-module view, so that a definition reached through an instance
        // resolves its own module's names rather than the root's.
        let mut own: HashMap<String, Def<'a>> = HashMap::default();
        for unit in &module.units {
            if let UnitKind::OpDef {
                name, params, body, ..
            } = &unit.kind
            {
                own.insert(
                    name.name.clone(),
                    Def {
                        params: params
                            .iter()
                            .map(|p| (p.name.name.clone(), p.arity))
                            .collect(),
                        body,
                        cacheable: true,
                    },
                );
            }
        }
        self.module_defs.insert(module.name.name.clone(), own);
    }

    pub(crate) fn add_instance_unit(&mut self, module: &'a Module, unit: &'a Unit) {
        let (name, params, instance) = match &unit.kind {
            UnitKind::ModuleDef {
                name,
                params,
                instance,
                ..
            } => (
                Some(name.name.clone()),
                params.iter().map(|p| p.name.name.clone()).collect(),
                instance,
            ),
            UnitKind::Instance { instance, .. } => (None, Vec::new(), instance),
            _ => return,
        };
        let Some(target) = self.modules.get(&instance.module.name).copied() else {
            // An `INSTANCE` of a **built-in** module – `INSTANCE Apalache`
            // (`TestSequencesExt.tla`), `INSTANCE Bags` inside the
            // community `BagsExt` – has no text to look through, and needs
            // none: its members are the built-in operators, which a bare
            // name already lowers. Registered with the instantiating module
            // as a stand-in that is never looked through (see
            // [`Instantiation::builtin`]); a `WITH` clause on it substitutes
            // for nothing the module declares, and is reported.
            if builtin_module(&instance.module.name) {
                if !instance.substitutions.is_empty() {
                    self.builtin_with
                        .push((instance.module.name.clone(), unit.span));
                }
                let inst = Instantiation {
                    module,
                    source: Some(module),
                    with: Vec::new(),
                    params,
                    builtin: true,
                };
                match name {
                    Some(n) => {
                        self.declare_instance(module, n, inst);
                    }
                    None => self.open_instances.push(inst),
                }
                return;
            }
            // The instantiated module was not loaded. That is an error to
            // report *now*, at registration, with the instance's own span –
            // a use of it would fail much later with a name error that
            // points at the use, not at the cause. (The previous behaviour
            // – return quietly and let a use fail – is exactly the
            // silent-drop class `spec/system/smtlib.md` §1.2 forbids.)
            self.missing_instances
                .push((instance.module.name.clone(), unit.span));
            return;
        };
        let inst = Instantiation {
            module: target,
            source: Some(module),
            with: instance
                .substitutions
                .iter()
                .map(|(n, e)| (n.name.clone(), e))
                .collect(),
            params,
            builtin: false,
        };
        match name {
            Some(n) => {
                self.declare_instance(module, n, inst);
            }
            None => self.open_instances.push(inst),
        }
    }

    pub(crate) fn add_unit(&mut self, unit: &'a Unit) {
        match &unit.kind {
            UnitKind::OpDef {
                name, params, body, ..
            } => {
                self.defs.insert(
                    name.name.clone(),
                    Def {
                        params: params
                            .iter()
                            .map(|p| (p.name.name.clone(), p.arity))
                            .collect(),
                        body,
                        cacheable: true,
                    },
                );
            }
            // A function definition `f[x \in S] == e` denotes the function
            // itself, not an operator, so it is expanded as `[x \in S |-> e]`
            // wherever `f` is used.
            UnitKind::FnDef {
                name, bounds, body, ..
            } => {
                self.funs
                    .insert(name.name.clone(), (bounds.as_slice(), body));
            }
            UnitKind::ConstantDecl(_)
            | UnitKind::VariableDecl(_)
            | UnitKind::Recursive(_)
            | UnitKind::Extends(_)
            | UnitKind::Instance { .. }
            | UnitKind::ModuleDef { .. }
            | UnitKind::Assume { .. }
            | UnitKind::Theorem { .. }
            | UnitKind::ProofDirective(_)
            | UnitKind::Separator
            | UnitKind::Submodule(_) => {}
        }
    }

    /// Register every module of a loaded spec, dependency-first.
    ///
    /// Without this a spec's imports are invisible and `Sequences`' `\o`,
    /// `TLC`'s `:>` and every operator a module extends fail to lower. The
    /// order matters: `LoadedSpec::modules` is dependency-first, so the root's
    /// own definitions are registered last and shadow anything it extends –
    /// which is what TLA+ means by overriding.
    /// The \`INSTANCE\` targets that could not be resolved, with their
    /// spans. Empty is the good case; a non-empty list is the caller's to
    /// report, because it names a defect in the specification (a module
    /// that was never defined), not a limitation of the checker.
    #[must_use]
    pub fn missing_instances(&self) -> &[(String, Span)] {
        &self.missing_instances
    }

    /// Every `INSTANCE` the lowering cannot honour, with the reason: a
    /// target that never resolved, or a `WITH` clause on a built-in module.
    pub fn instance_problems(&self) -> Vec<(String, Span, String)> {
        self.missing_instances
            .iter()
            .map(|(n, s)| {
                (
                    n.clone(),
                    *s,
                    "is neither defined in this file nor loaded from the search path".to_string(),
                )
            })
            .chain(self.builtin_with.iter().map(|(n, s)| {
                (
                    n.clone(),
                    *s,
                    "is a built-in module: it declares nothing a `WITH` clause could substitute"
                        .to_string(),
                )
            }))
            .collect()
    }

    /// Note every `RECURSIVE`-declared name and every self-referential
    /// definition, so the inline limit can name recursion as the cause.
    pub(crate) fn collect_recursive(&mut self, module: &'a Module) {
        nixie_base::stack_guard!();
        for unit in &module.units {
            if let UnitKind::Recursive(decls) = &unit.kind {
                for d in decls {
                    self.recursive_names.insert(d.name.name.clone());
                }
            }
            if let UnitKind::OpDef { name, body, .. } = &unit.kind
                && mentions_name(body, &name.name)
            {
                self.recursive_names.insert(name.name.clone());
            }
            if let UnitKind::Submodule(sub) = &unit.kind {
                self.collect_recursive(sub);
            }
        }
    }

    /// Index every module of a loaded specification: modules first, then
    /// instances, then the recursion census. Called once per
    /// []; a second call would re-register the same names, which
    /// is harmless but wasted.
    pub fn add_spec(&mut self, spec: &'a nixie_tla_syntax::LoadedSpec) {
        // Two passes: every module must be findable before any `INSTANCE` is
        // resolved, since a module may instantiate one that appears later.
        for (name, module) in &spec.modules {
            self.modules.insert(name.clone(), module);
        }
        self.reaches.get_mut().clear();
        for (_, module) in &spec.modules {
            self.index_module(module);
            self.collect_recursive(module);
        }
        // Only the root and what it *extends* contribute visible names.
        // `EXTENDS` re-exports, so the closure is taken transitively; an
        // `INSTANCE` target reached along the way does not join it.
        self.root = spec
            .modules
            .iter()
            .find(|(n, _)| *n == spec.root)
            .map(|(_, m)| m)
            .or(self.root);
        let mut visible: Vec<&str> = vec![spec.root.as_str()];
        let mut i = 0;
        while i < visible.len() {
            let Some((_, m)) = spec.modules.iter().find(|(n, _)| n == visible[i]) else {
                i += 1;
                continue;
            };
            for dep in m.extends() {
                if !visible.iter().any(|v| *v == dep.name) {
                    visible.push(&dep.name);
                }
            }
            i += 1;
        }
        // Dependency-first, so the root's own definitions are registered last
        // and shadow anything it extends – which is what overriding means.
        for (name, module) in &spec.modules {
            if visible.iter().any(|v| *v == name) {
                for unit in &module.units {
                    self.add_unit(unit);
                }
            }
        }
    }

    /// Lower the body of the named top-level definition.
    ///
    /// # Errors
    ///
    /// Returns [`LowerErrorKind::Unsupported`] if there is no such definition,
    /// or the first lowering error.
    /// Whether `qualifier` names an `INSTANCE` of a built-in module, whose
    /// members are the built-in operators (see [`Instantiation::builtin`]).
    pub(crate) fn is_builtin_instance(&self, qualifier: &str) -> bool {
        self.instance(qualifier).is_some_and(|i| i.builtin)
    }

    /// Whether `name` is a nullary member of some **unnamed** instance –
    /// visible unprefixed, which is what a role names.
    #[must_use]
    pub fn open_instances_visible(&self, name: &str) -> bool {
        self.open_instances.iter().any(|i| {
            !i.builtin
                && self
                    .module_defs
                    .get(&i.module.name.name)
                    .is_some_and(|m| m.get(name).is_some_and(|d| d.params.is_empty()))
        })
    }

    /// The user's definition of the operator symbol `op` where the lowering
    /// now reads: an instanced module's own, or a `LET`'s, and never the
    /// root's in its place.
    pub(crate) fn symbol_def(&self, op: &str) -> Option<Def<'a>> {
        let flat = self.defs.get(op);
        match self.ctx.last() {
            Some(c) if !c.identity => match self.definition_in(c.module, op) {
                Some(Defined::Op(def)) => Some(def),
                _ => flat.filter(|d| !d.cacheable).cloned(),
            },
            _ => flat.cloned(),
        }
    }

    /// Inline a user-defined operator that was written in operator position.
    pub(crate) fn push_symbol_inline(
        &mut self,
        op: &str,
        args: &[&'a Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        let Some(def) = self.symbol_def(op) else {
            return Err(LowerError::unsupported(
                &format!("the operator `{op}`"),
                "internal: it was reported as defined but is not",
                span,
            ));
        };
        if def.params.len() != args.len() {
            return Err(LowerError::new(
                LowerErrorKind::Arity {
                    name: op.to_string(),
                    expected: def.params.len(),
                    found: args.len(),
                },
                span,
            ));
        }
        stack.push(Frame::Inline {
            name: op.to_string(),
            params: def.params.clone(),
            body: def.body,
            span,
            cache_as: None,
            env: self.let_envs.get(op).cloned(),
            applied: (&[], self.current_module()),
        });
        for a in args.iter().rev() {
            stack.push(Frame::Expand(a));
        }
        Ok(())
    }

    /// Push the frames that look through `inst` at its member `member`,
    /// applied to `args`.
    pub(crate) fn push_instance_member(
        &mut self,
        inst_name: &str,
        member: &str,
        args: &[&'a Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        let Some(inst) = self.instance(inst_name).cloned() else {
            return Err(LowerError::unsupported(
                &format!("`{inst_name}!{member}`"),
                "no `INSTANCE` with that name is in scope, or the instantiated module was \
                 not found on the search path",
                span,
            ));
        };
        if !inst.params.is_empty() {
            return Err(LowerError::unsupported(
                &format!("`{inst_name}!{member}`"),
                "a parameterised instance must be applied, as `I(e)!Op`",
                span,
            ));
        }
        let named = nixie_tla_syntax::unnamed_instance_module(inst_name).is_none();
        let instance = named.then_some(inst_name);
        self.push_instance_body(&inst, member, instance, args, span, stack)
    }

    /// As [`Self::push_instance_member`], for a member reached without the
    /// instance's name: `instance` is `Some` only when the instance is a
    /// named one, `I == INSTANCE …`, whose members SANY names `I!op` when
    /// the instance substitutes.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn push_instance_body(
        &mut self,
        inst: &Instantiation<'a>,
        member: &str,
        instance: Option<&str>,
        args: &[&'a Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        let target = inst.module;
        // The module's own definition, else what it sees by that name: a
        // module it extends defines it, or an unnamed instance of theirs –
        // whose member is read in the module's scope, under both.
        let found = match self.definition_in(target, member) {
            Some(Defined::Op(def)) => Some(def),
            Some(Defined::Open(open)) if args.is_empty() => {
                let (names, ops, sources) = self.instance_substitutions(inst, span)?;
                stack.push(Frame::PopInstanceCtx);
                stack.push(Frame::OpenMember(open, member.to_string(), span));
                return self.push_instance_context(
                    inst,
                    names,
                    ops,
                    sources,
                    Arc::from([]),
                    Member::Op {
                        name: member.to_string(),
                        instance: instance.map(str::to_string),
                    },
                    &[],
                    stack,
                );
            }
            _ => None,
        };
        let Some(def) = found else {
            let of = &target.name.name;
            let why = if declares(target, member) {
                format!(
                    "it is declared by module `{of}`, and an instance has the module's \
                     definitions alone (SANY: unknown operator); write what the instance \
                     substitutes for it"
                )
            } else {
                format!("module `{of}` has no operator definition with that name")
            };
            return Err(LowerError::unsupported(&format!("`{member}`"), &why, span));
        };
        if def.params.len() != args.len() {
            return Err(LowerError::new(
                LowerErrorKind::Arity {
                    name: member.to_string(),
                    expected: def.params.len(),
                    found: args.len(),
                },
                span,
            ));
        }
        self.push_instance_frames(
            inst,
            def.params.clone(),
            Member::Op {
                name: member.to_string(),
                instance: instance.map(str::to_string),
            },
            def.body,
            args,
            span,
            stack,
        )
    }

    /// The frames that look through `inst`'s module and then expand `body`
    /// **in that module's scope**: every declared constant and variable of
    /// the module substituted (see [`Self::resolve_implicit`]), the member's
    /// own parameters bound to `args`, the instance context pushed, and
    /// `body` expanded under it.
    ///
    /// `body` is a member's definition when a role names one or an
    /// application reaches one (`member` says which, and through which
    /// instance), or a formula the specification writes inline
    /// (`[Next \/ Terminate]_v`); `member_params` is empty for the latter.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn push_instance_frames(
        &mut self,
        inst: &Instantiation<'a>,
        member_params: Arc<[(String, usize)]>,
        member: Member,
        body: &'a Expr,
        args: &[&'a Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        let (subst_names, subst_ops, subst_sources) = self.instance_substitutions(inst, span)?;
        // The body once the context is pushed ([`Frame::MemberBody`]): an
        // application taken by its values, or lowered and kept.
        stack.push(Frame::PopInstanceCtx);
        stack.push(Frame::MemberBody(body));
        self.push_instance_context(
            inst,
            subst_names,
            subst_ops,
            subst_sources,
            member_params,
            member,
            args,
            stack,
        )?;
        // Arguments last so they are on top of the value stack.
        for a in args.iter().rev() {
            stack.push(Frame::Expand(a));
        }
        Ok(())
    }

    /// The nullary member `member` read through a chain of named instances,
    /// outermost first, each named where the one before it is declared: a
    /// behaviour formula's role reached through them (`Spec == Y!Spec`:
    /// `Y!Init`, `Y!Next`), under their substitutions composed.
    ///
    /// # Errors
    ///
    /// An instance unknown where it is named, a member that is no nullary
    /// definition of the last one's module, or a lowering error.
    pub fn lower_member_through(
        &mut self,
        chain: &[String],
        member: &str,
        span: Span,
    ) -> Result<KeraRef> {
        let Some((last, outer)) = chain.split_last() else {
            return Err(LowerError::unsupported(
                &format!("`{member}`"),
                "internal: a member read through no instance",
                span,
            ));
        };
        self.under_instances(outer, span, |low| {
            let mut stack: Vec<Frame<'a>> = Vec::new();
            low.push_instance_member(last, member, &[], span, &mut stack)?;
            low.run_frames(stack, span)
        })
    }

    /// `expr`, written in the module the chain of named instances leads to,
    /// read through the chain ([`Self::lower_member_through`]): the
    /// subscript of a behaviour formula reached through an instance
    /// (`[][Next]_vars`, with `vars` the instanced module's), a part of one
    /// of its fairness conditions.
    ///
    /// # Errors
    ///
    /// An instance unknown where it is named, a substitution that does not
    /// lower, and `expr`, as [`Self::lower`] does.
    pub fn lower_expr_through(&mut self, chain: &[String], expr: &'a Expr) -> Result<KeraRef> {
        self.under_instances(chain, expr.span, |low| low.lower(expr))
    }

    /// Run `read` with the chain's instances entered from the root's scope,
    /// and leave every one entered, whether or not it failed.
    pub(crate) fn under_instances<T>(
        &mut self,
        chain: &[String],
        span: Span,
        read: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.lower_module = self.root.or(self.lower_module);
        let depth = self.ctx.len();
        let entered = chain.iter().try_for_each(|name| {
            let Some(inst) = self.instance(name).cloned() else {
                return Err(LowerError::unsupported(
                    &format!("`{name}!…`"),
                    "no `INSTANCE` with that name is in scope, or the instantiated module was \
                     not found on the search path",
                    span,
                ));
            };
            self.enter_instance(&inst, "", None, span)
        });
        let out = entered.and_then(|()| read(self));
        while self.ctx.len() > depth {
            self.leave_instance();
        }
        out
    }

    /// Record `name == INSTANCE …` as declared by `module`.
    fn declare_instance(&mut self, module: &'a Module, name: String, inst: Instantiation<'a>) {
        self.module_instances
            .entry(module.name.name.clone())
            .or_default()
            .insert(name, inst);
    }

    /// The instance `name` names where the lowering now reads: one of a `LET`
    /// open in the module being read; else one that module declares, or a
    /// module it extends; else one of a `LET` open elsewhere. Failing all – a reader that did not say which module it is in –
    /// the one instance of that name in the specification, if there is one
    /// and no other to confuse it with.
    pub(crate) fn instance(&self, name: &str) -> Option<&Instantiation<'a>> {
        self.instance_in(self.current_module().or(self.root), name)
    }

    /// [`Self::instance`], as `name` reads in `module`.
    pub(crate) fn instance_in(
        &self,
        module: Option<&'a Module>,
        name: &str,
    ) -> Option<&Instantiation<'a>> {
        // An unnamed one, as a path of instances has it.
        if let Some(of) = nixie_tla_syntax::unnamed_instance_module(name) {
            return self.reach(module?).modules.iter().find_map(|&m| {
                self.open_instances.iter().find(|i| {
                    !i.builtin
                        && i.module.name.name == of
                        && i.source.is_some_and(|s| std::ptr::eq(s, m))
                })
            });
        }
        let declared = |m: &'a Module| {
            self.module_instances
                .get(&m.name.name)
                .and_then(|d| d.get(name))
        };
        let of_let = self.instances.get(name);
        if let (Some((Some(within), inst)), Some(m)) = (of_let, module)
            && std::ptr::eq(*within, m)
        {
            return Some(inst);
        }
        if let Some(m) = module
            && let Some(inst) = self.reach(m).modules.iter().copied().find_map(declared)
        {
            return Some(inst);
        }
        if let Some((_, inst)) = of_let {
            return Some(inst);
        }
        let mut all = self.module_instances.values().filter_map(|d| d.get(name));
        match (all.next(), all.next()) {
            (Some(only), None) => Some(only),
            _ => None,
        }
    }

    /// Leave an instance entered by `enter_instance`.
    pub fn leave_instance(&mut self) {
        self.ctx.pop();
        self.scopes.pop();
        self.instance_action.pop();
    }

    /// Enter `inst` at its nullary member `member` for the temporal walk
    /// ([`Self::temporal_member`]): the instance's context pushed as the
    /// frame machine pushes it for an ordinary lowering ([`Frame::PushInstanceCtx`]),
    /// its substitutions lowered where the instance is written, and nothing
    /// else expanded – the caller walks the member's body under the context,
    /// and leaves it with [`Self::leave_instance`].
    ///
    /// # Errors
    ///
    /// A substitution that does not resolve or lower, as the frame machine
    /// reports it.
    pub(crate) fn enter_instance(
        &mut self,
        inst: &Instantiation<'a>,
        member: &str,
        instance: Option<&str>,
        span: Span,
    ) -> Result<()> {
        let (subst_names, subst_ops, subst_sources) = self.instance_substitutions(inst, span)?;
        // A value for the machine to return once the context is in force:
        // the substitutions are consumed by the frame that pushes it.
        let mut stack: Vec<Frame<'a>> = vec![Frame::PushLiteral(Kera::Bool(true).rc())];
        self.push_instance_context(
            inst,
            subst_names,
            subst_ops,
            subst_sources,
            Arc::from([]),
            Member::Op {
                name: member.to_string(),
                instance: instance.map(str::to_string),
            },
            &[],
            &mut stack,
        )?;
        self.run_frames(stack, span)?;
        Ok(())
    }

    /// `inst`'s substitutions: for every declared constant and variable of
    /// the instantiated module, explicit (`WITH`) or implicit, as the names
    /// of the values, the operator substitutions, and the sources to lower.
    ///
    /// Every constant and variable the instantiated module declares must be
    /// substituted: explicitly by `WITH`, or implicitly by the same-named
    /// symbol at the instance's declaring scope. Leaving one unsubstituted
    /// would silently read the *wrong* module's symbol – and an old
    /// fallback here did exactly that, minting a free kernel variable for
    /// any name it could not resolve, which the solver then treated as
    /// unconstrained. `test59.tla` is the shape that exposed it: the
    /// `LET x == y+1` before `M == INSTANCE test59a` is the same-named
    /// symbol test59a's `VARIABLE x` implicitly substitutes to.
    pub(crate) fn instance_substitutions(
        &mut self,
        inst: &Instantiation<'a>,
        span: Span,
    ) -> Result<Substitutions<'a>> {
        let target = inst.module;
        // What it extends declares counts as its own.
        let visible = self.reach(target);
        // A declared **operator** constant (`CONSTANT P(_, _)`) is replaced
        // by an operator, not a value: `INSTANCE ConstantOperator WITH
        // AreGood <- Equal` makes every `AreGood(a, b)` inside the module
        // `Equal(a, b)`. Lowered as a value, the replacement was an opaque
        // `AreGood` the encoder had no rule for (`ConstantOperatorImpl.tla`).
        let arity_of = |n: &str| -> usize { visible.arity(n) };
        let mut subst_names: Vec<String> = Vec::new();
        let mut subst_sources: Vec<SubstSource<'a>> = Vec::new();
        let mut subst_ops: Vec<(String, OpSubst<'a>)> = Vec::new();
        for (n, e) in &inst.with {
            if arity_of(n) > 0 {
                let def = self.operator_replacement(e, n, arity_of(n), span)?;
                subst_ops.push((n.clone(), def));
                continue;
            }
            subst_names.push(n.clone());
            subst_sources.push(SubstSource::Expr(e));
        }
        for d in visible.own.iter().map(|d| (*d).to_string()) {
            if subst_names.contains(&d) || subst_ops.iter().any(|(n, _)| n == &d) {
                continue;
            }
            match self.resolve_implicit(&d, inst, span)? {
                SubstSource::Op(def) => subst_ops.push((d, def)),
                src => {
                    subst_names.push(d);
                    subst_sources.push(src);
                }
            }
        }
        Ok((subst_names, subst_ops, subst_sources))
    }

    /// The frames that enter `inst`'s context: the lowered substitutions,
    /// then [`Frame::PushInstanceCtx`] – under which the caller expands
    /// what it will, and leaves with [`Frame::PopInstanceCtx`].
    ///
    /// The context is the module's **own** when the instance substitutes
    /// nothing and takes no parameters, and the module itself declares it
    /// ([`InstanceCtx::identity`]): then whatever is lowered under it means
    /// what it means in the module. What the member is marked as, for the
    /// action names, is read here too.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn push_instance_context(
        &mut self,
        inst: &Instantiation<'a>,
        subst_names: Vec<String>,
        subst_ops: Vec<(String, OpSubst<'a>)>,
        subst_sources: Vec<SubstSource<'a>>,
        member_params: Arc<[(String, usize)]>,
        member: Member,
        args: &[&'a Expr],
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        let target = inst.module;
        // The context is the module's own ([`InstanceCtx::identity`]): the
        // instance substitutes nothing and takes no parameters, and the
        // module itself declares it, as `EXTENDS` reaches a role. SANY
        // wraps no body of it in a substitution node, and TLC's walk of
        // `Next` enters its definitions as it enters any definition's.
        let identity = inst.with.is_empty()
            && inst.params.is_empty()
            && inst.source.is_some_and(|s| std::ptr::eq(s, target));
        // What TLC's walk of `Next` makes of the member: SANY wraps the body
        // of a member of a module that declares constants or variables in a
        // substitution node, and a substituted body is one action, named
        // `I!op` for a named instance and `op` for an unnamed one; a module
        // that declares nothing has its members entered like any definition.
        // So has one read in its own scope: every `<Model>Checks.tla`, a
        // module that extends the model, names its steps as the model does.
        let declares = !target.constants().is_empty() || !target.variables().is_empty();
        let action = match member {
            Member::Inline => None,
            Member::Op { name, instance } if declares && !identity => {
                Some(ActionInlined::Whole(Name::from(
                    instance
                        .map_or_else(|| name.to_string(), |i| format!("{i}!{name}"))
                        .as_str(),
                )))
            }
            Member::Op { name, .. } => Some(ActionInlined::Applied {
                name: Name::from(name.as_str()),
                args: args.to_vec(),
                module: target,
                bound: if args.is_empty() {
                    Arc::from([])
                } else {
                    self.bound_surface_names()
                },
                body: match self.definition_in(target, &name) {
                    Some(Defined::Op(def)) => {
                        Some((def.body, super::actions::Written::inside(target, def.body)))
                    }
                    _ => None,
                },
                at: None,
            }),
        };
        stack.push(Frame::PushInstanceCtx {
            module: target,
            subst_names,
            subst_ops,
            member_params,
            action,
            identity,
        });
        for src in subst_sources.into_iter().rev() {
            match src {
                SubstSource::Expr(e) => stack.push(Frame::Expand(e)),
                SubstSource::Value(v) => stack.push(Frame::PushLiteral(v)),
                SubstSource::Fun(name, bounds, body) => {
                    stack.push(Frame::ExpandFun(name, bounds, body));
                }
                SubstSource::Op(_) => {}
            }
        }
        Ok(())
    }

    /// Whether a use of `name` through the context open now is a **call** of
    /// the recursive operator rather than its inlining: the walk calls
    /// recursive operators ([`Lowerer::with_recursive_calls`]) and its
    /// parameters are first-order. Inlined, a recursive operator expands
    /// into itself until the depth limit stops it – which is what every
    /// `<Model>Checks.tla`, a module extending the model, did to a model
    /// with a recursive operator, and what any model did that reached one
    /// through an instance with a `WITH` clause. The body is lowered once
    /// where the call means what it means: in the module's own scope under
    /// an identity context, and under the instance's substitution otherwise
    /// ([`Self::queue_recursive`]).
    pub(crate) fn call_through(&self, name: &str, def: &Def<'_>, argc: usize) -> bool {
        self.recursive_calls
            && self.recursive_names.contains(name)
            && def.params.len() == argc
            && def.params.iter().all(|(_, arity)| *arity == 0)
            && self.ctx.last().is_some()
    }

    /// The key the calls of a recursive operator carry, as reached through
    /// the context open now: the operator's own name under a module read in
    /// its own scope, where its body means what it means in the module; and,
    /// under a substituting instance, one per context – the same context
    /// gives the same key, so the call inside the body is the definition's
    /// own, and two uses of one instance lower the body once each rather
    /// than share a key with another substitution.
    pub(crate) fn rec_key(&self, name: &str) -> String {
        match self.ctx.last() {
            Some(c) if !c.identity => format!("{name}@{:p}", Arc::as_ptr(c)),
            _ => name.to_string(),
        }
    }

    /// Queue `def` as the body of a called recursive operator, to be lowered
    /// once under `key` ([`Lowerer::recursive_definitions`]; the key of
    /// [`Self::rec_key`] for `name`), if it is not already.
    pub(crate) fn queue_recursive(&mut self, name: &str, key: &str, def: &Def<'a>) {
        let _ = name;
        if self.rec_defs.contains_key(key) || self.rec_pending.iter().any(|p| p.key == key) {
            return;
        }
        let chain = match self.ctx.last() {
            Some(c) if !c.identity => {
                self.rec_contexts.push(Arc::clone(c));
                Some(self.ctx.clone())
            }
            _ => None,
        };
        self.rec_pending.push(PendingRec {
            key: key.to_string(),
            def: def.clone(),
            chain,
        });
    }

    /// Resolve one *implicit* substitution: a declared name of the
    /// instantiated module that no `WITH` clause covers. The replacement is
    /// the same-named symbol at the instance's declaring scope, in the same
    /// order a bare name there would resolve:
    ///
    /// 1. an enclosing instance's substitution (nested instances compose);
    /// 2. a `.cfg`-pinned constant;
    /// 3. a visible nullary definition – module-level, or `LET`-scoped when
    ///    the instance itself sits in that `LET`;
    /// 4. a visible function definition `f[x \\in S] == e`;
    /// 5. a variable or constant the declaring module itself declares,
    ///    which lowers as the free kernel name of that symbol;
    /// 6. nothing – a hard error. The specification is ill-formed (TLA+
    ///    requires every declared name to be substituted), and inventing a
    ///    value here would fabricate a verdict.
    pub(crate) fn resolve_implicit(
        &self,
        name: &str,
        inst: &Instantiation<'a>,
        span: Span,
    ) -> Result<SubstSource<'a>> {
        // The declaring scope: the module the instance unit lives in, or –
        // for a `LET`-scoped instance – the module (or instance member) the
        // lowering walk is currently inside.
        let source = inst
            .source
            .or_else(|| self.ctx.last().map(|c| c.module))
            .or(self.lower_module);
        if let Some(v) = self.ctx.last().and_then(|c| c.subst.get(name)) {
            return Ok(SubstSource::Value(Arc::clone(v)));
        }
        // An operator substituted by an enclosing instance composes too.
        if let Some(def) = self.ctx.last().and_then(|c| c.ops.get(name)) {
            return Ok(SubstSource::Op(def.clone()));
        }
        // Inside another instance, the module it reads has names of its own
        // before the root's: `K == INSTANCE In` in a module that defines
        // `Most` substitutes that `Most`, whatever the root calls so. The
        // root's was read here, and an invariant TLC reports violated held.
        let here = self
            .ctx
            .last()
            .filter(|c| !c.identity)
            .and_then(|c| self.definition_in(c.module, name));
        if let Some(Defined::Fun(bounds, body)) = &here {
            return Ok(SubstSource::Fun(name.to_string(), bounds, body));
        }
        let own = match here {
            Some(Defined::Op(def)) => Some(def),
            Some(Defined::Open(_)) => {
                return Err(LowerError::unsupported(
                    &format!("`{name}`"),
                    "a member of an unnamed instance substitutes for it implicitly; write \
                     the substitution out",
                    span,
                ));
            }
            _ => None,
        };
        if own.is_none()
            && let Some(v) = self.constants.get(name)
        {
            return Ok(SubstSource::Value(Arc::clone(v)));
        }
        if let Some(def) = own.as_ref().or_else(|| self.defs.get(name)) {
            if def.params.is_empty() {
                return Ok(SubstSource::Expr(def.body));
            }
            // A same-named operator for a declared operator constant – the
            // implicit form of `WITH P <- Q`.
            let arity = self.reach(inst.module).arity(name);
            if arity > 0 {
                return self
                    .check_replacement_arity(def, name, arity, span)
                    .map(SubstSource::Op);
            }
            return Err(LowerError::unsupported(
                &format!("`{name}`"),
                &format!(
                    "it substitutes for a declared value of module `{}`, but is an \
                     operator of {} argument(s); `WITH {name} <- \\dots` must name a value",
                    inst.module.name.name,
                    def.params.len()
                ),
                span,
            ));
        }
        if let Some(&(bounds, body)) = self.funs.get(name) {
            return Ok(SubstSource::Fun(name.to_string(), bounds, body));
        }
        if let Some(m) = source
            && self.declares_in_closure(m, name)
        {
            return Ok(SubstSource::Value(
                Kera::Var(Name::from(name.to_string())).rc(),
            ));
        }
        Err(LowerError::unsupported(
            &format!("`{name}`"),
            &format!(
                "module `{}` declares it and no `WITH` replacement or same-named \
                 symbol is in scope at the instance",
                inst.module.name.name
            ),
            span,
        ))
    }

    /// What `name` is defined as where `m` is read: in `m`, in a module it
    /// extends, or in one of theirs' unnamed instances. A module the lowering
    /// has built in is not one to look in: its names are read as such.
    pub(crate) fn definition_in(&self, m: &'a Module, name: &str) -> Option<Defined<'a>> {
        let reach = self.reach(m);
        for (cur, funs) in reach.modules.iter().copied().zip(&reach.funs) {
            if let Some(def) = self
                .module_defs
                .get(&cur.name.name)
                .and_then(|d| d.get(name))
            {
                return Some(Defined::Op(def.clone()));
            }
            if let Some(&(bounds, body)) = funs.get(name) {
                return Some(Defined::Fun(bounds, body));
            }
            if let Some(inst) = self.open_in(cur, name) {
                return Some(Defined::Open(inst.clone()));
            }
        }
        None
    }

    /// The unnamed instance `m` itself writes that defines `name`.
    fn open_in(&self, m: &'a Module, name: &str) -> Option<&Instantiation<'a>> {
        self.open_instances.iter().find(|i| {
            !i.builtin
                && i.source.is_some_and(|s| std::ptr::eq(s, m))
                && self
                    .module_defs
                    .get(&i.module.name.name)
                    .is_some_and(|d| d.contains_key(name))
        })
    }

    /// The unnamed instance that makes `name` visible in `m`: one `m`
    /// writes, or a module it extends, nearest first.
    pub(crate) fn open_visible(&self, m: &'a Module, name: &str) -> Option<Instantiation<'a>> {
        self.reach(m)
            .modules
            .iter()
            .find_map(|&cur| self.open_in(cur, name))
            .cloned()
    }

    /// What is visible in `m` through what it extends: read once off the
    /// modules' units, and asked at every name lowered.
    fn reach(&self, m: &'a Module) -> Arc<Reach<'a>> {
        let at = std::ptr::from_ref(m);
        if let Some(known) = self.reaches.borrow().get(&at) {
            return Arc::clone(known);
        }
        let modules = self.extends_closure(m);
        let mut own: Vec<&'a str> = Vec::new();
        let mut arities: HashMap<&'a str, usize> = HashMap::default();
        let mut funs = Vec::with_capacity(modules.len());
        for cur in &modules {
            let mut named: crate::eval::Set<&str> = own.iter().copied().collect();
            for d in cur.constants() {
                arities.entry(&d.name.name).or_insert(d.arity);
                if named.insert(&d.name.name) {
                    own.push(&d.name.name);
                }
            }
            for v in cur.variables() {
                if named.insert(&v.name) {
                    own.push(&v.name);
                }
            }
            let mut of: Functions<'a> = HashMap::default();
            for u in &cur.units {
                if let UnitKind::FnDef {
                    name, bounds, body, ..
                } = &u.kind
                {
                    of.entry(&name.name).or_insert((bounds.as_slice(), body));
                }
            }
            funs.push(of);
        }
        let reach = Arc::new(Reach {
            modules,
            own,
            arities,
            funs,
            declares: self.declared_in_closure(m),
        });
        self.reaches.borrow_mut().insert(at, Arc::clone(&reach));
        reach
    }

    /// `m` and every module it extends, nearest first, but for the built-in
    /// ones.
    fn extends_closure(&self, m: &'a Module) -> Vec<&'a Module> {
        let mut out: Vec<&'a Module> = vec![m];
        let mut at = 0;
        while let Some(cur) = out.get(at).copied() {
            for e in cur.extends() {
                if let Some(x) = self.modules.get(&e.name).copied()
                    && !builtin_module(&e.name)
                    && !out.iter().any(|q| std::ptr::eq(*q, x))
                {
                    out.push(x);
                }
            }
            at += 1;
        }
        out
    }

    /// Is `name` declared as a constant or variable of `m`, or of any module
    /// `m` transitively extends? `EXTENDS` re-exports declarations, so a
    /// declaration reached through it is as good as `m`'s own.
    pub(crate) fn declares_in_closure(&self, m: &'a Module, name: &str) -> bool {
        self.reach(m).declares.contains(name)
    }

    /// The constants and variables [`Self::declares_in_closure`] knows.
    fn declared_in_closure(&self, m: &'a Module) -> crate::eval::Set<&'a str> {
        let mut out: crate::eval::Set<&'a str> = crate::eval::Set::default();
        let mut work: Vec<&'a Module> = vec![m];
        let mut seen: crate::eval::Set<&str> = crate::eval::Set::default();
        while let Some(cur) = work.pop() {
            if !seen.insert(cur.name.name.as_str()) {
                continue;
            }
            out.extend(cur.constants().iter().map(|d| d.name.name.as_str()));
            out.extend(cur.variables().iter().map(|v| v.name.as_str()));
            for e in cur.extends() {
                if let Some(em) = self.modules.get(&e.name) {
                    work.push(em);
                }
            }
        }
        out
    }

    /// The operator a `WITH` replacement names, for a declared operator
    /// constant of `arity` arguments: an operator definition in scope, an
    /// operator parameter, or a `LAMBDA`. Its parameters must match the
    /// declared arity; anything else is reported at the instance.
    pub(crate) fn operator_replacement(
        &self,
        e: &'a Expr,
        name: &str,
        arity: usize,
        span: Span,
    ) -> Result<OpSubst<'a>> {
        let mut kind = e;
        while let ExprKind::Paren(inner) | ExprKind::Label { body: inner, .. } = &kind.kind {
            kind = inner;
        }
        match &kind.kind {
            ExprKind::Name(q) if !q.is_qualified() => {
                let id = q.base().expect("a name has a base");
                let here = match self.lookup(&id.name) {
                    None => self.ctx_resolve(&id.name),
                    Some(_) => None,
                };
                let own = match here {
                    // An operator this module was itself given.
                    Some(CtxResolution::Op(op)) if op.def.params.len() == arity => {
                        return Ok(op);
                    }
                    Some(CtxResolution::Op(op)) => Some(op.def),
                    Some(CtxResolution::Def(def)) => Some(def),
                    _ => None,
                };
                if let Some(def) = own.as_ref().or_else(|| self.defs.get(&id.name)) {
                    return if def.params.is_empty() {
                        Err(LowerError::unsupported(
                            &format!("`{name}`"),
                            &format!(
                                "it is declared with {arity} argument(s) in the instantiated \
                                 module, and the operator substituting for it takes none"
                            ),
                            span,
                        ))
                    } else {
                        self.check_replacement_arity(def, name, arity, span)
                    };
                }
                if let Some(Binding::Op { params, body, .. }) = self.lookup(&id.name) {
                    let def = Def {
                        params: params.clone(),
                        body,
                        cacheable: false,
                    };
                    return self.check_replacement_arity(&def, name, arity, span);
                }
                Err(LowerError::unsupported(
                    &format!("`{name}`"),
                    "it is declared an operator in the instantiated module; the operator \
                     substituting for it must be a defined operator name or a `LAMBDA`",
                    span,
                ))
            }
            ExprKind::Lambda { params, body } => {
                let def = Def {
                    params: params.iter().map(|p| (p.name.clone(), 0)).collect(),
                    body,
                    cacheable: false,
                };
                self.check_replacement_arity(&def, name, arity, span)
            }
            _ => Err(LowerError::unsupported(
                &format!("`{name}`"),
                &format!(
                    "it is declared with {arity} argument(s) in the instantiated module, so \
                     the operator substituting for it must take as many"
                ),
                span,
            )),
        }
    }

    /// A replacement operator, its arity checked against the declared one,
    /// as written where the lowering now reads ([`OpSubst`]).
    pub(crate) fn check_replacement_arity(
        &self,
        def: &Def<'a>,
        name: &str,
        arity: usize,
        span: Span,
    ) -> Result<OpSubst<'a>> {
        if def.params.len() != arity {
            return Err(LowerError::new(
                LowerErrorKind::Arity {
                    name: name.to_string(),
                    expected: arity,
                    found: def.params.len(),
                },
                span,
            ));
        }
        Ok(OpSubst {
            def: Def {
                params: def.params.clone(),
                body: def.body,
                cacheable: false,
            },
            env: self.snapshot(),
            ctx: self.ctx.clone(),
        })
    }
}

/// Whether `module` declares `name` as a constant or a variable.
fn declares(module: &Module, name: &str) -> bool {
    module.units.iter().any(|u| match &u.kind {
        nixie_tla_syntax::UnitKind::ConstantDecl(ds) => ds.iter().any(|d| d.name.name == name),
        nixie_tla_syntax::UnitKind::VariableDecl(ns) => ns.iter().any(|n| n.name == name),
        _ => false,
    })
}
