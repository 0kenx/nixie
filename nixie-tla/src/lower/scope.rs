//! `Lowerer`: the scope half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl<'a> Lowerer<'a> {
    /// Pin `name` to a constant value, as a TLC configuration's
    /// `CONSTANT name = value` does.
    ///
    /// A substitution, not an assumption. TLC's own description is "replace
    /// the constant in the left-hand side with the constant expression in the
    /// right-hand side", and the difference is load-bearing rather than
    /// stylistic: an assumption `N = 3` reaches the solver, but the *encoder*
    /// needs the value earlier than that – `1..N` has no candidate list until
    /// `N` is literally `3`, and no amount of solver-level knowledge supplies
    /// one.
    ///
    /// Shadowed by any binder of the same name, and it wins over a definition
    /// of that name, which is the order TLC uses.
    pub fn bind_constant(&mut self, name: &str, value: KeraRef) {
        self.cache.remove(name);
        self.constants.insert(name.to_string(), value);
    }

    /// Withdraw a binding [`Self::bind_constant`] made, and forget every
    /// cached lowering with it.
    ///
    /// A definition lowered while the name was bound mentions the bound
    /// value in place of the name, and that lowering is cached under the
    /// definition's own name – so a cache entry that outlived the binding
    /// would be reused with the value still in it, and check a different
    /// formula (issue #47 instantiates `\A p \in P : WF_v(A(p))` per
    /// candidate through a binding, and the candidates must not leak into
    /// the specification proper). Clearing the whole cache costs re-lowering
    /// and nothing else.
    pub fn unbind_constant(&mut self, name: &str) {
        self.constants.remove(name);
        self.cache.clear();
    }

    /// Rebind `name` to the definition of `with`, as a TLC configuration's
    /// `name <- with` does.
    ///
    /// This is how a model-checking harness makes an infinite specification
    /// finite: `MCPaxos` replaces `Ballot` – declared a `CONSTANT`, or defined
    /// as `Nat` – with `MCBallot == 0..2`. It is a rebinding of the flat name
    /// space rather than a substitution pass, which is exactly what TLC does
    /// and what makes it work for a `CONSTANT` as well as a definition: a
    /// declared constant has no entry here, so adding one turns a name that
    /// was free into one that inlines.
    ///
    /// # Errors
    ///
    /// Fails if `with` is not defined, or if the two have different arities.
    /// An arity mismatch is a malformed configuration, and substituting across
    /// one would produce a term that means nothing – so it is reported rather
    /// than coerced. A `name` that is not itself defined is *not* an error: it
    /// is the ordinary case of replacing a declared `CONSTANT`.
    pub fn replace_definition(
        &mut self,
        name: &str,
        with: &str,
    ) -> core::result::Result<(), ReplaceError> {
        let Some(def) = self.defs.get(with).cloned() else {
            return Err(ReplaceError::NoSuchDefinition(with.to_string()));
        };
        if let Some(old) = self.defs.get(name)
            && old.params.len() != def.params.len()
        {
            return Err(ReplaceError::ArityMismatch {
                name: name.to_string(),
                wanted: old.params.len(),
                with: with.to_string(),
                found: def.params.len(),
            });
        }
        // The cache is keyed by name and holds the *previous* body's lowering,
        // so it has to go or the replacement silently does nothing.
        self.cache.remove(name);
        self.replacing
            .insert(std::ptr::from_ref(def.body), with.to_string());
        self.defs.insert(name.to_string(), def.clone());
        // The definition the root's name stands for may be an extended
        // module's own, and that module's other definitions read it in its
        // table (`module_defs`) before anything at the root: left as it was
        // there, `Next` in the extended module goes on calling the rule the
        // configuration replaced, and a mutant of it checks nothing. TLC's
        // replacement is of the definition itself, wherever it is read; so
        // is this one – in the root's own table, or the nearest module it
        // extends that defines the name, as the root resolves it.
        if let Some(root) = self.root {
            let home = if self
                .module_defs
                .get(&root.name.name)
                .is_some_and(|own| own.contains_key(name))
            {
                Some(root)
            } else {
                self.extends_definer(root, name)
            };
            if let Some(home) = home
                && let Some(own) = self.module_defs.get_mut(&home.name.name)
            {
                own.insert(name.to_string(), def);
            }
        }
        Ok(())
    }

    /// Lower the body of the named top-level definition – a unit of this
    /// module, a member of one of its **unnamed** instances (visible
    /// unprefixed, which is what a role names), or a definition of a module it
    /// transitively extends (`MC.tla` EXTENDS the specification, and the
    /// `.cfg` beside it says `INIT Init` / `SPECIFICATION Spec`: every role
    /// lives in the extended module).
    ///
    /// # Errors
    ///
    /// Returns [`LowerErrorKind::Unsupported`] if there is no such definition,
    /// or the first lowering error.
    pub fn lower_named(&mut self, module: &'a Module, name: &str) -> Result<KeraRef> {
        self.lower_module = Some(module);
        if self.root.is_none() {
            self.root = Some(module);
        }
        let found = module.units.iter().find_map(|u| match &u.kind {
            UnitKind::OpDef { name: n, body, .. } if n.name == name => Some(body),
            _ => None,
        });
        if let Some(body) = found {
            return self.lower(body);
        }
        // A member of an **unnamed** instance is visible unprefixed, so a
        // role may name it (`--inv=Safety` with `INSTANCE y2k WITH …`):
        // lower it through the instance machinery, substitution and all –
        // exactly what a bare use of the name inside a body does.
        let inst = self.open_visible(module, name);
        if let Some(inst) = inst {
            return self.lower_member(&inst, name);
        }
        // A definition of a module this one extends – in that module's scope;
        // see [`Self::lower_extended`].
        if let Some(defining) = self.extends_definer(module, name) {
            return self.lower_extended(defining, name);
        }
        Err(LowerError::unsupported(
            &format!("`{name}`"),
            "no operator definition with that name in this module (or its open instances)",
            nixie_tla_syntax::Span::default(),
        ))
    }

    /// [`Self::lower_named`], with the module whose scope `name` is read in.
    ///
    /// `module` is the root – the module whose unnamed instances and whose
    /// `EXTENDS` closure a bare name may resolve through. `home` is the
    /// module a **`SPECIFICATION` formula** was defined in: when it says
    /// `Init /\ [][Next]_vars`, those two names mean what they mean *there*,
    /// which is not what they mean at the root if the root redefines them.
    /// TLC and Apalache both read the formula in its own module, and a
    /// checker that resolved `Init` at the root would check the root's
    /// override against the extended module's `Next`.
    ///
    /// A role is read in `home`'s scope: `home`'s own definition, else the
    /// nearest module `home` extends, else a member of an unnamed instance one
    /// of them writes – never the root's, which may redefine the same name.
    ///
    /// # Errors
    ///
    /// As [`Self::lower_named`], when nothing in `home`'s scope defines the
    /// name.
    pub fn lower_named_in(
        &mut self,
        module: &'a Module,
        home: &'a Module,
        name: &str,
    ) -> Result<KeraRef> {
        if std::ptr::eq(module, home) {
            return self.lower_named(module, name);
        }
        let own = home
            .units
            .iter()
            .any(|u| matches!(&u.kind, UnitKind::OpDef { name: n, .. } if n.name == name));
        let defining = if own {
            Some(home)
        } else {
            self.extends_definer(home, name)
        };
        if defining.is_none()
            && let Some(inst) = self.open_visible(home, name)
        {
            // Visible there as its own definitions are.
            self.lower_module = Some(home);
            return self.lower_member(&inst, name);
        }
        match defining {
            Some(m) => self.lower_extended(m, name),
            None => {
                let why = format!(
                    "no operator definition with that name is visible in module `{}`",
                    home.name.name
                );
                Err(LowerError::unsupported(
                    &format!("`{name}`"),
                    &why,
                    nixie_tla_syntax::Span::default(),
                ))
            }
        }
    }

    /// Lower a formula the specification **writes inline**, in `home`'s
    /// scope: the action of a `[Next \/ Terminate]_v`, or a state-level
    /// conjunct that is not a name. `module` is the root, as for
    /// [`Self::lower_named_in`]; in the root's own scope the formula is
    /// lowered as it stands.
    ///
    /// # Errors
    ///
    /// The first lowering error.
    pub fn lower_expr_in(
        &mut self,
        module: &'a Module,
        home: &'a Module,
        expr: &'a Expr,
    ) -> Result<KeraRef> {
        if std::ptr::eq(module, home) {
            self.lower_module = Some(module);
            return self.lower(expr);
        }
        self.lower_module = Some(home);
        let inst = Instantiation {
            module: home,
            source: Some(home),
            with: Vec::new(),
            params: Vec::new(),
            builtin: false,
        };
        let mut stack: Vec<Frame<'a>> = Vec::new();
        self.push_instance_frames(
            &inst,
            Arc::from([]),
            Member::Inline,
            expr,
            &[],
            expr.span,
            &mut stack,
        )?;
        self.run_frames(stack, expr.span)
    }

    /// Whether a surface body reads the name `p` ([`reads_of`]), by a memo
    /// per body: a definition's body is inlined at every application of it.
    pub(crate) fn body_reads(&mut self, body: &'a Expr, p: &str) -> bool {
        let reads = self
            .body_reads
            .entry(body as *const Expr)
            .or_insert_with(|| {
                let mut reads = crate::eval::Set::default();
                let mut stack = vec![body];
                while let Some(e) = stack.pop() {
                    if let ExprKind::Name(q) = &e.kind
                        && q.path.len() == 1
                    {
                        reads.insert(q.path[0].name.clone());
                    }
                    stack.extend(e.subexprs());
                }
                Arc::new(reads)
            });
        reads.contains(p)
    }

    /// Whether a lowered term mentions `'` anywhere ([`mentions_prime`]),
    /// by a memo per node: a lowered term is shared and never changes, and
    /// an application's argument is asked of it once per application it is
    /// an argument of.
    pub(crate) fn mentions_prime(&mut self, term: &KeraRef) -> bool {
        if let Some(known) = self.known_prime(term) {
            return known;
        }
        let of = |t: &KeraRef| Arc::as_ptr(t);
        if let Some((_, b)) = self.primes.get(&of(term)) {
            return *b;
        }
        let mut visited: Vec<&KeraRef> = Vec::new();
        let mut stack = vec![term];
        while let Some(t) = stack.pop() {
            if self.primes.contains_key(&of(t)) {
                if self.primes[&of(t)].1 {
                    return true;
                }
                continue;
            }
            if matches!(t.as_ref(), Kera::Prime(_)) {
                self.primes.insert(of(t), (Arc::clone(t), true));
                return true;
            }
            visited.push(t);
            stack.extend(t.children());
        }
        for t in visited {
            self.primes.insert(of(t), (Arc::clone(t), false));
        }
        false
    }

    /// The surface names bound in the scopes in force – by a quantifier, by a
    /// definition's parameter, by a `LET` kept for an evaluating consumer –
    /// for the level rule of the action names ([`Self::with_action_names`]):
    /// SANY reads each as of the constant level.
    ///
    /// Sorted, and shared with every other application under the same names.
    pub(crate) fn bound_surface_names(&mut self) -> Arc<[String]> {
        use std::hash::BuildHasher as _;
        let mut names: Vec<&String> = self
            .scopes
            .iter()
            .flatten()
            .filter(|(name, b)| {
                matches!(b, Binding::Bound(_) | Binding::Value(_))
                    && name.as_str() != INSTANCE_BOUNDARY
            })
            .map(|(name, _)| name)
            .collect();
        names.sort_unstable();
        names.dedup();
        // A slice of the names and one of references to them hash alike.
        let state = crate::eval::BuildHasher::default();
        let hash = state.hash_one(names.as_slice());
        if let Some(known) = self
            .bound_names
            .find(hash, |k| k.iter().eq(names.iter().copied()))
        {
            return Arc::clone(known);
        }
        let list: Arc<[String]> = names.into_iter().cloned().collect();
        self.bound_names
            .insert_unique(hash, Arc::clone(&list), |k| state.hash_one(&**k));
        list
    }

    /// The module the expression being lowered is written in: the innermost
    /// instance's module, else the module of the walk – where an application's
    /// arguments are read, for the level rule of the action names
    /// ([`Self::with_action_names`]).
    pub(crate) fn current_module(&self) -> Option<&'a Module> {
        self.ctx.last().map(|c| c.module).or(self.lower_module)
    }

    /// Override the total work budget, in steps of the lowering walk.
    #[must_use]
    pub fn with_step_budget(mut self, n: usize) -> Self {
        self.step_budget = n;
        self
    }

    pub(crate) fn fresh_name(&mut self, base: &str) -> Name {
        self.fresh += 1;
        Name::from(format!("{base}#{}", self.fresh))
    }

    /// `t` with every binder in it renamed to a fresh name, occurrences
    /// included: a copy of a subterm that will sit beside the original (or
    /// beside another copy) keeps the binder-uniqueness invariant.
    pub(crate) fn refresh_binders(&mut self, t: &crate::KeraRef) -> crate::KeraRef {
        let mut binders: Vec<Name> = Vec::new();
        let mut visited: crate::eval::Set<*const crate::Kera> = crate::eval::Set::default();
        let mut stack: Vec<&crate::KeraRef> = vec![t];
        while let Some(x) = stack.pop() {
            if !visited.insert(std::sync::Arc::as_ptr(x)) {
                continue;
            }
            binders.extend(x.as_ref().binders().into_iter().cloned());
            stack.extend(x.as_ref().children());
        }
        if binders.is_empty() {
            return std::sync::Arc::clone(t);
        }
        let mut renames: HashMap<Name, Name> = HashMap::default();
        for b in binders {
            let fresh = self.fresh_name(b.as_str());
            renames.insert(b, fresh);
        }
        super::alpha_rename(t, &renames)
    }
}
