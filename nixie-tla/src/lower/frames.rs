//! `Lowerer`: the frames half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl<'a> Lowerer<'a> {
    /// The lowering walk over a pre-seeded frame stack; [`Self::lower`] with
    /// one `Expand` frame, and [`Self::lower_named`]'s open-instance path
    /// with the instance frames an unprefixed member needs.
    pub(crate) fn run_frames(&mut self, stack: Vec<Frame<'a>>, root_span: Span) -> Result<KeraRef> {
        nixie_base::stack_guard!(Err(crate::error::LowerError::stack_budget_exhausted()));
        let mut stack = stack;
        let mut values: Vec<KeraRef> = Vec::new();
        let mut steps = 0usize;

        // The value on top once seen: a frame leaves what it built there, and
        // it is shared ([`Self::share`]) before the next one reads it.
        let mut top: *const Kera = std::ptr::null();

        loop {
            if self.shared.is_some()
                && values.last().is_some_and(|v| Arc::as_ptr(v) != top)
                && let Some(v) = values.pop()
            {
                let v = self.share(v);
                top = Arc::as_ptr(&v);
                values.push(v);
            }
            let Some(frame) = stack.pop() else { break };
            // Inlining splices a definition's body in at every use, so a term
            // can be enormous without being deep. The budget bounds total work
            // and exists only to keep a pathological input from exhausting
            // memory.
            self.frames += 1;
            // An application taken from those kept is charged the frames its
            // lowering took: the budget bounds the work, and what the work
            // came to is shared, not gone ([`Lowerer::app_hit`]).
            steps += 1 + std::mem::take(&mut self.app_charge);
            if steps > self.step_budget {
                return Err(LowerError::new(
                    LowerErrorKind::BudgetExhausted {
                        limit: self.step_budget,
                    },
                    root_span,
                ));
            }
            match frame {
                Frame::PushScope { scope, env } => self.enter_scoped(&env, scope),
                Frame::BindMappedFold {
                    p0,
                    p1,
                    elem,
                    acc,
                    indices,
                } => {
                    // The function is the value this frame's expansion put
                    // directly beneath it: the body reads it as `fun[elem]`,
                    // and the collection is its `DOMAIN` – or the surface
                    // index set, lowered like any other expression.
                    let Some(fun) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "a fold over a function",
                            "internal: missing the function to fold over",
                            root_span,
                        ));
                    };
                    let read = Kera::FunApp(Arc::clone(&fun), Kera::Var(elem).rc()).rc();
                    let mut scope = HashMap::default();
                    scope.insert(p0, Binding::Value(read));
                    scope.insert(p1, Binding::Value(Kera::Var(acc).rc()));
                    // Through `enter_scoped`, like every scope its
                    // `Frame::PopScope` closes: `leave_scoped` pops one save
                    // per scope, and a scope pushed without one made it pop
                    // the *enclosing* frame's save instead – restoring an
                    // inlined definition's caller scopes early and leaving a
                    // binder's scope in force after the binder ended.
                    self.enter_scoped(&None, scope);
                    match indices {
                        Some(ix) => stack.push(Frame::Expand(ix)),
                        None => {
                            let dom = Kera::Domain(fun).rc();
                            stack.push(Frame::Kera(dom));
                        }
                    }
                }
                Frame::PopScope => self.leave_scoped(),
                Frame::BindExceptAt {
                    path_len,
                    before,
                    acc,
                } => {
                    // `@` in the k-th update of `[f EXCEPT !p1 = v1, !p2 = v2]`
                    // denotes the **partially updated** function applied at
                    // this update's path – not the original `f`, and certainly
                    // not the previous update's value.
                    //
                    // TLC settles it: `[[a |-> 1] EXCEPT !.a = 5, !.a = @ + 100].a`
                    // is 105, not 101, so `@` sees the 5. That follows from
                    // the language definition, where the multi-update form is
                    // an abbreviation for nested single updates and `@` in
                    // `[g EXCEPT ![c] = e]` denotes `g[c]`.
                    //
                    // With the bindings kept, the partially updated function is
                    // the name `acc`, which the `LET`s the `EXCEPT` is built as
                    // bind (`build_except_lets`); otherwise it is rebuilt here
                    // by replaying the earlier updates, exactly as
                    // `build_except` will.
                    //
                    // The old code took the function to be a fixed
                    // `path_len + 1` below the top of the value stack. That
                    // holds only for the *first* update; by the second, the
                    // first update's indices and value sit in between, so it
                    // picked up `v1` and lowered `@` to `v1[c2]`. Silent, and
                    // a wrong value rather than a refusal – it typed as a
                    // record where a model value belonged, which is how it
                    // was found.
                    let mut at = match &acc {
                        Some(name) => Kera::Var(name.clone()).rc(),
                        None => {
                            let n = values.len();
                            let skipped: usize = before.iter().map(|p| p + 1).sum();
                            let base_at = n
                                .checked_sub(path_len)
                                .and_then(|i| i.checked_sub(skipped))
                                .and_then(|i| i.checked_sub(1));
                            let Some(base_at) = base_at else {
                                return Err(LowerError::unsupported(
                                    "an `EXCEPT` update",
                                    "internal: the function being updated was not on the stack",
                                    root_span,
                                ));
                            };
                            let Some(mut acc) = values.get(base_at).cloned() else {
                                return Err(LowerError::unsupported(
                                    "an `EXCEPT` update",
                                    "internal: the function being updated was not on the stack",
                                    root_span,
                                ));
                            };
                            let mut c = base_at + 1;
                            for pl in &before {
                                let Some(path) = values.get(c..c + pl).map(<[KeraRef]>::to_vec)
                                else {
                                    break;
                                };
                                let Some(value) = values.get(c + pl).cloned() else {
                                    break;
                                };
                                acc = nest_except(acc, &path, value, root_span)?;
                                c += pl + 1;
                            }
                            acc
                        }
                    };
                    // This update's indices are the top of the stack.
                    let Some(cursor) = values.len().checked_sub(path_len) else {
                        return Err(LowerError::unsupported(
                            "an `EXCEPT` update",
                            "internal: missing index expressions",
                            root_span,
                        ));
                    };
                    for k in 0..path_len {
                        let Some(idx) = values.get(cursor + k) else {
                            break;
                        };
                        at = Kera::FunApp(at, Arc::clone(idx)).rc();
                    }
                    let mut scope = HashMap::default();
                    scope.insert("@".to_string(), Binding::Value(at));
                    // Closed by `Frame::PopScope`, so opened like the others
                    // (see `BindMappedFold`).
                    self.enter_scoped(&None, scope);
                }
                Frame::BuildExceptLets {
                    updates,
                    accs,
                    span,
                } => {
                    let n: usize = 1 + updates.iter().map(|u| 1 + u.path.len()).sum::<usize>();
                    let at = values.len().checked_sub(n).ok_or_else(|| {
                        LowerError::unsupported("an `EXCEPT`", "internal: missing its parts", span)
                    })?;
                    let kids: Vec<KeraRef> = values.split_off(at);
                    let built = build_except_lets(updates, &kids, &accs, span)?;
                    values.push(built);
                }
                Frame::KeepInCtx(ctx, body) => {
                    if let Some(v) = values.last()
                        && let Ok(mut lowered) = ctx.lowered.lock()
                    {
                        lowered.insert(body, Arc::clone(v));
                    }
                }
                Frame::CacheStore(name) => {
                    if let Some(v) = values.last() {
                        self.cache.insert(name, Arc::clone(v));
                    }
                }
                Frame::Inline {
                    name,
                    params,
                    body,
                    span,
                    cache_as,
                    env,
                    applied,
                } => {
                    if self.inline_depth >= self.max_inline_depth {
                        // `NIXIE_TLA_DEBUG_INLINE=1`: the definitions open
                        // at the limit, outermost first.
                        if std::env::var_os("NIXIE_TLA_DEBUG_INLINE").is_some() {
                            let open: Vec<String> = self
                                .inline_open
                                .iter()
                                .filter_map(|o| o.as_ref())
                                .map(|a| match a {
                                    ActionInlined::Whole(n) => format!("{n}[whole]"),
                                    ActionInlined::Applied { name, args, .. } => {
                                        format!("{name}/{}", args.len())
                                    }
                                })
                                .collect();
                            eprintln!(
                                "NIXIE_TLA_DEBUG_INLINE: {} open at the limit: {}",
                                open.len(),
                                open.join(" > ")
                            );
                        }
                        // A RECURSIVE-declared (or self-referential)
                        // definition hitting the limit is not "too deep",
                        // it is *infinite*: the named diagnostic says what
                        // to do instead, in Apalache's own terms.
                        if self.recursive_names.contains(&name) {
                            return Err(LowerError::unsupported(
                                &format!("the recursive operator `{name}`"),
                                "recursive operators have no finite inlining; Apalache \
                                 dropped them too – spell the recursion as ApaFoldSet / \
                                 ApaFoldSeqLeft, or as a recursive function",
                                span,
                            ));
                        }
                        return Err(LowerError::new(
                            LowerErrorKind::InlineLimit {
                                name,
                                limit: self.max_inline_depth,
                            },
                            span,
                        ));
                    }
                    let mut scope = HashMap::default();
                    // The arguments bound by name ([`Lowerer::with_let_bindings`]):
                    // their names and terms, the last parameter's first, as
                    // they come off the stack.
                    let mut bound: Vec<(Name, KeraRef)> = Vec::new();
                    for (p, arity) in params.iter().rev() {
                        if *arity > 0 {
                            // Bound by `expand` as an operator, not a value.
                            continue;
                        }
                        let Some(v) = values.pop() else {
                            return Err(LowerError::new(
                                LowerErrorKind::Arity {
                                    name: name.clone(),
                                    expected: params.len(),
                                    found: 0,
                                },
                                span,
                            ));
                        };
                        // An argument the body reads, whose evaluation
                        // allocates, branches or iterates, is bound as a
                        // `LET` the body forces on its first read, not spliced
                        // in at every read of the parameter – unless it is a
                        // formula that mentions `'`, an action the successor
                        // enumeration must walk by its shape (`is_a_value`).
                        // One the body never reads is not bound: the binding
                        // would never be forced, and costs its entry.
                        if self.let_bindings
                            && !is_a_read(&v)
                            && self.body_reads(body, p)
                            && (is_a_value(&v) || !self.mentions_prime(&v))
                        {
                            let fresh = self.fresh_name(p);
                            scope.insert(p.clone(), Binding::Bound(fresh.clone()));
                            bound.push((fresh, v));
                        } else {
                            scope.insert(p.clone(), Binding::Value(v));
                        }
                    }
                    if let Some(extra) = self.pending_ops.remove(&span.start.offset) {
                        for (k, v) in extra {
                            scope.insert(k, v);
                        }
                    }
                    // An application under these values was lowered before:
                    // its body stands as it came to, in a node of this
                    // application's own with its mark, and the application's
                    // mark on it as `Frame::PopInline` writes it.
                    let key = if bound.is_empty() {
                        self.app_key(
                            body,
                            scope.iter().chain(
                                env.iter()
                                    .flat_map(|e| e.scopes.iter().flat_map(|f| f.iter())),
                            ),
                            &[],
                        )
                    } else {
                        None
                    };
                    if let Some((at, names)) = key.as_ref()
                        && let Some((v, mark)) = self.app_hit(at, names)
                    {
                        let root = self.applied_again(&v, mark);
                        if let Some(inlined) = self.application_mark(&name, body, &applied) {
                            self.mark_inlined(&root, inlined);
                        }
                        if let Some(key) = cache_as {
                            stack.push(Frame::CacheStore(key));
                        }
                        values.push(root);
                        continue;
                    }
                    self.inline_depth += 1;
                    self.enter_scoped(&env, scope);
                    // The body's root is marked with the application once the
                    // body is lowered (`Frame::PopInline`): what the
                    // explicit-state engine names a step by. A lowerer not
                    // built to mark collects nothing.
                    let inlined = self.application_mark(&name, body, &applied);
                    self.inline_open.push(inlined);
                    // After the mark and the share cache, which read the
                    // body's root as it stands.
                    if !bound.is_empty() {
                        stack.push(Frame::WrapLets { bound });
                    }
                    if let Some(key) = cache_as {
                        stack.push(Frame::CacheStore(key));
                    }
                    stack.push(Frame::PopInline);
                    stack.push(Frame::AppKept(key, body, self.frames()));
                    stack.push(Frame::Expand(body));
                }
                Frame::MemberBody(body) => {
                    // The context is pushed: the member's body is applied to
                    // its parameters' values under the substitutions in
                    // force, and is taken or kept by those. What is bound
                    // around the use is no application's, unless the module
                    // is read in its own scope.
                    let from = if self.ctx.last().is_some_and(|c| c.identity) {
                        0
                    } else {
                        self.scopes.len() - 1
                    };
                    let key =
                        self.app_key(body, self.scopes[from..].iter().flat_map(|f| f.iter()), &[]);
                    if let Some((at, names)) = key.as_ref()
                        && let Some((v, mark)) = self.app_hit(at, names)
                    {
                        let root = self.applied_again(&v, mark);
                        values.push(root);
                    } else {
                        stack.push(Frame::AppKept(key, body, self.frames()));
                        stack.push(Frame::Expand(body));
                    }
                }
                Frame::AppKept(key, body, since) => {
                    if let Some(v) = values.last() {
                        self.keep_app(key, body, v, self.frames() - since);
                    }
                }
                Frame::PopInline => {
                    self.leave_scoped();
                    self.inline_depth = self.inline_depth.saturating_sub(1);
                    if let Some(Some(inlined)) = self.inline_open.pop()
                        && let Some(root) = values.last()
                    {
                        self.mark_inlined(root, inlined);
                    }
                }
                Frame::WrapLets { bound } => {
                    let body = values.pop().ok_or_else(|| {
                        LowerError::unsupported(
                            "an operator's body",
                            "internal: missing the body",
                            root_span,
                        )
                    })?;
                    // Outermost the first parameter's, as the parameters go.
                    let wrapped = bound.into_iter().fold(body, |body, (var, value)| {
                        Kera::Let { var, value, body }.rc()
                    });
                    values.push(wrapped);
                }
                Frame::PushLiteral(v) => values.push(v),
                Frame::BuildTuple(n) => {
                    let at = values.len().checked_sub(n).ok_or_else(|| {
                        LowerError::unsupported(
                            "an `EXCEPT` index",
                            "internal: missing index expressions",
                            root_span,
                        )
                    })?;
                    let parts: Vec<KeraRef> = values.split_off(at);
                    values.push(Kera::Tuple(parts).rc());
                }
                Frame::PushInstanceCtx {
                    module,
                    subst_names,
                    subst_ops,
                    member_params,
                    action,
                    identity,
                } => {
                    // The lowered substitutions come off first: the frames
                    // expanded them after the arguments, so their values are
                    // on top of them, the first name's value pushed last.
                    // The last name takes the first value off. Taken after
                    // the arguments instead, as they were, each name took
                    // the value pushed before its own and the first names
                    // the arguments themselves: `I!F(1)` through `I ==
                    // INSTANCE M WITH c <- 5` read `c` as `1` and `F`'s
                    // parameter as `5`, wherever both were in the frame
                    // (`Add(a) == a + c` hid it: the sum was the same).
                    let mut subst = HashMap::default();
                    for n in subst_names.iter().rev() {
                        let Some(v) = values.pop() else {
                            return Err(LowerError::unsupported(
                                "an `INSTANCE` substitution",
                                "internal: missing replacement",
                                root_span,
                            ));
                        };
                        subst.insert(n.clone(), v);
                    }
                    // Then the arguments, the last parameter's first, as
                    // `Frame::Inline` binds them. An operator parameter's
                    // argument is an opaque reference the body cannot
                    // apply: it comes off to keep the stack, and binds
                    // nothing, as before.
                    let mut scope = HashMap::default();
                    for (p, arity) in member_params.iter().rev() {
                        let Some(v) = values.pop() else {
                            return Err(LowerError::unsupported(
                                "an instance member application",
                                "internal: missing argument",
                                root_span,
                            ));
                        };
                        if *arity > 0 {
                            continue;
                        }
                        scope.insert(p.clone(), Binding::Value(v));
                    }
                    // Every substituted name – `WITH` replacements and
                    // implicit same-named symbols alike – arrives as a value
                    // pushed by `push_instance_body`; the resolution rules
                    // (enclosing instance, `.cfg` constant, definition,
                    // declared symbol, hard error) live in
                    // `resolve_implicit`, where the spans still point at the
                    // instance rather than at a late name error.
                    let ops: HashMap<String, OpSubst<'a>> = subst_ops.into_iter().collect();
                    // What is bound around the use of a member is not in
                    // scope in the module it is a member of.
                    if !identity {
                        scope.insert(
                            INSTANCE_BOUNDARY.to_string(),
                            Binding::Bound(Name::from(INSTANCE_BOUNDARY)),
                        );
                    }
                    let shared = self.context(InstanceCtx {
                        module,
                        subst,
                        ops,
                        identity,
                        lowered: std::sync::Mutex::default(),
                        hash: 0,
                    });
                    self.ctx.push(shared);
                    self.scopes.push(scope);
                    self.instance_action.push(action);
                }
                Frame::EnterCtx(ctx) => {
                    let here = core::mem::replace(&mut self.ctx, ctx);
                    self.ctx_saves.push(here);
                }
                Frame::LeaveCtx => {
                    if let Some(here) = self.ctx_saves.pop() {
                        self.ctx = here;
                    }
                }
                Frame::Site(e) => {
                    if let (Some(home), Some(root)) = (self.current_module(), values.last()) {
                        self.mark_site(root, actions::Written::inside(home, e));
                    }
                }
                Frame::OpenMember(inst, member, span) => {
                    self.push_instance_body(&inst, &member, None, &[], span, &mut stack)?;
                }
                Frame::PopInstanceCtx => {
                    self.ctx.pop();
                    self.scopes.pop();
                    // The member's lowered body is on the stack: marked with
                    // what TLC's walk makes of a member.
                    if let Some(inlined) = self.instance_action.pop().flatten()
                        && let Some(root) = values.last()
                    {
                        self.mark_inlined(root, inlined);
                    }
                }
                Frame::PopLetDefs(saved_defs, saved_insts) => {
                    self.exit_let((saved_defs, saved_insts))
                }
                // `f[x \in S] == e` at a use site: it denotes a *value*, so
                // it expands as `[x \in S |-> e]`.
                //
                // `f[x \in S, y \in T] == e` is a function of one variable
                // ranging over `S \X T`, exactly as the expression form
                // `[x \in S, y \in T |-> e]` already was – the two differ
                // only in where they are written, and lowering them
                // differently was the whole defect. Nesting binders instead
                // would be a different function: one that returns a function.
                Frame::PopRecursion(name) => {
                    self.recursing.remove(&name);
                }
                Frame::ExpandFun(name, bounds, body) => {
                    // Self-referential? Then the body must be lowered with the
                    // name *free*, and the result is a `RecFun` rather than an
                    // ordinary function constructor.
                    let recursive = mentions_name(body, &name);
                    if recursive {
                        self.recursing.insert(name.clone());
                        stack.push(Frame::PopRecursion(name.clone()));
                    }
                    let total: usize = bounds.iter().map(|b| b.patterns.len()).sum();
                    let mut scope = HashMap::default();
                    let var = if total == 1 {
                        let mut first = None;
                        for b in bounds {
                            for p in &b.patterns {
                                first = Some(self.bind_pattern(p, &mut scope));
                            }
                        }
                        first
                    } else if total == 0 {
                        None
                    } else {
                        Some(self.bind_product(bounds, &mut scope))
                    };
                    let Some(var) = var else {
                        return Err(LowerError::unsupported(
                            "a function definition with no bound variable",
                            "internal",
                            root_span,
                        ));
                    };
                    // The recursive name is a binder like any other, so it
                    // gets a fresh one and the body sees the fresh name
                    // through its scope: two recursive functions called
                    // `f` in sibling `LET`s would otherwise lower with the
                    // *same* binder, and inference – which keys free names
                    // by name – would fuse two unrelated functions into
                    // one variable. The binder-uniqueness check exists to
                    // make that impossible to reintroduce.
                    let rec_name = recursive.then(|| self.fresh_name(&name));
                    if let Some(rn) = &rec_name {
                        scope.insert(name.clone(), Binding::Value(Kera::Var(rn.clone()).rc()));
                    }
                    stack.push(Frame::BuildFun {
                        var,
                        domains: total,
                        recursive: rec_name,
                    });
                    stack.push(Frame::PopScope);
                    stack.push(Frame::Expand(body));
                    stack.push(Frame::PushScope { scope, env: None });
                    for b in bounds.iter().rev() {
                        for _ in 0..b.patterns.len() {
                            stack.push(Frame::Expand(&b.domain));
                        }
                    }
                }
                Frame::BuildFun {
                    var,
                    domains,
                    recursive,
                } => {
                    let Some(body) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "a function definition",
                            "internal: missing body",
                            root_span,
                        ));
                    };
                    let mut doms = Vec::with_capacity(domains);
                    for _ in 0..domains {
                        let Some(d) = values.pop() else {
                            return Err(LowerError::unsupported(
                                "a function definition",
                                "internal: missing domain",
                                root_span,
                            ));
                        };
                        doms.push(d);
                    }
                    doms.reverse();
                    let set = if doms.len() == 1 {
                        doms.swap_remove(0)
                    } else {
                        Kera::Times(doms).rc()
                    };
                    values.push(match recursive {
                        Some(name) => Kera::RecFun(Box::new(crate::kera::RecFun {
                            name,
                            var,
                            set,
                            body,
                        }))
                        .rc(),
                        None => Kera::FunDef { var, set, body }.rc(),
                    });
                }
                Frame::BuildBagOfAll { acc, elem, out } => {
                    let (Some(f_of_elem), Some(bag)) = (values.pop(), values.pop()) else {
                        return Err(LowerError::unsupported(
                            "`BagOfAll`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    // `B[elem]`: the copies carried over for this element.
                    let copies = Kera::FunApp(bag.clone(), Kera::Var(elem.clone()).rc()).rc();
                    // `[out \\in {F(elem)} |-> B[elem]]`: the singleton bag.
                    let single = Kera::FunDef {
                        var: out,
                        set: Kera::SetEnum(vec![f_of_elem]).rc(),
                        body: copies,
                    }
                    .rc();
                    // `acc (+) single`, through the same `\\oplus` desugaring
                    // every bag addition takes, so encoders and the evaluator
                    // see one shape.
                    let step = self
                        .bag_desugar("\\oplus", &[Kera::Var(acc.clone()).rc(), single])
                        .ok_or_else(|| {
                            LowerError::unsupported(
                                "`BagOfAll`",
                                "internal: bag addition has no lowering",
                                root_span,
                            )
                        })?;
                    values.push(
                        Kera::Fold(Box::new(crate::kera::Fold {
                            over: FoldOver::Set,
                            acc,
                            elem,
                            base: self.builtin_constant("EmptyBag").ok_or_else(|| {
                                LowerError::unsupported(
                                    "`BagOfAll`",
                                    "internal: EmptyBag has no lowering",
                                    root_span,
                                )
                            })?,
                            collection: Kera::Domain(bag).rc(),
                            body: step,
                        }))
                        .rc(),
                    );
                }
                Frame::BuildSelectSeq { acc, elem } => {
                    let (Some(f_of_elem), Some(seq)) = (values.pop(), values.pop()) else {
                        return Err(LowerError::unsupported(
                            "`SelectSeq`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    let keep = Kera::Ite(
                        f_of_elem,
                        Kera::Opaque(
                            Name::from("Append"),
                            vec![Kera::Var(acc.clone()).rc(), Kera::Var(elem.clone()).rc()].into(),
                        )
                        .rc(),
                        Kera::Var(acc.clone()).rc(),
                    )
                    .rc();
                    values.push(
                        Kera::Fold(Box::new(crate::kera::Fold {
                            over: FoldOver::SeqLeft,
                            acc,
                            elem,
                            base: Kera::Tuple(Vec::new()).rc(),
                            collection: seq,
                            body: keep,
                        }))
                        .rc(),
                    );
                }
                Frame::BuildLets { vars, span } => {
                    let Some(mut out) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "a `LET`'s body",
                            "internal: missing the body",
                            span,
                        ));
                    };
                    let at = values.len().checked_sub(vars.len()).ok_or_else(|| {
                        LowerError::unsupported(
                            "a `LET`'s definitions",
                            "internal: missing the values",
                            span,
                        )
                    })?;
                    let defined = values.split_off(at);
                    for (var, value) in vars.into_iter().zip(defined).rev() {
                        out = Kera::Let {
                            var,
                            value,
                            body: out,
                        }
                        .rc();
                    }
                    values.push(out);
                }
                Frame::StoreRecDef { name, params, span } => {
                    let Some(body) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "a `LET RECURSIVE` operator's body",
                            "internal: missing the body",
                            span,
                        ));
                    };
                    self.rec_defs.insert(
                        name.clone(),
                        crate::kera::RecDef {
                            name: Name::from(name),
                            params,
                            body,
                            closed: false,
                        },
                    );
                }
                Frame::BuildRecCall { name, argc, span } => {
                    let at = values.len().checked_sub(argc).ok_or_else(|| {
                        LowerError::unsupported(
                            "a recursive operator's arguments",
                            "internal: missing children",
                            span,
                        )
                    })?;
                    let args = values.split_off(at);
                    values.push(
                        Kera::RecCall {
                            name: Name::from(name),
                            args: args.into(),
                        }
                        .rc(),
                    );
                }
                Frame::BuildBuiltinOp { sym, span } => {
                    let (Some(y), Some(x)) = (values.pop(), values.pop()) else {
                        return Err(LowerError::unsupported(
                            "a built-in operator argument",
                            "internal: missing children",
                            span,
                        ));
                    };
                    let built = build_infix(sym, x, y, span, &mut self.fresh)?;
                    values.push(built);
                }
                Frame::Kera(k) => values.push(k),
                Frame::BuildFunAsSeq => {
                    let (Some(len), Some(f)) = (values.pop(), values.pop()) else {
                        return Err(LowerError::unsupported(
                            "`FunAsSeq`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    values.push(Kera::Opaque(Name::from("FunAsSeq"), vec![f, len].into()).rc());
                }
                Frame::BuildVariant { tag } => {
                    let Some(value) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "`Variant`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    values.push(
                        Kera::Variant {
                            tag: tag.into(),
                            value,
                        }
                        .rc(),
                    );
                }
                Frame::BuildVariantTag => {
                    let Some(v) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "`VariantTag`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    values.push(Kera::VariantTag(v).rc());
                }
                Frame::BuildVariantGet { tag, has_else } => {
                    let else_v = if has_else { values.pop() } else { None };
                    let Some(v) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "`VariantGet*`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    if has_else && else_v.is_none() {
                        return Err(LowerError::unsupported(
                            "`VariantGetOrElse`",
                            "internal: missing the default",
                            root_span,
                        ));
                    }
                    values.push(
                        Kera::VariantGet {
                            tag: tag.into(),
                            value: v,
                            or_else: else_v,
                        }
                        .rc(),
                    );
                }
                Frame::BuildVariantFilter { tag } => {
                    let Some(set) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "`VariantFilter`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    values.push(
                        Kera::VariantFilter {
                            tag: tag.into(),
                            set,
                        }
                        .rc(),
                    );
                }
                Frame::BuildMkSeq { var, n } => {
                    let Some(body) = values.pop() else {
                        return Err(LowerError::unsupported(
                            "`MkSeq`",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    let lo = Kera::Int("1".into()).rc();
                    let hi = Kera::Int(n.to_string()).rc();
                    values.push(
                        Kera::FunDef {
                            var,
                            set: Kera::Range(lo, hi).rc(),
                            body,
                        }
                        .rc(),
                    );
                }
                Frame::OpaqueAs { name } => {
                    let Some(arg) = values.pop() else {
                        return Err(LowerError::unsupported(
                            name.as_str(),
                            "internal: missing child",
                            root_span,
                        ));
                    };
                    values.push(Kera::Opaque(name, vec![arg].into()).rc());
                }
                Frame::BuildMkSeqOver { var } => {
                    let (Some(body), Some(n)) = (values.pop(), values.pop()) else {
                        return Err(LowerError::unsupported(
                            "__ApalacheMkSeq",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    values.push(
                        Kera::FunDef {
                            var,
                            set: Kera::Range(Kera::Int("1".into()).rc(), n).rc(),
                            body,
                        }
                        .rc(),
                    );
                }
                Frame::BuildFold { over, acc, elem } => {
                    let (Some(body), Some(collection), Some(base)) =
                        (values.pop(), values.pop(), values.pop())
                    else {
                        return Err(LowerError::unsupported(
                            "a fold",
                            "internal: missing children",
                            root_span,
                        ));
                    };
                    values.push(
                        Kera::Fold(Box::new(crate::kera::Fold {
                            over,
                            acc,
                            elem,
                            base,
                            collection,
                            body,
                        }))
                        .rc(),
                    );
                }
                Frame::Build(e, n) => {
                    let built = self.build(e, &mut values, n)?;
                    values.push(built);
                }
                Frame::Expand(e) => self.expand(e, &mut stack, &mut values)?,
            }
        }

        values.pop().ok_or_else(|| {
            LowerError::unsupported(
                "this expression",
                "internal: lowering produced no value",
                root_span,
            )
        })
    }

    /// Bind one bound group, producing the scope entries and the binder name.
    ///
    /// A plain pattern binds a fresh name directly. A tuple pattern binds one
    /// fresh name and projects the components out of it, which is what keeps
    /// every kernel binder single-variable.
    pub(crate) fn bind_pattern(
        &mut self,
        pat: &Pattern,
        scope: &mut HashMap<String, Binding<'a>>,
    ) -> Name {
        match pat {
            Pattern::Name(id) => {
                let fresh = self.fresh_name(&id.name);
                scope.insert(id.name.clone(), Binding::Bound(fresh.clone()));
                fresh
            }
            Pattern::Tuple(ids) => {
                let fresh = self.fresh_name("tuple");
                let tv = Kera::Var(fresh.clone()).rc();
                for (i, id) in ids.iter().enumerate() {
                    let idx = Kera::Int((i + 1).to_string()).rc();
                    scope.insert(
                        id.name.clone(),
                        Binding::Value(Kera::FunApp(Arc::clone(&tv), idx).rc()),
                    );
                }
                fresh
            }
        }
    }

    /// Push the frames for a chain of binders over `bounds`, ending in `body`.
    ///
    /// `make` turns (var, set, body) into the kernel node, so the same
    /// machinery serves `\A`, `\E`, `{x \in S : p}`, `{e : x \in S}` and
    /// `[x \in S |-> e]`.
    pub(crate) fn expand_binder_chain(
        &mut self,
        expr: &'a Expr,
        bounds: &'a [Bound],
        body: &'a Expr,
        stack: &mut Vec<Frame<'a>>,
    ) {
        // Children pushed, in evaluation order: every domain, then the body.
        // `Build` rebuilds the chain from them.
        let total: usize = bounds.iter().map(|b| b.patterns.len()).sum();
        let mut scope = HashMap::default();
        let mut names = Vec::with_capacity(total);
        for b in bounds {
            for p in &b.patterns {
                names.push(self.bind_pattern(p, &mut scope));
            }
        }
        self.binder_names.insert(expr.span.start.offset, names);

        stack.push(Frame::Build(expr, total + 1));
        stack.push(Frame::PopScope);
        if matches!(expr.kind, ExprKind::Quant { .. }) {
            self.push_sited(body, stack);
        } else {
            stack.push(Frame::Expand(body));
        }
        stack.push(Frame::PushScope { scope, env: None });
        // Domains are outside the binder's scope.
        for b in bounds.iter().rev() {
            for _ in 0..b.patterns.len() {
                stack.push(Frame::Expand(&b.domain));
            }
        }
    }

    /// Bind one fresh variable standing for a *tuple* of the `bounds`'
    /// variables, with each original name bound to its projection, and return
    /// that variable.
    ///
    /// Shared by every multi-variable binder, and shared on purpose: the
    /// projection rule is a semantic decision (`x` is component `i` of the
    /// bound tuple, counting across all the bounds, and a tuple pattern
    /// projects again inside that), and two copies of it would be two
    /// semantics to keep in agreement.
    pub(crate) fn bind_product(
        &mut self,
        bounds: &'a [Bound],
        scope: &mut HashMap<String, Binding<'a>>,
    ) -> Name {
        let tv = self.fresh_name("arg");
        let tvar = Kera::Var(tv.clone()).rc();
        let mut i = 0usize;
        for b in bounds {
            for p in &b.patterns {
                i += 1;
                let proj = Kera::FunApp(Arc::clone(&tvar), Kera::Int(i.to_string()).rc()).rc();
                match p {
                    Pattern::Name(id) => {
                        scope.insert(id.name.clone(), Binding::Value(proj));
                    }
                    Pattern::Tuple(ids) => {
                        for (j, id) in ids.iter().enumerate() {
                            let inner = Kera::FunApp(
                                Arc::clone(&proj),
                                Kera::Int((j + 1).to_string()).rc(),
                            )
                            .rc();
                            scope.insert(id.name.clone(), Binding::Value(inner));
                        }
                    }
                }
            }
        }
        tv
    }

    /// Bind one fresh variable over the product of `bounds`, projecting the
    /// components out of it.
    ///
    /// Shared by `[x \in S, y \in T |-> e]` and `{e : x \in S, y \in T}`:
    /// both range over every *combination*, and both must end up with a single
    /// kernel binder. Nesting binders instead is wrong for the set map – it
    /// yields a set of sets – and wrong for the function, whose domain is the
    /// product.
    pub(crate) fn expand_product_binder(
        &mut self,
        e: &'a Expr,
        bounds: &'a [Bound],
        body: &'a Expr,
        stack: &mut Vec<Frame<'a>>,
    ) {
        let total: usize = bounds.iter().map(|b| b.patterns.len()).sum();
        let mut scope = HashMap::default();
        let tv = self.bind_product(bounds, &mut scope);
        self.binder_names.insert(e.span.start.offset, vec![tv]);
        stack.push(Frame::Build(e, total + 1));
        stack.push(Frame::PopScope);
        stack.push(Frame::Expand(body));
        stack.push(Frame::PushScope { scope, env: None });
        for b in bounds.iter().rev() {
            for _ in 0..b.patterns.len() {
                stack.push(Frame::Expand(&b.domain));
            }
        }
    }

    /// Whether this application is one of Apalache's folds rather than a
    /// definition that happens to share the name.
    ///
    /// The `Apa` prefix exists to reserve these names, so in practice the
    /// answer is yes. What this guards is the one case where it is not – and
    /// it cannot simply defer whenever a definition exists, because
    /// `Apalache.tla` defines both names itself, `RECURSIVE`, and deferring
    /// would defer to *that*. So a definition wins only when the application
    /// does not look like a fold: its first argument is not a two-parameter
    /// operator, and no reading of it as a fold was ever going to work.
    pub(crate) fn folds_here(&self, name: &str, args: &'a [Expr]) -> bool {
        if self.lookup(name).is_none() && !self.defs.contains_key(name) {
            return true;
        }
        let Some(first) = args.first() else {
            return false;
        };
        matches!(
            self.as_operator(first),
            Some(Binding::Op { params, .. }) if params.len() == 2
        )
    }

    /// Lower `ApaFoldSet(Op, base, S)` / `ApaFoldSeqLeft(Op, base, seq)`.
    ///
    /// The operator's body is lowered **once**, with its two parameters left
    /// free and renamed to fresh names; [`Kera::Fold`] records which names
    /// they are, and whoever consumes the fold binds them. Lowering it once is
    /// the point: a set's members are not known here, so there is nothing to
    /// unroll against, and the encoder is where the candidate list lives.
    ///
    /// The parameters are renamed rather than kept because the body is lowered
    /// into a term that may sit inside an enclosing binder. Every binder
    /// lowering introduces is unique, and a fold's parameters have to join that
    /// discipline: otherwise a fold under `\E p \in S` whose operator also
    /// calls a parameter `p` would capture it.
    pub(crate) fn expand_fold(
        &mut self,
        e: &'a Expr,
        over: FoldOver,
        args: &'a [Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        self.expand_fold_with(e, over, args, false, span, stack)
    }

    /// The fold expansion proper, with the community modules' argument
    /// order available: their folds (`FoldSet`, `FoldSeq`, …) accumulate in
    /// the operator's **right** parameter – `op(element, accumulator)` –
    /// where `ApaFoldSet`/`ApaFoldSeqLeft` accumulate in the left, so the
    /// rewire binds the parameters the other way around rather than
    /// synthesizing a swapped operator.
    pub(crate) fn expand_fold_with(
        &mut self,
        e: &'a Expr,
        over: FoldOver,
        args: &'a [Expr],
        swapped: bool,
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        let [op, base, collection] = args else {
            return Err(LowerError::unsupported(
                "a fold",
                "internal: a fold takes three arguments",
                span,
            ));
        };
        let Some(Binding::Op { params, body, env }) = self.as_operator(op) else {
            return Err(LowerError::unsupported(
                "this fold",
                "its first argument must be an operator: pass a defined \
                 two-parameter operator or a `LAMBDA`",
                op.span,
            ));
        };
        if params.len() != 2 {
            return Err(LowerError::new(
                LowerErrorKind::Arity {
                    name: "the folding operator".into(),
                    expected: 2,
                    found: params.len(),
                },
                op.span,
            ));
        }
        if params.iter().any(|(_, arity)| *arity > 0) {
            return Err(LowerError::unsupported(
                "this fold",
                "its operator takes an operator of its own, which the kernel \
                 has no way to carry",
                op.span,
            ));
        }
        let acc = self.fresh_name(&params[0].0);
        let elem = self.fresh_name(&params[1].0);
        let mut scope = HashMap::default();
        if swapped {
            scope.insert(
                params[0].0.clone(),
                Binding::Value(Kera::Var(elem.clone()).rc()),
            );
            scope.insert(
                params[1].0.clone(),
                Binding::Value(Kera::Var(acc.clone()).rc()),
            );
        } else {
            scope.insert(
                params[0].0.clone(),
                Binding::Value(Kera::Var(acc.clone()).rc()),
            );
            scope.insert(
                params[1].0.clone(),
                Binding::Value(Kera::Var(elem.clone()).rc()),
            );
        }
        self.binder_names
            .insert(e.span.start.offset, vec![acc.clone(), elem.clone()]);
        stack.push(Frame::BuildFold { over, acc, elem });
        stack.push(Frame::PopScope);
        stack.push(Frame::Expand(body));
        stack.push(Frame::PushScope { scope, env });
        stack.push(Frame::Expand(collection));
        stack.push(Frame::Expand(base));
        Ok(())
    }

    /// Make a `LET`'s definitions visible for the body that follows –
    /// operators, functions and named instances, each shadowing what it
    /// shadows – and return what [`Self::exit_let`] restores afterwards.
    pub(crate) fn enter_let(
        &mut self,
        defs: &'a [nixie_tla_syntax::ast::Unit],
    ) -> Result<LetScope<'a>> {
        self.let_env_saves.push(Vec::new());
        self.let_rec_saves.push(Vec::new());
        let mut saved: Vec<(String, Option<Def<'a>>)> = Vec::new();
        let mut saved_insts: Vec<(String, Option<LetInstance<'a>>)> = Vec::new();
        for d in defs {
            match &d.kind {
                UnitKind::OpDef {
                    name, params, body, ..
                } => {
                    let def = Def {
                        params: params
                            .iter()
                            .map(|p| (p.name.name.clone(), p.arity))
                            .collect(),
                        body,
                        cacheable: false,
                    };
                    // The definition's lexical environment: the scopes in
                    // force here, where it is written – installed when its
                    // body is lowered at a use (see `Binding::Op::env`).
                    let env = self.snapshot();
                    let prev_env = self.let_envs.insert(name.name.clone(), env);
                    if let Some(saves) = self.let_env_saves.last_mut() {
                        saves.push((name.name.clone(), prev_env));
                    }
                    saved.push((name.name.clone(), self.defs.insert(name.name.clone(), def)));
                }
                UnitKind::FnDef {
                    name, bounds, body, ..
                } => {
                    self.funs
                        .insert(name.name.clone(), (bounds.as_slice(), body));
                    saved.push((name.name.clone(), None));
                }
                // `LET M == INSTANCE A [WITH …] IN …`: the instance is
                // scoped exactly like the definitions around it –
                // visible in the `IN` body, restored afterwards, and
                // shadowing a module-level instance of the same name
                // for that extent. test59.tla's `Next` is the case.
                UnitKind::ModuleDef {
                    name,
                    params,
                    instance,
                    ..
                } => {
                    let Some(target) = self.modules.get(&instance.module.name).copied() else {
                        return Err(LowerError::unsupported(
                            &format!("`{}`!…", name.name),
                            &format!(
                                "the instantiated module `{}` was not found on the \
                                     search path",
                                instance.module.name
                            ),
                            d.span,
                        ));
                    };
                    let inst = Instantiation {
                        module: target,
                        // The declaring scope is the module the walk
                        // is inside (or an instance member of it);
                        // recorded at use time, not here, because at
                        // this point only the frames know.
                        source: None,
                        with: instance
                            .substitutions
                            .iter()
                            .map(|(n, e)| (n.name.clone(), e))
                            .collect(),
                        params: params.iter().map(|p| p.name.name.clone()).collect(),
                        builtin: false,
                    };
                    let within = self.current_module().or(self.root);
                    saved_insts.push((
                        name.name.clone(),
                        self.instances.insert(name.name.clone(), (within, inst)),
                    ));
                }
                // A bare `INSTANCE M` unit cannot appear inside a
                // `LET` (its grammar is `name == INSTANCE …`), and the
                // parser cannot produce it there. If that ever
                // changes, refusing is the honest outcome – dropping
                // it silently would surface much later as a
                // name-resolution error pointing at the use.
                UnitKind::Instance { .. } => {
                    return Err(LowerError::unsupported(
                        "an `INSTANCE` inside `LET`",
                        "a `LET`-scoped instance must be named, `M == INSTANCE …`",
                        d.span,
                    ));
                }
                // For an evaluating consumer, a `LET RECURSIVE` operator is
                // called (`expand_apply`), its definition lowered for this
                // entry of the `LET` under a name of its own.
                UnitKind::Recursive(decls) if self.recursive_calls => {
                    for decl in decls {
                        self.let_rec_count += 1;
                        let unique = format!("{}#{}", decl.name.name, self.let_rec_count);
                        let prev = self.let_rec.insert(decl.name.name.clone(), unique);
                        if let Some(saves) = self.let_rec_saves.last_mut() {
                            saves.push((decl.name.name.clone(), prev));
                        }
                    }
                }
                UnitKind::Recursive(_) => {
                    return Err(LowerError::unsupported(
                        "`RECURSIVE` inside `LET`",
                        "a recursive operator has no finite unfolding; rewrite it as a \
                             fold over a finite set, or a function `[x \\in S |-> …]`",
                        d.span,
                    ));
                }
                UnitKind::ConstantDecl(_)
                | UnitKind::VariableDecl(_)
                | UnitKind::Extends(_)
                | UnitKind::Assume { .. }
                | UnitKind::Theorem { .. }
                | UnitKind::ProofDirective(_)
                | UnitKind::Separator
                | UnitKind::Submodule(_) => {}
            }
        }
        Ok((saved, saved_insts))
    }

    /// Restore the bindings a `LET`'s definitions shadowed, in the same order.
    pub(crate) fn exit_let(&mut self, (saved_defs, saved_insts): LetScope<'a>) {
        if let Some(recs) = self.let_rec_saves.pop() {
            for (name, prev) in recs.into_iter().rev() {
                match prev {
                    Some(u) => {
                        self.let_rec.insert(name, u);
                    }
                    None => {
                        self.let_rec.remove(&name);
                    }
                }
            }
        }
        if let Some(envs) = self.let_env_saves.pop() {
            for (name, prev) in envs {
                match prev {
                    Some(e) => {
                        self.let_envs.insert(name, e);
                    }
                    None => {
                        self.let_envs.remove(&name);
                    }
                }
            }
        }
        for (name, prev) in saved_defs {
            match prev {
                Some(d) => {
                    self.defs.insert(name, d);
                }
                None => {
                    self.defs.remove(&name);
                    self.funs.remove(&name);
                }
            }
        }
        for (name, prev) in saved_insts {
            match prev {
                Some(i) => {
                    self.instances.insert(name, i);
                }
                None => {
                    self.instances.remove(&name);
                }
            }
        }
    }

    pub(crate) fn expand(
        &mut self,
        e: &'a Expr,
        stack: &mut Vec<Frame<'a>>,
        values: &mut Vec<KeraRef>,
    ) -> Result<()> {
        nixie_base::stack_guard!(Err(crate::error::LowerError::stack_budget_exhausted()));
        let span = e.span;
        match &e.kind {
            ExprKind::Int { base, digits } => {
                let Some(dec) = digits_to_decimal(*base, digits) else {
                    return Err(LowerError::unsupported(
                        "this numeral",
                        "its digits are not valid in the base it was written in",
                        span,
                    ));
                };
                values.push(Kera::Int(dec).rc());
            }
            ExprKind::Str(s) => values.push(Kera::Str(Name::from(s)).rc()),
            ExprKind::Real(_) => {
                return Err(LowerError::unsupported(
                    "a real literal",
                    "the kernel has no real numbers; use integers, or `Reals` arithmetic \
                     once it is encoded",
                    span,
                ));
            }
            ExprKind::At => match self.lookup("@") {
                Some(Binding::Value(v)) => values.push(v),
                _ => {
                    return Err(LowerError::unsupported(
                        "`@`",
                        "it may only appear inside an `EXCEPT` update",
                        span,
                    ));
                }
            },
            ExprKind::Name(q) => self.expand_name(q, span, stack, values)?,
            ExprKind::Apply { head, args } => {
                self.expand_apply(e, head, args, span, stack)?;
            }
            ExprKind::Quant { kind, bounds, body } => {
                if matches!(kind, QuantKind::TemporalForall | QuantKind::TemporalExists) {
                    return Err(LowerError::unsupported(
                        "a temporal quantifier (`\\AA` / `\\EE`)",
                        "it quantifies over behaviours, which is spec structure rather than \
                         a kernel expression",
                        span,
                    ));
                }
                self.expand_binder_chain(e, bounds, body, stack);
            }
            ExprKind::UnboundedQuant { .. } => {
                return Err(LowerError::unsupported(
                    "an unbounded quantifier",
                    "give the bound variable a set to range over, as `\\A x \\in S : …`",
                    span,
                ));
            }
            ExprKind::Choose {
                pattern,
                domain,
                body,
            } => {
                let mut scope = HashMap::default();
                let Some(domain) = domain else {
                    // `CHOOSE x : P` is legal TLA+ and the standard idiom for
                    // a fresh value (`None == CHOOSE v : v \notin Values`), so
                    // the kernel carries it rather than rejecting it.
                    let name = self.bind_pattern(pattern, &mut scope);
                    self.binder_names.insert(span.start.offset, vec![name]);
                    stack.push(Frame::Build(e, 1));
                    stack.push(Frame::PopScope);
                    stack.push(Frame::Expand(body));
                    stack.push(Frame::PushScope { scope, env: None });
                    return Ok(());
                };
                let name = self.bind_pattern(pattern, &mut scope);
                self.binder_names.insert(span.start.offset, vec![name]);
                stack.push(Frame::Build(e, 2));
                stack.push(Frame::PopScope);
                stack.push(Frame::Expand(body));
                stack.push(Frame::PushScope { scope, env: None });
                stack.push(Frame::Expand(domain));
            }
            ExprKind::SetFilter {
                pattern,
                domain,
                pred,
            } => {
                let mut scope = HashMap::default();
                let name = self.bind_pattern(pattern, &mut scope);
                self.binder_names.insert(span.start.offset, vec![name]);
                stack.push(Frame::Build(e, 2));
                stack.push(Frame::PopScope);
                stack.push(Frame::Expand(pred));
                stack.push(Frame::PushScope { scope, env: None });
                stack.push(Frame::Expand(domain));
            }
            ExprKind::SetMap { expr, bounds } => {
                let total: usize = bounds.iter().map(|b| b.patterns.len()).sum();
                if total == 1 {
                    self.expand_binder_chain(e, bounds, expr, stack);
                } else {
                    // `{e : x \in S, y \in T}` collects `e` over every
                    // *combination*, giving one flat set. Nesting the binders
                    // instead produced a set of sets – `{{<<1, 2>>}}` where
                    // TLC gives `{<<1, 2>>}`. One variable ranges over the
                    // product and the components are projected out, the same
                    // shape a multi-variable function constructor uses.
                    self.expand_product_binder(e, bounds, expr, stack);
                }
            }
            ExprKind::FnConstruct { bounds, body } => {
                let total: usize = bounds.iter().map(|b| b.patterns.len()).sum();
                if total == 1 {
                    self.expand_binder_chain(e, bounds, body, stack);
                } else {
                    self.expand_product_binder(e, bounds, body, stack);
                }
            }
            // A subscripted action: its action and its subscript, lowered
            // like any binary node's operands. `build` makes a step term of
            // them where the temporal walk asked for one (`action_leaves`)
            // and refuses the node by name everywhere else, as it always did.
            ExprKind::Action {
                body, subscript, ..
            } => {
                stack.push(Frame::Build(e, 2));
                stack.push(Frame::Expand(subscript));
                stack.push(Frame::Expand(body));
            }
            // A `LET` of plain definitions, kept as bindings for an evaluating
            // consumer: each definition lowered once, in the scope of those
            // before it, then the body in the scope of all of them.
            ExprKind::Let { defs, body }
                if self.let_bindings
                    && !defs.is_empty()
                    && defs.iter().all(
                        |d| matches!(&d.kind, UnitKind::OpDef { params, .. } if params.is_empty()),
                    ) =>
            {
                let mut vars = Vec::with_capacity(defs.len());
                let mut frames: Vec<Frame<'a>> = Vec::with_capacity(2 * defs.len());
                for d in defs {
                    let UnitKind::OpDef {
                        name, body: value, ..
                    } = &d.kind
                    else {
                        continue;
                    };
                    let fresh = self.fresh_name(&name.name);
                    let mut scope = HashMap::default();
                    scope.insert(name.name.clone(), Binding::Bound(fresh.clone()));
                    frames.push(Frame::Expand(value));
                    frames.push(Frame::PushScope { scope, env: None });
                    vars.push(fresh);
                }
                stack.push(Frame::BuildLets { vars, span });
                for _ in defs {
                    stack.push(Frame::PopScope);
                }
                self.push_sited(body, stack);
                for f in frames.into_iter().rev() {
                    stack.push(f);
                }
            }
            ExprKind::Let { defs, body } => {
                let (saved, saved_insts) = self.enter_let(defs)?;
                stack.push(Frame::PopLetDefs(saved, saved_insts));
                self.push_sited(body, stack);
            }
            ExprKind::Except { base, updates } => {
                self.expand_except(e, base, updates, stack);
            }
            // A higher-order *parameter* whose spelling is an operator
            // symbol – `Foo(a, _--_) == a -- 0`, applied at `a -- 0` – binds
            // the operator passed at the call site (`Foo(7, +)`, `Foo(7,
            // ++)`, a `LAMBDA`). Scope wins over a module-level definition of
            // the same spelling, which is what shadowing means and what the
            // application path already does for named parameters. test42.tla
            // is the case.
            ExprKind::Infix { op, lhs, rhs, .. }
                if matches!(
                    self.lookup(op.as_str()),
                    Some(Binding::Op { .. }) | Some(Binding::BuiltinOp(_))
                ) =>
            {
                self.expand_higher_order_infix(op.as_str(), lhs, rhs, span, stack)?;
            }
            ExprKind::Prefix { op, operand, .. } | ExprKind::Postfix { op, operand, .. }
                if matches!(self.lookup(op.as_str()), Some(Binding::Op { .. })) =>
            {
                self.expand_higher_order_unary(op.as_str(), operand, span, stack)?;
            }
            // A user-defined operator symbol: `a \oplus b == …`, `-. z == …`.
            // The definition is registered under its spelling, so it must be
            // consulted before the built-in rules – otherwise every spec that
            // defines an infix operator fails to lower.
            ExprKind::Infix { op, lhs, rhs, .. } if self.symbol_def(op).is_some() => {
                self.push_symbol_inline(op, &[lhs, rhs], span, stack)?;
            }
            ExprKind::Prefix { op, operand, .. } | ExprKind::Postfix { op, operand, .. }
                if self.symbol_def(op).is_some() =>
            {
                self.push_symbol_inline(op, &[operand], span, stack)?;
            }
            // Everything else is "lower the children, then build".
            _ => {
                let kids = surface_children(e);
                stack.push(Frame::Build(e, kids.len()));
                for c in kids.into_iter().rev() {
                    stack.push(Frame::Expand(c));
                }
            }
        }
        Ok(())
    }

    /// Expand `e`, and mark what it lowers to with where it is written, for
    /// a lowerer that marks ([`Self::with_action_names`]).
    fn push_sited(&self, e: &'a Expr, stack: &mut Vec<Frame<'a>>) {
        if self.action_marks.is_some() {
            stack.push(Frame::Site(e));
        }
        stack.push(Frame::Expand(e));
    }

    /// Expand a bare or instance-qualified name reference (`ExprKind::Name`).
    fn expand_name(
        &mut self,
        q: &'a nixie_tla_syntax::ast::QualName,
        span: Span,
        stack: &mut Vec<Frame<'a>>,
        values: &mut Vec<KeraRef>,
    ) -> Result<()> {
        // `A!op` through an `INSTANCE` of a built-in module: the
        // built-in `op`, resolved as the bare name below.
        let through_builtin = q.is_qualified()
            && q.path
                .first()
                .is_some_and(|i| self.is_builtin_instance(&i.name));
        if q.is_qualified() && !through_builtin {
            let names: Vec<&str> = q.path.iter().map(|i| i.name.as_str()).collect();
            let (Some(inst), Some(member)) = (names.first(), names.get(1)) else {
                return Err(LowerError::unsupported(
                    "an instance-qualified name",
                    "internal: malformed path",
                    span,
                ));
            };
            if names.len() > 2 {
                return Err(LowerError::unsupported(
                    &format!("`{}`", names.join("!")),
                    "chained instance qualifiers are not resolved yet",
                    span,
                ));
            }
            return self.push_instance_member(inst, member, &[], span, stack);
        }
        let Some(id) = q.base() else {
            return Err(LowerError::unsupported("an empty name", "internal", span));
        };
        // Inside an instance, a bare name means the instantiated
        // module's symbol under that instance's substitution -- never
        // the instantiating module's same-named symbol.
        if self.lookup(&id.name).is_none()
            && let Some(res) = self.ctx_resolve(&id.name)
        {
            match res {
                CtxResolution::Value(v) => values.push(v),
                CtxResolution::Def(def) if self.call_through(&id.name, &def, 0) => {
                    let key = self.rec_key(&id.name);
                    self.queue_recursive(&id.name, &key, &def);
                    stack.push(Frame::BuildRecCall {
                        name: key,
                        argc: 0,
                        span,
                    });
                }
                CtxResolution::Def(def) if def.params.is_empty() => {
                    // A definition of the module means one thing under one
                    // context, whatever is bound where it is used.
                    let at = std::ptr::from_ref(def.body).addr();
                    if let Some(ctx) = self.ctx.last().filter(|_| def.cacheable) {
                        let known = ctx.lowered.lock().ok();
                        if let Some(v) = known.and_then(|m| m.get(&at).cloned()) {
                            values.push(v);
                            return Ok(());
                        }
                        if !crate::lower::polymorphic_body(def.body) {
                            stack.push(Frame::KeepInCtx(Arc::clone(ctx), at));
                        }
                    }
                    stack.push(Frame::Inline {
                        name: id.name.clone(),
                        params: Arc::from([]),
                        body: def.body,
                        span,
                        cache_as: None,
                        env: None,
                        applied: (&[], self.current_module()),
                    });
                }
                CtxResolution::Fun(..) if self.recursing.contains(&id.name) => {
                    values.push(Kera::Var(Name::from(id.name.clone())).rc());
                }
                CtxResolution::Fun(bounds, body) => {
                    stack.push(Frame::ExpandFun(id.name.clone(), bounds, body));
                }
                CtxResolution::Open(inst) => {
                    self.push_instance_body(&inst, &id.name, None, &[], span, stack)?;
                }
                CtxResolution::Def(def) | CtxResolution::Op(OpSubst { def, .. }) => {
                    return Err(LowerError::new(
                        LowerErrorKind::Arity {
                            name: id.name.clone(),
                            expected: def.params.len(),
                            found: 0,
                        },
                        span,
                    ));
                }
            }
            return Ok(());
        }
        match self.lookup(&id.name) {
            Some(Binding::Value(v)) => values.push(v),
            Some(Binding::Bound(n)) => values.push(Kera::Var(n).rc()),
            // An operator parameter has no value of its own; only an
            // application of it does.
            Some(Binding::Op { params, .. }) => {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: id.name.clone(),
                        expected: params.len(),
                        found: 0,
                    },
                    span,
                ));
            }
            Some(Binding::BuiltinOp(_)) => {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: id.name.clone(),
                        expected: 2,
                        found: 0,
                    },
                    span,
                ));
            }
            // A value the TLC configuration pinned (`CONSTANT N = 3`).
            // Substituted here rather than asserted as `N = 3`
            // downstream, because that is what the configuration
            // *means* – TLC replaces the constant – and because an
            // equation the solver knows does not help the encoder:
            // `1..N` needs a literal bound to have a candidate list at
            // all, and an assumption arrives far too late for that.
            None if self.constants.contains_key(&id.name) => {
                if let Some(v) = self.constants.get(&id.name) {
                    values.push(Arc::clone(v));
                }
            }
            None => match self.defs.get(&id.name).cloned() {
                Some(def) if def.params.is_empty() => {
                    // Only a module-level definition may be shared,
                    // and only outside an instance, where the
                    // substitution would change what the body means.
                    let shareable = def.cacheable
                        && self.ctx.is_empty()
                        && !crate::lower::polymorphic_body(def.body);
                    if shareable && let Some(v) = self.cache.get(&id.name) {
                        values.push(Arc::clone(v));
                        return Ok(());
                    }
                    stack.push(Frame::Inline {
                        name: id.name.clone(),
                        params: Arc::from([]),
                        body: def.body,
                        span,
                        cache_as: shareable.then(|| id.name.clone()),
                        env: self.let_envs.get(&id.name).cloned(),
                        applied: (&[], self.current_module()),
                    });
                }
                // An operator named but not applied: it is being
                // passed to something whose signature we do not know
                // (an unresolved standard-module operator such as
                // `ApaFoldSet`). Recorded as a zero-argument opaque
                // reference so the operator's identity survives; the
                // encoder must recognise it or decline.
                Some(_) => {
                    values.push(Kera::Opaque(Name::from(id.name.clone()), Vec::new().into()).rc())
                }
                None => match self.funs.get(&id.name).cloned() {
                    // A reference from *inside* the definition is the
                    // recursion itself: kept as a free name, which
                    // `Kera::RecFun` binds.
                    Some(_) if self.recursing.contains(&id.name) => {
                        values.push(Kera::Var(Name::from(id.name.clone())).rc());
                    }
                    Some((bounds, body)) => {
                        stack.push(Frame::ExpandFun(id.name.clone(), bounds, body));
                    }
                    None if self.builtin_constant_probe(&id.name) => {
                        if let Some(v) = self.builtin_constant(&id.name) {
                            values.push(v);
                        }
                    }
                    None => {
                        // An unnamed `INSTANCE M WITH …` makes M's
                        // members visible without a prefix.
                        let open = self.open_instances.iter().find(|i| {
                            self.module_defs
                                .get(&i.module.name.name)
                                .is_some_and(|d| d.contains_key(&id.name))
                        });
                        match open.cloned() {
                            Some(inst) => {
                                self.push_instance_body(&inst, &id.name, None, &[], span, stack)?;
                            }
                            None => values.push(Kera::Var(Name::from(id.name.clone())).rc()),
                        }
                    }
                },
            },
        }
        Ok(())
    }

    /// Expand an operator application (`ExprKind::Apply`), dispatching instance
    /// calls, Apalache/stdlib rewires, and higher-order/user definitions.
    fn expand_apply(
        &mut self,
        e: &'a Expr,
        head: &'a nixie_tla_syntax::ast::QualName,
        args: &'a [Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        nixie_base::stack_guard!(Err(crate::error::LowerError::stack_budget_exhausted()));
        // `A!op(args)` through an `INSTANCE` of a built-in module is
        // the built-in `op(args)`: no module to look through, so the
        // name's last part resolves as a bare one would.
        let through_builtin = head
            .path
            .first()
            .is_some_and(|q| self.is_builtin_instance(&q.name));
        if head.is_qualified() && !through_builtin {
            let names: Vec<&str> = head.path.iter().map(|i| i.name.as_str()).collect();
            let (Some(inst), Some(member)) = (names.first(), names.get(1)) else {
                return Err(LowerError::unsupported(
                    "an instance-qualified application",
                    "internal: malformed path",
                    span,
                ));
            };
            if names.len() > 2 {
                return Err(LowerError::unsupported(
                    &format!("`{}`", names.join("!")),
                    "chained instance qualifiers are not resolved yet",
                    span,
                ));
            }
            let arg_refs: Vec<&'a Expr> = args.iter().collect();
            return self.push_instance_member(inst, member, &arg_refs, span, stack);
        }
        let Some(id) = head.base() else {
            return Err(LowerError::unsupported("an empty name", "internal", span));
        };

        if self.try_expand_fold_or_seq_rewire(e, head, id, args, span, stack)? {
            return Ok(());
        }
        if self.try_expand_stdlib_rewire(e, head, id, args, span, stack)? {
            return Ok(());
        }
        // A parameter bound to a value cannot be applied: higher-order
        // parameters are inlined as values, and applying one needs the
        // operator itself, not its level.
        // Inside an instance, an application resolves against the
        // instantiated module first.
        let resolved = match self.lookup(&id.name) {
            None => self.ctx_resolve(&id.name),
            Some(_) => None,
        };
        if let Some(CtxResolution::Open(inst)) = &resolved {
            let arg_refs: Vec<&'a Expr> = args.iter().collect();
            return self.push_instance_body(inst, &id.name, None, &arg_refs, span, stack);
        }
        // The operator substituted for a declared one: its arguments are
        // read here, and its body where it was written.
        if let Some(CtxResolution::Op(op)) = &resolved
            && op.def.params.len() == args.len()
        {
            stack.push(Frame::LeaveCtx);
            stack.push(Frame::Inline {
                name: id.name.clone(),
                params: op.def.params.clone(),
                body: op.def.body,
                span,
                cache_as: None,
                env: Some(Arc::clone(&op.env)),
                applied: (args, self.current_module()),
            });
            stack.push(Frame::EnterCtx(op.ctx.clone()));
            for a in args.iter().rev() {
                stack.push(Frame::Expand(a));
            }
            return Ok(());
        }
        if let Some(CtxResolution::Def(def)) = resolved
            && def.params.len() == args.len()
        {
            // A recursive operator, read inside an instance, is called
            // here as at the root – under the instance's substitution,
            // under a key of its own; inlined, it expands into itself until
            // the depth limit stops it.
            if self.call_through(&id.name, &def, args.len()) {
                let key = self.rec_key(&id.name);
                self.queue_recursive(&id.name, &key, &def);
                stack.push(Frame::BuildRecCall {
                    name: key,
                    argc: args.len(),
                    span,
                });
                for a in args.iter().rev() {
                    stack.push(Frame::Expand(a));
                }
                return Ok(());
            }
            stack.push(Frame::Inline {
                name: id.name.clone(),
                params: def.params.clone(),
                body: def.body,
                span,
                cache_as: None,
                // The module's own definition, whatever a `LET` around the
                // use of the instance calls by its name.
                env: None,
                applied: (args, self.current_module()),
            });
            for a in args.iter().rev() {
                stack.push(Frame::Expand(a));
            }
            return Ok(());
        }
        // A parameter bound to a built-in symbol applies directly:
        // `Op(a, b)` with `Op` = `+` is the infix `+`, exactly.
        if let Some(Binding::BuiltinOp(sym)) = self.lookup(&id.name) {
            let [x, y] = args else {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: format!("the operator `{sym}`"),
                        expected: 2,
                        found: args.len(),
                    },
                    span,
                ));
            };
            stack.push(Frame::BuildBuiltinOp { sym, span });
            stack.push(Frame::Expand(y));
            stack.push(Frame::Expand(x));
            return Ok(());
        }
        // An operator *parameter* shadows a global definition.
        let (bound_op, bound_env) = match self.lookup(&id.name) {
            Some(Binding::Op { params, body, env }) => (
                Some(Def {
                    params,
                    body,
                    cacheable: false,
                }),
                env,
            ),
            _ => (None, None),
        };
        let bound_op_found = bound_op.is_some();
        let resolved = bound_op.or_else(|| self.defs.get(&id.name).cloned());
        // An operator parameter's lexical environment travels with
        // it; a `LET` definition's is recorded at its `LET`.
        let env = bound_env.or_else(|| self.let_envs.get(&id.name).cloned());
        let let_rec = if bound_op_found {
            None
        } else {
            self.let_rec.get(&id.name).cloned()
        };
        match resolved {
            // A `LET RECURSIVE` operator, called rather than inlined: its
            // body lowered once for this entry of its `LET`, in the `LET`'s
            // lexical environment, the first time it is called. The names
            // it reads from around its `LET` are bound where it is called –
            // a call is within the `LET` – and binder names are unique, so
            // the evaluator finds them in the call's environment.
            Some(def)
                if let Some(unique) = let_rec
                    && def.params.len() == args.len()
                    && def.params.iter().all(|(_, arity)| *arity == 0) =>
            {
                stack.push(Frame::BuildRecCall {
                    name: unique.clone(),
                    argc: args.len(),
                    span,
                });
                for a in args.iter().rev() {
                    stack.push(Frame::Expand(a));
                }
                if !self.rec_defs.contains_key(&unique) {
                    let mut scope = HashMap::default();
                    let mut params = Vec::with_capacity(def.params.len());
                    for (p, _) in def.params.iter() {
                        let fresh = self.fresh_name(p);
                        scope.insert(p.clone(), Binding::Bound(fresh.clone()));
                        params.push(fresh);
                    }
                    // A placeholder first: the body's own calls find the
                    // name taken and do not lower it again.
                    self.rec_defs.insert(
                        unique.clone(),
                        crate::kera::RecDef {
                            name: Name::from(unique.clone()),
                            params: params.clone(),
                            body: Kera::t(),
                            closed: false,
                        },
                    );
                    stack.push(Frame::StoreRecDef {
                        name: unique,
                        params,
                        span,
                    });
                    stack.push(Frame::PopScope);
                    stack.push(Frame::Expand(def.body));
                    stack.push(Frame::PushScope { scope, env });
                }
            }
            // A recursive operator, called rather than inlined
            // (`with_recursive_calls`): a module-level definition of
            // first-order parameters, reached outside any instance, or
            // under a module read in its own scope (where the root's
            // definition means what it means at the root: a checks module's
            // recursive rule, put in place of a model's by `name <- with`
            // and met from the model's own `Next`), whose body is lowered
            // once with its parameters free. Under a substitution it is
            // inlined: the body would have to mean something else.
            Some(def)
                if self.recursive_calls
                    && def.params.len() == args.len()
                    && self.recursive_names.contains(&id.name)
                    && env.is_none()
                    && self.ctx.last().is_none_or(|c| c.identity)
                    && def.cacheable
                    && def.params.iter().all(|(_, arity)| *arity == 0) =>
            {
                self.queue_recursive(&id.name, &id.name, &def);
                stack.push(Frame::BuildRecCall {
                    name: id.name.clone(),
                    argc: args.len(),
                    span,
                });
                for a in args.iter().rev() {
                    stack.push(Frame::Expand(a));
                }
            }
            Some(def) if def.params.len() == args.len() => {
                let mut ops: Vec<(String, Binding<'a>)> = Vec::new();
                let mut value_args: Vec<&'a Expr> = Vec::new();
                for ((pname, arity), arg) in def.params.iter().zip(args.iter()) {
                    if *arity == 0 {
                        value_args.push(arg);
                        continue;
                    }
                    let Some(b) = self.as_operator(arg) else {
                        return Err(LowerError::unsupported(
                            "this higher-order argument",
                            "a parameter declared as `F(_)` takes an operator: pass a \
                             defined operator name or a `LAMBDA`",
                            arg.span,
                        ));
                    };
                    ops.push((pname.clone(), b));
                }
                if !ops.is_empty() {
                    self.pending_ops.insert(span.start.offset, ops);
                }
                stack.push(Frame::Inline {
                    name: id.name.clone(),
                    params: def.params.clone(),
                    body: def.body,
                    span,
                    cache_as: None,
                    env,
                    applied: (args, self.current_module()),
                });
                for a in value_args.into_iter().rev() {
                    stack.push(Frame::Expand(a));
                }
            }
            Some(def) => {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: id.name.clone(),
                        expected: def.params.len(),
                        found: args.len(),
                    },
                    span,
                ));
            }
            None => {
                stack.push(Frame::Build(e, args.len()));
                for a in args.iter().rev() {
                    stack.push(Frame::Expand(a));
                }
            }
        }
        Ok(())
    }

    /// First half of stdlib rewires inside `expand_apply`: Apalache folds,
    /// `SelectSeq`, `SubSeq`/`Append` helpers, and community sequence/set rewires.
    fn try_expand_fold_or_seq_rewire(
        &mut self,
        e: &'a Expr,
        head: &'a nixie_tla_syntax::ast::QualName,
        id: &'a nixie_tla_syntax::ast::Ident,
        args: &'a [Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<bool> {
        nixie_base::stack_guard!(Err(crate::error::LowerError::stack_budget_exhausted()));
        // Apalache's folds take an *operator* as their first argument,
        // and they are intercepted here rather than resolved. Two
        // reasons, both load-bearing:
        //
        // * `Apalache.tla` defines them `RECURSIVE`, peeling one
        //   `CHOOSE __x \in __S` at a time. Inlining that reaches the
        //   depth limit, so the specification does not lower at all
        //   wherever that module is on the search path.
        // * Unresolved, the operator argument lowered to a bare
        //   `Opaque(name, [])`: the *identity* survived and the body
        //   did not, so nothing downstream could apply it.
        //
        // A local `LET` or a parameter of the same name still wins, so
        // a specification that defines its own `ApaFoldSet` keeps it.
        if !head.is_qualified()
            && let Some(over) = fold_kind(&id.name, args.len())
            && self.folds_here(&id.name, args)
        {
            self.expand_fold(e, over, args, span, stack)?;
            return Ok(true);
        }
        // `BagOfAll(F, B)`, through Apalache's own rewire
        // (`__rewire_bags_in_apalache.tla`): a fold over `DOMAIN B`
        // adding `[y \\in {F(e)} |-> B[e]]` to the accumulator. A
        // local definition of the same name still wins, exactly as
        // for the folds.
        // `SelectSeq(seq, F(_))` – Apalache's rewire to a left fold
        // that appends the elements `F` accepts. A local definition
        // of the same name still wins, exactly as for the folds.
        if !head.is_qualified()
            && id.name == "SelectSeq"
            && args.len() == 2
            && self.lookup("SelectSeq").is_none()
            && !self.defs.contains_key("SelectSeq")
        {
            let [seq, test] = args else {
                return Err(LowerError::unsupported(
                    "`SelectSeq`",
                    "internal: wrong argument count",
                    span,
                ));
            };
            let Some(Binding::Op { params, body, env }) = self.as_operator(test) else {
                return Err(LowerError::unsupported(
                    "`SelectSeq`",
                    "its second argument must be an operator: pass a defined \
                     operator name or a `LAMBDA`",
                    test.span,
                ));
            };
            if params.len() != 1 {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: "SelectSeq's operator".into(),
                        expected: 1,
                        found: params.len(),
                    },
                    test.span,
                ));
            }
            let acc = self.fresh_name("sel_acc");
            let elem = self.fresh_name("sel_e");
            let mut tscope = HashMap::default();
            tscope.insert(
                params[0].0.clone(),
                Binding::Value(Kera::Var(elem.clone()).rc()),
            );
            stack.push(Frame::BuildSelectSeq { acc, elem });
            stack.push(Frame::PopScope);
            stack.push(Frame::Expand(body));
            stack.push(Frame::PushScope { scope: tscope, env });
            stack.push(Frame::Expand(seq));
            return Ok(true);
        }
        // `Repeat(F, N, x)`: N-fold application of F, with the step
        // index – Apalache's `RepeatRule` – as ONE ordered fold over
        // the literal sequence `<<1..N>>`, **literal N in 0..=64
        // only** (a symbolic count has no finite unfolding, and
        // Apalache errors on non-constant counts too). A sequence
        // fold, not a set fold: F need not be commutative, and the
        // order `Repeat` defines is the step order.
        if !head.is_qualified()
            && id.name == "Repeat"
            && args.len() == 3
            && self.lookup("Repeat").is_none()
            && !self.defs.contains_key("Repeat")
        {
            let [op, count, start] = args else {
                return Err(LowerError::unsupported(
                    "`Repeat`",
                    "internal: wrong argument count",
                    span,
                ));
            };
            let Some(Binding::Op { params, body, env }) = self.as_operator(op) else {
                return Err(LowerError::unsupported(
                    "`Repeat`",
                    "its first argument must be an operator: pass a defined \
                     operator name or a `LAMBDA`",
                    op.span,
                ));
            };
            if params.len() != 2 {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: "Repeat's operator".into(),
                        expected: 2,
                        found: params.len(),
                    },
                    op.span,
                ));
            }
            let Some(n_big) = self.ground_int_expr(count) else {
                return Err(LowerError::unsupported(
                    "`Repeat`",
                    "its count must be a literal (a symbolic count has no finite \
                     unfolding, and Apalache errors on it too)",
                    count.span,
                ));
            };
            let Some(n) = self.int_of(&n_big) else {
                return Err(LowerError::unsupported(
                    "`Repeat`",
                    "a count outside the unfolding budget",
                    count.span,
                ));
            };
            if !(0..=64).contains(&n) {
                return Err(LowerError::unsupported(
                    "`Repeat`",
                    "a count outside 0..=64 (the unfolding budget)",
                    count.span,
                ));
            }
            let acc = self.fresh_name("rep_acc");
            let elem = self.fresh_name("rep_i");
            let items: Vec<KeraRef> = (1..=n).map(|k| Kera::Int(k.to_string()).rc()).collect();
            let mut scope = HashMap::default();
            scope.insert(
                params[0].0.clone(),
                Binding::Value(Kera::Var(acc.clone()).rc()),
            );
            scope.insert(
                params[1].0.clone(),
                Binding::Value(Kera::Var(elem.clone()).rc()),
            );
            self.binder_names
                .insert(e.span.start.offset, vec![acc.clone(), elem.clone()]);
            stack.push(Frame::BuildFold {
                over: FoldOver::SeqLeft,
                acc,
                elem,
            });
            stack.push(Frame::PopScope);
            stack.push(Frame::Expand(body));
            stack.push(Frame::PushScope { scope, env });
            stack.push(Frame::Kera(Kera::Tuple(items).rc()));
            stack.push(Frame::Expand(start));
            return Ok(true);
        }
        // `MkSeq(N, F)`: `[i \\in 1..N |-> F(i)]`, literal N only,
        // the operator intercepted here so `as_operator` can bind it
        // while it is still an `Expr`.
        if !head.is_qualified()
            && id.name == "MkSeq"
            && args.len() == 2
            && self.lookup("MkSeq").is_none()
            && !self.defs.contains_key("MkSeq")
        {
            let [count, op] = args else {
                return Err(LowerError::unsupported(
                    "`MkSeq`",
                    "internal: wrong argument count",
                    span,
                ));
            };
            let Some(Binding::Op { params, body, env }) = self.as_operator(op) else {
                return Err(LowerError::unsupported(
                    "`MkSeq`",
                    "its second argument must be an operator: pass a defined \
                     operator name or a `LAMBDA`",
                    op.span,
                ));
            };
            if params.len() != 1 {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: "MkSeq's operator".into(),
                        expected: 1,
                        found: params.len(),
                    },
                    op.span,
                ));
            }
            let Some(n_big) = self.ground_int_expr(count) else {
                return Err(LowerError::unsupported(
                    "`MkSeq`",
                    "its length must be a literal (a symbolic length has no enumerable \
                     domain)",
                    count.span,
                ));
            };
            let Some(n) = self.int_of(&n_big) else {
                return Err(LowerError::unsupported(
                    "`MkSeq`",
                    "a length outside the budget",
                    count.span,
                ));
            };
            if !(0..=4096).contains(&n) {
                return Err(LowerError::unsupported(
                    "`MkSeq`",
                    "a length outside 0..=4096 (the budget)",
                    count.span,
                ));
            }
            let var = self.fresh_name("apa_i");
            let mut scope = HashMap::default();
            scope.insert(
                params[0].0.clone(),
                Binding::Value(Kera::Var(var.clone()).rc()),
            );
            stack.push(Frame::BuildMkSeq { var, n });
            stack.push(Frame::PopScope);
            stack.push(Frame::Expand(body));
            stack.push(Frame::PushScope { scope, env });
            return Ok(true);
        }
        // The `Variants` module's operators (issue #17), intercepted
        // where the application **looks like** the typed operator:
        // a string-literal tag and the matching arity. The module's
        // own untyped definitions still win otherwise – a local
        // definition of the same name that does not look like the
        // builtin keeps its meaning, the same rule `folds_here`
        // applies.
        if !head.is_qualified()
            && let Some(vk) = variant_kind(&id.name, args)
        {
            match vk {
                VariantCall::Variant => {
                    let [tag, value] = args else {
                        return Err(LowerError::unsupported(
                            "`Variant`",
                            "internal: wrong argument count",
                            span,
                        ));
                    };
                    let Some(tag_lit) = self.ground_str_expr(tag) else {
                        return Err(LowerError::unsupported(
                            "`Variant`",
                            "its tag must be a string literal – a computed tag names \\
                             no constructor",
                            tag.span,
                        ));
                    };
                    stack.push(Frame::BuildVariant { tag: tag_lit });
                    stack.push(Frame::Expand(value));
                    return Ok(true);
                }
                VariantCall::Tag => {
                    let [v] = args else {
                        return Err(LowerError::unsupported(
                            "`VariantTag`",
                            "internal: wrong argument count",
                            span,
                        ));
                    };
                    stack.push(Frame::BuildVariantTag);
                    stack.push(Frame::Expand(v));
                    return Ok(true);
                }
                VariantCall::GetUnsafe | VariantCall::GetOrElse => {
                    let get_else = matches!(vk, VariantCall::GetOrElse);
                    let (tag, v, default) = match args {
                        [tag, v] => (tag, v, None),
                        [tag, v, d] => (tag, v, Some(d)),
                        _ => {
                            return Err(LowerError::unsupported(
                                "`VariantGet*`",
                                "internal: wrong argument count",
                                span,
                            ));
                        }
                    };
                    let Some(tag_lit) = self.ground_str_expr(tag) else {
                        return Err(LowerError::unsupported(
                            "`VariantGet*`",
                            "its tag must be a string literal",
                            tag.span,
                        ));
                    };
                    stack.push(Frame::BuildVariantGet {
                        tag: tag_lit,
                        has_else: get_else,
                    });
                    if let Some(d) = default {
                        stack.push(Frame::Expand(d));
                    }
                    stack.push(Frame::Expand(v));
                    return Ok(true);
                }
                VariantCall::Filter => {
                    let [tag, set] = args else {
                        return Err(LowerError::unsupported(
                            "`VariantFilter`",
                            "internal: wrong argument count",
                            span,
                        ));
                    };
                    let Some(tag_lit) = self.ground_str_expr(tag) else {
                        return Err(LowerError::unsupported(
                            "`VariantFilter`",
                            "its tag must be a string literal",
                            tag.span,
                        ));
                    };
                    stack.push(Frame::BuildVariantFilter { tag: tag_lit });
                    stack.push(Frame::Expand(set));
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Second half of stdlib rewires inside `expand_apply`: `FunAsSeq` and
    /// community fold/bag/set operator rewires.
    fn try_expand_stdlib_rewire(
        &mut self,
        e: &'a Expr,
        head: &'a nixie_tla_syntax::ast::QualName,
        id: &'a nixie_tla_syntax::ast::Ident,
        args: &'a [Expr],
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<bool> {
        // `FunAsSeq(f, len[, capacity])` – Apalache's cast of a
        // function's `1..len` prefix to a sequence. Lowered as one
        // kernel operator the encoder builds exactly (a window over
        // the function's own array), so `len` may be symbolic. The
        // capacity is a hint Apalache's encoding needs and this one
        // does not – the window's length already makes reads past
        // `len` dead – so it is accepted and inert here, never
        // silently reinterpreted.
        if !head.is_qualified()
            && id.name == "FunAsSeq"
            && (args.len() == 2 || args.len() == 3)
            && self.lookup("FunAsSeq").is_none()
            && !self.defs.contains_key("FunAsSeq")
        {
            let (f, len): (&'a Expr, &'a Expr) = match args {
                [f, len, _cap] => (f, len),
                [f, len] => (f, len),
                _ => {
                    return Err(LowerError::unsupported(
                        "`FunAsSeq`",
                        "internal: wrong argument count",
                        span,
                    ));
                }
            };
            stack.push(Frame::BuildFunAsSeq);
            stack.push(Frame::Expand(len));
            stack.push(Frame::Expand(f));
            return Ok(true);
        }
        // The community modules' folds, rewired exactly as
        // Apalache's `__rewire_*` modules rewire them:
        //
        // * `FoldSet(op, base, S)` (FiniteSetsExt) and
        //   `FoldSeq(op, base, seq)` (SequencesExt) accumulate in
        //   the operator's **right** parameter – `op(x, acc)` – so
        //   they are the kernel folds with the parameters bound the
        //   other way around.
        // * `FoldFunction(op, base, f)` / `FoldFunctionOnSet(op,
        //   base, f, I)` (Functions) fold over the *values* `f[x]`
        //   for `x \in I` (`DOMAIN f` for the former).
        //
        // A local definition of the same name still wins when the
        // application does not look like the fold – the same rule
        // `folds_here` applies to `ApaFoldSet`.
        if !head.is_qualified()
            && matches!(
                (id.name.as_str(), args.len()),
                ("FoldSet", 3) | ("FoldSeq", 3) | ("FoldFunction", 3) | ("FoldFunctionOnSet", 4)
            )
            && self.folds_here(&id.name, args)
        {
            match (id.name.as_str(), args.len()) {
                ("FoldSet", 3) => {
                    self.expand_fold_with(e, FoldOver::Set, args, true, span, stack)?;
                    return Ok(true);
                }
                ("FoldSeq", 3) => {
                    self.expand_fold_with(e, FoldOver::SeqLeft, args, true, span, stack)?;
                    return Ok(true);
                }
                ("FoldFunction", 3) => {
                    let [op, base, fun] = args else {
                        return Err(LowerError::unsupported(
                            "`FoldFunction`",
                            "internal: wrong argument count",
                            span,
                        ));
                    };
                    self.expand_mapped_fold(e, op, base, fun, None, stack)?;
                    return Ok(true);
                }
                ("FoldFunctionOnSet", 4) => {
                    let [op, base, fun, indices] = args else {
                        return Err(LowerError::unsupported(
                            "`FoldFunctionOnSet`",
                            "internal: wrong argument count",
                            span,
                        ));
                    };
                    self.expand_mapped_fold(e, op, base, fun, Some(indices), stack)?;
                    return Ok(true);
                }
                _ => {}
            }
        }
        // `__ApalacheMkSeq(N, F(_))`: the sequence `<<F(1), …,
        // F(N)>>`, as the function on `1..N` it is in TLA+ (a
        // sequence *is* a function on `1..n`). Apalache binds the
        // name to `ApalacheOper.mkSeq`; its text here is a dummy
        // (`<<>>`), never what a caller meant. A local definition of
        // the same name still wins, exactly as for the folds.
        // `__ApalacheSeqCapacity(s)` and `__NotSupportedByModelChecker(msg)`:
        // bound by Apalache to operators of its own, whose carried
        // text is a dummy (`0`, `CHOOSE x \in {}: TRUE` – the latter
        // is what a fold the checker does not support lowers to when
        // the dummy wins). Read as the kernel names before any
        // definition is inlined; a local definition of the same name
        // still wins.
        if !head.is_qualified()
            && matches!(
                (id.name.as_str(), args.len()),
                ("__ApalacheSeqCapacity", 1) | ("__NotSupportedByModelChecker", 1)
            )
            && self.lookup(&id.name).is_none()
        {
            stack.push(Frame::OpaqueAs {
                name: Name::from(id.name.clone()),
            });
            stack.push(Frame::Expand(&args[0]));
            return Ok(true);
        }
        if !head.is_qualified()
            && id.name == "__ApalacheMkSeq"
            && args.len() == 2
            && self.lookup("__ApalacheMkSeq").is_none()
        {
            let [n, f] = args else {
                return Err(LowerError::unsupported(
                    "__ApalacheMkSeq",
                    "internal: wrong argument count",
                    span,
                ));
            };
            let Some(Binding::Op { params, body, env }) = self.as_operator(f) else {
                return Err(LowerError::unsupported(
                    "__ApalacheMkSeq",
                    "its second argument must be an operator: pass a defined \
                     operator name or a `LAMBDA`",
                    f.span,
                ));
            };
            if params.len() != 1 {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: "__ApalacheMkSeq's operator".into(),
                        expected: 1,
                        found: params.len(),
                    },
                    f.span,
                ));
            }
            let var = self.fresh_name("mkseq_i");
            let mut fscope = HashMap::default();
            fscope.insert(
                params[0].0.clone(),
                Binding::Value(Kera::Var(var.clone()).rc()),
            );
            stack.push(Frame::BuildMkSeqOver { var });
            stack.push(Frame::PopScope);
            stack.push(Frame::Expand(body));
            stack.push(Frame::PushScope { scope: fscope, env });
            stack.push(Frame::Expand(n));
            return Ok(true);
        }
        if !head.is_qualified()
            && id.name == "BagOfAll"
            && args.len() == 2
            && self.lookup("BagOfAll").is_none()
            && !self.defs.contains_key("BagOfAll")
        {
            let [f, bag] = args else {
                return Err(LowerError::unsupported(
                    "`BagOfAll`",
                    "internal: wrong argument count",
                    span,
                ));
            };
            let Some(Binding::Op { params, body, env }) = self.as_operator(f) else {
                return Err(LowerError::unsupported(
                    "`BagOfAll`",
                    "its first argument must be an operator: pass a defined                              operator name or a `LAMBDA`",
                    f.span,
                ));
            };
            if params.len() != 1 {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: "BagOfAll's operator".into(),
                        expected: 1,
                        found: params.len(),
                    },
                    f.span,
                ));
            }
            let acc = self.fresh_name("bag_acc");
            let elem = self.fresh_name("bag_e");
            let out = self.fresh_name("bag_out");
            // `F(elem)`: F's body lowered once, its parameter bound to
            // the fold's element name.
            let mut fscope = HashMap::default();
            fscope.insert(
                params[0].0.clone(),
                Binding::Value(Kera::Var(elem.clone()).rc()),
            );
            stack.push(Frame::BuildBagOfAll { acc, elem, out });
            stack.push(Frame::PopScope);
            stack.push(Frame::Expand(body));
            stack.push(Frame::PushScope { scope: fscope, env });
            stack.push(Frame::Expand(bag));
            return Ok(true);
        }
        Ok(false)
    }

    /// Expand an `EXCEPT` update expression (`ExprKind::Except`).
    fn expand_except(
        &mut self,
        e: &'a Expr,
        base: &'a Expr,
        updates: &'a [nixie_tla_syntax::ast::ExceptUpdate],
        stack: &mut Vec<Frame<'a>>,
    ) {
        // Children, in order: the base, then per update every index
        // expression followed by the replacement value. `@` is bound
        // around each value by a `BindExceptAt` frame.
        let nchildren: usize = 1 + updates.iter().map(|u| 1 + u.path.len()).sum::<usize>();
        // With the bindings kept, an `EXCEPT` whose updates read `@` is built
        // with its accumulators bound (`build_except_lets`): the nested form
        // would evaluate the updates before an `@` again at each read of it.
        // Without one, or without the bindings (the encoder declines a
        // `LET`), the nested form.
        let accs: Option<Vec<Name>> =
            (self.let_bindings && updates.iter().any(|u| mentions_at(&u.value))).then(|| {
                updates
                    .iter()
                    .map(|_| self.fresh_name("acc"))
                    .collect::<Vec<Name>>()
            });
        match &accs {
            Some(accs) => stack.push(Frame::BuildExceptLets {
                updates,
                accs: accs.clone(),
                span: e.span,
            }),
            None => stack.push(Frame::Build(e, nchildren)),
        }
        // Each update needs to know the shape of the ones before it,
        // both to find the function on the shared value stack and to
        // rebuild what `@` refers to. Collected forwards, then used as
        // the frames are pushed in reverse.
        let path_lens: Vec<usize> = updates.iter().map(|u| u.path.len()).collect();
        for (k, u) in updates.iter().enumerate().rev() {
            let path_len = path_lens.get(k).copied().unwrap_or(0);
            stack.push(Frame::PopScope);
            stack.push(Frame::Expand(&u.value));
            stack.push(Frame::BindExceptAt {
                path_len,
                before: path_lens.get(..k).unwrap_or(&[]).to_vec(),
                acc: accs.as_ref().map(|a| a[k].clone()),
            });
            for sel in u.path.iter().rev() {
                match sel {
                    // One selector is one *index*, and `![i, j]` is a
                    // single application of a function of two
                    // arguments – which in TLA+ is a function of the
                    // pair. Flattening it into two steps reads it as
                    // `f[i][j]`, a different function and a different
                    // value; TLC gives
                    // `[f EXCEPT ![1,2] = 99][<<1,2>>] = 99`, not a
                    // nested update. `ExprKind::FnApply` already
                    // builds the tuple, so this is also what makes the
                    // two agree.
                    ExceptSel::Index(ix) if ix.len() == 1 => {
                        for i in ix {
                            stack.push(Frame::Expand(i));
                        }
                    }
                    ExceptSel::Index(ix) => {
                        stack.push(Frame::BuildTuple(ix.len()));
                        for i in ix.iter().rev() {
                            stack.push(Frame::Expand(i));
                        }
                    }
                    ExceptSel::Field(f) => {
                        stack.push(Frame::PushLiteral(Kera::Str(Name::from(&f.name)).rc()));
                    }
                }
            }
        }
        stack.push(Frame::Expand(base));
    }

    /// Expand an infix operator whose spelling is bound as a higher-order
    /// parameter in the current lexical scope.
    fn expand_higher_order_infix(
        &mut self,
        op: &str,
        lhs: &'a Expr,
        rhs: &'a Expr,
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        match self.lookup(op) {
            Some(Binding::BuiltinOp(sym)) => {
                stack.push(Frame::BuildBuiltinOp { sym, span });
                stack.push(Frame::Expand(rhs));
                stack.push(Frame::Expand(lhs));
            }
            Some(Binding::Op { params, body, env }) if params.len() == 2 => {
                stack.push(Frame::Inline {
                    name: op.to_string(),
                    params,
                    body,
                    span,
                    cache_as: None,
                    env,
                    applied: (&[], None),
                });
                stack.push(Frame::Expand(rhs));
                stack.push(Frame::Expand(lhs));
            }
            Some(Binding::Op { params, .. }) => {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: op.to_string(),
                        expected: params.len(),
                        found: 2,
                    },
                    span,
                ));
            }
            // The guard admits exactly the shapes above; reaching
            // this arm means a binding vanished mid-walk, which is
            // an internal defect to report, never to guess around.
            _ => {
                return Err(LowerError::unsupported(
                    &format!("the operator `{op}`"),
                    "internal: its operator binding disappeared from scope mid-walk",
                    span,
                ));
            }
        }
        Ok(())
    }

    /// Expand a prefix or postfix operator whose spelling is bound as a
    /// higher-order parameter in the current lexical scope.
    fn expand_higher_order_unary(
        &mut self,
        op: &str,
        operand: &'a Expr,
        span: Span,
        stack: &mut Vec<Frame<'a>>,
    ) -> Result<()> {
        match self.lookup(op) {
            Some(Binding::Op { params, body, env }) if params.len() == 1 => {
                stack.push(Frame::Inline {
                    name: op.to_string(),
                    params,
                    body,
                    span,
                    cache_as: None,
                    env,
                    applied: (&[], None),
                });
                stack.push(Frame::Expand(operand));
            }
            Some(Binding::Op { params, .. }) => {
                return Err(LowerError::new(
                    LowerErrorKind::Arity {
                        name: op.to_string(),
                        expected: params.len(),
                        found: 1,
                    },
                    span,
                ));
            }
            // A built-in operator symbol is always binary, so a
            // prefix/postfix use of one can only be this internal
            // defect; report it rather than guessing a meaning.
            _ => {
                return Err(LowerError::unsupported(
                    &format!("the operator `{op}`"),
                    "internal: its operator binding disappeared from scope mid-walk",
                    span,
                ));
            }
        }
        Ok(())
    }
}
