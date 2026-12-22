//! `Lowerer`: the operators half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl<'a> Lowerer<'a> {
    /// Lower `home`'s own definition `name` **in `home`'s scope**: through
    /// the instance machinery, as an instance of `home` with no `WITH`.
    ///
    /// Inside that context a bare name means `home`'s own definition before
    /// anything a module extending `home` redefines under the same name –
    /// which is what it means in TLA+. The flat name space alone would
    /// resolve `Init` inside `Spec == Init /\ [][Next]_vars` to the model
    /// file's own `Init` override, checking a different specification.
    ///
    /// `EXTENDS` re-exports declarations, so each constant and variable
    /// `home` declares substitutes to itself – or, through `resolve_implicit`,
    /// to the `.cfg` value pinned or replacement bound for it, exactly as at
    /// the root's own scope.
    pub(crate) fn lower_extended(&mut self, home: &'a Module, name: &str) -> Result<KeraRef> {
        self.lower_module = Some(home);
        let inst = Instantiation {
            module: home,
            source: Some(home),
            with: Vec::new(),
            params: Vec::new(),
            builtin: false,
        };
        self.lower_member(&inst, name)
    }

    /// Lower the member `name` of `inst`'s module through the instance
    /// machinery: substitution and all, exactly what a bare use of the name
    /// inside a body does.
    pub(crate) fn lower_member(&mut self, inst: &Instantiation<'a>, name: &str) -> Result<KeraRef> {
        let mut stack: Vec<Frame<'a>> = Vec::new();
        self.push_instance_body(
            inst,
            name,
            None,
            &[],
            nixie_tla_syntax::Span::default(),
            &mut stack,
        )?;
        self.run_frames(stack, nixie_tla_syntax::Span::default())
    }

    /// The nearest module `module` transitively extends that defines `name`,
    /// breadth-first so the closest one wins. `None` when nothing it extends
    /// defines `name`, or when `module` defines it itself – which
    /// [`Self::lower_named`] has already tried.
    pub(crate) fn extends_definer(&self, module: &'a Module, name: &str) -> Option<&'a Module> {
        let defines = |m: &'a Module| {
            m.units
                .iter()
                .any(|u| matches!(&u.kind, UnitKind::OpDef { name: n, .. } if n.name == name))
        };
        let mut queue: std::collections::VecDeque<&'a Module> = Default::default();
        queue.push_back(module);
        let mut seen: crate::eval::Set<&str> = crate::eval::Set::default();
        while let Some(cur) = queue.pop_front() {
            if !seen.insert(cur.name.name.as_str()) {
                continue;
            }
            for e in cur.extends() {
                if let Some(m) = self.modules.get(&e.name).copied() {
                    if defines(m) {
                        return Some(m);
                    }
                    queue.push_back(m);
                }
            }
        }
        None
    }

    /// The `Bags` standard-module vocabulary, desugared to the module's own
    /// definitions (`Bags.tla`, tla2tools) as kernel nodes – the same macro
    /// expansion TLA+ itself gives these operators. What desugars here
    /// evaluates and encodes through the ordinary function machinery,
    /// because a bag IS a function whose range is the positive naturals:
    ///
    /// ```text
    /// SetToBag(S)   == [e ∈ S |-> 1]
    /// BagToSet(B)   == DOMAIN B
    /// BagIn(e, B)   == e ∈ DOMAIN B
    /// CopiesIn(e,B) == IF e ∈ DOMAIN B THEN B[e] ELSE 0
    /// B1 (+) B2     == [e ∈ DOMAIN B1 ∪ DOMAIN B2 |->
    ///                    CopiesIn(e,B1) + CopiesIn(e,B2)]
    /// B1 (-) B2     == [e ∈ {d ∈ DOMAIN B1 : B1[d] − CopiesIn(d,B2) > 0} |->
    ///                    B1[e] − CopiesIn(e,B2)]
    ///                 (the module writes a `LET B == …` and filters its
    ///                  positive part; `B[d] > 0` there is exactly
    ///                  `B1[d] − CopiesIn(d,B2) > 0` on `DOMAIN B1`, so
    ///                  this is the same function without the local)
    /// B1 ⊑ B2       == (∀ e ∈ DOMAIN B1 : e ∈ DOMAIN B2)
    ///                 ∧ (∀ e ∈ DOMAIN B1 : B1[e] ≤ B2[e])
    /// ```
    ///
    /// The operators whose definitions need `CHOOSE` or recursion
    /// (`BagCardinality`'s `Sum`, `SubBag`, `BagUnion`, `BagOfAll`)
    /// deliberately do **not** desugar – they stay opaque and are declined
    /// by name downstream rather than approximated.
    /// The Apalache standard-library operators that lower exactly
    /// (`StandardLibrary.scala:59-80`).
    ///
    /// Everything not here stays `Opaque` and is typed by `standard_sig` or
    /// declined by name. `Guess` and `Gen` are **never** lowered – see the
    /// soundness note on each.
    pub(crate) fn apalache_op(
        &mut self,
        name: &str,
        args: &[KeraRef],
        _span: Span,
    ) -> Result<Option<KeraRef>> {
        // A user's local definition of the same name still wins: this is
        // reachable only after name resolution failed to find one, but a
        // `LET`-bound operator or parameter of the same name must not be
        // captured by the built-in either. (The call site has already failed
        // `lookup`, which covers both.)
        let k = |i: usize| Arc::clone(&args[i]);
        match (name, args.len()) {
            // TLC's `x :> y`: an exact function constructor, cheaper than
            // the general one.
            (":>", 2) => Ok(Some(
                Kera::FunDef {
                    var: self.fresh_name("apa_dom"),
                    set: Kera::SetEnum(vec![k(0)]).rc(),
                    body: k(1),
                }
                .rc(),
            )),
            // `__ApalacheSeqCapacity(s)`: Apalache's sequences are arrays
            // of a fixed capacity, and this is their capacity. Every carried
            // community module (`library/`) uses it one way – build
            // `__ApalacheMkSeq(Capacity(s) (+ 1), F)` and trim the result to
            // the length it wants with `SubSeq` – so any capacity of at least
            // `Len(s)` gives the same answer, and the length is the least one.
            // The sequences this checker builds have no spare room and no
            // other reader of a capacity.
            ("__ApalacheSeqCapacity", 1) => Ok(Some(
                Kera::Opaque(Name::from("Len"), vec![k(0)].into()).rc(),
            )),
            // `__NotSupportedByModelChecker(msg)`: Apalache's way of naming
            // an operator it refuses in its own rewires. Carried as an
            // opaque node, which the encoder refuses *by that message* where
            // it is reached – a definition nobody calls costs nothing, as in
            // Apalache, whose error comes at rewriting time.
            ("__NotSupportedByModelChecker", 1) => Ok(Some(
                Kera::Opaque(
                    Name::from("__NotSupportedByModelChecker"),
                    vec![k(0)].into(),
                )
                .rc(),
            )),
            // Apalache's assignment `x := e` is **equality**. `Apalache.tla`
            // defines it for TLC as `__x := __e == __x = __e`; Apalache reads
            // it as `ApalacheOper.assign`, typed `(a, a) => Bool`
            // (`ToEtcExpr.scala:854`) and rewritten to `lhs = rhs` by
            // `VCGenerator.removeAssignments`. It *names* an assignment –
            // `x' := e` in `Next`, `x := e` in `Init` – which the frame
            // analysis reads as the `=` it is.
            //
            // It was lowered as `:>`, a one-entry function: an assignment in
            // a formula was replaced by an inert term of function type, so
            // `Init == \E S \in SUBSET {1, 2}: /\ values := S` left `values`
            // unconstrained (and the type check refused the single-conjunct
            // form, `FoldSetInInit.tla`'s, with `Bool` against a function).
            (":=", 2) => Ok(Some(Kera::Eq(k(0), k(1)).rc())),
            ("@@", 2) => {
                // `f @@ g`: g's entries win over f's where domains overlap –
                // Apalache's `__rewire_functions_in_apalache` defines it as a
                // fold of single-entry updates; the direct kernel form is the
                // same function, built as one definition over the union of
                // domains with `CopiesIn`-style reads that consult g first.
                let var = self.fresh_name("apa_e");
                let e = Kera::Var(var.clone()).rc();
                let dom = Kera::SetBin(
                    SetOp::Union,
                    Kera::Domain(k(0)).rc(),
                    Kera::Domain(k(1)).rc(),
                )
                .rc();
                let in_f = Kera::In(Arc::clone(&e), Kera::Domain(k(0)).rc()).rc();
                let read_f = Kera::FunApp(k(0), Arc::clone(&e)).rc();
                let read_g = Kera::FunApp(k(1), Arc::clone(&e)).rc();
                let body = Kera::Ite(in_f, read_f, read_g).rc();
                Ok(Some(
                    Kera::FunDef {
                        var,
                        set: dom,
                        body,
                    }
                    .rc(),
                ))
            }
            // `Skolem`, `Expand`, `ConstCardinality`: identity on their
            // argument – Apalache's own rewires (`__rewire_*_in_apalache.tla`)
            // make each a no-op hint to *its* encoder; this encoder's sets are
            // already exact where they are decidable at all, so the hint is the
            // value.
            ("Skolem", 1) | ("Expand", 1) | ("ConstCardinality", 1) => Ok(Some(k(0))),
            // `SetAsFun(S)`: the function `[p[1] \\in {p[2] : p \\in S} ...]` –
            // exact as one `FunDef` over the *pairs*: domain =
            // `{p[1] : p \in S}`, value at `d` = `CHOOSE p \in S : p[1] = d`,
            // then `p[2]`. CHOOSE over a symbolic set is its own gap, so this
            // lowers to the same kernel shape and the encoder's `CHOOSE`
            // decides.
            ("SetAsFun", 1) => {
                // `[d \\in DOMAIN-of-pairs |-> CHOOSE p \\in S : p[1] = d][2]`
                // needs `CHOOSE` in the kernel body – lowered here as such.
                let var = self.fresh_name("apa_d");
                let d = Kera::Var(var.clone()).rc();
                let one = Kera::Int("1".into()).rc();
                let two = Kera::Int("2".into()).rc();
                let p1 = |p: &KeraRef| Kera::FunApp(Arc::clone(p), Arc::clone(&one)).rc();
                let p2 = |p: &KeraRef| Kera::FunApp(Arc::clone(p), Arc::clone(&two)).rc();
                let pvar_name = self.fresh_name("apa_p");
                let p = Kera::Var(pvar_name.clone()).rc();
                let eq = Kera::Eq(p1(&p), Arc::clone(&d)).rc();
                let chosen = Kera::Choose {
                    var: pvar_name,
                    set: k(0),
                    body: eq,
                }
                .rc();
                let body = p2(&chosen);
                let dom_var = self.fresh_name("apa_q");
                let q = Kera::Var(dom_var.clone()).rc();
                let dom = Kera::Map {
                    var: dom_var,
                    set: k(0),
                    expr: p1(&q),
                }
                .rc();
                Ok(Some(
                    Kera::FunDef {
                        var,
                        set: dom,
                        body,
                    }
                    .rc(),
                ))
            }
            _ => Ok(None),
        }
    }

    pub(crate) fn bag_desugar(&mut self, name: &str, args: &[KeraRef]) -> Option<KeraRef> {
        nixie_base::stack_guard!(None);
        // `IF e ∈ DOMAIN b THEN b[e] ELSE 0` over a shared operand pair.
        let copies_in = |_this: &mut Self, e: &KeraRef, b: &KeraRef| -> KeraRef {
            let dom = Kera::Domain(Arc::clone(b)).rc();
            Kera::Ite(
                Kera::In(Arc::clone(e), dom).rc(),
                Kera::FunApp(Arc::clone(b), Arc::clone(e)).rc(),
                Kera::Int("0".into()).rc(),
            )
            .rc()
        };
        let int0 = || Kera::Int("0".into()).rc();
        let int1 = || Kera::Int("1".into()).rc();
        match (name, args.len()) {
            ("SetToBag", 1) => Some(
                Kera::FunDef {
                    var: self.fresh_name("bag_e"),
                    set: Arc::clone(&args[0]),
                    body: int1(),
                }
                .rc(),
            ),
            ("BagToSet", 1) => Some(Kera::Domain(Arc::clone(&args[0])).rc()),

            // `BagUnion(S) == ApaFoldSet((+)-as-prefix, EmptyBag, S)`: a
            // fold adding each bag to the accumulator. Bag addition is
            // pointwise `+`, so the fold's value does not depend on the
            // order – the `ApaFoldSet` order-independence audit recognizes
            // exactly this body.
            ("BagUnion", 1) => {
                let acc = self.fresh_name("bag_acc");
                let elem = self.fresh_name("bag_e");
                let body = self.bag_desugar(
                    "\\oplus",
                    &[Kera::Var(acc.clone()).rc(), Kera::Var(elem.clone()).rc()],
                )?;
                Some(
                    Kera::Fold(Box::new(crate::kera::Fold {
                        over: FoldOver::Set,
                        acc,
                        elem,
                        base: self.builtin_constant("EmptyBag")?,
                        collection: Arc::clone(&args[0]),
                        body,
                    }))
                    .rc(),
                )
            }
            // `BagCardinality(B) == \\Sigma_{e \\in DOMAIN B} B[e]` –
            // Apalache's rewire folds `i + B[e]` from 0, and so does this.
            // A `+`-chain fold whose accumulator leaf is bare is provably
            // order-independent, which the `ApaFoldSet` audit checks.
            ("BagCardinality", 1) => {
                let acc = self.fresh_name("bag_i");
                let elem = self.fresh_name("bag_e");
                Some(
                    Kera::Fold(Box::new(crate::kera::Fold {
                        over: FoldOver::Set,
                        acc: acc.clone(),
                        elem: elem.clone(),
                        base: Kera::Int("0".into()).rc(),
                        collection: Kera::Domain(Arc::clone(&args[0])).rc(),
                        body: Kera::Arith(
                            ArithOp::Add,
                            Kera::Var(acc).rc(),
                            Kera::FunApp(Arc::clone(&args[0]), Kera::Var(elem).rc()).rc(),
                        )
                        .rc(),
                    }))
                    .rc(),
                )
            }
            ("BagIn", 2) => Some(
                Kera::In(
                    Arc::clone(&args[0]),
                    Kera::Domain(Arc::clone(&args[1])).rc(),
                )
                .rc(),
            ),
            ("CopiesIn", 2) => Some(copies_in(self, &args[0], &args[1])),
            // `B1 (+) B2`.
            ("\\oplus", 2) => {
                let var = self.fresh_name("bag_e");
                let e = Kera::Var(var.clone()).rc();
                let dom = Kera::SetBin(
                    SetOp::Union,
                    Kera::Domain(Arc::clone(&args[0])).rc(),
                    Kera::Domain(Arc::clone(&args[1])).rc(),
                )
                .rc();
                let sum = Kera::Arith(
                    ArithOp::Add,
                    copies_in(self, &e, &args[0]),
                    copies_in(self, &e, &args[1]),
                )
                .rc();
                Some(
                    Kera::FunDef {
                        var,
                        set: dom,
                        body: sum,
                    }
                    .rc(),
                )
            }
            // `B1 (-) B2`, on the filtered positive part.
            ("\\ominus", 2) => {
                let dvar = self.fresh_name("bag_d");
                let d = Kera::Var(dvar.clone()).rc();
                let diff_d = Kera::Arith(
                    ArithOp::Sub,
                    Kera::FunApp(Arc::clone(&args[0]), Arc::clone(&d)).rc(),
                    copies_in(self, &d, &args[1]),
                )
                .rc();
                let positive = Kera::Filter {
                    var: dvar,
                    set: Kera::Domain(Arc::clone(&args[0])).rc(),
                    pred: Kera::Cmp(CmpOp::Gt, diff_d, int0()).rc(),
                }
                .rc();
                let var = self.fresh_name("bag_e");
                let e = Kera::Var(var.clone()).rc();
                let body = Kera::Arith(
                    ArithOp::Sub,
                    Kera::FunApp(Arc::clone(&args[0]), Arc::clone(&e)).rc(),
                    copies_in(self, &e, &args[1]),
                )
                .rc();
                Some(
                    Kera::FunDef {
                        var,
                        set: positive,
                        body,
                    }
                    .rc(),
                )
            }
            // `B1 \sqsubseteq B2`.
            ("\\sqsubseteq", 2) => {
                let var = self.fresh_name("bag_e");
                let e = Kera::Var(var.clone()).rc();
                let in_dom2 =
                    Kera::In(Arc::clone(&e), Kera::Domain(Arc::clone(&args[1])).rc()).rc();
                let ordered = Kera::Cmp(
                    CmpOp::Le,
                    Kera::FunApp(Arc::clone(&args[0]), Arc::clone(&e)).rc(),
                    Kera::FunApp(Arc::clone(&args[1]), Arc::clone(&e)).rc(),
                )
                .rc();
                let body = Kera::And(vec![in_dom2, ordered]).rc();
                Some(
                    Kera::Forall {
                        var,
                        set: Kera::Domain(Arc::clone(&args[0])).rc(),
                        body,
                    }
                    .rc(),
                )
            }
            _ => None,
        }
    }

    /// `TRUE`, `FALSE` and `BOOLEAN` are part of the language, not names a
    /// module declares. Falling through to `Var("TRUE")` made them *free
    /// names*: the evaluator refused them, and an encoder would have seen an
    /// undeclared symbol where a boolean was meant.
    ///
    /// Checked only after scopes and definitions, so a binding of the same
    /// name still wins – the language reserves them, but nothing here
    /// depends on that.
    pub(crate) fn builtin_constant(&mut self, name: &str) -> Option<KeraRef> {
        match name {
            "TRUE" => Some(Kera::Bool(true).rc()),
            "FALSE" => Some(Kera::Bool(false).rc()),
            // `Variants!UNIT` – the unit value, per the module's own
            // annotation `@type: UNIT;`. The uninterpreted `UNIT` type and
            // the string that represents it are the module's design, kept
            // verbatim.
            "UNIT" => Some(Kera::Str("U_OF_UNIT".into()).rc()),
            "BOOLEAN" => {
                Some(Kera::SetEnum(vec![Kera::Bool(false).rc(), Kera::Bool(true).rc()]).rc())
            }
            // The nullary `Bags` operator lowers to its definition –
            // `SetToBag({})` is `[e \in {} |-> 1]` – so every consumer sees
            // the same function it would see for the spelled-out form. The
            // binder comes from `fresh_name` like every other binder: inference
            // keys bound variables by **name**, so one fixed name here meant
            // every `EmptyBag` in a specification shared a single element type
            // – `TestBags.tla` failed with "Str and Int" the moment a second
            // bag appeared.
            "EmptyBag" => {
                let var = self.fresh_name("bag_e");
                Some(
                    Kera::FunDef {
                        var,
                        set: Kera::SetEnum(Vec::new()).rc(),
                        body: Kera::Int("1".into()).rc(),
                    }
                    .rc(),
                )
            }
            _ => None,
        }
    }

    /// The  a ground value denotes, or a decline-shaped  the
    /// caller turns into its own error.
    pub(crate) fn int_of(&self, v: &crate::value::Value) -> Option<i128> {
        match v {
            crate::value::Value::Int(i) => Some(*i),
            _ => None,
        }
    }

    /// The integer a **ground surface** expression denotes, spot-lowered in
    /// a throwaway lowerer so nothing lands in the real caches. For
    /// `Repeat`/`MkSeq` counts, whose finiteness the lowering depends on.
    pub(crate) fn ground_int_expr(&mut self, e: &'a Expr) -> Option<crate::value::Value> {
        nixie_base::stack_guard!(None);
        let mut probe = Lowerer::new();
        probe.scopes = self.scopes.clone();
        probe.defs = self.defs.clone();
        probe.funs = self.funs.clone();
        let k = probe.lower(e).ok()?;
        match crate::eval::Evaluator::new().eval(&k) {
            Ok(v @ crate::value::Value::Int(_)) => Some(v),
            _ => None,
        }
    }

    /// The string a **ground surface** expression denotes, spot-lowered in
    /// a throwaway lowerer like [`Self::ground_int_expr`]. For `Variant`
    /// tags, whose constructor the literal names.
    pub(crate) fn ground_str_expr(&mut self, e: &'a Expr) -> Option<String> {
        nixie_base::stack_guard!(None);
        let mut probe = Lowerer::new();
        probe.scopes = self.scopes.clone();
        probe.defs = self.defs.clone();
        probe.funs = self.funs.clone();
        let k = probe.lower(e).ok()?;
        match crate::eval::Evaluator::new().eval(&k) {
            Ok(crate::value::Value::Str(s)) => Some(s.to_string()),
            _ => None,
        }
    }

    /// Whether [`Self::builtin_constant`] would produce a value for `name`,
    /// without borrowing the lowerer mutably for the common no case.
    pub(crate) fn builtin_constant_probe(&self, name: &str) -> bool {
        matches!(name, "TRUE" | "FALSE" | "BOOLEAN" | "EmptyBag" | "UNIT")
    }

    /// Read an argument as an *operator*: a defined name, an operator
    /// parameter already in scope, or a `LAMBDA`.
    pub(crate) fn as_operator(&self, arg: &'a Expr) -> Option<Binding<'a>> {
        nixie_base::stack_guard!(None);
        match &arg.kind {
            ExprKind::Lambda { params, body } => Some(Binding::Op {
                params: params.iter().map(|p| (p.name.clone(), 0)).collect(),
                body,
                // The `LAMBDA`'s own lexical environment: its free names
                // are the caller's, not the callee's.
                env: Some(self.snapshot()),
            }),
            ExprKind::Name(q) if !q.is_qualified() => {
                let id = q.base()?;
                if let Some(b @ Binding::Op { .. }) = self.lookup(&id.name) {
                    return Some(b);
                }
                // A built-in operator symbol: `FooBar(7, +)`, `FoldSet(\\cup,
                // 0, S)`. Only unambiguously-binary symbols (the AC set:
                // `+ * \\cup \\cap \\/ /\\`, plus the `\\union`/
                // `\\intersect` spellings) – unary and binary `-` must stay
                // distinct, and the token's fixity has already decided
                // which one a bare `-` is by the time it is a Name.
                if let Some(sym) = builtin_operator_symbol(&id.name) {
                    return Some(Binding::BuiltinOp(sym));
                }
                // An instanced module's own operator; one it was given has
                // a scope no binding carries, and is no argument here.
                match self.ctx_resolve(&id.name) {
                    Some(CtxResolution::Def(def)) => {
                        return Some(Binding::Op {
                            params: def.params.clone(),
                            body: def.body,
                            env: None,
                        });
                    }
                    Some(_) => return None,
                    None => {}
                }
                let def = self.defs.get(&id.name)?;
                Some(Binding::Op {
                    params: def.params.clone(),
                    body: def.body,
                    // A `LET` definition's environment was recorded at its
                    // `LET`; a top-level definition has none to install.
                    env: self.let_envs.get(&id.name).cloned(),
                })
            }
            ExprKind::Paren(inner) => self.as_operator(inner),
            _ => None,
        }
    }

    pub(crate) fn lookup(&self, name: &str) -> Option<Binding<'a>> {
        for s in self.scopes.iter().rev() {
            if let Some(b) = s.get(name) {
                return Some(b.clone());
            }
            if s.contains_key(INSTANCE_BOUNDARY) {
                return None;
            }
        }
        None
    }
}
