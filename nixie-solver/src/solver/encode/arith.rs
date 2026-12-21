//! `Solver`: the arith half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Register a compound Int/Real-sorted term as an opaque arithmetic atom.
    ///
    /// Used for `div`, `mod` and conditional values: the linear solver cannot
    /// express them as a combination of their operands, so each gets its own
    /// theory variable (and hence a model value), and its semantics arrive
    /// separately as the ground axioms asserted by
    /// [`Solver::instantiate_arith_axioms`].  Non-numeric terms are ignored.
    pub(crate) fn register_arith_atom(
        &mut self,
        term_id: TermId,
        sort: SortId,
        manager: &TermManager,
    ) {
        if sort != manager.sorts.int_sort && sort != manager.sorts.real_sort {
            return;
        }
        if self.arith_enc.arith_terms.contains(&term_id) {
            return;
        }
        self.arith_enc.arith_terms.insert(term_id);
        self.scopes
            .trail
            .push(TrailOp::ArithTermAdded { term: term_id });
        // Per-sort integrality: an `Int`-sorted atom is an integer variable
        // (mixed-integer mode marks exactly these), a `Real`-sorted one is
        // continuous.  Under pure LIA/LRA the mark agrees with the mode.
        if sort == manager.sorts.int_sort {
            self.arith.intern_integer(term_id);
        } else {
            self.arith.intern(term_id);
        }
    }

    /// Parse an arithmetic comparison and extract linear expression.
    /// Returns: (terms with coefficients, constant, constraint_type).
    ///
    /// Results are cached by `reason` (the comparison term id).
    /// `ParsedArithConstraint` is purely structural – it depends only on the
    /// term graph – so the cache is safe to retain across CDCL backtracks.
    pub(crate) fn parse_arith_comparison(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        constraint_type: ArithConstraintType,
        reason: TermId,
        manager: &mut TermManager,
    ) -> Option<ParsedArithConstraint> {
        // Fast path: return cached result if available.
        if let Some(cached) = self.arith_enc.arith_parse_cache.get(&reason) {
            return cached.clone();
        }

        let mut terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
        // The folded constant is accumulated EXACTLY (`BigRational`): the
        // walk's constant pipeline can no longer overflow, and a final
        // constant too wide for `Rational64` is synthesized into a wide
        // `IntConst` COLUMN below (the existing big-constant abstraction),
        // keeping such atoms decidable instead of gated.
        let mut constant = BigRational::zero();

        // Parse LHS (add positive coefficients).  `overflow` distinguishes
        // "the constant arithmetic left `Rational64` width" from "not
        // linear": an overflowing parse MUST gate the atom to `Unknown`
        // rather than leave it a free Boolean (a free Boolean the SAT core
        // assigns one truth value to is exactly the wrong-verdict shape the
        // honesty gate exists to prevent).
        let mut overflow = false;
        let lhs_ok = self.extract_linear_terms(
            lhs,
            Rational64::one(),
            &mut terms,
            &mut constant,
            manager,
            &mut overflow,
        );
        if lhs_ok.is_none() {
            if overflow {
                // Coefficient width: retry the WHOLE comparison with exact
                // coefficients and a positive rescale into width before
                // gating – the wide-coefficient classes (`2^63·v` and
                // friends) become decidable rows instead of free Booleans
                // gated to `Unknown`.
                if let Some(parsed) =
                    self.parse_arith_comparison_exact(lhs, rhs, constraint_type, reason, manager)
                {
                    self.arith_enc
                        .arith_parse_cache
                        .insert(reason, Some(parsed.clone()));
                    return Some(parsed);
                }
                self.arith_enc.arith_parse_overflow.insert(reason);
            }
            self.arith_enc.arith_parse_cache.insert(reason, None);
            return None;
        }

        // Parse RHS (subtract, so coefficients are negated)
        // For lhs OP rhs, we want lhs - rhs OP 0
        let rhs_ok = self.extract_linear_terms(
            rhs,
            -Rational64::one(),
            &mut terms,
            &mut constant,
            manager,
            &mut overflow,
        );
        if rhs_ok.is_none() {
            if overflow {
                if let Some(parsed) =
                    self.parse_arith_comparison_exact(lhs, rhs, constraint_type, reason, manager)
                {
                    self.arith_enc
                        .arith_parse_cache
                        .insert(reason, Some(parsed.clone()));
                    return Some(parsed);
                }
                self.arith_enc.arith_parse_overflow.insert(reason);
            }
            self.arith_enc.arith_parse_cache.insert(reason, None);
            return None;
        }

        // Combine like terms (checked: a coefficient sum that leaves `i64`
        // width is an overflow of the same class, gated identically).
        let mut combined: FxHashMap<TermId, Rational64> = FxHashMap::default();
        for (term, coef) in terms {
            let entry = combined.entry(term).or_insert(Rational64::zero());
            match entry.checked_add(&coef) {
                Some(v) => *entry = v,
                None => {
                    self.arith_enc.arith_parse_overflow.insert(reason);
                    self.arith_enc.arith_parse_cache.insert(reason, None);
                    return None;
                }
            }
        }

        // Remove zero coefficients
        let final_terms: SmallVec<[(TermId, Rational64); 4]> =
            combined.into_iter().filter(|(_, c)| !c.is_zero()).collect();

        // Move the EXACT folded constant to the RHS, choosing an EXACT
        // representation.  Scaling a linear row by a nonzero rational λ
        // preserves its solution set, so before falling back to the
        // big-constant COLUMN abstraction, try λ ∈ {1, 1/2, 1/4, ...} ∪
        // {-1, -1/2, ...}: a row whose constant leaves `i64` width in one
        // orientation is often exactly representable in another
        // (`-x > i64::MAX` – satisfiable at `x = -2^63` – becomes
        // `(-1/2)·x > 2^62`, all parts in range, DECIDED instead of
        // `unknown`).  λ < 0 flips an ordered comparison's direction.
        // Outcomes:
        //  (a) λ = 1 fits – the ordinary path, as before;
        //  (b) some λ fits – the scaled row (same solutions, exact);
        //  (c) no λ fits: integral constant – SYNTHESIZE it as a wide
        //      `IntConst` column (the big-constant abstraction: exact for
        //      refutation, certified on `sat`), registered with the honesty
        //      gate like a wide literal.  Exactly
        //      `-2^63` (fits `i64` as `MIN`, but its negation does not)
        //      synthesizes sign-flipped as `+2^63` at coefficient `-1`.
        //  (d) fractional, no λ, no column – unrepresentable anywhere;
        //      gate the atom honestly.
        let moved = -constant;
        // (scaled terms, scaled constant, sign of λ): sign < 0 means the
        // ordered comparison's direction was flipped by the scaling.
        type Scaled = (Vec<(TermId, Rational64)>, Rational64, i64);
        let mut chosen: Option<Scaled> = None;
        if narrow_rational64(&moved).is_some() {
            chosen = Some((
                final_terms.iter().copied().collect(),
                narrow_rational64(&moved)?,
                1,
            ));
        } else {
            for sign in [1i64, -1i64] {
                for k in 0..=62u32 {
                    let lambda = BigRational::new(BigInt::from(sign), BigInt::from(2u32).pow(k));
                    let Some(constant_r) = narrow_rational64(&(lambda.clone() * &moved)) else {
                        continue;
                    };
                    let mut scaled = Vec::with_capacity(final_terms.len());
                    let mut all_fit = true;
                    for &(t, c) in &final_terms {
                        let sc = lambda.clone()
                            * BigRational::new(BigInt::from(*c.numer()), BigInt::from(*c.denom()));
                        match narrow_rational64(&sc) {
                            Some(c_r) => scaled.push((t, c_r)),
                            None => {
                                all_fit = false;
                                break;
                            }
                        }
                    }
                    if all_fit {
                        chosen = Some((scaled, constant_r, sign));
                        break;
                    }
                }
                if chosen.is_some() {
                    break;
                }
            }
        }

        let (final_terms, constant_r, sign) = match chosen {
            Some(c) => c,
            None if moved.is_integer() => {
                // The column abstraction (see the comment above).  The
                // column REPLACES the moved-to-RHS constant: the assert
                // builds the row `Σ terms − constant ≤ 0`, so the column
                // term must carry `−moved` (NOT `+moved` – the row then
                // reads `Σ + coef·col ≤ 0` ≡ `Σ ≤ −coef·col = moved`,
                // the original constraint; the pre-fix `+moved`
                // coefficient asserted the NEGATED constant, and the λ
                // fast path almost always winning is the only reason that
                // inversion stayed latent).  `mk_int` takes a `BigInt` at
                // any width – no `i64::MIN` sign-flip special case is
                // needed, and the exact pin (`pin_int_const`) carries the
                // value the term itself carries.
                let col = manager.mk_int(moved.to_integer());
                let mut with_col: Vec<(TermId, Rational64)> = final_terms.iter().copied().collect();
                with_col.push((col, -Rational64::one()));
                (with_col, Rational64::zero(), 1)
            }
            None => {
                // A FRACTIONAL folded constant beyond `Rational64` width:
                // `moved = n/d` with `n` out of range.  No λ ever fixes a
                // numerator (λ = 1/2^k only cancels factors of two, and a
                // reduced `n` that leaves width after the integer-column
                // arm is not of that shape – the observed numerators are
                // `odd × 2^62`-scale sums such as `5·S + 73`), so this
                // used to gate the atom to `Unknown` outright.  The
                // numerator-column abstraction represents it exactly: an
                // integer column `col ↦ n` (any width, hash-consed per
                // value) at coefficient `−1/d` – `(−1/d)·col = −moved`
                // identically (the column replaces the moved-to-RHS
                // constant; see the integer arm's sign note), and the
                // column is PINNED to `n` by the assert path
                // (`pin_int_const`, exact singleton bounds), so the row
                // carries the true constant at every scope.
                // A denominator that does not narrow cannot back a
                // `Rational64` coefficient anywhere in this channel –
                // that residual class still gates honestly.
                let denom_big = moved.denom();
                let numer_big = moved.numer();
                let denom_narrow = denom_big.to_i64().filter(|d| *d > 0);
                let Some(denom) = denom_narrow else {
                    self.arith_enc.arith_parse_overflow.insert(reason);
                    self.arith_enc.arith_parse_cache.insert(reason, None);
                    return None;
                };
                let coef = Rational64::new(-1, denom);
                let col = manager.mk_int(numer_big.clone());
                let mut with_col: Vec<(TermId, Rational64)> = final_terms.iter().copied().collect();
                with_col.push((col, coef));
                (with_col, Rational64::zero(), 1)
            }
        };
        // λ < 0 flips an ordered comparison (an equality is symmetric).
        let constraint_type = if sign < 0 {
            match constraint_type {
                ArithConstraintType::Lt => ArithConstraintType::Gt,
                ArithConstraintType::Gt => ArithConstraintType::Lt,
                ArithConstraintType::Le => ArithConstraintType::Ge,
                ArithConstraintType::Ge => ArithConstraintType::Le,
                // (ArithConstraintType has no Eq variant; equalities pass
                // through parse as Le placeholders with the Eq recorded in
                // var_to_constraint, and Le↔Ge is the correct flip for the
                // symmetric pair the equality asserts.)
            }
        } else {
            constraint_type
        };
        let final_terms: SmallVec<[(TermId, Rational64); 4]> = final_terms.into_iter().collect();

        // A column that *is* an `IntConst` is the big-constant abstraction of
        // `extract_linear_terms`: the tableau sees the constant as a free
        // variable.  Remember it so the `Sat` honesty gate can demand exact
        // certification before printing a model over the abstraction.  The
        // column's exact value reaches the tableau another way: the theory
        // manager pins every wide-constant column of a row to that value when
        // the row is asserted or checked (`TheoryManager::pin_big_const_columns`),
        // which is also what keeps two distinct constants distinct – the two
        // columns are bound to two different values – so no order row between
        // them is emitted here.
        if final_terms.iter().any(|&(t, _)| {
            manager.get(t).is_some_and(|node| match &node.kind {
                TermKind::IntConst(big) => big.to_i64().is_none(),
                _ => false,
            })
        }) {
            self.arith_enc.arith_abstracted_big_const = true;
        }

        let result = ParsedArithConstraint {
            terms: final_terms,
            constant: constant_r, // Move constant to RHS
            constraint_type,
            reason_term: reason,
            eq_placeholder: false,
        };

        self.arith_enc
            .arith_parse_cache
            .insert(reason, Some(result.clone()));
        Some(result)
    }

    /// Extract linear terms from an arithmetic expression.
    /// Returns None if the term is not linear.
    ///
    /// # Overflow honesty
    ///
    /// The coefficients and folded constants live in `Rational64` (`i64`
    /// numerator/denominator).  Every arithmetic step below is CHECKED: on
    /// overflow the walk fails with `*overflow = true`, which
    /// [`Solver::parse_arith_comparison`] turns into the atom's linear-parse
    /// failure *and* a mark in [`Solver::arith_parse_overflow`] so the
    /// arithmetic honesty gate answers `Unknown` for the atom.  The previous
    /// unchecked arithmetic PANICKED under a debug build
    /// (`9223372036854775807 + 1` on two literals that each fit) and
    /// **silently wrapped in release** – the workspace `[profile.release]` has
    /// no `overflow-checks` – which is a wrong-coefficient (wrong verdict)
    /// hazard, not a crash: a wrapped constant turns a valid linear atom into
    /// a different linear atom.  Construction-time constant folding
    /// (`TermManager::mk_add` and friends) removed the common case at the
    /// root; this is the defense in depth for the nesting the folder cannot
    /// flatten (`(- (+ x i64::MAX) (- 0 1))` folds its leaves but sums
    /// `MAX + 1` only here).
    ///
    /// # Explicit stack, not native recursion
    ///
    /// The walk uses an explicit work-stack.  The recursive version's frames
    /// stacked *on top of* [`Solver::encode_depth`]'s at the leaf (the encoder
    /// calls [`Solver::parse_arith_comparison`] from a comparison arm), so the
    /// true worst-case native stack was `encode_depth × cap + this walk × its
    /// own depth` – the encoder's depth cap never bounded it.  Worse, the
    /// encoder does not descend into arithmetic operands at all: a single
    /// shallow atom `(< deep-arith-chain 0)` reached this walk with the whole
    /// chain, and `parse_arith_comparison` is also called from theory paths
    /// (e.g. `TermKind::Eq`) on MBQI instantiation results that never pass the
    /// assert-time depth gate.  A stack overflow here is a fatal process abort
    /// no `Result` can report, and a depth cap would be dishonest: `None`
    /// means "not linear", so a capped deep-but-linear chain would silently
    /// drop the atom's theory meaning and gate the whole problem to `Unknown`.
    ///
    /// Only the `Mul` arm carries resume state: a product is linear iff at
    /// most one factor is non-constant, so each factor is evaluated into a
    /// *fresh* accumulation context and classified when it completes.  The
    /// suspended parent context travels inside the `Mul` frame itself, which
    /// makes the "stack empty at finalize" case unrepresentable – no `pop().
    /// expect(..)` is needed anywhere.
    ///
    /// On failure the caller's buffers are untouched (the recursive version
    /// left partial writes behind); the only callers that keep the buffers,
    /// [`Solver::parse_arith_comparison`] and `parity_row_of`, discard them on
    /// `None`, so this is unobservable.
    pub(crate) fn extract_linear_terms(
        &self,
        term_id: TermId,
        scale: Rational64,
        terms: &mut SmallVec<[(TermId, Rational64); 4]>,
        constant: &mut BigRational,
        manager: &TermManager,
        overflow: &mut bool,
    ) -> Option<()> {
        /// One linear-accumulation context: the `(term, coefficient)` pairs
        /// and folded constant of the sub-expression currently being walked.
        /// The constant is EXACT (`BigRational`): constants cannot overflow
        /// this pipeline, so only coefficient arithmetic can fail (`overflow`).
        struct Level {
            terms: SmallVec<[(TermId, Rational64); 4]>,
            constant: BigRational,
            /// This level's terms include a wide-constant COLUMN (the
            /// big-const abstraction): the level is "non-constant" only by
            /// abstraction, not by shape. When such a level makes a product
            /// nonlinear, the failure is a WIDTH failure of an originally
            /// linear term – it must gate the atom to `Unknown`
            /// (`arith_parse_overflow`), because the structural
            /// nonlinear-shape check cannot see it (the original term looks
            /// like const·var) and an ungated atom is a free Boolean the
            /// SAT core satisfies at will (wrong `sat` on
            /// `(= v0 (+ (* 9223372036854775808 v1) 1))` with
            /// `v0 = 0, v1 > 0`).
            wide_const: bool,
            /// How many wide-constant columns were pushed so far: lets a
            /// finished sub-walk (the memo below) say whether ITS terms
            /// hold one, where the flag only says the whole walk does.
            wide_marks: u32,
            /// `term → index in terms`, once the terms outgrow the inline
            /// capacity of the list (a memoized walk's levels only).
            index: Option<FxHashMap<TermId, usize>>,
        }
        impl Level {
            fn new() -> Self {
                Level {
                    wide_const: false,
                    wide_marks: 0,
                    index: None,
                    terms: SmallVec::new(),
                    constant: BigRational::zero(),
                }
            }

            /// Add `coef` to `term`'s coefficient, merging it with the
            /// entry an earlier arrival made – the way the consumer of the
            /// walk combines like terms, one coefficient at a time from
            /// left to right.  A memoized walk's levels combine as they go:
            /// a shared sub-term's form is appended once per path that
            /// reaches it, and unmerged that grows with the tree (2ⁿ
            /// entries for `d_n = d_{n-1} + d_{n-1}`) where the combined
            /// form is one entry.  `None` when the sum leaves `Rational64`.
            fn add(&mut self, term: TermId, coef: Rational64) -> Option<()> {
                if let Some(index) = &self.index {
                    if let Some(&at) = index.get(&term) {
                        self.terms[at].1 = self.terms[at].1.checked_add(&coef)?;
                        return Some(());
                    }
                } else if let Some(entry) = self.terms.iter_mut().find(|(t, _)| *t == term) {
                    entry.1 = entry.1.checked_add(&coef)?;
                    return Some(());
                }
                if self.index.is_none() && self.terms.len() >= self.terms.inline_size() {
                    self.index = Some(
                        self.terms
                            .iter()
                            .enumerate()
                            .map(|(at, &(t, _))| (t, at))
                            .collect(),
                    );
                }
                self.terms.push((term, coef));
                if let Some(index) = &mut self.index {
                    index.insert(term, self.terms.len() - 1);
                }
                Some(())
            }

            /// Append another level's whole form (a memo hit).
            fn add_form(&mut self, form: &Level) -> Option<()> {
                for &(term, coef) in &form.terms {
                    self.add(term, coef)?;
                }
                self.constant += &form.constant;
                self.wide_marks += form.wide_marks;
                self.wide_const |= form.wide_const;
                Some(())
            }
        }
        /// A leaf's coefficient enters the current level: merged in a
        /// memoized walk, appended as the recursive version did otherwise.
        fn push(
            cur: &mut Level,
            term: TermId,
            coef: Rational64,
            merge: bool,
            overflow: &mut bool,
        ) -> Option<()> {
            if merge && cur.add(term, coef).is_none() {
                *overflow = true;
                return None;
            }
            if !merge {
                cur.terms.push((term, coef));
            }
            Some(())
        }
        /// Resume state for one `Mul` node.  A product is linear iff at most
        /// one factor is non-constant; each factor is evaluated into a fresh
        /// [`Level`] and classified here when it completes.  The single
        /// non-constant factor may carry several variable terms AND an
        /// additive constant (e.g. `a - 1`, `(+ x y 2)`): multiplying it by
        /// the product of every *other* (constant) factor keeps the result
        /// linear (`2·(a − 1) = 2a − 2`).  The previous code rejected such a
        /// factor outright, which silently dropped the atom's theory meaning
        /// and reported `sat`/`unknown` for goals that were in fact linear –
        /// a false `sat` on the `20170829-Rodin` family
        /// (`not (< (+ (* 2 (- a 1)) b 1) (+ (* 2 a) b)))`.
        struct MulFrame {
            args: SmallVec<[TermId; 4]>,
            /// Index of the next factor to evaluate; factors `..next-1` have
            /// been classified already, factor `next-1` (if `next > 0`) is the
            /// one whose result is sitting in the current level.
            next: usize,
            /// Product of the pure-constant factors seen so far, EXACT:
            /// feeds the constant pipeline (never overflows).  The
            /// coefficient multiplier derived from it at finalize is
            /// narrowed to `Rational64` there (and gates on failure).
            const_product: BigRational,
            /// The single non-constant factor seen so far, in full linear
            /// form (variable terms + additive constant).  A second
            /// non-constant factor makes the product nonlinear.
            non_const_factor: Option<Level>,
            /// The scale the whole product contributes at.
            scale: Rational64,
            /// The suspended accumulation context of the `Mul`'s parent,
            /// restored when the product finalizes.
            parent: Level,
        }
        enum Work {
            /// Fold `term` into the current level at the given scale.
            Visit(TermId, Rational64),
            /// Classify the factor that just finished (when `next > 0`) and
            /// either evaluate the next factor or finalize the product.
            Mul(Box<MulFrame>),
            /// The sub-walk of `term` is complete and `cur` holds its
            /// linear form (memoized walks, where every compound term
            /// accumulates into a level of its own).
            Finish(TermId, Rational64),
        }

        let exact = |r: &Rational64| -> BigRational {
            BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()))
        };

        // A term whose DAG has n nodes and whose tree has 2ⁿ leaves (`d_i =
        // d_{i-1} + d_{i-1}`, `let` bindings, every generated encoding) is
        // walked once per leaf path here, 2ⁿ times.  The walk counts its
        // compound visits against the distinct compound terms it has seen;
        // a tree far larger than its DAG restarts in a memoized mode: every
        // compound term accumulates into a level of its own, with like
        // terms merged as they arrive, and the level is recorded by `(term,
        // scale)` – the same form a re-walk would append, appended from the
        // memo at the next visit (issue #78: `d_39` was 11 G instructions,
        // and 2ⁿ leaf entries in the output list).  Formulas without
        // sharing never restart: they take the historical walk unchanged
        // and pay one set insert per compound term.
        let mut visits: usize = 0;
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        let mut memo: Option<FxHashMap<(TermId, Rational64), Level>> = None;
        // The levels suspended under the compound terms being walked
        // (memoized mode only).
        let mut levels: Vec<Level> = Vec::new();
        const SHARING_VISITS: usize = 64;
        const SHARING_RATIO: usize = 4;
        let mut cur = Level::new();
        let mut work: Vec<Work> = vec![Work::Visit(term_id, scale)];

        // A compound term `$id` about to be walked at `$sc`.
        macro_rules! compound {
            ($id:expr, $sc:expr) => {{
                visits += 1;
                if memo.is_some() {
                    levels.push(core::mem::replace(&mut cur, Level::new()));
                    work.push(Work::Finish($id, $sc));
                } else {
                    seen.insert($id);
                    if visits > SHARING_VISITS && visits > SHARING_RATIO * seen.len() {
                        seen = FxHashSet::default();
                        memo = Some(FxHashMap::default());
                        work = vec![Work::Visit(term_id, scale)];
                        cur = Level::new();
                        continue;
                    }
                }
            }};
        }

        while let Some(item) = work.pop() {
            match item {
                Work::Finish(id, sc) => {
                    // Only a completed sub-walk reaches its finish (a
                    // failure returns from the whole function), so `cur` is
                    // the term's form.  It is recorded, then appended to
                    // the level it was walked under – read back from the
                    // memo, so the form is held once.
                    let form = core::mem::replace(&mut cur, levels.pop()?);
                    if let Some(memo) = memo.as_mut() {
                        memo.insert((id, sc), form);
                    }
                    if let Some(form) = memo.as_ref().and_then(|memo| memo.get(&(id, sc)))
                        && cur.add_form(form).is_none()
                    {
                        *overflow = true;
                        return None;
                    }
                }
                Work::Visit(id, sc) => {
                    let term = manager.get(id)?;
                    let is_compound = matches!(
                        term.kind,
                        TermKind::Add(_)
                            | TermKind::Sub(_, _)
                            | TermKind::Neg(_)
                            | TermKind::Mul(_)
                    );
                    if is_compound
                        && let Some(form) = memo.as_ref().and_then(|memo| memo.get(&(id, sc)))
                    {
                        if cur.add_form(form).is_none() {
                            *overflow = true;
                            return None;
                        }
                        continue;
                    }
                    match &term.kind {
                        // Integer constant.  The constant pipeline is exact
                        // (`BigRational`), so a sum of individually-fitting
                        // literals can no longer overflow here – the class
                        // that used to panic in debug and silently wrap in
                        // release, and (after checked arithmetic landed) gate
                        // to `Unknown`, now folds exactly and is handed to
                        // the wide-column synthesis at the parse boundary.
                        TermKind::IntConst(n) => match n.to_i64() {
                            Some(val) => {
                                cur.constant += &exact(&sc) * BigRational::from(BigInt::from(val));
                            }
                            None => {
                                // A BigInt too large for the `Rational64`
                                // tableau is abstracted to its own opaque
                                // column: every occurrence of the same
                                // hash-consed constant shares one column, so
                                // the parsed system is the original with
                                // that constant replaced by a fresh free
                                // variable.  That is exact in the refutation
                                // direction (an abstracted conflict holds
                                // for *every* column value, in particular
                                // the constant's true value) and guarded on
                                // the `sat` direction (see the
                                // `arith_abstracted_big_const` honesty gate
                                // in `check_with_arith_refinement`).
                                // Replacing this arm's old `?` rejection is
                                // what kept the Verus `uHi 64 = 2^64`
                                // family answerable only by `unknown`.
                                push(&mut cur, id, sc, memo.is_some(), overflow)?;
                                cur.wide_const = true;
                                cur.wide_marks += 1;
                            }
                        },

                        // Rational constant (exact – see the `IntConst` arm).
                        TermKind::RealConst(r) => {
                            cur.constant += &exact(&sc) * exact(r);
                        }

                        // Bitvector constant - treat as integer (exact).
                        TermKind::BitVecConst { value, .. } => {
                            let val = value.to_i64()?;
                            cur.constant += &exact(&sc) * BigRational::from(BigInt::from(val));
                        }

                        // Variable (or bitvector variable - treat as integer variable)
                        TermKind::Var(_) => {
                            push(&mut cur, id, sc, memo.is_some(), overflow)?;
                        }

                        // Uninterpreted function application whose sort is numeric -- treat
                        // as an opaque arithmetic variable.  This is the UFLIA / UFLRA case:
                        // e.g. `f(k)` in `(> (f k) 10)` where `f : Int -> Int`.  By
                        // representing `f(k)` as an arithmetic variable we ensure that
                        //   (a) the arithmetic solver tracks it and assigns it a model value,
                        //   (b) the constraint `f(k) > 10` is handled consistently with any
                        //       later instantiation that produces `f(k) <= 10`.
                        //
                        // Nested applications (`f(f(k))`) are opaque arithmetic variables
                        // exactly like flat ones.  Excluding them – the mirror of the old
                        // restriction in `track_theory_vars` – did not make the solver
                        // conservative, it made it *wrong*: failing the linear parse leaves
                        // the whole atom without a theory meaning, so it survives as a free
                        // boolean and the solver reports `sat` for formulas it never
                        // satisfied.  The Nelson-Oppen equality propagation the exclusion
                        // was waiting for is now in place and explained
                        // (`TheoryManager::assert_explained_equality`).
                        TermKind::Apply { .. } => {
                            let sort = term.sort;
                            let is_numeric =
                                sort == manager.sorts.int_sort || sort == manager.sorts.real_sort;
                            if !is_numeric {
                                // Non-numeric Apply (e.g. uninterpreted predicate) -- not linear.
                                return None;
                            }
                            push(&mut cur, id, sc, memo.is_some(), overflow)?;
                        }

                        // Array select with numeric sort: treat `(select a i) : Int/Real` as
                        // an opaque arithmetic atom with the given scale coefficient.  This
                        // allows expressions such as `(+ (select a 0) (select a 1))` to be
                        // parsed as linear arithmetic sums.
                        TermKind::Select(_, _) => {
                            let sort = term.sort;
                            let is_numeric =
                                sort == manager.sorts.int_sort || sort == manager.sorts.real_sort;
                            if !is_numeric {
                                // Select of non-numeric sort (e.g. Bool array) -- not linear.
                                return None;
                            }
                            push(&mut cur, id, sc, memo.is_some(), overflow)?;
                        }

                        // Datatype accessor with numeric sort: `(head l) : Int` is an opaque
                        // arithmetic atom, exactly like `(select a i)`.  Without this the
                        // linear parse of `(= (head l) 10)` failed, no constraint reached the
                        // tableau, and `(= (head l) 10) ∧ (= (head l) 11)` was answered `sat`
                        // – the accessor is one ground term and cannot hold two values.
                        // `dt_axioms` supplies the rest of the accessor's meaning; here it
                        // only has to be *a* variable so that two occurrences agree.
                        TermKind::DtSelector { .. } => {
                            let sort = term.sort;
                            let is_numeric =
                                sort == manager.sorts.int_sort || sort == manager.sorts.real_sort;
                            if !is_numeric {
                                // Accessor of a non-numeric field -- not a linear atom.
                                return None;
                            }
                            push(&mut cur, id, sc, memo.is_some(), overflow)?;
                        }

                        // Addition: fold every operand at the same scale.
                        // Children are pushed in reverse so they pop (and hence
                        // append to `cur.terms`) left-to-right, exactly like the
                        // recursive descent did.
                        TermKind::Add(args) => {
                            compound!(id, sc);
                            for &arg in args.iter().rev() {
                                work.push(Work::Visit(arg, sc));
                            }
                        }

                        // Subtraction.  `Ratio` has no `checked_neg`, so the
                        // scale negation goes through `0 - sc` (`CheckedSub`):
                        // the only failing input is `i64::MIN`'s numerator.
                        TermKind::Sub(lhs, rhs) => {
                            let Some(neg_sc) = Rational64::zero().checked_sub(&sc) else {
                                *overflow = true;
                                return None;
                            };
                            compound!(id, sc);
                            work.push(Work::Visit(*rhs, neg_sc));
                            work.push(Work::Visit(*lhs, sc));
                        }

                        // Negation (same checked form as `Sub`'s scale).
                        TermKind::Neg(arg) => {
                            let Some(neg_sc) = Rational64::zero().checked_sub(&sc) else {
                                *overflow = true;
                                return None;
                            };
                            compound!(id, sc);
                            work.push(Work::Visit(*arg, neg_sc));
                        }

                        // Multiplication of linear terms.  Suspend the current
                        // context inside the frame; each factor is evaluated
                        // into a fresh one (matching the recursive version's
                        // per-factor `sub_terms`/`sub_constant` buffers).
                        TermKind::Mul(args) => {
                            compound!(id, sc);
                            work.push(Work::Mul(Box::new(MulFrame {
                                args: args.iter().copied().collect(),
                                next: 0,
                                const_product: BigRational::one(),
                                non_const_factor: None,
                                scale: sc,
                                parent: core::mem::replace(&mut cur, Level::new()),
                            })));
                        }

                        // Integer `div`/`mod` and Int/Real-sorted `ite`: opaque arithmetic
                        // atoms.  Their meaning is not expressible as a linear combination
                        // of their operands, so the linear solver gets a variable and the
                        // *definition* arrives separately as ground axioms – see
                        // [`Solver::instantiate_arith_axioms`].  Until those axioms are
                        // asserted the term stays in nobody's theory, which is exactly what
                        // the honesty gate in `encode_guards` watches for.
                        //
                        // Real-sorted `Div` is deliberately excluded: `(/ x y)` is exact
                        // rational division, whose defining identity `x = y * (x / y)` is
                        // nonlinear, so it keeps failing the parse and stays gated.
                        TermKind::Mod(_, _) if term.sort == manager.sorts.int_sort => {
                            push(&mut cur, id, sc, memo.is_some(), overflow)?;
                        }
                        TermKind::Div(_, _) if term.sort == manager.sorts.int_sort => {
                            push(&mut cur, id, sc, memo.is_some(), overflow)?;
                        }
                        TermKind::Ite(_, _, _)
                            if term.sort == manager.sorts.int_sort
                                || term.sort == manager.sorts.real_sort =>
                        {
                            push(&mut cur, id, sc, memo.is_some(), overflow)?;
                        }

                        // Not linear.  The catch-all is the honest reject
                        // channel here – "shape the linear solver cannot
                        // represent" – so a future `TermKind` variant fails
                        // the parse (and the atom stays gated) rather than
                        // being mis-folded.
                        _ => return None,
                    }
                }
                Work::Mul(mut frame) => {
                    if frame.next > 0 {
                        // Classify the factor whose evaluation just completed
                        // into the current (per-factor) level.
                        if cur.terms.is_empty() {
                            // Pure constant factor – absorb into the running
                            // product of constant factors (exact; the
                            // `Rational64` narrowing happens at finalize).
                            frame.const_product *= &cur.constant;
                        } else {
                            // Non-constant factor (one or more variable terms,
                            // possibly with an additive constant).  A product
                            // is linear iff at most one factor is non-constant,
                            // so a second such factor makes it nonlinear.
                            if frame.non_const_factor.is_some() {
                                // Unless the non-constancy is the big-const
                                // ABSTRACTION's doing: a wide constant column
                                // makes `const·var` parse as `var·var`, and
                                // the shape check downstream cannot see the
                                // difference. That is a width failure of a
                                // linear term – record it so the honesty gate
                                // answers `Unknown` instead of letting the
                                // atom float free.
                                let abstraction_caused = cur.wide_const
                                    || frame
                                        .non_const_factor
                                        .as_ref()
                                        .is_some_and(|l| l.wide_const);
                                if abstraction_caused {
                                    *overflow = true;
                                }
                                return None;
                            }
                            frame.non_const_factor =
                                Some(core::mem::replace(&mut cur, Level::new()));
                        }
                    }
                    if frame.next < frame.args.len() {
                        let arg = frame.args[frame.next];
                        frame.next += 1;
                        cur = Level::new();
                        work.push(Work::Mul(frame));
                        work.push(Work::Visit(arg, Rational64::one()));
                    } else {
                        // All factors classified: restore the parent context
                        // and contribute the product to it.  `c_exact` (the
                        // scale times every constant factor) scales BOTH the
                        // single non-constant factor's variable terms and its
                        // additive constant.  The COEFFICIENTS must live in
                        // `Rational64`, so `c_exact` is narrowed for them and
                        // an unrepresentable product gates the atom
                        // (coefficient overflow); the CONSTANT contribution
                        // uses `c_exact` directly and cannot fail.
                        let c_exact = exact(&frame.scale) * &frame.const_product;
                        let Some(c_r) = narrow_rational64(&c_exact) else {
                            *overflow = true;
                            return None;
                        };
                        cur = frame.parent;
                        match frame.non_const_factor {
                            None => {
                                cur.constant += c_exact;
                            }
                            Some(level) => {
                                for (v, coef) in level.terms {
                                    let Some(scaled) = c_r.checked_mul(&coef) else {
                                        *overflow = true;
                                        return None;
                                    };
                                    push(&mut cur, v, scaled, memo.is_some(), overflow)?;
                                }
                                cur.constant += c_exact * &level.constant;
                            }
                        }
                    }
                }
            }
        }

        // The work stack is empty, so every `Mul` frame has finalized and
        // `cur` is the root-level context again.  Only now touch the caller's
        // buffers, preserving the recursive version's append order.
        for pair in cur.terms {
            terms.push(pair);
        }
        *constant += &cur.constant;
        Some(())
    }

    /// The EXACT (`BigRational`-coefficient) variant of
    /// [`Self::extract_linear_terms`], used only as the cold-path retry when
    /// the narrow walk failed on coefficient width. Differences from the
    /// narrow walk, all consequences of unlimited coefficients:
    ///  * a wide integer constant is a plain CONSTANT here – no
    ///    big-const column abstraction, so `const·var` stays linear and
    ///    exact (in the narrow walk the abstraction turns it into
    ///    `var·var`, which is exactly the failure being retried);
    ///  * the `Mul` finalize applies the exact product directly – nothing
    ///    narrows, nothing can overflow;
    ///  * the caller rescales the whole result into width
    ///    (`scale_exact_row`), which is sound because a POSITIVE multiple
    ///    of the row preserves its zero bound.
    ///
    /// Faithfully mirrors the narrow walk's structure (iterative, same
    /// frame discipline) so the two cannot drift semantically.
    pub(crate) fn extract_linear_terms_exact(
        &self,
        term_id: TermId,
        scale: BigRational,
        terms: &mut Vec<(TermId, BigRational)>,
        constant: &mut BigRational,
        manager: &TermManager,
    ) -> Option<()> {
        struct Level {
            terms: Vec<(TermId, BigRational)>,
            constant: BigRational,
            /// `term → index in terms` (a memoized walk's levels only).
            index: Option<FxHashMap<TermId, usize>>,
        }
        impl Level {
            fn new() -> Self {
                Level {
                    index: None,
                    terms: Vec::new(),
                    constant: BigRational::zero(),
                }
            }

            /// Add `coef` to `term`'s coefficient, merging it with an
            /// earlier entry (as the narrow walk's memoized levels do).
            fn add(&mut self, term: TermId, coef: BigRational) {
                if self.index.is_none() {
                    self.index = Some(
                        self.terms
                            .iter()
                            .enumerate()
                            .map(|(at, &(t, _))| (t, at))
                            .collect(),
                    );
                }
                let at = self
                    .index
                    .as_ref()
                    .and_then(|index| index.get(&term))
                    .copied();
                if let Some(at) = at {
                    self.terms[at].1 += coef;
                    return;
                }
                self.terms.push((term, coef));
                if let Some(index) = self.index.as_mut() {
                    index.insert(term, self.terms.len() - 1);
                }
            }

            fn add_form(&mut self, form: &Level) {
                for &(term, ref coef) in &form.terms {
                    self.add(term, coef.clone());
                }
                self.constant += &form.constant;
            }
        }
        /// A leaf's coefficient enters the current level: merged in a
        /// memoized walk, appended as the historical walk does otherwise.
        fn push(cur: &mut Level, term: TermId, coef: BigRational, merge: bool) {
            if merge {
                cur.add(term, coef);
            } else {
                cur.terms.push((term, coef));
            }
        }
        struct MulFrame {
            args: SmallVec<[TermId; 4]>,
            next: usize,
            const_product: BigRational,
            non_const_factor: Option<Level>,
            scale: BigRational,
            parent: Level,
        }
        enum Work {
            Visit(TermId, BigRational),
            Mul(Box<MulFrame>),
            /// The sub-walk of `term` is complete and `cur` holds its form
            /// (memoized walks; see the narrow walk's `Finish`).
            Finish(TermId, BigRational),
        }

        // The same sharing memo as the narrow walk (issue #78): a tree far
        // larger than its DAG restarts with every compound term accumulating
        // into a level of its own, merged and recorded by `(term, scale)`.
        let mut visits: usize = 0;
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        // By term, then by scale: a borrowed scale cannot key a map entry
        // that owns one, and a term is shared under few distinct scales.
        let mut memo: Option<FxHashMap<TermId, Vec<(BigRational, Level)>>> = None;
        let mut levels: Vec<Level> = Vec::new();
        const SHARING_VISITS: usize = 64;
        const SHARING_RATIO: usize = 4;
        let root_scale = scale.clone();
        let mut cur = Level::new();
        let mut work: Vec<Work> = vec![Work::Visit(term_id, scale)];

        macro_rules! compound {
            ($id:expr, $sc:expr) => {{
                visits += 1;
                if memo.is_some() {
                    levels.push(core::mem::replace(&mut cur, Level::new()));
                    work.push(Work::Finish($id, $sc.clone()));
                } else {
                    seen.insert($id);
                    if visits > SHARING_VISITS && visits > SHARING_RATIO * seen.len() {
                        seen = FxHashSet::default();
                        memo = Some(FxHashMap::default());
                        work = vec![Work::Visit(term_id, root_scale.clone())];
                        cur = Level::new();
                        continue;
                    }
                }
            }};
        }

        while let Some(item) = work.pop() {
            match item {
                Work::Finish(id, sc) => {
                    let form = core::mem::replace(&mut cur, levels.pop()?);
                    let at = memo.as_mut().map(|memo| {
                        let forms = memo.entry(id).or_default();
                        match forms.iter().position(|(scale, _)| *scale == sc) {
                            Some(at) => {
                                forms[at].1 = form;
                                at
                            }
                            None => {
                                forms.push((sc, form));
                                forms.len() - 1
                            }
                        }
                    });
                    let recorded = at.and_then(|at| {
                        memo.as_ref()
                            .and_then(|memo| memo.get(&id))
                            .map(|forms| &forms[at].1)
                    });
                    if let Some(form) = recorded {
                        cur.add_form(form);
                    }
                }
                Work::Visit(id, sc) => {
                    let term = manager.get(id)?;
                    let is_compound = matches!(
                        term.kind,
                        TermKind::Add(_)
                            | TermKind::Sub(_, _)
                            | TermKind::Neg(_)
                            | TermKind::Mul(_)
                    );
                    let recorded = memo
                        .as_ref()
                        .filter(|_| is_compound)
                        .and_then(|memo| memo.get(&id))
                        .and_then(|forms| forms.iter().find(|(at, _)| *at == sc))
                        .map(|(_, form)| form);
                    if let Some(form) = recorded {
                        cur.add_form(form);
                        continue;
                    }
                    match &term.kind {
                        TermKind::IntConst(n) => {
                            cur.constant += &sc * BigRational::from(n.clone());
                        }
                        TermKind::RealConst(r) => {
                            cur.constant += &sc * exact_real(r);
                        }
                        TermKind::BitVecConst { value, .. } => {
                            cur.constant += &sc * BigRational::from(value.clone());
                        }
                        TermKind::Var(_) => {
                            push(&mut cur, id, sc, memo.is_some());
                        }
                        TermKind::Apply { .. }
                        | TermKind::Select(_, _)
                        | TermKind::DtSelector { .. } => {
                            let sort = term.sort;
                            let is_numeric =
                                sort == manager.sorts.int_sort || sort == manager.sorts.real_sort;
                            if !is_numeric {
                                return None;
                            }
                            push(&mut cur, id, sc, memo.is_some());
                        }
                        TermKind::Mod(_, _) if term.sort == manager.sorts.int_sort => {
                            push(&mut cur, id, sc, memo.is_some());
                        }
                        TermKind::Div(_, _) if term.sort == manager.sorts.int_sort => {
                            push(&mut cur, id, sc, memo.is_some());
                        }
                        TermKind::Ite(_, _, _)
                            if term.sort == manager.sorts.int_sort
                                || term.sort == manager.sorts.real_sort =>
                        {
                            push(&mut cur, id, sc, memo.is_some());
                        }
                        TermKind::Add(args) => {
                            compound!(id, sc);
                            for &arg in args.iter().rev() {
                                work.push(Work::Visit(arg, sc.clone()));
                            }
                        }
                        TermKind::Sub(lhs, rhs) => {
                            let neg_sc = -&sc;
                            compound!(id, sc);
                            work.push(Work::Visit(*rhs, neg_sc));
                            work.push(Work::Visit(*lhs, sc));
                        }
                        TermKind::Neg(inner) => {
                            let neg_sc = -&sc;
                            compound!(id, sc);
                            work.push(Work::Visit(*inner, neg_sc));
                        }
                        TermKind::Mul(args) => {
                            compound!(id, sc);
                            work.push(Work::Mul(Box::new(MulFrame {
                                args: args.iter().copied().collect(),
                                next: 0,
                                const_product: BigRational::one(),
                                non_const_factor: None,
                                scale: sc,
                                parent: core::mem::replace(&mut cur, Level::new()),
                            })));
                        }
                        _ => return None,
                    }
                }
                Work::Mul(mut frame) => {
                    if frame.next > 0 {
                        if cur.terms.is_empty() {
                            frame.const_product *= &cur.constant;
                        } else {
                            if frame.non_const_factor.is_some() {
                                // Genuinely nonlinear (two non-constant
                                // factors by shape – the exact walk has no
                                // abstraction that could fake this).
                                return None;
                            }
                            frame.non_const_factor =
                                Some(core::mem::replace(&mut cur, Level::new()));
                        }
                    }
                    if frame.next < frame.args.len() {
                        let arg = frame.args[frame.next];
                        frame.next += 1;
                        cur = Level::new();
                        work.push(Work::Mul(frame));
                        work.push(Work::Visit(arg, BigRational::one()));
                    } else {
                        let c_exact = &frame.scale * &frame.const_product;
                        cur = frame.parent;
                        match frame.non_const_factor {
                            None => {
                                cur.constant += c_exact;
                            }
                            Some(level) => {
                                for (v, coef) in level.terms {
                                    push(&mut cur, v, &c_exact * &coef, memo.is_some());
                                }
                                cur.constant += c_exact * &level.constant;
                            }
                        }
                    }
                }
            }
        }
        for pair in cur.terms {
            terms.push(pair);
        }
        *constant += &cur.constant;
        Some(())
    }

    /// Exact-coefficient retry for [`Self::parse_arith_comparison`]: both
    /// sides walked with `BigRational` coefficients (wide constants exact,
    /// no abstraction), like terms combined exactly, and the whole row
    /// rescaled into `Rational64` width by a POSITIVE factor
    /// (`scale_exact_row`) – sound because the atom's bound is zero, which
    /// a positive multiple preserves. `None` when the row is genuinely
    /// nonlinear or no representable scale exists (the caller gates).
    pub(crate) fn parse_arith_comparison_exact(
        &self,
        lhs: TermId,
        rhs: TermId,
        constraint_type: ArithConstraintType,
        reason: TermId,
        manager: &TermManager,
    ) -> Option<ParsedArithConstraint> {
        let mut terms: Vec<(TermId, BigRational)> = Vec::new();
        let mut constant = BigRational::zero();
        self.extract_linear_terms_exact(
            lhs,
            BigRational::one(),
            &mut terms,
            &mut constant,
            manager,
        )?;
        self.extract_linear_terms_exact(
            rhs,
            -BigRational::one(),
            &mut terms,
            &mut constant,
            manager,
        )?;
        // Combine like terms exactly.
        let mut combined: Vec<(TermId, BigRational)> = Vec::new();
        for (term, coef) in terms {
            match combined.iter_mut().find(|(t, _)| *t == term) {
                Some(slot) => slot.1 += coef,
                None => combined.push((term, coef)),
            }
        }
        combined.retain(|(_, c)| !c.is_zero());
        // Move the constant to the RHS and scale into width.
        let moved = -constant;
        let (scaled, constant_r) = nixie_theories::arithmetic::scale_exact_row(&combined, &moved)?;
        Some(ParsedArithConstraint {
            terms: scaled.into_iter().collect(),
            constant: constant_r,
            constraint_type,
            reason_term: reason,
            eq_placeholder: false,
        })
    }

    /// z3-style "triangle" axiomatization of arithmetic↔EUF equality sharing.
    ///
    /// For every interned integer arithmetic term `t` and every integer
    /// constant `c` appearing in the formula, add the valid clauses
    ///
    /// ```text
    ///   (t = c)  ⟺  (t ≤ c) ∧ (t ≥ c)
    /// ```
    /// i.e. `(~eq ∨ le)`, `(~eq ∨ ge)`, `(eq ∨ ~le ∨ ~ge)`.
    ///
    /// This complements *model-based* equality merging with *axiom-based*
    /// combination: CDCL decides the equality atoms, the arithmetic solver
    /// **validates** each decision via `check()` (a plain consistency test, no
    /// reason extraction), and EUF merges with the equality atom – which carries
    /// a SAT variable – as the reason.  Soundness is thus structural: only
    /// logically-valid clauses are added, and every merge is justified by an
    /// assigned atom.
    ///
    /// This is what makes the deeply-nested `ite`/`Sum` chains of
    /// `EufLaArithmetic/hard` reduce: once CDCL sets `eq(ite_result, c)=true`
    /// for the value `c` the arithmetic constraints actually force, arith
    /// accepts it, EUF merges `ite_result` with `c`, and congruence closure
    /// collapses the rest of the chain.
    ///
    /// RESTRICTION: only the fresh `ite`-result constants (`__nixie_ite_*`)
    /// introduced by `eliminate_nonbool_ite` are axiomatized.  Targeting exactly
    /// them keeps the added boolean structure tiny so CDCL is not disrupted on
    /// other benchmark families (e.g. WiSA), which would otherwise time out
    /// from the clause blow-up of axiomatizing every arith term.
    pub(crate) fn axiomatize_arith_constant_equalities(&mut self, manager: &mut TermManager) {
        use crate::prelude::FxHashSet;

        // The triangle axiomatization is a *quantifier-free* theory-combination
        // technique: the non-convex LIA⇄EUF gaps it closes (EufLaArithmetic/hard)
        // are all QF_*.  On a quantified goal the fresh eq/le/ge Boolean
        // structure it introduces perturbs MBQI's model-based instantiation
        // (shifting convergence and risking spurious / missed instantiations),
        // so it is scoped out there – quantified combination falls back to the
        // existing model-based path.  This also keeps the axiomatization
        // idempotent across the repeated `check`s of an MBQI search.
        if self.quant.has_quantifiers {
            return;
        }

        let int_sort = manager.sorts.int_sort;

        // The `ite`-result constants the axiomatization is for: those whose
        // *identity* another theory reads – an argument of an uninterpreted
        // application, an array index, a datatype's field. Merging such a term
        // with a constant in EUF is what collapses the chain (`f(ite) = f(c)`);
        // an `ite` result that occurs only inside arithmetic – a summand of a
        // counting sum, `(ite (set.member e s) 1 0)` – has no congruence to
        // collapse, and axiomatizing it against every constant of the formula
        // mints three free atoms per (ite, constant) that the search then
        // decides one by one before any real atom: a nine-set cardinality
        // problem with five elements and six constants carried 810 of them and
        // 86 000 decisions for a `sat` z3 finds in milliseconds (issue #195).
        let mut interface: FxHashSet<TermId> = FxHashSet::default();
        for &assertion in &self.asserted.assertions {
            for st in collect_subterms(assertion, manager) {
                let Some(data) = manager.get(st) else {
                    continue;
                };
                let args: SmallVec<[TermId; 4]> = match &data.kind {
                    TermKind::Apply { args, .. } | TermKind::DtConstructor { args, .. } => {
                        args.clone()
                    }
                    TermKind::Select(_, i) | TermKind::DtSelector { arg: i, .. } => {
                        smallvec::smallvec![*i]
                    }
                    TermKind::Store(_, i, _) => smallvec::smallvec![*i],
                    _ => continue,
                };
                for a in args {
                    if manager.get(a).is_some_and(|t| t.sort == int_sort) {
                        interface.insert(a);
                    }
                }
            }
        }

        // Integer-sorted `ite`-result constants to axiomatize against constants.
        let terms: Vec<TermId> = self
            .ite
            .ite_result_terms
            .iter()
            .copied()
            .filter(|&t| {
                manager.get(t).is_some_and(|tm| tm.sort == int_sort) && interface.contains(&t)
            })
            .collect();
        if terms.is_empty() {
            return;
        }

        // Distinct integer constants appearing in the original assertions.
        // Derived from `assertions` (fixed per scope) rather than
        // `var_to_parsed_arith` (which grows as MBQI / theory-axiom
        // instantiation add atoms across search rounds): a stable source keeps
        // the axiomatization idempotent across repeated `check`s on the same
        // goal.  Walking assertion subterms also reaches constants buried in
        // quantifier bodies, so they are axiomatized from the first `check`.
        let mut const_vals: FxHashSet<i64> = FxHashSet::default();
        for &assertion in &self.asserted.assertions {
            for st in collect_subterms(assertion, manager) {
                if let Some(tm) = manager.get(st) {
                    if let TermKind::IntConst(n) = &tm.kind {
                        if let Some(v) = n.to_i64() {
                            const_vals.insert(v);
                        }
                    }
                }
            }
        }
        if const_vals.is_empty() {
            return;
        }
        let mut consts: Vec<i64> = const_vals.into_iter().collect();
        consts.sort_unstable();

        // Bound the work: skip axiomatization on very large interfaces to
        // avoid clause blow-up (the model-based path still handles them).
        const MAX_PAIRS: usize = 4096;
        if terms.len().saturating_mul(consts.len()) > MAX_PAIRS {
            return;
        }

        for &t in &terms {
            for &c in &consts {
                let pair = (t, c);
                if !self.arith_enc.arith_const_axiom_pairs.insert(pair) {
                    // Already axiomatized this (term, const) pair in a prior
                    // `check` whose clauses are still live.  Clauses emitted
                    // inside a `push` scope are NOT still live after the
                    // matching `pop` – the insert below journals the key so
                    // the pop retracts it and a later `check` re-emits the
                    // axioms (the same scope contract as
                    // `numeric_eq_split_pairs`).
                    continue;
                }
                self.scopes
                    .trail
                    .push(crate::solver::trail::TrailOp::ArithConstAxiomPairAdded { pair });
                let c_term = manager.mk_int(c);
                if c_term == t {
                    self.arith_enc.arith_const_axiom_pairs.remove(&pair);
                    continue;
                }
                let eq_term = manager.mk_eq(t, c_term);
                let le_term = manager.mk_le(t, c_term);
                let ge_term = manager.mk_ge(t, c_term);
                let eq_lit = self.encode(eq_term, manager);
                let le_lit = self.encode(le_term, manager);
                let ge_lit = self.encode(ge_term, manager);
                // (t = c) -> (t <= c)
                self.sat.add_clause([eq_lit.negate(), le_lit]);
                // (t = c) -> (t >= c)
                self.sat.add_clause([eq_lit.negate(), ge_lit]);
                // (t <= c) ∧ (t >= c) -> (t = c)
                self.sat
                    .add_clause([eq_lit, le_lit.negate(), ge_lit.negate()]);
                // Record the pair so a later `check` does not re-emit these
                // clauses, and a retracting `pop` drops the mark so they are
                // re-axiomatized when needed again.
                self.scopes.trail.push(TrailOp::ArithConstAxiomAdded {
                    term: t,
                    const_val: c,
                });
                // No phase bias on `eq`: the z3-style theory propagation in
                // `final_check` deterministically forces the correct `le`/`ge`
                // (and thus `eq`) once arithmetic fixes the ite-result to a
                // constant.  Biasing `eq` toward `true` would instead make CDCL
                // wastefully try `eq=true` for the *wrong* constants first
                // (arith conflict → backtrack) before the propagation fires.
                let _ = eq_lit;
            }
        }
    }

    /// Whether both sides of an equality are linear arithmetic terms
    /// (`extract_linear_terms` classifies; an application, a read or a
    /// variable is an atom).  The two strict clauses of an asserted equality
    /// are emitted for these only; see [`Self::ensure_numeric_equality_splits`].
    fn linear_sides(&self, a: TermId, b: TermId, manager: &TermManager) -> bool {
        let mut of = false;
        [a, b].iter().all(|&t| {
            self.extract_linear_terms(
                t,
                Rational64::one(),
                &mut smallvec::SmallVec::new(),
                &mut num_rational::BigRational::zero(),
                manager,
                &mut of,
            )
            .is_some()
        })
    }

    /// Under the `NIXIE_EQ2INEQ` knob and a declared `QF_IDL`, every pair
    /// takes its two bounds in place of the trichotomy: `(a = b) ↔ (a ≤ b ∧
    /// a ≥ b)` over the two comparison atoms and no strict one (see
    /// [`Self::add_arith_eq_bounds_clause`]).
    pub(crate) fn ensure_numeric_equality_splits(&mut self, manager: &mut TermManager) {
        let int_sort = manager.sorts.int_sort;
        let real_sort = manager.sorts.real_sort;
        let eq_bounds = self.equality_takes_bounds();
        let defer = self.defer_passive_eq_splits();
        // Collect the assertion spine first (avoids holding &self.asserted.assertions
        // across the &mut self clause emission below).
        let assertions: Vec<TermId> = self.asserted.assertions.clone();
        // The arithmetic terms of the whole goal.  At assert time the set
        // grew one assertion at a time, so a side passive when its equality
        // was asserted may be active by now; rebuilt here from everything.
        if defer {
            self.distinct.active_numeric_terms.clear();
            for &a in &assertions {
                self.note_active_numeric_terms(a, manager);
            }
        }
        // The equalities the goal asserts on its own – an assertion that is
        // the equality, nothing above it – take the two strict clauses (see
        // `add_arith_trichotomy_clause`): the unit facts a front end writes
        // for a frame condition, a function point or an array read pinned to
        // its index.  An equality elsewhere in a formula keeps the
        // trichotomy alone.
        let lone_equalities: FxHashSet<TermId> = assertions
            .iter()
            .copied()
            .filter(|&a| {
                manager
                    .get(a)
                    .is_some_and(|t| matches!(t.kind, TermKind::Eq(..)))
            })
            .collect();
        for &assertion in &assertions {
            for st in collect_subterms(assertion, manager) {
                let Some(t) = manager.get(st) else { continue };
                // A negation needs the trichotomy alone: the equality is
                // false there and the strict atoms are the search's to decide.
                let strict = lone_equalities.contains(&st);
                let (a, b) = match &t.kind {
                    TermKind::Not(inner) => {
                        let Some(it) = manager.get(*inner) else {
                            continue;
                        };
                        match &it.kind {
                            TermKind::Eq(a, b) => (*a, *b),
                            _ => continue,
                        }
                    }
                    TermKind::Eq(a, b) => (*a, *b),
                    _ => continue,
                };
                let na = manager
                    .get(a)
                    .is_some_and(|t| t.sort == int_sort || t.sort == real_sort);
                let nb = manager
                    .get(b)
                    .is_some_and(|t| t.sort == int_sort || t.sort == real_sort);
                if !na || !nb {
                    continue;
                }
                // A definitional equality needs no trichotomy: an `ite`-result
                // variable is its condition's, and a purification proxy is
                // the term it stands for. Their two strict atoms are free
                // decisions the search pays for in every branch – the
                // counting sums of a six-disjunct set transition carry 636
                // of them, and 300 000 of its 490 000 decisions went to
                // them (issue #195). The trichotomy stays with every
                // equality the goal asks about.
                // ...literal branches: `(ite c 1 0)`, a counting sum's
                // summand. Its result is one of two constants whichever way
                // `c` goes, so a false `(= 1 v)` says `v = 0` through the
                // definition and needs no ordering of its own; an `ite`
                // over non-literal branches keeps its trichotomy (three
                // QF_ANIA cells of the differential sample went `unknown`
                // without it).
                let literal_ite = |t: TermId| {
                    self.ite.ite_defs.get(&t).is_some_and(|&(c, x, y)| {
                        let _ = c;
                        [x, y].iter().all(|&b| {
                            matches!(manager.get(b).map(|d| &d.kind), Some(TermKind::IntConst(_)))
                        })
                    })
                };
                if literal_ite(a) || literal_ite(b) {
                    continue;
                }
                let pair = if a < b { (a, b) } else { (b, a) };
                // A passive side: no clause until a final check or a model
                // shows the split is wanted (`defer_numeric_eq_splits`).
                if defer && self.numeric_eq_pair_is_deferrable(a, b, manager) {
                    self.defer_numeric_eq_split(pair);
                    continue;
                }
                // Dedup across `check`s (the trichotomy clause persists in
                // the SAT core, which only backtracks to root), journaled so
                // a `pop` that retracts the clause re-arms the pair.
                if self.memo_numeric_eq_split(pair) {
                    let strict = strict && self.linear_sides(a, b, manager);
                    self.add_arith_eq_split(a, b, manager, strict, eq_bounds);
                }
            }
        }
        // A pair deferred at assert time whose sides are both active now
        // takes its clause here, as it always did.
        if defer {
            let mut pairs: Vec<(TermId, TermId)> = self
                .distinct
                .deferred_numeric_eq_splits
                .iter()
                .copied()
                .collect();
            pairs.sort_unstable();
            for pair @ (a, b) in pairs {
                if !self.numeric_eq_pair_is_deferrable(a, b, manager)
                    && self.memo_numeric_eq_split(pair)
                {
                    self.add_arith_eq_split(a, b, manager, false, eq_bounds);
                }
            }
        }
    }

    /// Whether this goal defers the strict split of a numeric equality with
    /// a passive side: a declared QF_UFIDL by default, a declared QF_UFLIA
    /// under its own knob (the logics where the general path always runs, so
    /// the final check that proposes a deferred split exists; the pure
    /// difference-logic route is never taken under either).  See
    /// [`DistinctState::deferred_numeric_eq_splits`].
    fn defer_passive_eq_splits(&self) -> bool {
        match self.asserted.logic.as_deref() {
            Some("QF_UFIDL") => self.config.knobs.eq_defer_split,
            Some("QF_UFLIA") => {
                self.config.knobs.eq_defer_split && self.config.knobs.eq_defer_split_uflia
            }
            _ => false,
        }
    }

    /// Mark every term of `term` that takes part in arithmetic: an operand
    /// of `+ − * div mod neg` or of a comparison, and the result of such an
    /// operator.  `collect_subterms` walks through `let`.  No-op when the
    /// goal defers nothing.
    pub(crate) fn note_active_numeric_terms(&mut self, term: TermId, manager: &TermManager) {
        if !self.defer_passive_eq_splits() {
            return;
        }
        let (int_sort, real_sort) = (manager.sorts.int_sort, manager.sorts.real_sort);
        for st in collect_subterms(term, manager) {
            let Some(t) = manager.get(st) else { continue };
            let numeric = t.sort == int_sort || t.sort == real_sort;
            // An `ite` over numeric branches, and the variable the encoder
            // mints for its result, are arithmetic in everything but kind:
            // their value is a branch's, and an equality between two of them
            // is one the search needs ordered from the start (pete2/c7b_i,
            // 2.9 s with their trichotomies, 45 s without).
            if matches!(t.kind, TermKind::Ite(..)) && numeric {
                self.distinct.active_numeric_terms.insert(st);
            }
            if self.ite.ite_defs.contains_key(&st) {
                self.distinct.active_numeric_terms.insert(st);
            }
            // An argument of an uninterpreted function takes part in
            // congruence, which the arrangement of the arguments drives: the
            // search orders its equalities from the start, as it always did
            // (pete, uclid).
            if let TermKind::Apply { args, .. } = &t.kind {
                self.distinct
                    .active_numeric_terms
                    .extend(args.iter().copied().filter(|&x| {
                        manager
                            .get(x)
                            .is_some_and(|n| n.sort == int_sort || n.sort == real_sort)
                    }));
            }
            let operands: Vec<TermId> = match &t.kind {
                TermKind::Neg(a) => vec![*a],
                TermKind::Add(args) | TermKind::Mul(args) => args.iter().copied().collect(),
                TermKind::Sub(a, b)
                | TermKind::Div(a, b)
                | TermKind::Mod(a, b)
                | TermKind::Lt(a, b)
                | TermKind::Le(a, b)
                | TermKind::Gt(a, b)
                | TermKind::Ge(a, b) => vec![*a, *b],
                _ => continue,
            };
            self.distinct.active_numeric_terms.insert(st);
            self.distinct.active_numeric_terms.extend(operands);
        }
    }

    /// The assertion's own disequality walk (`add_arith_diseq_split`): its
    /// arithmetic terms are marked first, then the walk may defer the split
    /// of a pair with a passive side.  The only deferring site; every other
    /// caller of the walk – an MBQI instance, an assumption – emits at once.
    pub(crate) fn add_assertion_diseq_splits(&mut self, term: TermId, manager: &mut TermManager) {
        self.note_active_numeric_terms(term, manager);
        let saved = self.distinct.deferring_passive_eq_splits;
        self.distinct.deferring_passive_eq_splits = self.defer_passive_eq_splits();
        self.add_arith_diseq_split(term, manager);
        self.distinct.deferring_passive_eq_splits = saved;
    }

    /// Whether the equality `a = b` defers its strict split: both sides
    /// numeric, each a variable or an application or an arithmetic compound,
    /// and a side that is a variable or an application under no arithmetic
    /// operator or comparison.  A numeral, an `ite` or a read on either side
    /// keeps the clause at once – `(= t c)` is the shape every front end
    /// writes for a bound, an `ite` result is a definition of its own, and
    /// the arrays wait for this rule to be measured on them.
    fn numeric_eq_pair_is_deferrable(&self, a: TermId, b: TermId, manager: &TermManager) -> bool {
        let numeric = |t: TermId| {
            manager.get(t).is_some_and(|n| {
                n.sort == manager.sorts.int_sort || n.sort == manager.sorts.real_sort
            })
        };
        if !numeric(a) || !numeric(b) {
            return false;
        }
        let atom = |t: TermId| {
            manager
                .get(t)
                .is_some_and(|n| matches!(n.kind, TermKind::Var(_) | TermKind::Apply { .. }))
        };
        let compound = |t: TermId| {
            manager.get(t).is_some_and(|n| {
                matches!(
                    n.kind,
                    TermKind::Neg(_)
                        | TermKind::Add(_)
                        | TermKind::Sub(_, _)
                        | TermKind::Mul(_)
                        | TermKind::Div(_, _)
                        | TermKind::Mod(_, _)
                )
            })
        };
        if !((atom(a) && atom(b)) || (atom(a) && compound(b)) || (compound(a) && atom(b))) {
            return false;
        }
        let passive = |t: TermId| atom(t) && !self.distinct.active_numeric_terms.contains(&t);
        passive(a) || passive(b)
    }

    /// Defer the strict split of `pair`: remembered until the clause is
    /// emitted by any path, and journaled so a `pop` re-arms the pair.
    pub(super) fn defer_numeric_eq_split(&mut self, pair: (TermId, TermId)) {
        if self.distinct.numeric_eq_split_pairs.contains(&pair) {
            return;
        }
        if self.distinct.deferred_numeric_eq_splits.insert(pair) {
            self.scopes
                .trail
                .push(crate::solver::trail::TrailOp::NumericEqSplitPairDeferred { pair });
        }
    }

    /// Dedup across `check`s: the trichotomy clause persists in the SAT core
    /// (it only backtracks to root, never removes base clauses), so
    /// re-emitting the same pair every `check` accumulated duplicates
    /// forever (scope_rebase).  Returns false for a pair seen this call or a
    /// prior one.  The clause is emitted into the CURRENT SAT scope, so a
    /// later `pop` retracts it; the memo entry is journaled so the same pop
    /// retracts the dedup key and the next `check` re-emits the clause (the
    /// memo's "persists forever" assumption only holds within one scope).  A
    /// deferred pair is deferred no longer once its clause exists.
    pub(in crate::solver) fn memo_numeric_eq_split(&mut self, pair: (TermId, TermId)) -> bool {
        if !self.distinct.numeric_eq_split_pairs.insert(pair) {
            return false;
        }
        self.scopes
            .trail
            .push(crate::solver::trail::TrailOp::NumericEqSplitPairAdded { pair });
        self.distinct.deferred_numeric_eq_splits.remove(&pair);
        true
    }

    /// Whether this goal's numeric equalities take their bounds in place of
    /// a trichotomy: the `NIXIE_EQ2INEQ` knob under a declared `QF_IDL`, the
    /// logic Z3's `setup_QF_IDL` sets `arith.eq2ineq` for.  Read wherever a
    /// split is emitted, so an assertion and a check of the same goal agree.
    fn equality_takes_bounds(&self) -> bool {
        self.config.knobs.eq_bounds && self.asserted.logic.as_deref() == Some("QF_IDL")
    }

    /// The split clause of one equality: its two bounds, or the trichotomy.
    fn add_arith_eq_split(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        manager: &mut TermManager,
        strict: bool,
        bounds: bool,
    ) {
        if self.distinct.deferring_passive_eq_splits
            && self.numeric_eq_pair_is_deferrable(lhs, rhs, manager)
        {
            self.defer_numeric_eq_split(if lhs < rhs { (lhs, rhs) } else { (rhs, lhs) });
            return;
        }
        if bounds {
            self.add_arith_eq_bounds_clause(lhs, rhs, manager);
        } else {
            self.add_arith_trichotomy_clause(lhs, rhs, manager, strict);
        }
    }

    /// Define a numeric equality by its two bounds, `(a = b) ↔ (a ≤ b ∧
    /// a ≥ b)`, with no strict atom minted: Z3's `arith.eq2ineq`, which its
    /// `setup_QF_IDL` sets for the declared logic.  Here it is a knob's arm
    /// ([`SolverKnobs::eq_bounds`]).
    ///
    /// A trichotomy gives the search three atoms per equality, two of them
    /// strict ones it decides freely; here a forced disequality is one of two
    /// bounds left to falsify, and the arithmetic sees a non-strict atom on
    /// each side.  Valid for every totally ordered sort, so the gate is not a
    /// soundness assumption; under every other logic the trichotomy stays,
    /// since a combination reads an equality's own row.
    fn add_arith_eq_bounds_clause(&mut self, lhs: TermId, rhs: TermId, manager: &mut TermManager) {
        let eq_term = manager.mk_eq(lhs, rhs);
        if manager
            .get(eq_term)
            .is_some_and(|t| matches!(t.kind, TermKind::True | TermKind::False))
        {
            return;
        }
        let le_term = manager.mk_le(lhs, rhs);
        let ge_term = manager.mk_ge(lhs, rhs);
        let eq_lit = self.encode(eq_term, manager);
        let le_lit = self.encode(le_term, manager);
        let ge_lit = self.encode(ge_term, manager);
        self.sat.add_clause([eq_lit.negate(), le_lit]);
        self.sat.add_clause([eq_lit.negate(), ge_lit]);
        self.sat
            .add_clause([eq_lit, le_lit.negate(), ge_lit.negate()]);
    }

    /// Bring [`Solver::entailed_int_consts`] up to date with the assertion
    /// stack: for every term some **top-level** assertion pins to an integer
    /// literal, record the value every model must give it.
    ///
    /// Each assertion's top-level `And` spine is walked, because a conjunct of
    /// an unconditionally asserted conjunction is itself unconditionally
    /// asserted.  Nothing below a disjunction, negation, implication or
    /// quantifier is collected – those equalities are conditional and would not
    /// hold in every model, so using one as a quantifier bound could expand
    /// over the wrong interval.
    ///
    /// Only the assertions added since the last call are folded in, and `pop`
    /// resets both the map and the watermark (see [`Solver::pop`]), so the map
    /// is always exactly "consequences of the live assertion set" and the total
    /// scanning cost stays linear in the number of assertions.
    ///
    /// This is what lets `(assert (= n 5))` make `(< i n)` a *concrete* bound
    /// for [`Solver::finite_expand_assertion`]; without it a symbolic bound
    /// would leave the quantifier unexpanded.
    pub(crate) fn refresh_entailed_int_constants(&mut self, manager: &TermManager) {
        if self.arith_enc.entailed_int_consts_upto >= self.asserted.assertions.len() {
            return;
        }
        let mut entailed = core::mem::take(&mut self.arith_enc.entailed_int_consts);
        let int_sort = manager.sorts.int_sort;
        let mut stack: Vec<TermId> = Vec::new();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();

        for &assertion in &self.asserted.assertions[self.arith_enc.entailed_int_consts_upto..] {
            stack.push(assertion);
            while let Some(current) = stack.pop() {
                if !visited.insert(current) {
                    continue;
                }
                let Some(kind) = manager.get(current).map(|t| t.kind.clone()) else {
                    continue;
                };
                match kind {
                    TermKind::And(args) => stack.extend(args.iter().copied()),
                    TermKind::Eq(lhs, rhs) => {
                        let pinned = match (
                            manager.get(lhs).map(|t| t.kind.clone()),
                            manager.get(rhs).map(|t| t.kind.clone()),
                        ) {
                            (Some(TermKind::IntConst(value)), _) => Some((rhs, value)),
                            (_, Some(TermKind::IntConst(value))) => Some((lhs, value)),
                            _ => None,
                        };
                        if let Some((symbol, value)) = pinned
                            && manager.get(symbol).is_some_and(|t| t.sort == int_sort)
                        {
                            entailed.entry(symbol).or_insert(value);
                        }
                    }
                    _ => {}
                }
            }
        }
        self.arith_enc.entailed_int_consts = entailed;
        self.arith_enc.entailed_int_consts_upto = self.asserted.assertions.len();
    }

    /// Emit the trichotomy clause for every numeric equality atom encoded
    /// since the last drain.
    pub(crate) fn drain_numeric_eq_splits(&mut self, manager: &mut TermManager) {
        nixie_core::stack_guard!();
        if self.distinct.draining_numeric_eq_splits {
            return;
        }
        self.distinct.draining_numeric_eq_splits = true;
        while let Some((a, b)) = self.distinct.pending_numeric_eq_splits.pop() {
            self.emit_collision_trichotomy(a, b, manager);
        }
        self.distinct.draining_numeric_eq_splits = false;
    }

    /// Purify numeric (Int/Real) arguments of uninterpreted-function
    /// applications into fresh shared variables, mirroring
    /// [`Self::abstract_compound_bool_args`].
    ///
    /// `track_theory_vars` deliberately does not intern UF-application
    /// arguments, so a constant or arithmetic-compound argument such as
    /// `f(3)` or `f(fmt1 + 1)` is never an arithmetic interface term: an
    /// arithmetic-derived equality like `y = 3` (from `y = x+1, x = 2`) cannot
    /// propagate to EUF, and the congruence `f(y) = f(3)` never fires – the
    /// root cause of the QF_UFLIA / QF_UFIDL false-SAT.  Replacing `f(arg)`
    /// with `f(v)` plus the defining equality `v = arg` makes `v` a shared
    /// term (UF argument + arithmetic variable via the equality), so the
    /// Nelson-Oppen / model-based combination propagates `v = k` and EUF
    /// congruence closes.  This is the standard Nelson-Oppen purification step
    /// (cvc5's tight interface).
    ///
    /// Kinds already interned as shared arith terms by `track_theory_vars`
    /// (Var, Apply, Select, Ite, Div, Mod, DtSelector) are left in place; only
    /// constants and arithmetic compounds are abstracted. The substitution
    /// itself is shielded for bag element positions – see
    /// [`substitute_keeping_bag_elements`].
    pub(crate) fn purify_numeric_uf_args(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> TermId {
        use crate::prelude::FxHashMap;
        use nixie_core::ast::collect_subterms;
        let int_sort = manager.sorts.int_sort;
        let real_sort = manager.sorts.real_sort;
        // Collect numeric constants that appear as a `Mul` factor: proxying one
        // of these would (via the global `substitute`) rewrite the coefficient
        // too, manufacturing spurious nonlinearity.  See the arg-scan note.
        let mut coefficient_consts: FxHashSet<TermId> = FxHashSet::default();
        for st in collect_subterms(term, manager) {
            let Some(t) = manager.get(st) else { continue };
            if let TermKind::Mul(args) = &t.kind {
                for &a in args {
                    if let Some(at) = manager.get(a) {
                        if matches!(at.kind, TermKind::IntConst(_) | TermKind::RealConst(_)) {
                            coefficient_consts.insert(a);
                        }
                    }
                }
            }
        }
        let mut to_abstract: Vec<TermId> = Vec::new();
        for st in collect_subterms(term, manager) {
            let Some(t) = manager.get(st) else { continue };
            // Soundness: a fresh proxy variable is necessarily *free*, so it
            // cannot replace a subterm under a true quantifier (`forall`/
            // `exists`) -- it would escape the quantifier's scope and turn a
            // satisfiable quantified formula unsatisfiable (observed on
            // UFLIA/division_property).  `let`/`match` are transparent local
            // bindings whose bound variables are already `Var`s (hence already
            // shared, not abstracted), and their compound arguments reference
            // only free declared variables, so purifying under them is sound;
            // guarding them too would skip the QF_UFLIA `let`-heavy Wisa cases
            // that most need purification.
            if matches!(t.kind, TermKind::Forall { .. } | TermKind::Exists { .. }) {
                return term;
            }
            // ARRAY INDICES: `select`/`store` index arguments are shared
            // between the array theory (which reads them through congruence)
            // and arithmetic (which is the only thing that can *entail* two
            // of them equal).  A CONSTANT index is the blind spot: it never
            // becomes an arithmetic interface term, so `nelson_oppen_combine`'s
            // model-equal probe cannot pair it with an equal-valued variable
            // index, the congruence `select(A, n) = select(A, 1)` is never
            // derived from the entailed `n = 1`, and a refutable input answers
            // `sat`.  This is the `pr30#3` class, one theory over.
            //
            // The index is PINNED, not purified: the array theory matches
            // store and select indices by `TermId` (`direct_store_map`,
            // `row_same_guard`), so substituting a proxy would silently
            // change which writes a read is judged to alias.  The pin is a
            // tautological row (`c = c`) that constrains nothing and only
            // makes the constant visible as an interface term.
            if let TermKind::Select(_, index) | TermKind::Store(_, index, _) = &t.kind {
                let idx = *index;
                if let Some(it) = manager.get(idx)
                    && (it.sort == int_sort || it.sort == real_sort)
                    && matches!(it.kind, TermKind::IntConst(_) | TermKind::RealConst(_))
                {
                    self.pin_interface_const(idx, manager);
                }
            }
            if let TermKind::Apply { func, args } = &t.kind {
                // Per-function gate: never purify the numeric arguments of a
                // function that appears in a quantifier – its ground pins must
                // reach MBQI/model-certification as clean `Eq`. An unrelated
                // quantifier over another function does not suppress this one.
                if self.quant.quantifier_uf_funcs.contains(func) {
                    // Root fix for this gate's blind spot (pr30#3 class): the
                    // function stays un-purified, so its CONSTANT numeric
                    // arguments never become arithmetic interface terms – no
                    // interface-equality mechanism can pair `3` with an
                    // equal-valued shared `y`, the congruence `f(y) = f(3)`
                    // (from the entailed `y = 3`) is never derived, and a
                    // refutable input answers `sat` (pr30 regression;
                    // previously masked by the removed exit-gate backstop).
                    // Pin each constant into arithmetic as an interface term
                    // fixed to its literal value: the sound model-equal probe
                    // in `nelson_oppen_combine` can then pair them,
                    // `entailed_equal_reason` re-verifies the equality with
                    // two feasibility checks, and congruence closes the case
                    // at the root.  Compound numeric args stay unpinned in
                    // this slice (an unpinned intern would float at an
                    // arbitrary value and only misdirect candidates); a
                    // numeral proxied elsewhere covers this function too via
                    // the global substitution.
                    for &arg in args {
                        self.pin_interface_const(arg, manager);
                    }
                    continue;
                }
                for &arg in args {
                    let Some(at) = manager.get(arg) else { continue };
                    let numeric = at.sort == int_sort || at.sort == real_sort;
                    let already_shared = matches!(
                        at.kind,
                        TermKind::Var(_)
                            | TermKind::Apply { .. }
                            | TermKind::Select(_, _)
                            | TermKind::Ite(_, _, _)
                            | TermKind::Div(_, _)
                            | TermKind::Mod(_, _)
                            | TermKind::DtSelector { .. }
                    );
                    // A constant that also appears as a `Mul` coefficient
                    // elsewhere in the term must NOT be proxied: the global
                    // `substitute` below would rewrite that coefficient too,
                    // turning a linear `(* 4 x)` into the nonlinear
                    // `(* proxy x)` and tripping the `arith_atoms_need_theory`
                    // honesty gate.  Such a constant is the same `TermId` in
                    // both roles (the interner dedups literals), so it cannot
                    // be substituted in only one position via the global map.
                    let is_const =
                        matches!(at.kind, TermKind::IntConst(_) | TermKind::RealConst(_));
                    if numeric
                        && !already_shared
                        && !(is_const && coefficient_consts.contains(&arg))
                    {
                        to_abstract.push(arg);
                    }
                }
            }
        }
        if to_abstract.is_empty() {
            return term;
        }
        let mut map: FxHashMap<TermId, TermId> = FxHashMap::default();
        for arg in to_abstract {
            if map.contains_key(&arg) {
                continue;
            }
            let Some(at) = manager.get(arg) else { continue };
            let v = manager.mk_var(
                &nixie_core::reserved::reserved_name("numarg", &arg.0.to_string()),
                at.sort,
            );
            map.insert(arg, v);
        }
        let mut side: Vec<TermId> = Vec::with_capacity(map.len());
        for (arg, v) in &map {
            side.push(manager.mk_eq(*v, *arg));
        }
        let rewritten = substitute_keeping_bag_elements(term, &map, manager);
        // Record the arg->proxy map so `(get-value ((f 3)))` can resolve the
        // original application to its purified twin's model value (pr30).
        self.quant.numarg_proxies.extend(map);
        let mut parts = side;
        parts.insert(0, rewritten);
        manager.mk_and(parts)
    }

    /// Pin a numeric constant into arithmetic as an interface term fixed to
    /// its literal value, so theory combination can pair it with an
    /// equal-valued shared term.
    ///
    /// Called from [`Self::purify_numeric_uf_args`] for the two kinds of
    /// constant that need it – arguments of an un-purified (quantified)
    /// function, and `select`/`store` indices. See
    /// [`Solver::interface_const_pins`] for why each one would otherwise be
    /// invisible, and the comments at those call sites for the false-`sat`
    /// each closes.
    ///
    /// SOUND: the asserted row is a tautology (`c = c`), so its bound can
    /// never be violated and the pin constrains nothing.  The reason tag
    /// names no literal; it is recorded as an EMPTY `DerivedReasons`
    /// explanation (an equality that holds structurally and rests on no
    /// assertion), so a feasibility certificate citing the pin contributes
    /// nothing to the conflict clause instead of losing justification – the
    /// failure mode `terms_to_conflict_clause` case (3) exists for.  The row
    /// is idempotent (`is_interned` guard) and survives user `push`/`pop` in
    /// lockstep with the scope it was asserted at (re-encode re-pins).
    /// Constants that do not fit `Rational64` are skipped: the pre-fix gap
    /// remains for them (missed pairing only, never a wrong answer).
    pub(crate) fn pin_interface_const(&mut self, arg: TermId, manager: &TermManager) {
        if !self.arith_enc.interface_const_pins.contains_key(&arg)
            && let Some(value) = self.interface_constant_value(arg, manager)
        {
            self.arith_enc.interface_const_pins.insert(arg, value);
        }
    }

    /// Exact closed constant recognized by the existing interface purifier.
    /// Reading this value neither adds arithmetic variables nor changes search.
    pub(crate) fn interface_constant_value(
        &self,
        arg: TermId,
        manager: &TermManager,
    ) -> Option<Rational64> {
        // CLOSED-FORM evaluation, three layers:
        //
        // 1. Int `div`/`mod` of closed constants – Euclidean per SMT-LIB
        //    (the same semantics `arith_axioms` axiomatises as
        //    `m = q·n + r ∧ 0 ≤ r < |n|`; Rust's `div_euclid`/`rem_euclid`
        //    match it exactly, checked for overflow).  A ZERO divisor is
        //    uninterpreted per SMT-LIB – any value is admissible – so the
        //    pin must skip it: pinning a value would fabricate a semantics
        //    the logic does not define.
        // 2. the atom parser's linear extractor, for any numeric argument
        //    that folds to a variable-free linear form – literals (`3`,
        //    `4.0`), negated literals (`(- 4)`, not constant-folded by the
        //    parser), and compound constants (`(- 8 2)`, `(+ 1 (* 2 3))`).
        //    Variable-bearing compounds are skipped by the empty-`terms`
        //    test.  (In the extractor `div`/`mod`/`ite` are opaque terms,
        //    hence layer 1 running first.)
        // 3. Real `div` of closed rational constants – exact rational
        //    division; zero divisor skipped as uninterpreted, same as 1.
        //
        // Anything else (symbolic operands, `ite`, out-of-`i64` magnitudes,
        // overflow while folding) stays unpinned: missed pairing only, never
        // a wrong value.
        let node = manager.get(arg)?;
        let int_sort = manager.sorts.int_sort;
        let real_sort = manager.sorts.real_sort;
        let value = match &node.kind {
            TermKind::Div(m, n) if node.sort == int_sort => {
                let (m, n) = match (
                    super::super::arith_axioms::int_constant(*m, manager),
                    super::super::arith_axioms::int_constant(*n, manager),
                ) {
                    (Some(m), Some(n)) => (m, n),
                    _ => return None,
                };
                if n == 0 {
                    return None; // uninterpreted per SMT-LIB: no value to pin
                }
                let r = m.checked_rem_euclid(n)?;
                let q = m.checked_sub(r)?.checked_div(n)?;
                num_rational::Rational64::from_integer(q)
            }
            TermKind::Mod(m, n) if node.sort == int_sort => {
                let (m, n) = match (
                    super::super::arith_axioms::int_constant(*m, manager),
                    super::super::arith_axioms::int_constant(*n, manager),
                ) {
                    (Some(m), Some(n)) => (m, n),
                    _ => return None,
                };
                if n == 0 {
                    return None;
                }
                num_rational::Rational64::from_integer(m.checked_rem_euclid(n)?)
            }
            TermKind::Div(m, n) if node.sort == real_sort => {
                let mut mterms: smallvec::SmallVec<[(TermId, Rational64); 4]> =
                    smallvec::SmallVec::new();
                let mut nterms: smallvec::SmallVec<[(TermId, Rational64); 4]> =
                    smallvec::SmallVec::new();
                let (mut mc, mut nc) = (BigRational::zero(), BigRational::zero());
                let mut of = false;
                if self
                    .extract_linear_terms(
                        *m,
                        Rational64::one(),
                        &mut mterms,
                        &mut mc,
                        manager,
                        &mut of,
                    )
                    .is_none()
                    || !mterms.is_empty()
                    || self
                        .extract_linear_terms(
                            *n,
                            Rational64::one(),
                            &mut nterms,
                            &mut nc,
                            manager,
                            &mut of,
                        )
                        .is_none()
                    || !nterms.is_empty()
                {
                    return None;
                }
                if nc.is_zero() {
                    return None; // uninterpreted per SMT-LIB
                }
                // The pin value must be `Rational64`-representable.
                narrow_rational64(&(mc / nc))?
            }
            _ => {
                let mut terms: smallvec::SmallVec<[(TermId, Rational64); 4]> =
                    smallvec::SmallVec::new();
                let mut constant = BigRational::zero();
                let mut of = false;
                if self
                    .extract_linear_terms(
                        arg,
                        Rational64::one(),
                        &mut terms,
                        &mut constant,
                        manager,
                        &mut of,
                    )
                    .is_none()
                    || !terms.is_empty()
                {
                    return None;
                }
                // A pin value must fit the `Rational64` the model stores;
                // an exact-but-wide value simply has no pin to record.
                narrow_rational64(&constant)?
            }
        };
        Some(value)
    }

    /// Add the arithmetic trichotomy clause `(a = b) OR (a < b) OR (a > b)` for
    /// an Int/Real operand pair, so that a disequality forced by the Boolean
    /// structure reaches the `ArithSolver` as a strict ordering constraint.
    ///
    /// No-op for non-numeric operands (EUF/BV disequalities are handled by their
    /// own theory).  The clause is valid for every total order, hence safe to
    /// add unconditionally; the three literals reuse the atoms `encode` already
    /// created, so nothing new is asserted about the problem.
    pub(crate) fn add_arith_trichotomy_clause(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        manager: &mut TermManager,
        strict: bool,
    ) {
        nixie_core::stack_guard!();
        let is_numeric = manager
            .get(lhs)
            .is_some_and(|t| t.sort == manager.sorts.int_sort || t.sort == manager.sorts.real_sort);
        if !is_numeric {
            return;
        }
        let eq_term = manager.mk_eq(lhs, rhs);
        // `mk_eq` folds a syntactically identical pair to `true`; the clause is
        // then trivially satisfied and carries no information.
        if manager
            .get(eq_term)
            .is_some_and(|t| matches!(t.kind, TermKind::True | TermKind::False))
        {
            return;
        }
        let lt_term = manager.mk_lt(lhs, rhs);
        let gt_term = manager.mk_gt(lhs, rhs);
        let eq_lit = self.encode(eq_term, manager);
        let lt_lit = self.encode(lt_term, manager);
        let gt_lit = self.encode(gt_term, manager);
        self.sat.note_trichotomy(eq_lit, [lt_lit, gt_lit]);
        self.sat.add_clause([eq_lit, lt_lit, gt_lit]);
        // The other two tautologies of a total order: an equality excludes
        // both strict comparisons.  With the trichotomy clause alone, an
        // equality the assertions fix leaves `a < b` and `a > b` as free
        // atoms the SAT core decides and the arithmetic solver refutes one
        // conflict at a time – 320 unit facts `(= x_i i)` cost 154,399
        // decisions against 0 for the same facts written `<=`/`>=` (issue
        // #71); a function point `(= (f 3) 4)` and an array read pinned to
        // its index are the shapes a front end writes most.  Both clauses are
        // valid for every totally ordered sort, so a true equality fixes the
        // two strict atoms by unit propagation, at whatever level it is fixed.
        //
        // Emitted for an equality the goal asserts on its own, between
        // linear terms, only (`ensure_numeric_equality_splits` decides; the
        // pairwise enumerations of `distinct`, the care graph, the
        // instantiation-time disequality splits and every equality nested in
        // a larger formula pass `false`).  For a pair the solver minted
        // itself the clauses are equally valid and were measured to move the
        // search onto trajectories that cost more: `distinct` over 250 LIA
        // variables 1.3 G → 2.0 G (the chain arrangement reached with 718
        // decisions instead of 4 147, each on a tableau the early equalities
        // had filled in) and a 320-constructor enumeration with a shared
        // variable 18.7 G → 39.7 G through the three `dtsize` pairs.  Over
        // the equalities nested in the assertions too they measured both
        // ways: three `unknown` goals became `sat`, against a relation join
        // and a QF_ANIA goal going `sat` → `unknown` and seven corpus cells
        // at 1.25–1.46×; the record is in the study of the pass.
        if strict {
            self.sat.add_clause([eq_lit.negate(), lt_lit.negate()]);
            self.sat.add_clause([eq_lit.negate(), gt_lit.negate()]);
        }

        // A clique of asserted disequalities between otherwise-free integer
        // variables (the `*_ai_*` SMT-LIB array families) leaves CDCL with one
        // `<`/`>` choice per edge.  Independent default phases describe an
        // arbitrary tournament, which usually contains many directed cycles;
        // the arithmetic solver then has to reject those cycles one conflict
        // at a time.  Prefer the single acyclic orientation induced by the
        // interned term order instead.  This is only a phase hint -- both
        // literals remain in the valid trichotomy clause -- so constraints
        // requiring the opposite order can still flip either atom normally.
        //
        // Restrict the hint to plain variables.  For compound arithmetic
        // terms, term-id order has no relationship to their forced numeric
        // order and would be noise rather than a useful symmetry-breaking
        // posture.
        let plain_vars = manager
            .get(lhs)
            .is_some_and(|t| matches!(t.kind, TermKind::Var(_)))
            && manager
                .get(rhs)
                .is_some_and(|t| matches!(t.kind, TermKind::Var(_)));
        if self.arrays.has_array_ops && plain_vars {
            let lhs_before_rhs = lhs.raw() < rhs.raw();
            self.sat
                .set_deterministic_phase(lt_lit.var(), lhs_before_rhs);
            self.sat
                .set_deterministic_phase(gt_lit.var(), !lhs_before_rhs);
        }
    }

    /// Walk a term and give every arithmetic disequality source –
    /// `Not(Eq(a, b))` and `Distinct(a, b, ...)` – the trichotomy clause
    /// `(a = b) OR (a < b) OR (a > b)`, so the ArithSolver knows about the
    /// disequality and doesn't assign both sides equal values.
    ///
    /// The clause is a *tautology* over a totally ordered sort, so it can be
    /// added regardless of the Boolean context the disequality sits in.  When
    /// the context forces `a = b` to false (an asserted `not (= a b)` or a
    /// pairwise disequality of an asserted `distinct`), unit propagation leaves
    /// `(a < b) OR (a > b)` and the `ArithSolver` receives a genuine strict
    /// ordering constraint instead of silently ignoring the disequality.
    ///
    /// Emitting the *unguarded* split `(a < b) OR (a > b)` instead would be
    /// unsound: for `(or p (not (= x 0)))` it forces `x != 0` even when the
    /// formula is satisfied through `p`.
    ///
    /// The walk is an explicit-stack DFS preorder (children left-to-right),
    /// never native recursion: it runs on MBQI instantiation results, which
    /// are produced *during* `check` and never pass the assert-time
    /// `term_exceeds_encode_depth` gate, and instantiation can compose depth
    /// round over round – so the reachable depth is input-controlled and the
    /// `()` return type leaves no honest way to cap it.  The visited set
    /// bounds re-expansion of shared DAG nodes (work), not chain depth.
    pub(crate) fn add_arith_diseq_split(&mut self, term: TermId, manager: &mut TermManager) {
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = vec![term];
        let bounds = self.equality_takes_bounds();

        while let Some(current) = stack.pop() {
            if !visited.insert(current) {
                continue;
            }

            let Some(t) = manager.get(current).cloned() else {
                continue;
            };

            match &t.kind {
                TermKind::Not(inner) => {
                    let inner_id = *inner;
                    if let Some(inner_t) = manager.get(inner_id).cloned()
                        && let TermKind::Eq(lhs, rhs) = &inner_t.kind
                    {
                        self.add_arith_eq_split(*lhs, *rhs, manager, false, bounds);
                    }
                    // Also descend into the inner term.
                    stack.push(inner_id);
                }
                TermKind::Distinct(args) => {
                    // For *numeric* arguments the theory layer only learns about
                    // each pair through the strict ordering atoms introduced
                    // here (uninterpreted/other sorts no-op below).  This
                    // enumeration must mirror the encoding the `Distinct` arm
                    // actually takes: pairwise (n ≤ 32, or any arity over a
                    // sort neither EUF-owned nor arithmetic) creates one
                    // disequality atom per pair, each needing this split.
                    // This enumeration must mirror the encoding the
                    // `Distinct` arm actually takes.  Pairwise (n ≤ 32, or a
                    // sort the injective map does not own) creates one
                    // disequality atom per pair, each needing this split.
                    // The large-arity numeric case is now the injective map,
                    // whose atoms carry **no** pairwise disequalities:
                    // emitting C(n,2) trichotomies on top of it re-adds the
                    // quadratic blowup the encoding exists to remove and
                    // measurably drowns the search in redundant splits (see
                    // the study).  The injective encoder emits these splits
                    // itself on its bail-to-pairwise path
                    // (`emit_distinct_pairwise_trichotomies`), so the
                    // (astronomically unlikely) name-collision fallback stays
                    // exactly as strong.
                    let injective_owned = Self::distinct_takes_injective(args, manager);
                    if !injective_owned {
                        let args_clone: Vec<TermId> = args.iter().copied().collect();
                        for i in 0..args_clone.len() {
                            for j in (i + 1)..args_clone.len() {
                                self.add_arith_eq_split(
                                    args_clone[i],
                                    args_clone[j],
                                    manager,
                                    false,
                                    bounds,
                                );
                            }
                        }
                    }
                }
                TermKind::And(args) | TermKind::Or(args) => {
                    // Reverse push so children pop – and their clauses are
                    // emitted – left-to-right, as the recursive DFS did.
                    for &arg in args.iter().rev() {
                        stack.push(arg);
                    }
                }
                TermKind::Implies(lhs, rhs) => {
                    // Descend into both sides: an arithmetic disequality sits
                    // in the antecedent of an implication just as often as in
                    // the consequent (`(=> (distinct x y) p)` – the parity
                    // graph family), and the trichotomy clause is a tautology
                    // either way.
                    stack.push(*lhs);
                    stack.push(*rhs);
                }
                TermKind::Xor(a, b) => {
                    // `(xor (= x y) p)` leaves the disequality under `xor`,
                    // which the older walk skipped entirely.
                    stack.push(*b);
                    stack.push(*a);
                }
                TermKind::Ite(cond, then_br, else_br) => {
                    stack.push(*cond);
                    stack.push(*else_br);
                    stack.push(*then_br);
                }
                _ => {}
            }
        }
    }

    /// Add trichotomy clauses `Eq(a,b) OR Lt(a,b) OR Gt(a,b)` for every
    /// arithmetic `Eq(a,b)` sub-term in the given MBQI instantiation result.
    ///
    /// This ensures that when the SAT solver assigns an arithmetic Eq to false
    /// (disequality), the ArithSolver learns a strict ordering constraint
    /// (Lt or Gt) and doesn't assign equal values.
    ///
    /// Only called for MBQI instantiation results, not for all assertions,
    /// to avoid blowing up the clause database on non-quantified problems.
    ///
    /// Explicit-stack DFS preorder for the same reason as
    /// [`Solver::add_arith_diseq_split`]: instantiation results never pass the
    /// assert-time depth gate, and `()` has no honest cap channel.
    pub(crate) fn add_arith_eq_trichotomy(&mut self, term: TermId, manager: &mut TermManager) {
        // Encoder-internal tautological units (the injective map's A-family)
        // skip the trichotomy – see `encode_distinct_injective`.
        if self.distinct.suppress_numeric_eq_trichotomy {
            return;
        }
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = vec![term];

        while let Some(current) = stack.pop() {
            if !visited.insert(current) {
                continue;
            }

            let Some(t) = manager.get(current).cloned() else {
                continue;
            };

            match &t.kind {
                TermKind::Eq(lhs, rhs) => {
                    let lhs_is_numeric = manager.get(*lhs).is_some_and(|lt| {
                        lt.sort == manager.sorts.int_sort || lt.sort == manager.sorts.real_sort
                    });
                    // Only add trichotomy when at least one side is an
                    // uninterpreted function application (Apply). This is the
                    // pattern that appears in injectivity / congruence axioms
                    // where f(a)=f(b) needs to be split into f(a)<f(b) or
                    // f(a)>f(b) when the equality is false.
                    //
                    // The narrowness is no longer load-bearing: since the
                    // encoder queues every numeric equality atom it mints
                    // while solving (`pending_numeric_eq_splits`), the atoms
                    // this arm declines are covered anyway.  It is kept as
                    // written so MBQI's clause order does not move.  (The
                    // former reading of the `Select` exclusion – "the array
                    // theory handles those" – was false and is what the
                    // read-over-write index equality's wrong `sat` rested on:
                    // the array theory mints the index equality, it does not
                    // give it arithmetic meaning.)
                    let lhs_is_apply = manager
                        .get(*lhs)
                        .is_some_and(|lt| matches!(lt.kind, TermKind::Apply { .. }));
                    let rhs_is_apply = manager
                        .get(*rhs)
                        .is_some_and(|rt| matches!(rt.kind, TermKind::Apply { .. }));
                    if lhs_is_numeric && (lhs_is_apply || rhs_is_apply) {
                        let (l, r) = (*lhs, *rhs);
                        // Add trichotomy: Eq(a,b) OR Lt(a,b) OR Gt(a,b)
                        let eq_var = self.get_or_create_var(current);
                        let eq_lit = Lit::pos(eq_var);
                        let lt_term = manager.mk_lt(l, r);
                        let gt_term = manager.mk_gt(l, r);
                        let lt_lit = self.encode(lt_term, manager);
                        let gt_lit = self.encode(gt_term, manager);
                        self.sat.add_clause([eq_lit, lt_lit, gt_lit]);
                    }
                }
                TermKind::Not(arg) => {
                    stack.push(*arg);
                }
                TermKind::And(args) | TermKind::Or(args) => {
                    // Reverse push so children pop left-to-right, preserving
                    // the recursive version's clause-emission order.
                    for &arg in args.iter().rev() {
                        stack.push(arg);
                    }
                }
                TermKind::Implies(lhs, rhs) => {
                    stack.push(*rhs);
                    stack.push(*lhs);
                }
                TermKind::Ite(_, then_br, else_br) => {
                    stack.push(*else_br);
                    stack.push(*then_br);
                }
                _ => {}
            }
        }
    }
}
