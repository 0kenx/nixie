//! Fold and `CHOOSE` (bounded and unbounded) encoding arms split out of
//! [`Encoder::go_inner`].

use super::*;
use std::sync::Arc;

impl Encoder {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn encode_fold(
        &mut self,
        _term: &KeraRef,
        over: &FoldOver,
        acc: &Name,
        elem: &Name,
        base: &KeraRef,
        collection: &KeraRef,
        body: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let mut a = self.value(base, tm)?;
        match over {
            FoldOver::Set => {
                // A set has no fold order: TLA+ leaves it unspecified,
                // so the value of the fold is only well defined when
                // the operator's n-fold composition is order-
                // independent – associativity and commutativity in the
                // usual case. Folding in candidate order regardless
                // (which is what this used to do) makes the answer a
                // function of the order the candidates were written
                // in, which is not a property of the specification:
                // the *evaluator* folds in sorted order, so the two
                // disagree on `ApaFoldSet(F, 0, {3, 2})` for
                // `F(a, b) == a * b + a` – the encoder answered `8`
                // and the replay expected `9`.
                //
                // So the operator is classified first. An order-
                // independent one folds in candidate order. Any
                // other folds in **some** order – which is Apalache's
                // semantics: `FoldSetRule` enumerates the set by an
                // unknown bijection and lets the solver pick it, so
                // a violation reachable under some order is reported
                // and `NoError` means every order. Here the orders
                // are the permutations of a small literal set, the
                // result an `ite` over them under a fresh index: the
                // same existential, written out. A set that is not a
                // small fully-present candidate list has too many
                // orders to write, and declines as before.
                let order_independent = set_fold_order_independent(body, acc, elem, collection)
                    || at_most_one_element(collection);
                // A fold needs a candidate list, exactly as a bounded
                // quantifier does, so it goes through the same
                // coercion: a set-sorted term this encoder built is a
                // union of singletons and its candidates read back off
                // it, while a genuinely opaque set variable has none
                // and is declined. Answering from the base alone would
                // be the shape of the bug Apalache fixed for infinite
                // sets (their issue 1691), and the same wrong answer.
                let cell = self.set(collection, tm)?;
                // The base `<<>>` starts the accumulator in the
                // *sequence* shape when the elements are scalar, for
                // the reason the sequence branch below gives: a step
                // that appends yields a one-element sequence, and an
                // `ite` between that and the empty tuple has no one
                // shape to be (`SequencesExt!SetToSeq`).
                if let Value::Tuple(parts) = &*a
                    && parts.is_empty()
                    && let Some(Value::Scalar(f)) = cell.members.first().map(|m| &*m.value)
                    && let Ok(elem_sort) = self.sort_of(*f, tm)
                {
                    let seq_sort = crate::sorts::seq_sort(elem_sort, tm);
                    a = Rc::new(Value::Scalar(self.empty_seq(seq_sort, elem_sort, tm)?));
                }
                // One fold, in the order the members are given: a step
                // takes effect only when the candidate is present
                // **and** is not a duplicate of an earlier present
                // one – the guard `cardinality` uses and the one
                // Apalache builds in `SetOps.dedup`. Without the
                // second half, `ApaFoldSet(+, 0, {x, y})` would answer
                // `x + y` when `x = y`.
                fn fold_in_order(
                    this: &mut Encoder,
                    members: &[Member],
                    mut a: Rc<Value>,
                    acc: &Name,
                    elem: &Name,
                    body: &KeraRef,
                    tm: &mut TermManager,
                ) -> Result<Rc<Value>> {
                    nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
                    for (i, m) in members.iter().enumerate() {
                        let mut counts = vec![m.present];
                        for earlier in &members[..i] {
                            let same = this.shape(eq_values(&m.value, &earlier.value, tm))?;
                            let dup = tm.mk_and([earlier.present, same]);
                            counts.push(tm.mk_not(dup));
                        }
                        let counts = tm.mk_and(counts);
                        let stepped = this.with_two_bound(
                            acc,
                            Rc::clone(&a),
                            elem,
                            Rc::clone(&m.value),
                            body,
                            tm,
                        )?;
                        let picked =
                            ite_values(counts, &stepped, &a, tm).ok_or(EncodeError::ShapeClash)?;
                        a = Rc::new(picked);
                    }
                    Ok(a)
                }
                if order_independent {
                    a = fold_in_order(self, &cell.members, a, acc, elem, body, tm)?;
                } else {
                    const MAX_ORDERED_MEMBERS: usize = 6;
                    if !members_all_present(&cell.members, tm)
                        || cell.members.len() > MAX_ORDERED_MEMBERS
                    {
                        return Err(EncodeError::Unsupported(
                            "an `ApaFoldSet` whose operator is not associative and \
                             commutative, over a set that is not a literal of at most 6 \
                             members: TLA+ specifies no fold order for a set, and every \
                             order would have to be written out"
                                .into(),
                        ));
                    }
                    let n = cell.members.len();
                    let results = permutations(n)
                        .into_iter()
                        .map(|p| {
                            let members: Vec<Member> =
                                p.iter().map(|&i| cell.members[i].clone()).collect();
                            fold_in_order(self, &members, Rc::clone(&a), acc, elem, body, tm)
                        })
                        .collect::<Result<Vec<_>>>()?;
                    // A fresh result, constrained to be one of
                    // the orders' results – a disjunction of
                    // equalities, which the solver decides, where a
                    // 720-way `ite` over datatype terms it did not.
                    // The solver picks the order, as Apalache's
                    // bijection does. A function's result is a
                    // domain and a graph, so the fresh value is a
                    // pair of them.
                    if results.iter().all(|r| matches!(&**r, Value::Fun { .. })) {
                        let (dom_sort, arr_sort) = match &*results[0] {
                            Value::Fun { domain, array } => {
                                (self.sort_of(*domain, tm)?, self.sort_of(*array, tm)?)
                            }
                            _ => unreachable!("all results are functions"),
                        };
                        let n = self.fresh;
                        self.fresh = self.fresh.wrapping_add(1);
                        let dom = tm.mk_var(&format!("@@fold_order_dom_{n}"), dom_sort);
                        let arr = tm.mk_var(&format!("@@fold_order_arr_{n}"), arr_sort);
                        let mut same = Vec::with_capacity(results.len());
                        for r in &results {
                            let Value::Fun { domain, array } = &**r else {
                                unreachable!("all results are functions");
                            };
                            let d = tm.mk_eq(dom, *domain);
                            let g = tm.mk_eq(arr, *array);
                            same.push(tm.mk_and([d, g]));
                        }
                        self.side.push(tm.mk_or(same));
                        a = Rc::new(Value::Fun {
                            domain: dom,
                            array: arr,
                        });
                    } else {
                        let mut terms = Vec::with_capacity(results.len());
                        for r in &results {
                            terms.push(self.reify(r, tm)?);
                        }
                        let sort = self.sort_of(terms[0], tm)?;
                        let name = format!("@@fold_order_{}", self.fresh);
                        self.fresh = self.fresh.wrapping_add(1);
                        let picked = tm.mk_var(&name, sort);
                        let same = terms
                            .iter()
                            .map(|t| tm.mk_eq(picked, *t))
                            .collect::<Vec<_>>();
                        self.side.push(tm.mk_or(same));
                        a = Rc::new(Value::Scalar(picked));
                    }
                }
            }

            // A sequence has neither problem: every element is there,
            // once, in order. It does have to *be* a sequence – a
            // literal tuple, which is what a TLA+ sequence is – and a
            // sequence-sorted state variable has no encoding yet, so
            // it is declined rather than approximated.
            FoldOver::SeqLeft => {
                // Read off the *kernel* term rather than the encoded
                // value. `<<…>>` is a tuple and a sequence at once, so
                // whether it encodes to a structural tuple or to a
                // sequence datatype depends on the sort inference gave
                // it – and a fold over a literal does not care which.
                // Taking the components here is exact either way.
                let items: Vec<Rc<Value>> = match collection.as_ref() {
                    Kera::Tuple(xs) => {
                        let mut out = Vec::with_capacity(xs.len());
                        for x in xs {
                            out.push(self.value(x, tm)?);
                        }
                        out
                    }
                    _ => match &*self.value(collection, tm)? {
                        Value::Tuple(items) => items.clone(),
                        _ => {
                            return Err(EncodeError::Unsupported(
                                "a fold over a sequence that is not a literal".into(),
                            ));
                        }
                    },
                };
                // The base `<<>>` is a tuple *and* a sequence, and
                // inference keeps whichever shape is more precise –
                // which for a fold over a literal comparison target
                // can be the *tuple* shape, while the steps produce
                // sequences (`Append`). Starting the accumulator in
                // the sequence shape (same value: the empty sequence)
                // keeps every step at one sort – the issue's
                // "the base takes the accumulator's sort".
                if let Value::Tuple(parts) = &*a
                    && parts.is_empty()
                    && let Some(first) = items.first()
                    && let Value::Scalar(f) = &**first
                    && let Ok(elem_sort) = self.sort_of(*f, tm)
                {
                    let seq_sort = crate::sorts::seq_sort(elem_sort, tm);
                    a = Rc::new(Value::Scalar(self.empty_seq(seq_sort, elem_sort, tm)?));
                }
                for item in items {
                    a = self.with_two_bound(acc, a, elem, item, body, tm)?;
                }
            }
        }
        Ok(a)
    }

    pub(super) fn encode_choose(
        &mut self,
        term: &KeraRef,
        var: &Name,
        set: &KeraRef,
        body: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let filter: KeraRef = Arc::new(Kera::Filter {
            var: var.clone(),
            set: Arc::clone(set),
            pred: Arc::clone(body),
        });
        let Value::Set(cell) = &*self.value(&filter, tm)? else {
            return Err(EncodeError::Unsupported(
                "`CHOOSE` over a set with no candidate list".into(),
            ));
        };
        // The element sort: from the members when there are any, and
        // from the caller's inference when the filter came out empty
        // (`CHOOSE x \\in {} : TRUE` is a term with a type).
        let elem_sort = match cell.members.first().map(|m| &*m.value) {
            Some(Value::Scalar(k)) => self.sort_of(*k, tm)?,
            _ => {
                let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "`CHOOSE` over an empty filter, with no element sort to give it".into(),
                    ));
                };
                sort
            }
        };
        let filtered = self.native_set_of(&cell.members, elem_sort, tm)?;
        scalar(tm.mk_set_choose(filtered))
    }

    pub(super) fn encode_choose_unbounded(
        &mut self,
        _term: &KeraRef,
        var: &Name,
        body: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        if let Kera::Not(inner) = body.as_ref()
            && let Kera::In(x, s) = inner.as_ref()
            && matches!(x.as_ref(), Kera::Var(n) if n == var)
        {
            let inside = self.value(s, tm)?;
            let Value::Scalar(set_term) = &*inside else {
                return Err(EncodeError::Unsupported(
                    "`CHOOSE x : x \\notin S` over a set with no term form".into(),
                ));
            };
            let set_term = *set_term;
            let Some(elem_sort) = self.element_sort_of(set_term, tm).ok() else {
                return Err(EncodeError::Unsupported(
                    "`CHOOSE x : x \\notin S` over a set with no element sort".into(),
                ));
            };
            // The key is the set's **canonical value** when it is
            // ground – two spellings of the same set (`{1, 2}` and
            // `{2, 1}`) are one idiom and must share one constant,
            // which is what CHOOSE's determinism says. A set that is
            // not ground keeps its term identity.
            let ground_key = match nixie_tla::Evaluator::new().eval(s) {
                Ok(nixie_tla::Value::Set(members)) => {
                    let mut parts: Vec<String> = members.iter().map(|v| format!("{v:?}")).collect();
                    parts.sort();
                    Some(parts.join(","))
                }
                _ => None,
            };
            let key: UnboundedChooseKey = match &ground_key {
                Some(k) => UnboundedChooseKey::Ground(k.clone(), elem_sort),
                None => UnboundedChooseKey::Term(set_term, elem_sort),
            };
            let chosen = self.unbounded_chooses.entry(key).or_insert_with(|| {
                let n = self.fresh;
                self.fresh = self.fresh.wrapping_add(1);
                tm.mk_var(&format!("@choose_fresh_{n}"), elem_sort)
            });
            let member = tm.mk_set_member(*chosen, set_term);
            let outside = tm.mk_not(member);
            self.side.push(outside);
            scalar(*chosen)
        } else {
            Err(EncodeError::Unsupported(
                "an unbounded `CHOOSE` whose predicate is not the fresh-value idiom \\
                 (`CHOOSE x : x \\notin S`)"
                    .into(),
            ))
        }
    }
}
