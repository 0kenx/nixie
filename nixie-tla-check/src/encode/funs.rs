//! Function-space, function definition/application, `EXCEPT`, and `DOMAIN`
//! encoding arms split out of [`Encoder::go_inner`].

use super::*;
use std::sync::Arc;

impl Encoder {
    pub(super) fn encode_fun_set(
        &mut self,
        term: &KeraRef,
        set: &KeraRef,
        cod: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        // A domain that is a conditional is two function sets under
        // the condition – `[IF empty THEN {} ELSE {1} -> {}]` is
        // `{EmptyFun}` or `{}` by `empty` (`EmptyFunctionSet.tla`) –
        // and the set of functions over a *symbolic* domain has no
        // list to write.
        if let Kera::Ite(c, a, b) = set.as_ref() {
            let cond = self.go(c, tm)?;
            let branch = |this: &mut Self, dom: &KeraRef, tm: &mut TermManager| {
                let node: KeraRef = Arc::new(Kera::FunSet {
                    set: Arc::clone(dom),
                    cod: Arc::clone(cod),
                });
                if let Some(sort) = this.node_sorts.get(&Arc::as_ptr(term)).copied() {
                    this.node_sorts.insert(Arc::as_ptr(&node), sort);
                }
                this.value(&node, tm)
            };
            let va = branch(self, a, tm)?;
            let vb = branch(self, b, tm)?;
            return match ite_values(cond, &va, &vb, tm) {
                Some(v) => Ok(Rc::new(v)),
                None => Err(EncodeError::ShapeClash),
            };
        }
        const MAX_FUNCTIONS: usize = 64;
        let base = self.set_as_arena(set, tm)?;
        let cod_cell = self.set_as_arena(cod, tm)?;
        if !members_all_present(&base.members, tm) || !members_all_present(&cod_cell.members, tm) {
            return Err(EncodeError::NotEnumerable(
                "a function set `[S -> T]` over a domain or codomain that is not a \
                 literal"
                    .into(),
            ));
        }
        let count: Option<usize> = if cod_cell.members.is_empty() {
            Some(if base.members.is_empty() { 1 } else { 0 })
        } else {
            cod_cell
                .members
                .len()
                .checked_pow(u32::try_from(base.members.len().max(1)).unwrap_or(u32::MAX))
        };
        if count.is_none_or(|n| n > MAX_FUNCTIONS) {
            return Err(EncodeError::TooManyCandidates {
                limit: MAX_FUNCTIONS,
            });
        }
        // The domain's element sort and the range's: from the
        // members when there are any, else from the sort inference
        // gave the term (`Set(Fun(d, r))`).
        let node = self
            .node_sorts
            .get(&Arc::as_ptr(term))
            .copied()
            .and_then(|s| match tm.sorts.get(s).map(|k| k.kind.clone()) {
                // A function as a set member is the `@fun` datatype
                // (`sorts::member_sort_of`); read its two sorts back.
                Some(nixie_core::SortKind::Set(f)) => {
                    match tm.sorts.get(f).map(|k| k.kind.clone()) {
                        Some(nixie_core::SortKind::Array { domain, range }) => {
                            Some((domain, range))
                        }
                        _ => crate::sorts::fun_sorts(f, tm),
                    }
                }
                _ => None,
            });
        let mut keys = Vec::with_capacity(base.members.len());
        for m in &base.members {
            let Value::Scalar(k) = &*m.value else {
                return Err(EncodeError::Unsupported(
                    "a function set whose domain members have no SMT sort".into(),
                ));
            };
            keys.push(*k);
        }
        let dom_elem = match keys.first() {
            Some(k) => Some(self.sort_of(*k, tm)?),
            None => node.map(|(d, _)| d),
        };
        let mut values = Vec::with_capacity(cod_cell.members.len());
        for m in &cod_cell.members {
            values.push(self.reify(&m.value, tm)?);
        }
        let rng = match values.first() {
            Some(v) => Some(self.sort_of(*v, tm)?),
            None => node.map(|(_, r)| r),
        };
        let (Some(dom_elem), Some(rng)) = (dom_elem, rng) else {
            return Err(EncodeError::Unsupported(
                "a function set over an empty domain or codomain, with no sorts to \
                 build the functions at"
                    .into(),
            ));
        };
        let dom = self.native_set_of(&base.members, dom_elem, tm)?;
        let array_sort = tm.sorts.array(dom_elem, rng);
        // Every choice of a value per key: the graphs, over the base.
        let mut members: Vec<Member> = Vec::with_capacity(count.unwrap_or(0));
        if count == Some(0) {
            // `[S -> {}]` with `S` non-empty: no function at all.
        } else if base.members.is_empty() {
            let array = self.fun_base(array_sort, tm);
            members.push(Member {
                value: Rc::new(Value::Fun { domain: dom, array }),
                present: tm.mk_bool(true),
            });
        } else {
            let mut choice = vec![0usize; keys.len()];
            loop {
                let mut array = self.fun_base(array_sort, tm);
                for (k, &c) in keys.iter().zip(choice.iter()) {
                    array = tm.mk_store(array, *k, values[c]);
                }
                members.push(Member {
                    value: Rc::new(Value::Fun { domain: dom, array }),
                    present: tm.mk_bool(true),
                });
                // Next choice, odometer style.
                let mut i = 0;
                while i < choice.len() {
                    choice[i] += 1;
                    if choice[i] < values.len() {
                        break;
                    }
                    choice[i] = 0;
                    i += 1;
                }
                if i == choice.len() {
                    break;
                }
            }
        }
        self.mk_set(members)
    }

    pub(super) fn encode_fun_def(
        &mut self,
        term: &KeraRef,
        var: &Name,
        set: &KeraRef,
        body: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let base = self.set_as_arena(set, tm)?;
        let mut entries = Vec::with_capacity(base.members.len());
        for m in &base.members {
            // Reified, not required to be scalar already: a domain of
            // tuples and a range of records are both ordinary, and
            // both are datatypes now.
            let key = self.reify(&m.value, tm)?;
            let image = self.with_bound(var, Rc::clone(&m.value), body, tm)?;
            let val = self.reify(&image, tm)?;
            entries.push((key, val, m.present));
        }
        // Sorts come from the entries when there are any, and from the
        // caller's type inference when there are none: `[x \in {} |-> e]`
        // is a real function and its sort is not recoverable from the
        // term. Declined rather than guessed.
        let (dom_sort, rng_sort) = match entries.first() {
            Some((k, v, _)) => (self.sort_of(*k, tm)?, self.sort_of(*v, tm)?),
            None => {
                let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
                    if std::env::var_os("NIXIE_TLA_DEBUG_SORT").is_some() {
                        eprintln!("[fundef-sort-miss2] ptr={:?}", Arc::as_ptr(term));
                    }
                    return Err(EncodeError::Unsupported(
                        "a function over an empty domain, with no sort to give it".into(),
                    ));
                };
                match tm.sorts.get(sort).map(|s| s.kind.clone()) {
                    Some(nixie_core::SortKind::Array { domain, range }) => (domain, range),
                    _ if crate::sorts::seq_element(sort, tm).is_some() => {
                        // `[i \in 1..n |-> e]` handed to a sequence
                        // operator is typed `Seq(e)` – a sequence
                        // *is* a function on `1..n`, and the empty one
                        // is the function on `Int` at `e` (the
                        // operators take the cast; the comparison with
                        // a tuple crosses the shapes in `eq_values`).
                        (
                            tm.sorts.int_sort,
                            crate::sorts::seq_element(sort, tm).ok_or(EncodeError::ShapeClash)?,
                        )
                    }
                    _ => {
                        return Err(EncodeError::Unsupported(
                            "a function whose declared sort is not an array".into(),
                        ));
                    }
                }
            }
        };
        for (k, v, _) in &entries {
            if self.sort_of(*k, tm)? != dom_sort || self.sort_of(*v, tm)? != rng_sort {
                return Err(EncodeError::Unsupported(
                    "a function whose domain or values do not share one sort".into(),
                ));
            }
        }
        let domain = self.native_set_of(&base.members, dom_sort, tm)?;
        let array_sort = tm.sorts.array(dom_sort, rng_sort);
        let mut array = self.fun_base(array_sort, tm);
        for (key, val, present) in &entries {
            // A candidate that may not be present must not be written
            // unconditionally. The conditional is put on the *value*
            // rather than on the store, so every `ite` here is at the
            // range sort – the generic mux pass owns that, while an
            // `ite` between two arrays is left for the array theory to
            // recurse through and is better not built at all.
            let old = tm.mk_select(array, *key);
            let chosen = tm.mk_ite(*present, *val, old);
            array = tm.mk_store(array, *key, chosen);
        }
        Ok(Rc::new(Value::Fun { domain, array }))
    }

    pub(super) fn encode_rec_fun(
        &mut self,
        term: &KeraRef,
        name: &Name,
        var: &Name,
        set: &KeraRef,
        body: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let key = (Arc::as_ptr(term), self.step);
        if let Some((domain, array)) = self.recfuns.get(&key).copied() {
            return Ok(Rc::new(Value::Fun { domain, array }));
        }
        // The sort has to be known before the body is encoded, and the
        // body is the only thing that would reveal it – so it comes
        // from the caller's type inference, exactly as an empty set's
        // does.
        let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
            return Err(EncodeError::Unsupported(
                "a recursive function whose sort was not supplied".into(),
            ));
        };
        let Some(nixie_core::SortKind::Array { domain: dom, .. }) =
            tm.sorts.get(sort).map(|s| s.kind.clone())
        else {
            return Err(EncodeError::Unsupported(
                "a recursive function whose declared sort is not an array".into(),
            ));
        };
        let cell = self.set(set, tm)?;
        let members = cell.members.clone();
        let domain = self.native_set_of(&members, dom, tm)?;
        let array = tm.mk_var(&format!("@recfun_{}_{}", name, self.step), sort);
        self.recfuns.insert(key, (domain, array));
        let me = Rc::new(Value::Fun { domain, array });
        for m in &members {
            let Value::Scalar(k) = &*m.value else {
                return Err(EncodeError::Unsupported(
                    "a recursive function over a domain whose members have no sort".into(),
                ));
            };
            let k = *k;
            let at =
                self.with_two_bound(name, Rc::clone(&me), var, Rc::clone(&m.value), body, tm)?;
            let value = self.reify(&at, tm)?;
            let here = tm.mk_select(array, k);
            let eq = tm.mk_eq(here, value);
            // A candidate that is not in the domain says nothing about
            // the function, so the equation is guarded by its
            // presence: an arena candidate list over-approximates.
            let guarded = tm.mk_implies(m.present, eq);
            self.side.push(guarded);
        }
        Ok(me)
    }

    pub(super) fn encode_fun_app(
        &mut self,
        _term: &KeraRef,
        f: &KeraRef,
        i: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        // `<<a, b>>[1]` is `a`, whichever shape the literal's sort
        // gave it. Taken apart structurally, the component keeps its
        // own representation – an arena set stays an arena set –
        // rather than being reified into the sequence's element sort
        // and read back out of the graph (issue #182: a literal that
        // meets a sequence is sequence-sorted now).
        if let Kera::Tuple(xs) = f.as_ref()
            && let Some(n) = ground_int(i)
            && let Some(k) = usize::try_from(&n).ok().filter(|k| *k >= 1)
            && let Some(x) = xs.get(k - 1)
        {
            return self.value(x, tm);
        }
        let target = self.value(f, tm)?;
        let target = self.normalize_fun(target, tm)?;
        // A read of a **function-into-sets state variable**
        // (`msgs[n]`, `mis.tla`) is enumerated over the variable's
        // range universe, each candidate guarded by membership in
        // the real read: the native set term alone has no candidate
        // list, and a variant filter, a powerset or a quantifier over
        // it declined. The universe is a superset of the set's
        // members at every step (the frame argument), so the guard
        // keeps the reading exact.
        if let Value::Fun { array, .. } = &*target
            && let Some((name, primed)) = state_var_of(f)
            && self.frames.range_universe.contains_key(&name)
        {
            let at = self.step + u32::from(primed);
            let index = self.go(i, tm)?;
            let read = tm.mk_select(*array, index);
            if let Some(cell) = self.range_members_at(&name, at, read, tm) {
                return Ok(Rc::new(Value::Set(cell)));
            }
        }
        // A **sequence** is indexed through its window: `s[i]` is
        // `fun[off + i]`, and the index need not be a literal – which
        // is the point, since `events[Len(events)]` is how a
        // specification reads the last thing that happened.
        if let Value::Scalar(seq) = &*target
            && let Ok(sort) = self.sort_of(*seq, tm)
            && crate::sorts::seq_element(sort, tm).is_some()
        {
            let seq = *seq;
            let index = self.go(i, tm)?;
            let at = self.seq_at(seq, index, sort, tm)?;
            return scalar(at);
        }
        match &*target {
            // A tuple is a function on `1..n`, so a literal index
            // selects a component. A non-literal index into a
            // heterogeneous tuple has no well-sorted answer, and is
            // refused rather than approximated.
            Value::Tuple(parts) => {
                // The index as the encoder reads it, too: `hist[Len(hist)]`
                // on a bound tuple is `Len` of a structural tuple, a
                // literal once encoded – and a window read through the
                // reified sequence would hide the component from the
                // set reduction (a trace invariant's `hist[Len(hist)].In`
                // went `Unknown` behind `select(store …)`).
                let literal = match ground_int(i) {
                    Some(n) => Some(n),
                    None => int_lit(self.go(i, tm)?, tm),
                };
                let Some(n) = literal else {
                    // A *sequence* literal read at a symbolic index –
                    // `s[i]` inside `{ s[i] : i \in DOMAIN s }`, the
                    // community `ToSet` – is a window read: the tuple
                    // as the sequence datatype it also is, at the
                    // element sort inference gave the literal. A
                    // heterogeneous tuple has no such reading and is
                    // refused, as before.
                    // At the sort inference gave the literal when
                    // that is a sequence; else at the one sort every
                    // component has – a homogeneous tuple is a
                    // sequence of that element type, which is also
                    // what the TLA+ `<<1, 2, 3>>` literal denotes.
                    let mut items = Vec::with_capacity(parts.len());
                    for item in parts.clone() {
                        items.push(self.reify(&item, tm)?);
                    }
                    let elem = match self
                        .node_sorts
                        .get(&Arc::as_ptr(f))
                        .copied()
                        .and_then(|s| crate::sorts::seq_element(s, tm))
                    {
                        Some(e) => Some(e),
                        None => match items.first() {
                            None => None,
                            Some(first) => {
                                let e = self.sort_of(*first, tm)?;
                                let all = items
                                    .iter()
                                    .all(|t| self.sort_of(*t, tm).is_ok_and(|s| s == e));
                                all.then_some(e)
                            }
                        },
                    };
                    let Some(elem) = elem else {
                        return Err(EncodeError::Unsupported(
                            "a tuple indexed by a non-literal".into(),
                        ));
                    };
                    let sort = crate::sorts::seq_sort(elem, tm);
                    let mut built = self.empty_seq(sort, elem, tm)?;
                    for e in items {
                        built = self.seq_append(built, e, sort, tm)?;
                    }
                    let index = self.go(i, tm)?;
                    let at = self.seq_at(built, index, sort, tm)?;
                    return scalar(at);
                };
                let idx = usize::try_from(&n).ok().filter(|k| *k >= 1);
                let Some(v) = idx.and_then(|k| parts.get(k - 1)) else {
                    return Err(EncodeError::Unsupported(format!(
                        "index {n} into a {}-tuple",
                        parts.len()
                    )));
                };
                Ok(Rc::clone(v))
            }
            // A record is a function on its field names; `r.f` lowers
            // to exactly this shape.
            Value::Record(fields) => {
                let Kera::Str(name) = i.as_ref() else {
                    return Err(EncodeError::Unsupported(
                        "a record indexed by a non-literal field name".into(),
                    ));
                };
                let Some(v) = fields.get(name.as_str()) else {
                    return Err(EncodeError::Unsupported(format!(
                        "field `{name}`, which the record does not have"
                    )));
                };
                Ok(Rc::clone(v))
            }
            // The domain is carried, so nothing is being approximated
            // away here. `f[x]` for an `x` outside the domain is
            // *undefined* in TLA+ and the array answers with whatever
            // the base holds – the standard underspecified reading,
            // and the same one Apalache takes.
            Value::Fun { array, .. } => {
                let idx = self.go(i, tm)?;
                scalar(tm.mk_select(*array, idx))
            }
            // A tuple or record that reached here as a *term* rather
            // than structurally – a member of a set of tuples, or a
            // record-valued state variable. It is a datatype, so the
            // index selects a field.
            Value::Scalar(t) if self.sort_of(*t, tm).is_ok_and(|s| tm.sorts.is_datatype(s)) => {
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                self.select_field(t, sort, i, tm)
            }
            // A bare array with no domain: a function reached through
            // a select (`f[x][y]`), where the inner sort carries no
            // domain of its own.
            Value::Scalar(arr) => {
                let idx = self.go(i, tm)?;
                self.domain_unmodelled = true;
                scalar(tm.mk_select(*arr, idx))
            }
            Value::Set(_) => Err(EncodeError::Unsupported(
                "a set applied as a function".into(),
            )),
        }
    }

    pub(super) fn encode_except(
        &mut self,
        _term: &KeraRef,
        fun: &KeraRef,
        index: &KeraRef,
        value: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let target = self.value(fun, tm)?;
        let target = self.normalize_fun(target, tm)?;
        match &*target {
            Value::Tuple(parts) => {
                let Some(n) = ground_int(index) else {
                    return Err(EncodeError::Unsupported(
                        "`EXCEPT` on a tuple at a non-literal index".into(),
                    ));
                };
                let at = usize::try_from(&n).ok().filter(|k| *k >= 1);
                let Some(at) = at.filter(|k| *k <= parts.len()) else {
                    return Err(EncodeError::Unsupported(format!(
                        "`EXCEPT` at index {n} of a {}-tuple",
                        parts.len()
                    )));
                };
                let mut parts = parts.clone();
                parts[at - 1] = self.value(value, tm)?;
                Ok(Rc::new(Value::Tuple(parts)))
            }
            Value::Record(fields) => {
                let Kera::Str(name) = index.as_ref() else {
                    return Err(EncodeError::Unsupported(
                        "`EXCEPT` on a record at a non-literal field".into(),
                    ));
                };
                if !fields.contains_key(name.as_str()) {
                    return Err(EncodeError::Unsupported(format!(
                        "`EXCEPT` on field `{name}`, which the record does not have"
                    )));
                }
                let mut fields = fields.clone();
                fields.insert(name.to_string(), self.value(value, tm)?);
                Ok(Rc::new(Value::Record(fields)))
            }
            // `[f EXCEPT ![i] = v]` keeps the domain: Apalache's
            // both `FunExcept` rules copy `dom(f)` over unchanged
            // ("the domain, as it does not change"), and TLC errors
            // on an out-of-domain key, so no checkable specification
            // relies on the result at one. The stored point at such
            // a key is invisible to `DOMAIN g` and to domain-relative
            // equality – checked here exactly as the ecosystem does.
            Value::Fun { domain, array } => {
                let idx = self.go(index, tm)?;
                // The stored value at the graph's range sort: a set
                // stored into a function into sets (`msgs' = [msgs
                // EXCEPT ![2] = X]`, `X` a subset) is a term there,
                // and the empty subset has no sort of its own.
                let val = match tm.get(*array).map(|a| a.sort) {
                    Some(arr_sort) => match element_sort_of_array(arr_sort, tm) {
                        Some(range) => self.value_at_sort(value, range, tm)?,
                        None => self.go(value, tm)?,
                    },
                    None => self.go(value, tm)?,
                };
                let array = tm.mk_store(*array, idx, val);
                Ok(Rc::new(Value::Fun {
                    domain: *domain,
                    array,
                }))
            }
            // `EXCEPT` on a reified tuple or record rebuilds the
            // constructor with one field replaced. Taking it apart and
            // putting it back is exact: a single-constructor datatype
            // has no other shape to be.
            Value::Scalar(t) if self.sort_of(*t, tm).is_ok_and(|s| tm.sorts.is_datatype(s)) => {
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                let Some(fields) = self.struct_fields(sort, tm) else {
                    return Err(EncodeError::Unsupported(
                        "`EXCEPT` on a datatype with no fields".into(),
                    ));
                };
                let Some(want) = self.field_name(index) else {
                    return Err(EncodeError::Unsupported(
                        "`EXCEPT` on a tuple or record at a non-literal index".into(),
                    ));
                };
                if !fields.iter().any(|(f, _)| *f == want) {
                    return Err(EncodeError::Unsupported(format!(
                        "`EXCEPT` at `{want}`, which this value does not have"
                    )));
                }
                let replacement = self.go(value, tm)?;
                let mut args = Vec::with_capacity(fields.len());
                for (f, fs) in &fields {
                    if *f == want {
                        args.push(replacement);
                    } else {
                        args.push(tm.mk_dt_selector(f, t, *fs));
                    }
                }
                let name = crate::sorts::struct_name(&fields, tm);
                scalar(tm.mk_dt_constructor(&name, args, sort))
            }
            Value::Scalar(arr) => {
                let idx = self.go(index, tm)?;
                let val = self.go(value, tm)?;
                self.domain_unmodelled = true;
                scalar(tm.mk_store(*arr, idx, val))
            }
            Value::Set(_) => Err(EncodeError::Unsupported("`EXCEPT` on a set".into())),
        }
    }

    pub(super) fn encode_domain(&mut self, f: &KeraRef, tm: &mut TermManager) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let target = self.value(f, tm)?;
        let target = self.normalize_fun(target, tm)?;
        let yes = tm.mk_bool(true);
        match &*target {
            Value::Tuple(parts) => {
                let members = (1..=parts.len())
                    .map(|i| Member {
                        value: Rc::new(Value::Scalar(tm.mk_int(i as i64))),
                        present: yes,
                    })
                    .collect();
                self.mk_set(members)
            }
            Value::Record(fields) => {
                let members = fields
                    .keys()
                    .map(|k| Member {
                        value: Rc::new(Value::Scalar(tm.mk_string_lit(k))),
                        present: yes,
                    })
                    .collect();
                self.mk_set(members)
            }
            // Exact, which is the whole point of carrying a domain.
            Value::Fun { domain, .. } => scalar(*domain),
            // A **sequence's** domain is `1..Len(s)`, a length this
            // encoder has no literal for: as a candidate list it has
            // no members to offer. Read through the datatype's
            // fields instead, it became `{1, 2, 3}` – one candidate
            // per selector, unguarded – and `PizzaOrder.tla`'s
            // `\A i, j \in DOMAIN delivered[c]` was asked about
            // three indices whatever the sequence's length (a
            // violation the replay refused, so `Unknown`). A
            // quantifier over it takes the symbolic route
            // ([`Self::quantify_symbolic`]); as a value it declines.
            Value::Scalar(t) if crate::sorts::seq_element(self.sort_of(*t, tm)?, tm).is_some() => {
                // A sequence *built here* with a literal length on
                // its constructor – `SubSeq(s, 1, 3)` of a literal,
                // `__ApalacheMkSeq(3, F)`, `Reverse(<<1, 2, 3>>)` –
                // has the domain `1..len` as a candidate list: the
                // window is `1..len` wherever it starts in the graph.
                // One built at a symbolic length has no list to
                // offer, and declines as before.
                let literal_len = match tm.get(*t).map(|d| d.kind.clone()) {
                    Some(nixie_core::TermKind::DtConstructor { args, .. }) if args.len() == 3 => {
                        match tm.get(args[1]).map(|d| d.kind.clone()) {
                            Some(nixie_core::TermKind::IntConst(n)) => Some(n),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                match literal_len {
                    Some(n) if n >= num_bigint::BigInt::from(0) => {
                        let count = usize::try_from(&n).map_err(|_| {
                            EncodeError::Unsupported("a sequence longer than usize".into())
                        })?;
                        if count > self.max_candidates {
                            return Err(EncodeError::TooManyCandidates {
                                limit: self.max_candidates,
                            });
                        }
                        let members = (1..=count)
                            .map(|i| Member {
                                value: Rc::new(Value::Scalar(
                                    tm.mk_int(num_bigint::BigInt::from(i as u64)),
                                )),
                                present: yes,
                            })
                            .collect();
                        self.mk_set(members)
                    }
                    _ => Err(EncodeError::NotEnumerable(
                        "`DOMAIN` of a sequence whose length is not a literal".to_string(),
                    )),
                }
            }
            // A reified tuple or record still knows its own domain:
            // the field names are in the datatype declaration.
            Value::Scalar(t) if self.sort_of(*t, tm).is_ok_and(|s| tm.sorts.is_datatype(s)) => {
                let sort = self.sort_of(*t, tm)?;
                let Some(fields) = self.struct_fields(sort, tm) else {
                    return Err(EncodeError::Unsupported(
                        "`DOMAIN` of a datatype with no fields".into(),
                    ));
                };
                let members = fields
                    .iter()
                    .enumerate()
                    .map(|(i, (f, _))| Member {
                        value: Rc::new(Value::Scalar(match f.strip_prefix("@f") {
                            Some(name) => tm.mk_string_lit(name),
                            None => tm.mk_int((i + 1) as i64),
                        })),
                        present: yes,
                    })
                    .collect();
                self.mk_set(members)
            }
            Value::Scalar(_) | Value::Set(_) => Err(EncodeError::Unsupported(
                "`DOMAIN` of a function the array encoding does not carry a domain for".into(),
            )),
        }
    }
}
