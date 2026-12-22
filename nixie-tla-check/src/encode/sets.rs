//! Set membership (`In`), binary set operations (`SetBin`), and set
//! constructors (`SetEnum`, `Range`, `Filter`, `Map`, `Powerset`, `BigUnion`)
//! split out of [`Encoder::go_inner`].

use super::*;
use std::sync::Arc;

impl Encoder {
    pub(super) fn encode_in(&mut self, term: &KeraRef, tm: &mut TermManager) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match term.as_ref() {
            Kera::In(f, s) if matches!(s.as_ref(), Kera::FunSet { .. }) => {
                let Kera::FunSet { set, cod } = s.as_ref() else {
                    return Err(EncodeError::Unsupported("a function set".into()));
                };
                let value = self.value(f, tm)?;
                let value = self.normalize_fun(value, tm)?;
                let Value::Fun { domain, array } = &*value else {
                    return Err(EncodeError::Unsupported(
                        "`\\in [S -> T]` applied to something that is not a function".into(),
                    ));
                };
                let (domain, array) = (*domain, *array);
                let elem = self.element_sort_of(domain, tm)?;
                let base = self.set_as_arena(set, tm)?;
                let want = self.native_set_of(&base.members, elem, tm)?;
                // Remember that this domain's members are exactly `set`'s, so
                // a later `DOMAIN f` (a quantifier, a fold) enumerates instead
                // of declining. See `known_domains`.
                self.known_domains
                    .entry(domain)
                    .or_insert_with(|| base.members.clone());
                let mut conj = vec![tm.mk_eq(domain, want)];
                for m in &base.members {
                    let Value::Scalar(key) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "a function domain whose members have no SMT sort".into(),
                        ));
                    };
                    let image = Rc::new(Value::Scalar(tm.mk_select(array, *key)));
                    let inside = self.membership(image, cod, tm)?;
                    // A candidate that is not in `S` constrains nothing.
                    let absent = tm.mk_not(m.present);
                    conj.push(tm.mk_or([absent, inside]));
                }
                scalar(tm.mk_and(conj))
            }
            // `[S -> T]` as a **value** – `w = [{1, 2, 3} -> {1, 2, 3}]` in
            // `test1.tla`, `[{} -> {}] = {EmptyFun}` in `EmptyFunctionSet.tla`
            // – is the set of the functions from `S` to `T`, enumerated when
            // both are literals and there are at most 64 of them: one member
            // per choice of values, the domain term shared, each graph a
            // store chain over the shared base. Anything larger, or over a
            // set that is not a literal, has no list worth writing, and
            // declines by name.
            Kera::In(a, s) if standard_set(s).is_some() => {
                let Some(name) = standard_set(s) else {
                    return Err(EncodeError::Unsupported("a standard set".into()));
                };
                let x = self.go(a, tm)?;
                in_standard(x, name, tm)
                    .map(|t| Rc::new(Value::Scalar(t)))
                    .ok_or_else(|| EncodeError::Unsupported(format!("`{name}` as a set")))
            }
            // `x \in SUBSET Int` holds of every set of integers: the type
            // checker gave `x` a set sort over `Int`, and every member of it
            // is an integer. Read as a membership in the powerset of a set
            // to enumerate, it declined as "`Int` used as a value" – which is
            // what refused `TypeOkay == myVariable \in [P -> SUBSET Int]`
            // (`FunInInfiniteSubset.tla`). `SUBSET Nat` is not read this
            // way: its members must also be non-negative, and the set
            // theory has no "every member" to say it with.
            Kera::In(a, s) if matches!(s.as_ref(), Kera::Powerset(base) if standard_set(base) == Some("Int")) =>
            {
                // Encoded, not skipped: its encoding may record a domain or
                // a witness that another occurrence reads.
                let _ = self.go(a, tm)?;
                scalar(tm.mk_bool(true))
            }
            // `x \in a..b` is `a <= x /\ x <= b` – Apalache's own rewrite
            // (`ExprOptimizer`), and the difference between a range with a
            // symbolic bound being checkable and not: the arena needs ground
            // ends to enumerate, the comparison needs nothing. This is the
            // single largest blocker class in the corpus ("`..` with a
            // non-literal upper bound", 21+ specifications).
            Kera::In(x, s) if matches!(s.as_ref(), Kera::Range(_, _)) => {
                let Kera::Range(lo, hi) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("..".into()));
                };
                let e = self.go(x, tm)?;
                let l = self.go(lo, tm)?;
                let h = self.go(hi, tm)?;
                let ge = tm.mk_ge(e, l);
                let le = tm.mk_le(e, h);
                scalar(tm.mk_and([ge, le]))
            }
            // `r \in [f_1 : S_1, …, f_n : S_n]` is the conjunction of the
            // field memberships – never an enumeration of the cartesian
            // product, which is what the arena path would need. Each field's
            // membership goes back through the ordinary dispatch, so a range
            // or a standard set as `S_i` composes (`SetMembershipSimplifier`'s
            // structural rule, the same one `Nat` already takes).
            Kera::In(r, s) if matches!(s.as_ref(), Kera::RecordSet(_)) => {
                let Kera::RecordSet(fs) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("a record set".into()));
                };
                let mut conj = Vec::with_capacity(fs.len());
                for (name, set) in fs {
                    let field: KeraRef = Arc::new(Kera::FunApp(
                        Arc::clone(r),
                        Arc::new(Kera::Str(name.clone())),
                    ));
                    let v = self.value(&field, tm)?;
                    conj.push(self.membership(v, set, tm)?);
                }
                scalar(tm.mk_and(conj))
            }
            // `t \in S_1 \\X … \\X S_n` is likewise componentwise.
            Kera::In(t, s) if matches!(s.as_ref(), Kera::Times(_)) => {
                let Kera::Times(sets) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("\\X".into()));
                };
                let mut conj = Vec::with_capacity(sets.len());
                for (i, set) in sets.iter().enumerate() {
                    let index = Arc::new(Kera::Int((i + 1).to_string()));
                    let field: KeraRef = Arc::new(Kera::FunApp(Arc::clone(t), index));
                    let v = self.value(&field, tm)?;
                    conj.push(self.membership(v, set, tm)?);
                }
                scalar(tm.mk_and(conj))
            }
            // `s \in Seq(S)`: pointwise, `\A i \in 1..Len(s) : s[i] \in S`,
            // enumerated when the elements are statically known – a literal
            // tuple – and declined otherwise (a symbolic sequence's length
            // has no enumeration until the frames work lands). Never a
            // blanket TRUE for a "type-defining" `S`: `<<1, -2>> \notin
            // Seq(Nat)` is a fact about values, and the type checker only
            // ever knew the elements were `Int`.
            Kera::In(a, s) if matches!(s.as_ref(), Kera::Opaque(n, xs) if n.as_str() == "Seq" && xs.len() == 1) =>
            {
                let Kera::Opaque(_, xs) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("Seq".into()));
                };
                let inner = Arc::clone(&xs[0]);
                // A literal tuple's components are the whole membership
                // question; each goes through the ordinary `\in` dispatch,
                // so `Nat`, ranges and set terms all compose.
                let parts: Option<Vec<Rc<Value>>> = match a.as_ref() {
                    Kera::Tuple(ks) => {
                        let mut out = Vec::with_capacity(ks.len());
                        for k in ks {
                            out.push(self.value(k, tm)?);
                        }
                        Some(out)
                    }
                    _ => match &*self.value(a, tm)? {
                        Value::Tuple(vs) => Some(vs.clone()),
                        _ => None,
                    },
                };
                match parts {
                    Some(ps) => {
                        let mut conj = Vec::with_capacity(ps.len());
                        for p in ps {
                            conj.push(self.membership(p, &inner, tm)?);
                        }
                        // Empty is `TRUE`: the empty sequence is in every
                        // `Seq(S)`, elements or no elements.
                        scalar(tm.mk_and(conj))
                    }
                    None => Err(EncodeError::Unsupported(
                        "`\\in Seq(S)` over a sequence whose elements are not \
                     statically known (a symbolic length has no enumeration)"
                            .into(),
                    )),
                }
            }
            // `x \in SUBSET T` is subset-or-equal, decided by the set theory
            // – no 2^n expansion, no candidate list. This is Apalache's
            // `PowSetCtorRule` in substance: keep the powerset symbolic and
            // decide membership structurally.
            Kera::In(a, s) if matches!(s.as_ref(), Kera::Powerset(_)) => {
                let Kera::Powerset(base) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("SUBSET".into()));
                };
                let elem = self.go(a, tm)?;
                let inner = match standard_set(base) {
                    // `x \\subseteq Nat` has no native set to test against
                    // (the standard infinite sets are not values), and it
                    // says "every member of `x` is a natural": one universal
                    // over the element sort, its body the membership reading
                    // `\\in Nat` already has. `{1} \\in SUBSET Nat` was
                    // refused here for want of a term for `Nat`.
                    Some(kind) => {
                        let sort = self.sort_of(elem, tm)?;
                        let Some(nixie_core::SortKind::Set(el)) =
                            tm.sorts.get(sort).map(|x| x.kind.clone())
                        else {
                            return Err(EncodeError::Unsupported(
                                "SUBSET of a base with no element sort".into(),
                            ));
                        };
                        let e_name = format!("@@q{}_e", self.fresh);
                        self.fresh = self.fresh.wrapping_add(1);
                        let e = tm.mk_var(&e_name, el);
                        let member = tm.mk_set_member(e, elem);
                        let in_base = match (kind, el) {
                            ("Int", _) if el == tm.sorts.int_sort => tm.mk_bool(true),
                            ("Nat", _) if el == tm.sorts.int_sort => {
                                let zero = tm.mk_int(num_bigint::BigInt::from(0));
                                tm.mk_ge(e, zero)
                            }
                            _ => {
                                return Err(EncodeError::Unsupported(format!(
                                    "`{kind}` as a base with no membership reading"
                                )));
                            }
                        };
                        let not_member = tm.mk_not(member);
                        let guarded = tm.mk_or([not_member, in_base]);
                        tm.mk_forall([(e_name.as_str(), el)], guarded)
                    }
                    None => match self.set_repr(base, tm)? {
                        SetRepr::Native(t) => t,
                        SetRepr::Arena(cell) => {
                            // The base's element sort is the sort of its members;
                            // when there are none, the element being tested is a
                            // set whose element sort is the one to use (a subset
                            // of the empty set is `{}` at that sort). Anything
                            // else has no sort to build the empty base at, and is
                            // declined rather than guessed.
                            let e = match cell.members.first().map(|m| &*m.value) {
                                Some(Value::Scalar(k)) => self.sort_of(*k, tm)?,
                                _ => {
                                    let s = self.sort_of(elem, tm)?;
                                    match tm.sorts.get(s).map(|x| x.kind.clone()) {
                                        Some(nixie_core::SortKind::Set(el)) => el,
                                        _ => {
                                            return Err(EncodeError::Unsupported(
                                                "SUBSET of a base with no element sort".into(),
                                            ));
                                        }
                                    }
                                }
                            };
                            self.native_set_of(&cell.members, e, tm)?
                        }
                    },
                };
                scalar(tm.mk_set_subset(elem, inner))
            }
            // Membership in a binary set operation whose one side is a
            // standard **infinite** set is encoded structurally on that side,
            // because the standard side has no finite representation to
            // enumerate: `N \in Nat \ {0}` is `N >= 0 /\ N /= 0`, not a
            // candidate list. Without this, an `ASSUME` pinning a constant
            // with exactly this shape cannot be encoded, is dropped, and the
            // search runs with an arbitrary `N` – the `EWD840.tla` shape.
            //
            // The finite side goes back through the ordinary `\in` dispatch
            // (by re-encoding a synthesized `In` node), so every other
            // membership encoding – native, arena, structural – applies to it
            // unchanged. A recursion here is always on the *non-standard*
            // side, so it cannot loop.
            Kera::In(a, s) if bin_standard(s).is_some() => {
                let (op, std_first, x, y) = bin_standard(s).expect("checked above");
                // `elem` as an SMT term, needed for the structural side; a
                // structural membership only exists for scalar elements.
                let mut side = |t: &KeraRef, structural: bool| -> Result<TermId> {
                    if structural {
                        let name = standard_set(t).expect("caller checked");
                        let e = self.go(a, tm)?;
                        in_standard(e, name, tm)
                            .ok_or_else(|| EncodeError::Unsupported(format!("`{name}` as a set")))
                    } else {
                        let node: KeraRef = Arc::new(Kera::In(Arc::clone(a), Arc::clone(t)));
                        match &*self.value(&node, tm)? {
                            Value::Scalar(v) => Ok(*v),
                            _ => Err(EncodeError::Unsupported(
                                "a membership test that did not produce a Boolean".into(),
                            )),
                        }
                    }
                };
                let lhs = side(x, std_first);
                let rhs = side(y, !std_first);
                let (l, r) = (lhs?, rhs?);
                let combined = match op {
                    SetOp::Union => tm.mk_or([l, r]),
                    SetOp::Intersect => tm.mk_and([l, r]),
                    // `a \ b`: in `a` and not in `b`.
                    SetOp::Difference => {
                        if std_first {
                            let not_r = tm.mk_not(r);
                            tm.mk_and([l, not_r])
                        } else {
                            let not_l = tm.mk_not(l);
                            tm.mk_and([not_l, r])
                        }
                    }
                };
                scalar(combined)
            }
            // `i \in DOMAIN s` for a sequence `s` is `1 <= i <= Len(s)`:
            // the window's domain, as two comparisons – the same reading
            // `x \in a..b` gets, and for the same reason (no literal
            // length to enumerate).
            Kera::In(a, s)
                if matches!(s.as_ref(), Kera::Domain(_)) && self.sequence_domain(s, tm)? =>
            {
                let Kera::Domain(f) = s.as_ref() else {
                    return Err(EncodeError::Unsupported("`DOMAIN`".into()));
                };
                let seq = match &*self.value(f, tm)? {
                    Value::Scalar(t) => *t,
                    _ => return Err(EncodeError::ShapeClash),
                };
                let i = self.go(a, tm)?;
                let len = self.seq_len(seq, tm);
                let one = tm.mk_int(num_bigint::BigInt::from(1));
                let ge = tm.mk_ge(i, one);
                let le = tm.mk_le(i, len);
                scalar(tm.mk_and([ge, le]))
            }
            // Membership follows the *set's* representation, not the mode.
            // `x \in 1..3` in native mode reaches an arena candidate list,
            // because `..` has no native form; dispatching on the mode
            // declined it.
            Kera::In(a, s) => match self.set_repr(s, tm)? {
                SetRepr::Native(set) => {
                    // An element that is a set is a term at the set's
                    // element sort: an empty `{}` written as the element has
                    // no sort of its own to be reified at.
                    let e = match self.element_sort_of(set, tm) {
                        Ok(sort) => self.value_at_sort(a, sort, tm)?,
                        Err(_) => self.go(a, tm)?,
                    };
                    // A sequence datatype against a set of tuple datatypes,
                    // or the reverse – the same crossing `=` makes
                    // (`seq_pair`), for membership: `ApaFoldSet(Append, <<>>,
                    // {1, 2, 3}) \in { <<1, 2, 3>>, … }` has the fold's
                    // result as a sequence and the literal's members as
                    // tuples, and a membership across two sorts is nothing
                    // the solver can decide.
                    if let Some(t) = self.seq_cross_membership(e, set, tm)? {
                        return scalar(t);
                    }
                    scalar(tm.mk_set_member(e, set))
                }
                SetRepr::Arena(cell) => {
                    let v = self.value(a, tm)?;
                    // A **set as an element** – `{} \\notin kSubset(1, {1, 2,
                    // 3})` (`FiniteSetsExt`) – has no structural equality
                    // against a candidate that is a set: both are terms,
                    // reified at the one element sort, and membership is
                    // their equality under each candidate's guard.
                    if matches!(&*v, Value::Set(_))
                        || cell
                            .members
                            .iter()
                            .any(|m| matches!(&*m.value, Value::Set(_)))
                    {
                        if cell.members.is_empty() {
                            return scalar(tm.mk_false());
                        }
                        // The element sort is read off the first member that
                        // has one: a filter keeps every candidate of its base
                        // under a guard, the empty subset included.
                        let mut element = None;
                        for m in &cell.members {
                            if let Ok(t) = self.reify(&m.value, tm)
                                && let Ok(s) = self.sort_of(t, tm)
                            {
                                element = Some(s);
                                break;
                            }
                        }
                        let Some(element) = element else {
                            return Err(EncodeError::Unsupported(
                                "a set of empty sets, where a single value is needed: no \
                             element sort to build the empty sets at"
                                    .into(),
                            ));
                        };
                        let e = self.reify_at(&v, element, tm)?;
                        let mut disj = Vec::with_capacity(cell.members.len());
                        for m in &cell.members {
                            let mt = self.reify_at(&m.value, element, tm)?;
                            let same = tm.mk_eq(e, mt);
                            disj.push(tm.mk_and([m.present, same]));
                        }
                        return scalar(tm.mk_or(disj));
                    }
                    let t = self.shape(member_of(&v, &cell, tm))?;
                    scalar(t)
                }
            },
            // A **subset witness** (issue #185): the skolemizing pass
            // writes `\E b \in SUBSET S : P(b)` as `P(S \cap f)`, `f` a
            // fresh set. Over a base with a candidate list of its own –
            // `{x \in 1..4 : x \notin s}`, a filter of a literal – the
            // witness keeps that list, each member guarded by its
            // membership in `f`: one free Boolean per member, Apalache's
            // cherry-pick over `SUBSET`. Whatever reads it (a cardinality,
            // an equality, a quantifier) then reads a structured set, as it
            // read each enumerated subset; promoted to one native term like
            // any other mixed pair, its `Cardinality` is the theory's own
            // `set.card`, which a query as small as "three of these five"
            // came back undecided on. Over a native base – a set variable –
            // the intersection is the native term below, which is the
            // point of the rewrite.
            _ => Err(EncodeError::Unsupported(describe(term.as_ref()))),
        }
    }

    pub(super) fn encode_set_bin(
        &mut self,
        term: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match term.as_ref() {
            Kera::SetBin(SetOp::Intersect, a, b)
                if matches!(b.as_ref(), Kera::Var(n)
                if !self.bound.contains_key(n)
                    && nixie_tla::lower::is_skolem_witness(n.as_str()))
                    && matches!(self.value(a, tm).as_deref(), Ok(Value::Set(_))) =>
            {
                let cell = self.set(a, tm)?;
                let witness = self.go(b, tm)?;
                let mut members = Vec::with_capacity(cell.members.len());
                for m in &cell.members {
                    let e = self.reify(&m.value, tm)?;
                    let chosen = tm.mk_set_member(e, witness);
                    members.push(Member {
                        value: Rc::clone(&m.value),
                        present: tm.mk_and([m.present, chosen]),
                    });
                }
                self.mk_set(members)
            }
            Kera::SetBin(op, a, b) => match self.set_pair(a, b, tm)? {
                // Two native terms whose candidates are all *present* – two
                // literals, `{2, 6} \cup {3}` – are rebuilt over them, in
                // the canonical order, so that they and `{2, 6, 3}` are one
                // term. A candidate list with guarded members is a frame's or
                // a filter's: rebuilding it would write every member of the
                // universe out with its guard (`s \cup {x}` for a framed `s`
                // is one union term, not a hundred guarded singletons – the
                // memory and time of `SetSndRcv.tla`, `Invariants.tla` and
                // `MC3_TwoPhaseTyped.tla` went up by that), so such a side
                // is combined as it stands, as before.
                (SetRepr::Native(x), SetRepr::Native(y)) => {
                    let rebuilt = match (self.candidates_of(x, 0, tm), self.candidates_of(y, 0, tm))
                    {
                        (Some(xs), Some(ys))
                            if members_all_present(&xs, tm) && members_all_present(&ys, tm) =>
                        {
                            let members = self.bin_members(*op, xs, &ys, y, tm)?;
                            let members = self.merge_members(members, tm);
                            let elem = self.element_sort_of(x, tm)?;
                            Some(self.native_set_of(&members, elem, tm)?)
                        }
                        _ => None,
                    };
                    scalar(match rebuilt {
                        Some(t) => t,
                        None => match op {
                            SetOp::Union => tm.mk_set_union(x, y),
                            SetOp::Intersect => tm.mk_set_inter(x, y),
                            SetOp::Difference => tm.mk_set_minus(x, y),
                        },
                    })
                }
                (SetRepr::Arena(x), SetRepr::Arena(y)) => {
                    let mut members = Vec::new();
                    match op {
                        // Candidates of both sides, each keeping its own
                        // membership. Duplicates across the two lists are
                        // fine: membership is a disjunction, so counting a
                        // value twice changes nothing. Cardinality
                        // de-duplicates separately.
                        SetOp::Union => {
                            members.extend(x.members.iter().cloned());
                            members.extend(y.members.iter().cloned());
                            members = self.merge_members(members, tm);
                        }
                        SetOp::Intersect => {
                            for m in &x.members {
                                let inside = self.shape(member_of(&m.value, &y, tm))?;
                                members.push(Member {
                                    value: Rc::clone(&m.value),
                                    present: tm.mk_and([m.present, inside]),
                                });
                            }
                        }
                        SetOp::Difference => {
                            for m in &x.members {
                                let inside = self.shape(member_of(&m.value, &y, tm))?;
                                let outside = tm.mk_not(inside);
                                members.push(Member {
                                    value: Rc::clone(&m.value),
                                    present: tm.mk_and([m.present, outside]),
                                });
                            }
                        }
                    }
                    self.mk_set(members)
                }
                // `set_pair` promotes to a single representation, so a mixed
                // pair cannot reach here. Written as a refusal rather than an
                // `unreachable!`: the rule against `expect` is exactly about
                // "cannot happen" arms surviving a refactor.
                _ => Err(EncodeError::ShapeClash),
            },

            // ======== sets ========
            // Native: a set literal is a union of singletons, which is also
            // the normal form CVC5 uses for a set constant.
            _ => Err(EncodeError::Unsupported(describe(term.as_ref()))),
        }
    }

    pub(super) fn encode_set_construct(
        &mut self,
        term: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match term.as_ref() {
            Kera::SetEnum(xs) if self.set_encoding == SetEncoding::Native => {
                // One canonical order (see [`Self::native_set_of`]): the
                // same elements spelled in another order are the same term.
                let mut singles: Vec<TermId> = Vec::with_capacity(xs.len());
                for x in xs {
                    let e = self.go(x, tm)?;
                    singles.push(tm.mk_set_singleton(e));
                }
                singles.sort_unstable();
                let mut acc: Option<TermId> = None;
                for single in singles {
                    acc = Some(match acc {
                        None => single,
                        Some(prev) => tm.mk_set_union(prev, single),
                    });
                }
                match acc {
                    Some(t) => scalar(t),
                    // `{}` carries no element to take a sort from, so the
                    // sort has to come from the caller's type inference.
                    // Declined, never guessed: an empty set at the wrong
                    // element sort is a different value.
                    None => match self.node_sorts.get(&Arc::as_ptr(term)).copied() {
                        Some(set_sort) => scalar(tm.mk_set_empty_at(set_sort)),
                        None => Err(EncodeError::Unsupported(
                            "`{}` with no element sort to give it".into(),
                        )),
                    },
                }
            }
            Kera::SetEnum(xs) => {
                let yes = tm.mk_bool(true);
                let mut members = Vec::with_capacity(xs.len());
                for x in xs {
                    members.push(Member {
                        value: self.value(x, tm)?,
                        present: yes,
                    });
                }
                self.mk_set(members)
            }
            // `a..b` is enumerable only when both ends are *ground*. A
            // symbolic bound has no finite candidate list, and inventing one
            // would silently check a different specification – but ground is
            // not the same as literal, and reading it as literal is what kept
            // `0 .. N-1` out after a `.cfg` had already pinned `N`.
            Kera::Range(a, b) => {
                let lo = ground_int(a).ok_or_else(|| {
                    EncodeError::NotEnumerable("`..` with a non-literal lower bound".into())
                })?;
                let hi = ground_int(b).ok_or_else(|| {
                    EncodeError::NotEnumerable("`..` with a non-literal upper bound".into())
                })?;
                let yes = tm.mk_bool(true);
                let mut members = Vec::new();
                let mut i = lo.clone();
                while i <= hi {
                    if members.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    members.push(Member {
                        value: Rc::new(Value::Scalar(tm.mk_int(i.clone()))),
                        present: yes,
                    });
                    i += 1;
                }
                self.mk_set(members)
            }
            // A comprehension in native mode is declined **only when its base
            // set has no candidate list**. When the base is enumerable – a
            // literal, a range, a set this encoder built, or a framed state
            // set – the filter/map is built as an arena cell and converted
            // back with `native_set_of`, exactly as a bounded quantifier
            // already crosses that line through `set_as_arena`. Declining
            // the enumerable case was what blocked `MustardWatch.tla`'s
            // `{t \in Threads : …}` in `Init`, where the base is a literal.
            Kera::Filter { var, set, pred } if self.set_encoding == SetEncoding::Native => {
                // A filter over an infinite **integer** set whose predicate
                // bounds the binder from both sides by ground literals –
                // `{v \in Int : v >= 0 /\ v <= 50}`, Apalache's `Range`
                // idiom in its liveness cells – has exactly the ground range
                // for members. The predicate is still evaluated per candidate
                // below (`present`), so a bound read wrong could only ever
                // *offer* a non-member, never drop one; and no two-sided
                // ground bound means no candidates, the honest refusal.
                // (only `Int`/`Nat` bases: an infinite set is the case the arena cannot enumerate)
                let base = match nixie_tla::kera::bounded_int_range(
                    var,
                    pred,
                    matches!(set.as_ref(), Kera::Var(n) if n.as_str() == "Nat"),
                ) {
                    Some((lo, hi)) => {
                        if hi - lo > self.max_candidates as i128 {
                            return Err(EncodeError::NotEnumerable(
                                "an integer filter whose bounds exceed the candidate budget"
                                    .to_string(),
                            ));
                        }
                        let mut members = Vec::with_capacity((hi - lo + 1) as usize);
                        for v in lo..=hi {
                            members.push(Member {
                                value: Rc::new(Value::Scalar(tm.mk_int(v))),
                                present: tm.mk_bool(true),
                            });
                        }
                        SetCell { members }
                    }
                    None => self.set_as_arena(set, tm)?,
                };
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let keep = self.with_bound(var, Rc::clone(&m.value), pred, tm)?;
                    let Value::Scalar(keep) = &*keep else {
                        return Err(EncodeError::Unsupported(
                            "a set-valued filter predicate".into(),
                        ));
                    };
                    members.push(Member {
                        value: Rc::clone(&m.value),
                        present: tm.mk_and([m.present, *keep]),
                    });
                }
                self.mk_set(members)
            }
            Kera::Map { var, set, expr } if self.set_encoding == SetEncoding::Native => {
                let base = self.set_as_arena(set, tm)?;
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let mapped = self.with_bound(var, Rc::clone(&m.value), expr, tm)?;
                    members.push(Member {
                        value: mapped,
                        present: m.present,
                    });
                }
                self.mk_set(members)
            }
            Kera::Filter { var, set, pred } => {
                let base = self.set(set, tm)?;
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let keep = self.with_bound(var, Rc::clone(&m.value), pred, tm)?;
                    let Value::Scalar(keep) = &*keep else {
                        return Err(EncodeError::Unsupported(
                            "a set-valued filter predicate".into(),
                        ));
                    };
                    members.push(Member {
                        value: Rc::clone(&m.value),
                        present: tm.mk_and([m.present, *keep]),
                    });
                }
                self.mk_set(members)
            }
            Kera::Map { var, set, expr } => {
                let base = self.set(set, tm)?;
                let mut members = Vec::with_capacity(base.members.len());
                for m in &base.members {
                    let mapped = self.with_bound(var, Rc::clone(&m.value), expr, tm)?;
                    members.push(Member {
                        value: mapped,
                        present: m.present,
                    });
                }
                self.mk_set(members)
            }

            // `UNION S` flattens one level: every candidate of every candidate,
            // present when both the inner set and the member are.
            // `SUBSET S` as a **value**: the full 2^n expansion over the
            // base's candidate list, bounded by `max_candidates` – the same
            // budget that guards every other blow-up, and for the same
            // reason: 2^n turns a large set into an out-of-memory kill
            // where the budget turns it into a named refusal. Members are
            // conditional exactly when the base's candidates are.
            //
            // Only the *value* needs the expansion. Membership took the
            // structural shortcut above, so a `SUBSET` that is only ever
            // tested never enumerates at all.
            Kera::Powerset(base) => {
                let cell = self.set(base, tm)?;
                // The base's size bounds the expansion (`POWERSET_BASE_MAX`),
                // counted over the base's **distinct ground values**: an
                // arena cell keeps its duplicates (`{one, two, 3, three,
                // three}` in `TestSets.tla`, which the set constructor
                // "will miss" on purpose), and two candidates that are one
                // value make one subset, not two.
                let mut distinct: Vec<Member> = Vec::with_capacity(cell.members.len());
                for m in &cell.members {
                    let dup = match &*m.value {
                        Value::Scalar(t) => distinct.iter().any(|d| match &*d.value {
                            Value::Scalar(u) => u == t || same_ground_value(*u, *t, tm),
                            _ => false,
                        }),
                        _ => false,
                    };
                    if !dup {
                        distinct.push(Member {
                            value: Rc::clone(&m.value),
                            present: m.present,
                        });
                    }
                }
                if distinct.len() > POWERSET_BASE_MAX {
                    return Err(EncodeError::Unsupported(format!(
                        "`SUBSET` of a set with {} members: a powerset is expanded \
                     up to 2^{} (its subsets are structured sets the solver \
                     relates pairwise)",
                        distinct.len(),
                        POWERSET_BASE_MAX
                    )));
                }
                let cell = SetCell { members: distinct };
                // Bit-parallel over the candidate list: `out` starts as the
                // one empty-subset candidate and each base member doubles it.
                let mut out = vec![Member {
                    value: Rc::new(Value::Set(SetCell {
                        members: Vec::new(),
                    })),
                    present: tm.mk_bool(true),
                }];
                for m in &cell.members {
                    if out.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    let mut next = Vec::with_capacity(out.len() * 2);
                    for sub in &out {
                        // Without this member.
                        next.push(Member {
                            value: Rc::clone(&sub.value),
                            present: sub.present,
                        });
                        // With it – its own presence guards the choice.
                        let Value::Set(inner) = &*sub.value else {
                            return Err(EncodeError::ShapeClash);
                        };
                        let mut members = inner.members.clone();
                        members.push(Member {
                            value: Rc::clone(&m.value),
                            present: m.present,
                        });
                        next.push(Member {
                            value: Rc::new(Value::Set(SetCell { members })),
                            present: tm.mk_and([sub.present, m.present]),
                        });
                    }
                    out = next;
                }
                self.mk_set(out)
            }
            Kera::BigUnion(a) => {
                let outer = self.set(a, tm)?;
                let mut members = Vec::new();
                for m in &outer.members {
                    // A member that is a native set term (`{}` encodes to
                    // `set.empty` at its sort; a set this encoder built is a
                    // union of guarded singletons) is read back into its
                    // candidates, as a quantifier over it would be.
                    let inner = match &*m.value {
                        Value::Set(inner) => Some(inner.clone()),
                        Value::Scalar(t) => self
                            .framed_candidates(*t, tm)
                            .or_else(|| self.candidates_of(*t, 0, tm))
                            .map(|members| SetCell { members }),
                        _ => None,
                    };
                    let Some(inner) = inner else {
                        return Err(EncodeError::NotEnumerable(
                            "`UNION` of something that is not a set of sets".into(),
                        ));
                    };
                    for k in &inner.members {
                        members.push(Member {
                            value: Rc::clone(&k.value),
                            present: tm.mk_and([m.present, k.present]),
                        });
                    }
                }
                self.mk_set(members)
            }

            // ======== tuples and records ========
            // Structural, not an SMT value: TLA+ tuples and records are
            // heterogeneous, so flattening them into an array would force
            // every component to one sort.
            // `<<…>>` is a tuple *and* a sequence – TLA+ does not distinguish
            // them – so which one it encodes to is decided by the sort the
            // caller's type inference gave this node, not by the term. `<<>>`
            // is the case that forces it: an empty tuple has no component to
            // take a sort from, and `history = <<>>` where `history` is a
            // `Seq(Str)` is comparing against the empty *sequence*.
            _ => Err(EncodeError::Unsupported(describe(term.as_ref()))),
        }
    }
}
