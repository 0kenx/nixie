//! Standard-module `Kera::Opaque` operator encoding arms (`ToString`,
//! `Sequences`, `TLC`, `Gen`/`Guess`, `Bags`) split out of [`Encoder::go_inner`].

use super::*;
use std::sync::Arc;

impl Encoder {
    pub(super) fn encode_opaque(
        &mut self,
        term: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match term.as_ref() {
            Kera::Opaque(name, args) if name.as_str() == "ToString" && args.len() == 1 => {
                let Value::Scalar(t) = &*self.value(&args[0], tm)? else {
                    return Err(EncodeError::Unsupported(
                        "`ToString` of a structured value".into(),
                    ));
                };
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                // A literal prints here, so the query holds no conversion.
                let printed = match tm.get(t).map(|d| &d.kind) {
                    Some(nixie_core::TermKind::IntConst(n)) => Some(n.to_string()),
                    Some(nixie_core::TermKind::True) => Some("TRUE".to_string()),
                    Some(nixie_core::TermKind::False) => Some("FALSE".to_string()),
                    _ => None,
                };
                if let Some(printed) = printed {
                    scalar(tm.mk_string_lit(&printed))
                } else if sort == tm.sorts.int_sort {
                    let zero = tm.mk_int(num_bigint::BigInt::from(0));
                    let natural = tm.mk_ge(t, zero);
                    let digits = tm.mk_int_to_str(t);
                    let magnitude = tm.mk_neg(t);
                    let magnitude = tm.mk_int_to_str(magnitude);
                    let minus = tm.mk_string_lit("-");
                    let negative = tm.mk_str_concat(minus, magnitude);
                    scalar(tm.mk_ite(natural, digits, negative))
                } else if sort == tm.sorts.bool_sort {
                    let yes = tm.mk_string_lit("TRUE");
                    let no = tm.mk_string_lit("FALSE");
                    scalar(tm.mk_ite(t, yes, no))
                } else if sort == tm.sorts.string_sort() {
                    let quote = tm.mk_string_lit("\"");
                    let open = str_concat(quote, t, tm);
                    scalar(str_concat(open, quote, tm))
                } else {
                    Err(EncodeError::Unsupported(
                        "`ToString` of a value that is not an integer, a Boolean or a string"
                            .into(),
                    ))
                }
            }
            Kera::Opaque(name, args)
                if matches!(
                    (name.as_str(), args.len()),
                    ("Len", 1)
                        | ("__ApalacheSeqCapacity", 1)
                        | ("Append", 2)
                        | ("Head", 1)
                        | ("Tail", 1)
                        | ("\\o", 2)
                        | ("SubSeq", 3)
                        | ("FunAsSeq", 2)
                ) =>
            {
                self.encode_opaque_sequence(term, name, args, tm)
            }
            // TLC's tracing and assertion operators, encoded as `TLC.tla`
            // *defines* them rather than approximated:
            //
            //     Print(out, val)  == val
            //     PrintT(out)      == TRUE
            //     Assert(val, out) == IF val = TRUE THEN TRUE
            //                                       ELSE CHOOSE v : TRUE
            //
            // `out` is the string TLC would print. It cannot reach the value,
            // so it is deliberately not encoded: declining a specification
            // because its *message* has no encoding would be a refusal about
            // the wrong term.
            //
            // The `ELSE` branch is the whole difficulty. `CHOOSE v : TRUE` is
            // a value TLA+ leaves unspecified -- some fixed member of the
            // universe, the same one at every occurrence -- so a failing
            // `Assert` does **not** have the value `FALSE`. Encoding it as
            // `FALSE` would turn TLC's abort into a violation the
            // specification does not have; encoding it as `TRUE` would hide
            // one. It is encoded as a single shared free Boolean, which is
            // exactly what "unspecified" means and is the only reading that
            // neither manufactures nor hides a counterexample.
            //
            // The free Boolean is chosen by the solver *within the query*, so
            // a failing `Assert` under an invariant still reports a
            // `Violation` -- it means "there is a behaviour, and a reading of
            // the unspecified value, under which the invariant fails", which
            // is a genuine failure to establish it and is what TLC reports by
            // halting. In `Init` or `Next` the same freedom means the state is
            // *not* pruned, so no counterexample is deleted. That is the
            // asymmetry the rest of the encoder keeps: a `Violation` may be
            // spurious, `NoViolationWithin` stays sound.
            Kera::Opaque(name, args)
                if matches!(
                    (name.as_str(), args.len()),
                    ("Print", 2) | ("PrintT", 1) | ("Assert", 2)
                ) =>
            {
                match name.as_str() {
                    "PrintT" => scalar(tm.mk_bool(true)),
                    "Print" => self.value(&args[1], tm),
                    // `Assert`. Inference already unifies the condition with
                    // `BOOLEAN`, so `val = TRUE` is `val`; the check below is
                    // what makes that a fact rather than a belief.
                    _ => {
                        let encoded = self.value(&args[0], tm)?;
                        let Value::Scalar(cond) = &*encoded else {
                            return Err(EncodeError::Unsupported(
                                "`Assert` of a condition that is not a scalar".into(),
                            ));
                        };
                        let cond = *cond;
                        let bool_sort = tm.sorts.bool_sort;
                        if self.sort_of(cond, tm)? != bool_sort {
                            return Err(EncodeError::Unsupported(
                                "`Assert` of a condition that is not Boolean".into(),
                            ));
                        }
                        // One name for every occurrence: `CHOOSE` picks the
                        // same value each time it is written, and two
                        // independent free Booleans would let one failing
                        // `Assert` be read two ways at once.
                        let arbitrary = tm.mk_var(CHOOSE_ANY_BOOL, bool_sort);
                        scalar(tm.mk_or([cond, arbitrary]))
                    }
                }
            }

            // Standard-module operators whose meaning is arena-level.
            // Cardinality follows the set's representation too: the theory
            // decides it for a native set, the de-duplicating sum for an
            // arena one.
            // `IsABag(B) == \\A x \\in DOMAIN B : B[x] > 0` over the
            // function value, whose domain is carried. Kept as an operator
            // rather than desugared in the lowerer because the evaluator
            // answers it totally (`IsABag(42)` is FALSE, not an error).
            // `Gen(n)`: Apalache's generator of a value of the type the
            // inference gives the node – an arbitrary scalar, a set of at
            // most `n` arbitrary members, a function of at most `n` arbitrary
            // points – "under-constrained, so the model is the largest one
            // the bound admits". One fresh value per occurrence (`Bug2973.tla`:
            // `a = Gen(1), b = Gen(1), a /= b` is satisfiable), one per step
            // when it is written under a prime-bearing formula, like a
            // skolem witness. The bound is structural: each candidate is
            // guarded by a fresh Boolean, so the set's cardinality and the
            // function's domain are at most `n` by construction, and no
            // cardinality reasoning is needed to see it.
            Kera::Opaque(name, args) if name.as_str() == "Gen" && args.len() == 1 => {
                let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "`Gen` with no sort from the type inference".into(),
                    ));
                };
                let bound = ground_int(&args[0])
                    .and_then(|n| usize::try_from(n).ok())
                    .filter(|&n| n <= 64)
                    .ok_or_else(|| {
                        EncodeError::Unsupported(
                            "`Gen` of a bound that is not a small literal".into(),
                        )
                    })?;
                self.gen_value(sort, bound, tm)
            }
            // `Guess(S)`: Apalache's nondeterministic pick – a fresh member
            // of `S`; when `S` is empty, the *default value* of the element
            // sort (`DefaultValueFactory`: `0`, `FALSE`, the string `None`,
            // the empty set, the empty function), so that two occurrences
            // of one empty guess agree as Apalache's do (`TestGuessEmpty`:
            // `x <= 0 \/ x > 0` with `x == Guess({})`). Not its
            // `Apalache.tla` body, a `CHOOSE`: that fixes one member, and an
            // invariant that fails for another would hold for the fixed one.
            // A sort with no default (a record, a sequence) leaves the empty
            // case free: more behaviours than Apalache's, and a violation
            // found through one does not replay.
            Kera::Opaque(name, args) if name.as_str() == "Guess" && args.len() == 1 => {
                let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "`Guess` with no sort from the type inference".into(),
                    ));
                };
                let set_term = match self.set_repr(&args[0], tm)? {
                    SetRepr::Native(t) => t,
                    SetRepr::Arena(cell) => self.native_set_of(&cell.members, sort, tm)?,
                };
                let n = self.fresh;
                self.fresh = self.fresh.wrapping_add(1);
                let guess = tm.mk_var(&format!("@guess_{n}_at{}", self.step), sort);
                let member = tm.mk_set_member(guess, set_term);
                let otherwise = match default_value(sort, tm) {
                    Some(d) => {
                        let set_sort = tm.sorts.set(sort);
                        let empty = tm.mk_set_empty_at(set_sort);
                        let is_empty = tm.mk_eq(set_term, empty);
                        let is_default = tm.mk_eq(guess, d);
                        tm.mk_and([is_empty, is_default])
                    }
                    None => tm.mk_true(),
                };
                let either = tm.mk_or([member, otherwise]);
                self.side.push(either);
                scalar(guess)
            }
            // `$CaseNoMatch`: what Sany puts in a `CASE` with no `OTHER`
            // arm. TLA+ leaves the expression undefined there; Apalache
            // reads it as one fixed, unknown value of the arm's sort, and so
            // does this – a rigid constant, the same wherever it is written.
            // A behaviour through an unmatched arm is one TLA+ does not
            // have, so a violation found through it is replayed as the
            // undefined step it is (`Unknown`), and a proof over the larger
            // set of behaviours is a proof.
            Kera::Opaque(name, args) if name.as_str() == "$CaseNoMatch" && args.is_empty() => {
                let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
                    return Err(EncodeError::Unsupported(
                        "`$CaseNoMatch` with no sort from the type inference".into(),
                    ));
                };
                scalar(tm.mk_var(&format!("@case_no_match_{}", sort.0), sort))
            }
            // Apalache's own refusal, by its own message: the carried
            // community modules name the operators it does not support
            // this way (`MapThenFoldSet`, `FoldBag`, `TupleOf`, …), and the
            // checker fails at rewriting time when one is reached. Refused
            // here when reached, for the same reason and with the same words.
            Kera::Opaque(name, args)
                if name.as_str() == "__NotSupportedByModelChecker" && args.len() == 1 =>
            {
                let Kera::Str(what) = args[0].as_ref() else {
                    return Err(EncodeError::Unsupported(
                        "`__NotSupportedByModelChecker` with a non-literal message".into(),
                    ));
                };
                let what = what.clone();
                Err(EncodeError::Unsupported(format!(
                    "an operator Apalache's own modules refuse by the model checker: {what}"
                )))
            }
            Kera::Opaque(name, args) if matches!((name.as_str(), args.len()), ("IsABag", 1)) => {
                let f = self.value(&args[0], tm)?;
                let f = self.normalize_fun(f, tm)?;
                let Value::Fun { domain, array } = &*f else {
                    return Err(EncodeError::Unsupported(
                        "`IsABag` of something that is not a function".into(),
                    ));
                };
                let (domain, array) = (*domain, *array);
                let cell = self.candidates_of(domain, 0, tm).ok_or_else(|| {
                    EncodeError::NotEnumerable(
                        "`IsABag` over a domain with no candidate list".into(),
                    )
                })?;
                let zero = tm.mk_int(0);
                let mut conj = Vec::with_capacity(cell.len());
                for m in cell.iter() {
                    let Value::Scalar(k) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "a function domain whose members have no SMT sort".into(),
                        ));
                    };
                    let read = tm.mk_select(array, *k);
                    let positive = tm.mk_gt(read, zero);
                    conj.push(tm.mk_implies(m.present, positive));
                }
                scalar(tm.mk_and(conj))
            }
            Kera::Opaque(name, args)
                if matches!(
                    (name.as_str(), args.len()),
                    ("Cardinality", 1) | ("IsFiniteSet", 1)
                ) =>
            {
                // `Cardinality(a..b)` is arithmetic – `IF a <= b THEN
                // b - a + 1 ELSE 0` – rather than an enumeration, so a
                // symbolic bound costs nothing (Apalache's `ExprOptimizer`
                // does the same). Note `a..b` may be *empty*: TLA+ ranges
                // are empty when `a > b`, not ill-formed.
                if name.as_str() == "Cardinality"
                    && matches!(args[0].as_ref(), Kera::Range(_, _))
                    && let Kera::Range(lo, hi) = args[0].as_ref()
                {
                    let l = self.go(lo, tm)?;
                    let h = self.go(hi, tm)?;
                    let nonempty = tm.mk_le(l, h);
                    let one = tm.mk_int(1);
                    let span = tm.mk_sub(h, l);
                    let count = tm.mk_add([span, one]);
                    let zero = tm.mk_int(0);
                    return scalar(tm.mk_ite(nonempty, count, zero));
                }
                let repr = self.set_repr(&args[0], tm)?;
                match (name.as_str(), repr) {
                    // A subset witness over a set variable is a native
                    // intersection (issue #185), and its cardinality is
                    // counted over its base's candidates, as each
                    // enumerated subset's was: the theory's `set.card` is
                    // the weaker reading, and `Fix365_ExistsSubset.tla` –
                    // `\E X \in SUBSET S : Cardinality(X) >= 2 /\ S' = X`
                    // – came back undecided on it.
                    ("Cardinality", SetRepr::Native(set)) => {
                        match self.subset_witness_candidates(set, tm) {
                            Some(members) => {
                                let t = self.shape(cardinality(&SetCell { members }, tm))?;
                                scalar(t)
                            }
                            None => scalar(tm.mk_set_card(set)),
                        }
                    }
                    ("Cardinality", SetRepr::Arena(cell)) => {
                        let t = self.shape(cardinality(&cell, tm))?;
                        scalar(t)
                    }
                    // Every set either encoding can hold is finite: the arena
                    // by construction, and the theory is the theory of
                    // *finite* sets.
                    _ => scalar(tm.mk_bool(true)),
                }
            }
            // Every other construct has an arm: a new one fails to compile
            // here rather than declining unnamed.
            Kera::Opaque(_, _) => Err(EncodeError::Unsupported(describe(term.as_ref()))),
            _ => Err(EncodeError::Unsupported(describe(term.as_ref()))),
        }
    }

    fn encode_opaque_sequence(
        &mut self,
        term: &KeraRef,
        name: &Name,
        args: &[KeraRef],
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        // A sequence has two shapes here, and the operators take
        // either – the same discipline `set_repr` follows for sets.
        // `<<"a", "b">>` is a tuple *and* a sequence, and which one it
        // encoded to depends on the sort inference gave the literal;
        // an operator that only understood the datatype would decline
        // `Len(<<"a", "b">>)`, which is how this came up.
        let mut value = self.value(&args[0], tm)?;
        // TLC's strings are sequences of characters, and `\o` joins
        // two of them: the SMT string concatenation, exactly. Type
        // inference has already made both sides strings or neither.
        if name.as_str() == "\\o"
            && let Value::Scalar(lhs) = &*value
            && self.sort_of(*lhs, tm)? == tm.sorts.string_sort()
        {
            let lhs = *lhs;
            let Value::Scalar(rhs) = &*self.value(&args[1], tm)? else {
                return Err(EncodeError::Unsupported(
                    "`\\o` of a string and something that is not one".into(),
                ));
            };
            return scalar(str_concat(lhs, *rhs, tm));
        }
        value = self.normalize_fun(value, tm)?;
        // `SubSeq(literal, m, n)` with a symbolic bound: the literal
        // as the sequence datatype it also is, so that the window
        // arithmetic below applies – offset `m - 1`, length
        // `n - m + 1`, nothing copied. The element sort is the
        // literal's when inference gave it a sequence, else the one
        // sort every component has.
        if name.as_str() == "SubSeq"
            && let Value::Tuple(parts) = &*value
            && (ground_int(&args[1]).is_none() || ground_int(&args[2]).is_none())
        {
            let mut items = Vec::with_capacity(parts.len());
            for item in parts.clone() {
                items.push(self.reify(&item, tm)?);
            }
            let elem = match self
                .node_sorts
                .get(&Arc::as_ptr(&args[0]))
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
                    "`SubSeq` of a heterogeneous tuple with a symbolic bound".into(),
                ));
            };
            let sort = crate::sorts::seq_sort(elem, tm);
            let mut built = self.empty_seq(sort, elem, tm)?;
            for e in items {
                built = self.seq_append(built, e, sort, tm)?;
            }
            value = Rc::new(Value::Scalar(built));
        }
        if let Value::Tuple(items) = &*value {
            let items = items.clone();
            return match name.as_str() {
                "Len" | "__ApalacheSeqCapacity" => {
                    let n = i64::try_from(items.len()).map_err(|_| {
                        EncodeError::Unsupported("a sequence longer than i64".into())
                    })?;
                    scalar(tm.mk_int(num_bigint::BigInt::from(n)))
                }
                "Append" => {
                    let e = self.value(&args[1], tm)?;
                    let mut out = items;
                    out.push(e);
                    Ok(Rc::new(Value::Tuple(out)))
                }
                "Tail" => {
                    if items.is_empty() {
                        return Err(EncodeError::Unsupported(
                            "`Tail` of the empty sequence".into(),
                        ));
                    }
                    Ok(Rc::new(Value::Tuple(items[1..].to_vec())))
                }
                "SubSeq" => {
                    let (from, to) = (ground_int(&args[1]), ground_int(&args[2]));
                    let (Some(from), Some(to)) = (from, to) else {
                        return Err(EncodeError::Unsupported(
                            "`SubSeq` of a literal with a symbolic bound".into(),
                        ));
                    };
                    // TLA+ counts from 1, and an empty range is the
                    // empty sequence rather than an error.
                    let lo = usize::try_from(&from).unwrap_or(1).max(1);
                    let hi = usize::try_from(&to).unwrap_or(0).min(items.len());
                    let picked = if lo > hi {
                        Vec::new()
                    } else {
                        items[lo - 1..hi].to_vec()
                    };
                    Ok(Rc::new(Value::Tuple(picked)))
                }
                "\\o" => {
                    let rest = self.seq_items(&args[1], tm)?;
                    let mut out = items;
                    out.extend(rest);
                    Ok(Rc::new(Value::Tuple(out)))
                }
                // `Head(<<>>)` is undefined in TLA+. A structural
                // tuple has no value to offer for it and none is
                // invented.
                _ => items
                    .first()
                    .map(Rc::clone)
                    .ok_or_else(|| EncodeError::Unsupported("`Head` of the empty sequence".into())),
            };
        }
        // `FunAsSeq(f, len)` – the cast itself: a window of length
        // `len` at offset 0 over the function's own array, so
        // `s[i]` reads `f[i]` exactly and every read past `len` is
        // dead by the window's length. The element sort is the one
        // inference gave this term (`Seq(a)`); the array's own sort
        // must agree – the cast is exact or it is refused.
        if name.as_str() == "FunAsSeq" {
            let Value::Fun { array, .. } = &*value else {
                return Err(EncodeError::Unsupported(
                    "`FunAsSeq` applied to something that is not a function".into(),
                ));
            };
            let array = *array;
            let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
                return Err(EncodeError::Unsupported(
                    "`FunAsSeq` whose element sort was not inferred".into(),
                ));
            };
            let Some(elem) = crate::sorts::seq_element(sort, tm) else {
                return Err(EncodeError::Unsupported(
                    "`FunAsSeq` whose inferred sort is not a sequence".into(),
                ));
            };
            let array_sort = self.sort_of(array, tm)?;
            match tm.sorts.get(array_sort).map(|s| s.kind.clone()) {
                Some(nixie_core::SortKind::Array { domain, range })
                    if domain == tm.sorts.int_sort && range == elem => {}
                _ => {
                    return Err(EncodeError::Unsupported(
                        "`FunAsSeq` over a function whose array is not Int-keyed at the \
                         sequence's element sort"
                            .into(),
                    ));
                }
            }
            let len = self.go(&args[1], tm)?;
            let zero = tm.mk_int(num_bigint::BigInt::from(0));
            let seq_sort = crate::sorts::seq_sort(elem, tm);
            let ctor = tm
                .sorts
                .datatype_name(seq_sort)
                .ok_or(EncodeError::ShapeClash)?
                .to_string();
            return scalar(tm.mk_dt_constructor(&ctor, [zero, len, array], seq_sort));
        }
        // A function on a finite, fully present domain is the
        // sequence of its values – `__ApalacheMkSeq`'s result, which
        // the carried modules hand to `SubSeq` – read here as the
        // `FunAsSeq` cast at the domain's size. The element sort is
        // the array's range, which must agree with the one inference
        // gave the term.
        let seq_value: Rc<Value> = match &*value {
            Value::Fun { domain, array } => {
                let members = self.candidates_of(*domain, 0, tm).ok_or_else(|| {
                    EncodeError::NotEnumerable(
                        "a function over a domain with no candidate list, read as a \
                         sequence"
                            .into(),
                    )
                })?;
                if !members_all_present(&members, tm) {
                    return Err(EncodeError::Unsupported(
                        "a function over a guarded domain, read as a sequence".into(),
                    ));
                }
                let n = i64::try_from(members.len())
                    .map_err(|_| EncodeError::Unsupported("a sequence longer than i64".into()))?;
                let array_sort = self.sort_of(*array, tm)?;
                let Some(nixie_core::SortKind::Array {
                    domain,
                    range: elem,
                }) = tm.sorts.get(array_sort).map(|s| s.kind.clone())
                else {
                    return Err(EncodeError::Unsupported(
                        "a function read as a sequence whose graph is not an array".into(),
                    ));
                };
                if domain != tm.sorts.int_sort {
                    return Err(EncodeError::Unsupported(
                        "a function read as a sequence whose array is not Int-keyed".into(),
                    ));
                }
                // When inference gave the term a sort, it is this one.
                if let Some(given) = self.node_sorts.get(&Arc::as_ptr(term)).copied()
                    && crate::sorts::seq_element(given, tm) != Some(elem)
                {
                    return Err(EncodeError::Unsupported(
                        "a function read as a sequence at another element sort than its \
                         graph's"
                            .into(),
                    ));
                }
                let sort = crate::sorts::seq_sort(elem, tm);
                let ctor = tm
                    .sorts
                    .datatype_name(sort)
                    .ok_or(EncodeError::ShapeClash)?
                    .to_string();
                let zero = tm.mk_int(num_bigint::BigInt::from(0));
                let len = tm.mk_int(num_bigint::BigInt::from(n));
                Rc::new(Value::Scalar(tm.mk_dt_constructor(
                    &ctor,
                    [zero, len, *array],
                    sort,
                )))
            }
            _ => Rc::clone(&value),
        };
        let Value::Scalar(target) = &*seq_value else {
            return Err(EncodeError::Unsupported(format!(
                "`{name}` applied to something that is not a sequence"
            )));
        };
        let target = *target;
        let sort = self.sort_of(target, tm)?;
        let Some(elem) = crate::sorts::seq_element(sort, tm) else {
            return Err(EncodeError::Unsupported(format!(
                "`{name}` applied to something that is not a sequence"
            )));
        };
        match name.as_str() {
            "Len" | "__ApalacheSeqCapacity" => scalar(self.seq_len(target, tm)),
            "Append" => {
                let v = self.value(&args[1], tm)?;
                let e = self.reify(&v, tm)?;
                if self.sort_of(e, tm)? != elem {
                    return Err(EncodeError::Unsupported(
                        "`Append` of a value at the wrong element sort".into(),
                    ));
                }
                let out = self.seq_append(target, e, sort, tm)?;
                scalar(out)
            }
            // `Tail(s)` moves the window forward by one and shortens
            // it. Nothing is copied and no element moves, which is the
            // whole reason the offset is in the representation.
            //
            // TLA+ leaves `Tail(<<>>)` undefined, and so does this: the
            // length becomes `-1`, a sequence nothing can read from,
            // rather than an error about a state the specification may
            // never reach.
            "Tail" => {
                let off = self.seq_off(target, tm);
                let len = self.seq_len(target, tm);
                let fun = self.seq_fun(target, elem, tm);
                let one = tm.mk_int(num_bigint::BigInt::from(1));
                let minus = tm.mk_int(num_bigint::BigInt::from(-1));
                let off2 = tm.mk_add([off, one]);
                let len2 = tm.mk_add([len, minus]);
                let name = tm
                    .sorts
                    .datatype_name(sort)
                    .ok_or(EncodeError::ShapeClash)?
                    .to_string();
                scalar(tm.mk_dt_constructor(&name, [off2, len2, fun], sort))
            }
            // `SubSeq(s, m, n)` moves the window and resizes it:
            // element `i` of the result is element `m + i - 1` of `s`,
            // so the offset gains `m - 1` and the length becomes
            // `n - m + 1`. Nothing is copied, for the same reason
            // `Tail` copies nothing – and `Tail` is exactly
            // `SubSeq(s, 2, Len(s))`.
            //
            // The bounds may be symbolic: they are arithmetic on the
            // offset and the length, not a count of anything that has
            // to be enumerated.
            "SubSeq" => {
                let from = self.go(&args[1], tm)?;
                let to = self.go(&args[2], tm)?;
                let off = self.seq_off(target, tm);
                let fun = self.seq_fun(target, elem, tm);
                let one = tm.mk_int(num_bigint::BigInt::from(1));
                let minus = tm.mk_int(num_bigint::BigInt::from(-1));
                let shift = tm.mk_add([from, minus]);
                let off2 = tm.mk_add([off, shift]);
                let span = tm.mk_sub(to, from);
                let len2 = tm.mk_add([span, one]);
                let name = tm
                    .sorts
                    .datatype_name(sort)
                    .ok_or(EncodeError::ShapeClash)?
                    .to_string();
                scalar(tm.mk_dt_constructor(&name, [off2, len2, fun], sort))
            }
            // `s \o t` where `t` is a *literal*, which is the only
            // shape a bounded encoding can take exactly: appending its
            // elements one at a time. Concatenating two symbolic
            // sequences needs their lengths known, and is declined
            // rather than approximated.
            "\\o" => {
                let rest = self.seq_items(&args[1], tm)?;
                let mut out = target;
                for item in rest {
                    // A record or a tuple element arrives *structural*
                    // – field by field – and a sequence holds one term
                    // per element, so it is reified into its datatype
                    // here. This is the ordinary crossing between the
                    // two forms, not a special case: a queue of
                    // records is the shape every generated
                    // specification uses.
                    let e = self.reify(&item, tm)?;
                    out = self.seq_append(out, e, sort, tm)?;
                }
                scalar(out)
            }
            // `Head(s)` is `s[1]`. TLA+ leaves it *undefined* on the
            // empty sequence, and so does this: the array's value
            // there is whatever the base holds, which is an
            // unconstrained term – some value, never a chosen one.
            _ => {
                let one = tm.mk_int(num_bigint::BigInt::from(1));
                let at = self.seq_at(target, one, sort, tm)?;
                scalar(at)
            }
        }
    }
}
