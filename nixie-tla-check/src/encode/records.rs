//! Tuple, record, variant, `RecordSet`, and Cartesian product (`Times`)
//! encoding arms split out of [`Encoder::go_inner`].

use super::*;
use std::sync::Arc;

impl Encoder {
    pub(super) fn encode_tuple_record_variant(
        &mut self,
        term: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        match term.as_ref() {
            Kera::Tuple(xs)
                if self
                    .node_sorts
                    .get(&Arc::as_ptr(term))
                    .copied()
                    .and_then(|s| crate::sorts::seq_element(s, tm))
                    .is_some() =>
            {
                let Some(sort) = self.node_sorts.get(&Arc::as_ptr(term)).copied() else {
                    return Err(EncodeError::ShapeClash);
                };
                let Some(elem) = crate::sorts::seq_element(sort, tm) else {
                    return Err(EncodeError::ShapeClash);
                };
                let mut seq = self.empty_seq(sort, elem, tm)?;
                for x in xs {
                    let v = self.value(x, tm)?;
                    let v = self.reify_at(&v, elem, tm)?;
                    seq = self.seq_append(seq, v, sort, tm)?;
                }
                scalar(seq)
            }
            Kera::Tuple(xs) => {
                let mut parts = Vec::with_capacity(xs.len());
                for x in xs {
                    parts.push(self.value(x, tm)?);
                }
                Ok(Rc::new(Value::Tuple(parts)))
            }
            Kera::Record(fs) => {
                let mut fields = std::collections::BTreeMap::new();
                for (k, v) in fs {
                    fields.insert(k.to_string(), self.value(v, tm)?);
                }
                Ok(Rc::new(Value::Record(fields)))
            }
            // ======== variants (issue #17) ========
            // `Variant("Tag", v)`: the datatype constructor application.
            // The sort is the row's datatype, supplied by inference (the
            // node cannot sort itself: a one-tag node does not know the
            // union it flows into), and the payload is reified to the
            // constructor's payload sort – a structural payload (a record)
            // becomes the datatype term it is.
            Kera::Variant { tag, value } => {
                let v = self.value(value, tm)?;
                let sort = self
                    .node_sorts
                    .get(&Arc::as_ptr(term))
                    .copied()
                    .ok_or_else(|| {
                        EncodeError::Unsupported(
                            "`Variant` whose variant row has no sort yet".into(),
                        )
                    })?;
                let payload_sort = crate::sorts::variant_ctor_payload(sort, tag.as_str(), tm)
                    .ok_or_else(|| {
                        EncodeError::Unsupported(format!(
                            "`Variant(\"{tag}\")` on a row that has no such tag"
                        ))
                    })?;
                let payload = self.reify(&v, tm)?;
                if self.sort_of(payload, tm)? != payload_sort {
                    return Err(EncodeError::Unsupported(format!(
                        "`Variant(\"{tag}\")` whose payload is not at the tag's sort"
                    )));
                }
                scalar(tm.mk_dt_constructor(&format!("@v_{tag}"), [payload], sort))
            }
            // `VariantTag(v)`: a chain of testers, one per constructor of the
            // row's datatype. The final arm is the last tag – the chain
            // covers every constructor, so the solver never reaches it.
            Kera::VariantTag(v) => {
                let target = self.value(v, tm)?;
                let Value::Scalar(t) = &*target else {
                    return Err(EncodeError::Unsupported(
                        "`VariantTag` of a value that is not a variant".into(),
                    ));
                };
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                let tags = variant_tags(sort, tm).ok_or_else(|| {
                    EncodeError::Unsupported(
                        "`VariantTag` of a value whose sort is not a variant row".into(),
                    )
                })?;
                let [first, rest @ ..] = tags.as_slice() else {
                    return Err(EncodeError::Unsupported(
                        "`VariantTag` of an empty variant row".into(),
                    ));
                };
                let mut out = tm.mk_string_lit(first);
                for tag in rest {
                    let tester = tm.mk_dt_tester(&format!("@v_{tag}"), t);
                    let lit = tm.mk_string_lit(tag);
                    out = tm.mk_ite(tester, lit, out);
                }
                scalar(out)
            }
            // `VariantGet{tag, v, or_else}`: the payload selector. On the
            // wrong tag, the selector is an SMT datatype accessor off its
            // own constructor – underspecified by the theory, which is
            // exactly the "fresh unconstrained value, never a fixed
            // default" the issue asks for. `or_else` turns it into the
            // given value under a tester.
            Kera::VariantGet {
                tag,
                value,
                or_else,
            } => {
                let target = self.value(value, tm)?;
                let Value::Scalar(t) = &*target else {
                    return Err(EncodeError::Unsupported(
                        "`VariantGet` of a value that is not a variant".into(),
                    ));
                };
                let t = *t;
                let sort = self.sort_of(t, tm)?;
                let payload_sort = crate::sorts::variant_ctor_payload(sort, tag.as_str(), tm)
                    .ok_or_else(|| {
                        EncodeError::Unsupported(format!(
                            "`VariantGet` on a variant row without the tag `{tag}`"
                        ))
                    })?;
                let selected = tm.mk_dt_selector("@vp", t, payload_sort);
                let Some(e) = or_else else {
                    return scalar(selected);
                };
                let ev = self.value(e, tm)?;
                let eterm = self.reify(&ev, tm)?;
                if self.sort_of(eterm, tm)? != payload_sort {
                    return Err(EncodeError::Unsupported(
                        "`VariantGetOrElse` whose default is not at the tag's sort".into(),
                    ));
                }
                let tester = tm.mk_dt_tester(&format!("@v_{tag}"), t);
                scalar(tm.mk_ite(tester, selected, eterm))
            }
            // `VariantFilter("Tag", S)`: the candidates of `S`, kept under
            // the tag's tester and mapped to their payloads. A filter and a
            // map in one pass – exact, because the tester decides and the
            // payload selector reads the same constructor.
            Kera::VariantFilter { tag, set } => {
                let cell = self.set(set, tm)?;
                let mut members = Vec::with_capacity(cell.members.len());
                for m in &cell.members {
                    let Value::Scalar(t) = &*m.value else {
                        return Err(EncodeError::Unsupported(
                            "`VariantFilter` over a non-variant member".into(),
                        ));
                    };
                    let t = *t;
                    let sort = self.sort_of(t, tm)?;
                    let payload_sort = crate::sorts::variant_ctor_payload(sort, tag.as_str(), tm)
                        .ok_or_else(|| {
                        EncodeError::Unsupported(format!(
                            "`VariantFilter` on a variant row without the tag `{tag}`"
                        ))
                    })?;
                    let tester = tm.mk_dt_tester(&format!("@v_{tag}"), t);
                    let present = tm.mk_and([m.present, tester]);
                    members.push(Member {
                        value: scalar_clone(tm.mk_dt_selector("@vp", t, payload_sort)),
                        present,
                    });
                }
                self.mk_set(members)
            }
            // `[a : S, b : T]` is the set of records with one field drawn from
            // each set – a cartesian product over the field sets.
            Kera::RecordSet(fs) => {
                /// A partial record under construction, with the guard that
                /// says every field chosen so far is really in its set.
                type Partial = (Vec<(String, Rc<Value>)>, TermId);
                let mut combos: Vec<Partial> = vec![(Vec::new(), tm.mk_bool(true))];
                for (name, set) in fs {
                    let cell = self.set(set, tm)?;
                    let mut next = Vec::new();
                    for (prefix, guard) in &combos {
                        for m in &cell.members {
                            let mut fields = prefix.clone();
                            fields.push((name.to_string(), Rc::clone(&m.value)));
                            next.push((fields, tm.mk_and([*guard, m.present])));
                        }
                    }
                    if next.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    combos = next;
                }
                let members = combos
                    .into_iter()
                    .map(|(fields, present)| Member {
                        value: Rc::new(Value::Record(fields.into_iter().collect())),
                        present,
                    })
                    .collect();
                self.mk_set(members)
            }
            // `A \X B \X ...` is the set of tuples, one component per set.
            Kera::Times(sets) => {
                let mut combos: Vec<(Vec<Rc<Value>>, TermId)> =
                    vec![(Vec::new(), tm.mk_bool(true))];
                for set in sets {
                    let cell = self.set(set, tm)?;
                    let mut next = Vec::new();
                    for (prefix, guard) in &combos {
                        for m in &cell.members {
                            let mut parts = prefix.clone();
                            parts.push(Rc::clone(&m.value));
                            next.push((parts, tm.mk_and([*guard, m.present])));
                        }
                    }
                    if next.len() > self.max_candidates {
                        return Err(EncodeError::TooManyCandidates {
                            limit: self.max_candidates,
                        });
                    }
                    combos = next;
                }
                let members = combos
                    .into_iter()
                    .map(|(parts, present)| Member {
                        value: Rc::new(Value::Tuple(parts)),
                        present,
                    })
                    .collect();
                self.mk_set(members)
            }

            // ======== binders over a set ========
            // Instantiated, not quantified: one copy of the body per candidate.
            // A domain with no candidate list – a native set the solver
            // owns, `1..n` for a symbolic `n`, the domain of a sequence –
            // is quantified instead ([`Self::quantify_symbolic`]): exact for
            // the satisfiability questions a violation asks, and the
            // solver's own `Unknown` where a model of a universal cannot be
            // certified. Declining was the only alternative.
            _ => Err(EncodeError::Unsupported(describe(term.as_ref()))),
        }
    }
}
