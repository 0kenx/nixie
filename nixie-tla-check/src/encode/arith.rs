//! Control-flow (`Ite`), equality (`Eq`), and arithmetic (`Arith`) encoding
//! arms split out of [`Encoder::go_inner`].

use super::*;

impl Encoder {
    pub(super) fn encode_ite(
        &mut self,
        _term: &KeraRef,
        c: &KeraRef,
        t: &KeraRef,
        e: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let c = self.go(c, tm)?;
        let (tv, ev) = (self.value(t, tm)?, self.value(e, tm)?);
        // An `IF` over values that are not one term, read part by
        // part. A function is a domain and a graph, and `IF c THEN f
        // ELSE g` is a function whose domain is `IF c THEN DOMAIN f
        // ELSE DOMAIN g` and whose graph is the same choice of
        // graphs – exact, since it is `f` or `g` whole. A set in
        // candidate form is the candidates of both sides, the one
        // side's present only where `c`, the other's only where
        // `~c`: membership is a disjunction over candidates, so a
        // value on both sides is counted twice and correctly.
        //
        // The lasso encoding writes one such `IF` for **every**
        // function-valued state variable (`__saved_f' = IF __InLoop'
        // = __InLoop THEN __saved_f ELSE f`), and refused it as "a
        // function where a single value is needed": no specification
        // with a function variable reached a liveness check
        // (`Bug2107.tla`, three cells of Apalache's suite).
        match (&*tv, &*ev) {
            (
                Value::Fun {
                    domain: dt,
                    array: at,
                },
                Value::Fun {
                    domain: de,
                    array: ae,
                },
            ) => {
                let domain = tm.mk_ite(c, *dt, *de);
                let array = tm.mk_ite(c, *at, *ae);
                Ok(Rc::new(Value::Fun { domain, array }))
            }
            (Value::Set(_), Value::Set(_))
            | (Value::Set(_), Value::Scalar(_))
            | (Value::Scalar(_), Value::Set(_)) => {
                let repr = |v: &Rc<Value>| match &**v {
                    Value::Set(cell) => Some(SetRepr::Arena(cell.clone())),
                    Value::Scalar(t) if self.element_sort_of(*t, tm).is_ok() => {
                        Some(SetRepr::Native(*t))
                    }
                    _ => None,
                };
                match (repr(&tv), repr(&ev)) {
                    (Some(x @ SetRepr::Native(_)), Some(y @ SetRepr::Native(_))) => {
                        let (SetRepr::Native(x), SetRepr::Native(y)) = (x, y) else {
                            unreachable!("matched Native above");
                        };
                        scalar(tm.mk_ite(c, x, y))
                    }
                    (Some(SetRepr::Arena(x)), Some(SetRepr::Arena(y))) => {
                        let mut members = Vec::new();
                        for m in &x.members {
                            members.push(Member {
                                value: Rc::clone(&m.value),
                                present: tm.mk_and([c, m.present]),
                            });
                        }
                        let not_c = tm.mk_not(c);
                        for m in &y.members {
                            members.push(Member {
                                value: Rc::clone(&m.value),
                                present: tm.mk_and([not_c, m.present]),
                            });
                        }
                        self.mk_set(members)
                    }
                    (Some(x), Some(y)) => {
                        // One side in each form: to the native form,
                        // as `set_pair` promotes – an arena set is a
                        // union of singletons, so it can always be
                        // written out, and a native one may be an
                        // opaque variable that has no candidates.
                        let (p, q) = match (&x, &y) {
                            (SetRepr::Native(p), SetRepr::Arena(q)) => {
                                let elem = self.element_sort_of(*p, tm)?;
                                (*p, self.native_set_of(&q.members, elem, tm)?)
                            }
                            (SetRepr::Arena(p), SetRepr::Native(q)) => {
                                let elem = self.element_sort_of(*q, tm)?;
                                (self.native_set_of(&p.members, elem, tm)?, *q)
                            }
                            _ => unreachable!("one side of each form, checked above"),
                        };
                        scalar(tm.mk_ite(c, p, q))
                    }
                    _ => Err(EncodeError::Unsupported(
                        "an `IF` over a set and a value of another shape".into(),
                    )),
                }
            }
            _ => {
                let t = self.reify(&tv, tm)?;
                let e = self.reify(&ev, tm)?;
                scalar(tm.mk_ite(c, t, e))
            }
        }
    }

    pub(super) fn encode_eq(
        &mut self,
        a: &KeraRef,
        b: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        // A function read out of a set, a record or a tuple is the
        // datatype term; compared with the pair form elsewhere, it
        // is unpacked first, and the equality is the pair's.
        let x = self.value(a, tm)?;
        let x = self.normalize_fun(x, tm)?;
        let y = self.value(b, tm)?;
        let y = self.normalize_fun(y, tm)?;
        let mixed = matches!(
            (&*x, &*y),
            (Value::Set(_), Value::Scalar(_)) | (Value::Scalar(_), Value::Set(_))
        );
        if mixed
            && let Ok((p, q)) = self.set_pair(a, b, tm)
            && let (SetRepr::Native(p), SetRepr::Native(q)) = (p, q)
        {
            return scalar(tm.mk_eq(p, q));
        }
        // A **sequence** compared with a tuple. `<<>>` is both, and
        // which one it encoded to depends on the sort inference gave
        // that literal – so `h = <<>>` can have a sequence on one side
        // and a structural tuple on the other. Comparing those as
        // different shapes would report two TLA+-equal values unequal,
        // which is a counterexample the specification does not have.
        //
        // Promoted rather than declined, the same way a mixed pair of
        // set representations is.
        if let Some((p, q)) = self.seq_pair(&x, &y, tm)? {
            return scalar(self.seq_eq(p, q, tm)?);
        }
        // Two sequences in the datatype shape: pointwise over their
        // windows, not the datatype's structural equality.
        if let (Value::Scalar(p), Value::Scalar(q)) = (&*x, &*y)
            && self
                .sort_of(*p, tm)
                .is_ok_and(|s| crate::sorts::seq_element(s, tm).is_some())
            && self
                .sort_of(*q, tm)
                .is_ok_and(|s| crate::sorts::seq_element(s, tm).is_some())
        {
            return scalar(self.seq_eq(*p, *q, tm)?);
        }
        let t = match eq_values(&x, &y, tm) {
            Some(t) => t,
            // Two values of one sort in two shapes – a record
            // variable against a record literal whose field is a
            // function, a tuple against a reified tuple: reified,
            // the datatype's equality is the componentwise one.
            None => {
                let p = self.reify(&x, tm)?;
                let q = self.reify(&y, tm)?;
                if self.sort_of(p, tm)? != self.sort_of(q, tm)? {
                    return Err(EncodeError::ShapeClash);
                }
                tm.mk_eq(p, q)
            }
        };
        scalar(t)
    }

    pub(super) fn encode_arith(
        &mut self,
        op: ArithOp,
        a: &KeraRef,
        b: &KeraRef,
        tm: &mut TermManager,
    ) -> Result<Rc<Value>> {
        nixie_core::stack_guard!(Err(EncodeError::StackBudgetExhausted));
        let x = self.go(a, tm)?;
        let y = self.go(b, tm)?;
        scalar(match op {
            ArithOp::Add => tm.mk_add([x, y]),
            ArithOp::Sub => tm.mk_sub(x, y),
            ArithOp::Mul => tm.mk_mul([x, y]),
            // SMT-LIB `div`/`mod` on Int are Euclidean, which is what
            // TLA+ requires for the positive divisors it defines.
            ArithOp::Div => tm.mk_div(x, y),
            ArithOp::Mod => tm.mk_mod(x, y),
            // `^` with a **ground** exponent is a product – exact,
            // linear once unfolded, and the only form with a value
            // the replay can confirm. A negative exponent is
            // undefined in TLA+ and refused; a symbolic one is
            // non-linear and declined by name rather than
            // approximated by an uninterpreted function whose models
            // nothing could replay.
            ArithOp::Exp => {
                // A ground base to a ground exponent is **one
                // literal**, the one the evaluator computes – so the
                // replay reads the same value by construction – up
                // to a budget on its size. Unfolding `2^256` as 256
                // multiplications refused it (`SafeMath.tla`); the
                // oracle folds it too (`ConstSimplifierBase`), up to
                // `Double.MaxValue`.
                // An exponent that is a read of a store chain at
                // a literal index (`__B[__y]` in the carried
                // `ProductBag`) is the stored value: the solver
                // has no reading of a product whose operand is an
                // `ite` over array reads, and the literal has
                // none of the problem.
                let x = read_at_a_literal(x, tm);
                let y = read_at_a_literal(y, tm);
                let a0 = ground_int(a).or_else(|| int_lit(x, tm));
                let b0 = ground_int(b).or_else(|| int_lit(y, tm));
                if let (Some(a0), Some(b0)) = (a0.clone(), b0.clone()) {
                    let lit = folded_power(a0, b0, tm)?;
                    return scalar(lit);
                }
                if b0.is_none() {
                    // A **symbolic** exponent is exact up to
                    // `POW_UNROLL` and uninterpreted beyond it, as
                    // `Guess` is "some member": `b^e` is the chain
                    // `e = 0 ? 1 : e = 1 ? b : … : e = K ? b^K : c`,
                    // `c` a rigid unknown constant. Apalache hands `^` to the
                    // SMT solver's nonlinear arithmetic; this is the
                    // same function where the exponent is small,
                    // and a proof is a proof over the larger set of
                    // models (any value for the tail), while a
                    // counterexample is replayed with the true
                    // `b^e` – one resting on the tail's arbitrary
                    // value is refused, `Unknown`, never a false
                    // `Error`.
                    return scalar(self.symbolic_power(x, y, tm));
                }
                let n = b0.expect("a ground exponent, as just tested");
                if n < num_bigint::BigInt::ZERO {
                    return Err(EncodeError::Unsupported(
                        "`^` with a negative exponent (undefined in TLA+)".into(),
                    ));
                }
                let Ok(exp) = u32::try_from(&n) else {
                    return Err(EncodeError::Unsupported(
                        "`^` with an exponent too large to unfold".into(),
                    ));
                };
                if exp > 64 {
                    return Err(EncodeError::Unsupported(
                        "`^` with an exponent above the unfolding budget of 64".into(),
                    ));
                }
                if exp == 0 {
                    tm.mk_int(1)
                } else {
                    let mut acc = x;
                    for _ in 1..exp {
                        acc = tm.mk_mul([acc, x]);
                    }
                    acc
                }
            }
        })
    }
}
