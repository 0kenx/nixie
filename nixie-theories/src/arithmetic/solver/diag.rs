//! `ArithSolver`: the diag half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl ArithSolver {
    /// Diagnostic: reset the theory-combination probe counters.
    #[cfg(feature = "std")]
    pub fn diag_reset(&mut self) {
        super::super::simplex::diag::reset();
    }

    /// Diagnostic: print the theory-combination probe counters.
    #[cfg(feature = "std")]
    pub fn diag_print(&mut self) {
        super::super::simplex::diag::print();
    }

    /// Diagnostic: print timing shares against total solve wall-clock (ns).
    #[cfg(feature = "std")]
    pub fn diag_print_timing(&mut self, total_ns: u64) {
        super::super::simplex::diag::print_timing(total_ns);
    }

    /// Debug-only (NIXIE_SCAN_VIOL): one-line description of a term's current
    /// arithmetic state – simplex var id, model value, lower/upper bounds,
    /// and whether the integral B&B snapshot supplies the value.
    #[cfg(debug_assertions)]
    pub fn debug_describe_term(&self, t: TermId) -> Option<String> {
        let &var = self.term_to_var.get(&t)?;
        let val = self.value(t);
        let lo = self
            .simplex
            .get_lower(var)
            .map(|b| format!("{:?}", b.value.narrow().map(|v| v.real)));
        let hi = self
            .simplex
            .get_upper(var)
            .map(|b| format!("{:?}", b.value.narrow().map(|v| v.real)));
        Some(format!(
            "{t:?}/v{var} val={val:?} lo={lo:?} hi={hi:?} lia_model={}",
            self.lia_model.contains_key(&var)
        ))
    }

    /// LP-implied integer range `[lo, hi]` for `term` over the simplex's
    /// current feasible region, by minimizing then maximizing the term with the
    /// primal simplex (`optimize_linexpr`).  Returns `None` if `term` is not a
    /// TEMP DIAG (item 51 hunt).
    pub fn debug_peek_crossing_lit(&self) -> Option<&Vec<u32>> {
        self.simplex.debug_peek_crossing()
    }

    /// Debug accessors for the `NIXIE_APROP_VERIFY` oracle dump: which
    /// store (tracker vs simplex) holds a variable's bound and its reasons.
    #[doc(hidden)]
    pub fn debug_prop_bound(&self, var: VarId, lower: bool) -> Option<(DeltaRational, TermId)> {
        if lower {
            self.prop_get_lower(var).map(|e| (e.value, e.reason))
        } else {
            self.prop_get_upper(var).map(|e| (e.value, e.reason))
        }
    }

    /// Debug: tracker + simplex bound state for a TERM (mapped through the
    /// arith-side `term_to_var`, the same map the derivation uses).
    /// Debug: a compact kind tag for one term (the reason-id resolver in
    /// the derive trace).
    /// Debug: replay `derive_expr_bound_reasons`'s per-term bound choice
    /// (side, value, reason ids) for both directions – the value-level
    /// trace for the `NIXIE_APROP_VERIFY` oracle.
    #[doc(hidden)]
    pub fn debug_derive_trace(&self, terms: &[(TermId, Rational64)]) -> String {
        use core::fmt::Write as _;
        let mut out = String::new();
        for &(t, coef) in terms {
            let Some(&v) = self.term_to_var.get(&t) else {
                let _ = write!(out, " {t:?}:no-var");
                continue;
            };
            let _ = write!(out, " {t:?}:v{v}");
            let lo: Option<(DeltaRational, Vec<String>, bool)> = self
                .prop_get_lower(v)
                .map(|e| (e.value, vec![format!("{:?}", e.reason)], false))
                .or_else(|| {
                    self.simplex.get_lower(v).and_then(|b| {
                        b.value.narrow().map(|val| {
                            (
                                val,
                                b.all_reasons()
                                    .map(|r| match self.reasons.get(r as usize) {
                                        Some(t) => format!("{r}:{t:?}"),
                                        None => format!("{r}:DANGLING"),
                                    })
                                    .collect::<Vec<_>>(),
                                true,
                            )
                        })
                    })
                });
            let hi: Option<(DeltaRational, Vec<String>, bool)> = self
                .prop_get_upper(v)
                .map(|e| (e.value, vec![format!("{:?}", e.reason)], false))
                .or_else(|| {
                    self.simplex.get_upper(v).and_then(|b| {
                        b.value.narrow().map(|val| {
                            (
                                val,
                                b.all_reasons()
                                    .map(|r| match self.reasons.get(r as usize) {
                                        Some(t) => format!("{r}:{t:?}"),
                                        None => format!("{r}:DANGLING"),
                                    })
                                    .collect::<Vec<_>>(),
                                true,
                            )
                        })
                    })
                });
            let fmt_b = |b: Option<(DeltaRational, Vec<String>, bool)>, want: &str| match b {
                Some((val, rts, sx)) => {
                    format!(
                        "{want}={val:?}/{}[{}]",
                        if sx { "SX" } else { "TR" },
                        rts.join(",")
                    )
                }
                None => format!("{want}=NONE"),
            };
            let _ = write!(
                out,
                " {t:?}*{coef}[{}{}]",
                fmt_b(lo, "lo"),
                fmt_b(hi, ",hi"),
            );
        }
        out
    }

    /// Debug: tracker (value, reason) pair per direction plus the simplex's
    /// live (lo, hi) values, all for one TERM.
    #[doc(hidden)]
    pub fn debug_term_bounds(&self, term: TermId) -> Option<DebugTermBounds> {
        let &v = self.term_to_var.get(&term)?;
        Some(DebugTermBounds {
            tracker_lo: self.debug_prop_bound(v, true),
            tracker_hi: self.debug_prop_bound(v, false),
            simplex: self.debug_simplex_bounds_simple(v),
        })
    }

    /// Debug: the simplex's live bounds (values only).
    #[doc(hidden)]
    pub fn debug_simplex_bounds_simple(
        &self,
        var: VarId,
    ) -> Option<(Option<DeltaRational>, Option<DeltaRational>)> {
        let lo = self.simplex.get_lower(var).and_then(|b| b.value.narrow());
        let hi = self.simplex.get_upper(var).and_then(|b| b.value.narrow());
        if lo.is_none() && hi.is_none() {
            None
        } else {
            Some((lo, hi))
        }
    }

    /// Debug: the simplex's live bounds for `var` (value, primary, aux len).
    #[doc(hidden)]
    pub fn debug_simplex_bounds(
        &self,
        var: VarId,
    ) -> Option<(Option<DeltaRational>, Option<DeltaRational>, usize, usize)> {
        let lo = self
            .simplex
            .get_lower(var)
            .and_then(|b| b.value.narrow().map(|v| (v, b.reason, b.aux_reasons.len())));
        let hi = self
            .simplex
            .get_upper(var)
            .and_then(|b| b.value.narrow().map(|v| (v, b.reason, b.aux_reasons.len())));
        match (lo, hi) {
            (None, None) => None,
            (l, h) => Some((
                l.map(|x| x.0),
                h.map(|x| x.0),
                l.map(|x| x.2).unwrap_or(0),
                h.map(|x| x.2).unwrap_or(0),
            )),
        }
    }
}
