//! Check the whole numeric arrangement that an array candidate relies on.

use super::*;
use num_rational::BigRational;

impl TheoryManager<'_> {
    fn exact_interface_value(&self, term: TermId) -> Option<BigRational> {
        let node = self.manager.get(term)?;
        if node.sort != self.manager.sorts.int_sort && node.sort != self.manager.sorts.real_sort {
            return None;
        }
        match &node.kind {
            TermKind::IntConst(v) => Some(BigRational::from_integer(v.clone())),
            TermKind::RealConst(v) => {
                Some(BigRational::new((*v.numer()).into(), (*v.denom()).into()))
            }
            _ => self.theories.arith_ref().value_exact(term),
        }
    }

    /// Model-equal arguments may be merged only as a temporary candidate.
    /// Ask CDCL for care splits if that partition conflicts, disagrees with
    /// numeric results, or induces new array equalities whose read consequences
    /// have not been refined. Compatible scalar partitions need no extra atoms.
    pub(super) fn check_array_numeric_partition(&mut self) {
        self.split_arguments_of_distinguished_applications();
        let mut terms: Vec<_> = self
            .theories
            .euf()
            .app_argument_terms()
            .into_iter()
            .collect();
        terms.sort_unstable();
        let mut groups: FxHashMap<(BigRational, nixie_core::SortId), TermId> = FxHashMap::default();
        let mut pairs = Vec::new();
        for term in terms {
            let Some(node) = self.manager.get(term) else {
                continue;
            };
            if node.sort != self.manager.sorts.int_sort && node.sort != self.manager.sorts.real_sort
            {
                continue;
            }
            let Some(value) = self.exact_interface_value(term) else {
                continue;
            };
            let Some(first) = groups.get(&(value.clone(), node.sort)).copied() else {
                groups.insert((value, node.sort), term);
                continue;
            };
            let (Some(a), Some(b)) = (
                self.theories.euf().term_to_node(first),
                self.theories.euf().term_to_node(term),
            ) else {
                continue;
            };
            // A pair the e-graph keeps apart is an arrangement CDCL has
            // already decided (or a disequality the formula states): the
            // arithmetic model reads both at one value only because it has
            // no order atom between them yet, and that is the model
            // builder's to separate, not a merge to ask about.  Asked for
            // again after its split was decided false, the pair came back
            // with the same request and no atom to add, and the round read
            // that as exhaustion (the token ring's deadlock query under
            // relevancy answered `unknown` where the plain search says `sat`).
            if !self.theories.euf().are_equal_immutable(a, b)
                && !self.theories.euf().are_proven_disequal(a, b)
            {
                pairs.push((first, term));
            }
        }
        if pairs.is_empty() {
            return;
        }
        // Before/after class comparison keeps array equality obligations out
        // of a scratch scope: the ordinary array refinement must see them.
        let array_classes: Vec<_> = self
            .theories
            .euf()
            .all_node_indices()
            .filter_map(|node| {
                let term = self.theories.euf().node_term(node)?;
                let sort = self.manager.sorts.get(self.manager.get(term)?.sort)?;
                if matches!(sort.kind, nixie_core::SortKind::Array { .. }) {
                    Some((node, self.theories.euf().find_immutable(node)))
                } else {
                    None
                }
            })
            .collect();
        self.theories.euf().push();
        let mut needs_split = false;
        for &(a, b) in &pairs {
            let (Some(na), Some(nb)) = (
                self.theories.euf().term_to_node(a),
                self.theories.euf().term_to_node(b),
            ) else {
                needs_split = true;
                break;
            };
            if self.theories.euf().merge(na, nb, b).is_err() {
                needs_split = true;
                break;
            }
        }
        if self.theories.euf().check_conflicts().is_some() {
            needs_split = true;
        }
        let mut array_witness = FxHashMap::default();
        for (node, old_class) in array_classes {
            if needs_split {
                break;
            }
            let class = self.theories.euf().find_immutable(node);
            if let Some(old) = array_witness.insert(class, old_class)
                && old != old_class
            {
                needs_split = true;
            }
        }
        let mut numeric_witness: FxHashMap<u32, BigRational> = FxHashMap::default();
        let nodes: Vec<_> = self.theories.euf().all_node_indices().collect();
        for node in nodes {
            if needs_split {
                break;
            }
            let Some(term) = self.theories.euf().node_term(node) else {
                continue;
            };
            let Some(value) = self.exact_interface_value(term) else {
                continue;
            };
            let class = self.theories.euf().find_immutable(node);
            if let Some(old) = numeric_witness.insert(class, value.clone())
                && old != value
            {
                needs_split = true;
            }
        }
        self.theories.euf().pop();
        if needs_split {
            self.arrangement_splits.extend(pairs);
        }
    }

    /// A committed `f(A) ≠ f(B)` says its arguments differ, and a model in
    /// which `A` and `B` are one value is no model.  The plain search
    /// decides `(= A B)` in its own descent – a care split, or a free choice
    /// – and the conflict `A = B → f(A) = f(B)` teaches it `A ≠ B`, which
    /// the array theory's extensionality then turns into a differing read.
    /// Under the relevancy search nothing needs that equality: it has no
    /// clause (congruence lives in the e-graph), its sort has no
    /// trichotomy, and so it stayed unassigned while the model builder gave
    /// the two rows one value – two spellings of `((as const ..) ea)`, read
    /// equal by the printed-model net, `(distinct (h (select a x)) (h
    /// (select a y)))` false on a `sat`.  The disequality is read through
    /// the e-graph: its sides are often the purification proxies of the two
    /// results, and the applications are the members of their classes.
    /// Numeric arguments are the care graph's
    /// (`arrange_model_equal_pairs`, by arithmetic value); every other sort
    /// is asked for here, by structure alone.
    fn split_arguments_of_distinguished_applications(&mut self) {
        // The plain search decides these equalities itself.
        if self.round.knobs.sat_relevancy == 0 {
            return;
        }
        for (l, r) in self.theories.euf().live_diseq_pairs() {
            let (Some(nl), Some(nr)) = (
                self.theories.euf().term_to_node(l),
                self.theories.euf().term_to_node(r),
            ) else {
                continue;
            };
            let (rl, rr) = (
                self.theories.euf().find_immutable(nl),
                self.theories.euf().find_immutable(nr),
            );
            let left = self.theories.euf().class_members(rl);
            let right = self.theories.euf().class_members(rr);
            for &al in &left {
                let Some(fl) = self.theories.euf().node_func(al) else {
                    continue;
                };
                // One argument: `f(A) ≠ f(B)` is `A ≠ B`.  With more, the
                // two tuples differ, which says no single argument does –
                // and the reads of the array theory are all binary.
                if self
                    .theories
                    .euf()
                    .node_args(al)
                    .is_some_and(|args| args.len() != 1)
                {
                    continue;
                }
                for &ar in &right {
                    if self.theories.euf().node_func(ar) != Some(fl) {
                        continue;
                    }
                    let largs = self
                        .theories
                        .euf()
                        .node_args(al)
                        .cloned()
                        .unwrap_or_default();
                    let rargs = self
                        .theories
                        .euf()
                        .node_args(ar)
                        .cloned()
                        .unwrap_or_default();
                    for (&a, &b) in largs.iter().zip(rargs.iter()) {
                        if a == b || self.theories.euf().are_equal_immutable(a, b) {
                            continue;
                        }
                        let (Some(ta), Some(tb)) = (
                            self.theories.euf().node_term(a),
                            self.theories.euf().node_term(b),
                        ) else {
                            continue;
                        };
                        let decided = self.tables.term_to_var.iter().any(|(&atom, &var)| {
                            matches!(
                                self.manager.get(atom).map(|d| &d.kind),
                                Some(TermKind::Eq(x, y))
                                    if (*x, *y) == (ta, tb) || (*x, *y) == (tb, ta)
                            ) && self.is_level_assigned(var)
                        });
                        // Numeric arguments are the care graph's (by arithmetic
                        // value, `arrange_model_equal_pairs` and the grouping
                        // below); constants apart are not a question.
                        let numeric = |t: TermId| {
                            self.manager.get(t).is_some_and(|d| {
                                d.sort == self.manager.sorts.int_sort
                                    || d.sort == self.manager.sorts.real_sort
                            })
                        };
                        if decided
                            || numeric(ta)
                            || self.theories.euf().are_proven_disequal(a, b)
                            || self.theories.euf().classes_value_apart(a, b)
                        {
                            continue;
                        }
                        self.arrangement_splits.push((ta, tb));
                    }
                }
            }
        }
    }
}
