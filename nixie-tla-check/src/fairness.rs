//! Fairness assumptions on the lasso (issue #47).
//!
//! A `SPECIFICATION` is often written `Init /\ [][Next]_vars /\ WF_vars(Next)`,
//! or with the per-process idiom `\A self \in Node : WF_vars(step(self))`. A
//! lasso search that ignored the conjunct would report an **unfair** lasso –
//! one that stutters forever with an action enabled, say – as a behaviour of
//! the specification, and so as a counterexample to a liveness property the
//! specification keeps. Up to now the checker declined a temporal property
//! under fairness, by name. This module assumes it.
//!
//! # What a fairness condition says of a lasso
//!
//! On a lasso – a prefix, then a cycle repeated forever – `WF_v(A)` and
//! `SF_v(A)` are statements about the cycle alone:
//!
//! ```text
//! WF_v(A) is violated  iff  A is enabled at EVERY cycle state  and  no cycle step is an <A>_v step
//! SF_v(A) is violated  iff  A is enabled at SOME cycle state  and  no cycle step is an <A>_v step
//! ```
//!
//! (`ENABLED <A>_v` at a state `s` is "some next state `s''` has
//! `A(s, s'') /\ s'' != s` on the subscript's variables"; `<A>_v` is the
//! same with the step actually taken.) A lasso is a behaviour of the
//! specification only if no fairness conjunct is violated, so the lasso
//! search must report a violating lasso **only when it is fair**.
//!
//! # Both are checked exactly, on the concrete cycle
//!
//! The one statement about a cycle a bounded query can make exactly is a
//! **positive** one: `__fair_taken_i' = __fair_taken_i \/ (InLoop' /\
//! <A>_v)` accumulates over the unrolling and, at the close, says whether a
//! cycle step took the action (an existential inside `A` is in positive
//! polarity there, which the skolemizing pass handles exactly). What a
//! fairness assumption must *exclude* is the negation of such a statement –
//! "enabled somewhere in the cycle and taken nowhere", or "enabled
//! everywhere and taken nowhere" – and `ENABLED` is a statement about
//! **all** next states: `A(s, s'')` with a free `s''` is satisfied by any
//! `s''` where the action fails, so a free shadow copy of the state claims
//! "not enabled" wherever the solver likes. (A first version tried exactly
//! that for strong fairness; it excluded nothing, and every candidate
//! reached the concrete check below.)
//!
//! So a fairness instance constrains the symbolic query only through
//! `taken`, and every candidate lasso is **examined** on its concrete cycle
//! (`Bmc::fairness_of`): `taken` by the evaluator on every cycle step,
//! and `ENABLED` by the solver on each cycle state, the state pinned into
//! `A` as literals ([`enabled`]). A lasso found unfair is ruled out by a
//! clause with the evidence the examination produced: for `WF`, every lasso
//! whose cycle stays within the states just found enabling (they all
//! enable, concretely); for `SF`, every lasso whose cycle **contains** one
//! of them; and, in both, that takes no step of the action. The search
//! resumes at the same depth.
//!
//! The direction of each step is the safe one. A reported lasso satisfied
//! every assumption on its concrete cycle; an assumption that could not be
//! evaluated exactly is `Unknown`, never dropped; an unfair lasso that could
//! not be ruled out is `Unknown` too, never reported and never dismissed.
//!
//! # Quantified fairness
//!
//! `\A p \in P : WF_v(A(p))` is instantiated per candidate of `P` – one
//! instance each, guarded by `c \in P` – so `P` must have statically known
//! members (a literal, a pinned `CONSTANT`, a ground range); a domain
//! without them is declined by name, as `\A` over an unconstrained set
//! always is here.

use std::collections::HashMap;
use std::sync::Arc;

use nixie_core::{SortId, SortKind, TermManager};
use nixie_tla::Value;
use nixie_tla::kera::{Kera, KeraRef, Name};
use nixie_tla::lower::{Syms, skolemize_with_syms_at};

pub use nixie_tla_explicit::fairness::{Instance, Kind, Verdict, examine, lower};
pub(crate) use nixie_tla_explicit::fairness::{assumed, taken_on};

use crate::encode::Encoder;
use crate::trace::State;

/// The prefix of every auxiliary variable this module adds to the rewritten
/// specification: hidden from the trace like the lasso's own bookkeeping.
pub const AUX_PREFIX: &str = "__fair_";

/// The kernel literal for a decoded TLA+ value at `sort`, with the sorts the
/// literal's own nodes cannot supply declared to `encoder` (`{}` and the
/// binder of a function literal).
///
/// `None` for a value with no literal form at its sort – the honest refusal
/// that makes pinning fail, and with it the check, by name.
pub(crate) fn value_literal(
    v: &Value,
    sort: SortId,
    tm: &mut TermManager,
    encoder: &mut Encoder,
    fresh: &mut u32,
) -> Option<KeraRef> {
    nixie_core::stack_guard!(None);
    let kind = tm.sorts.get(sort).map(|s| s.kind.clone())?;
    let out = match (v, &kind) {
        (Value::Bool(b), _) => Kera::Bool(*b).rc(),
        (Value::Int(i), _) => Kera::Int(i.to_string()).rc(),
        (Value::Str(s), SortKind::String) => Kera::Str(s.clone()).rc(),
        // A value of an uninterpreted sort is its name, as it was when the
        // specification declared it.
        (Value::Str(name), SortKind::Uninterpreted(_)) => {
            Kera::Var(Name::from(name.to_string())).rc()
        }
        (Value::Set(xs), SortKind::Set(e)) => {
            let mut parts = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                parts.push(value_literal(x, *e, tm, encoder, fresh)?);
            }
            let node = Kera::SetEnum(parts).rc();
            encoder.declare_node_sort(&node, sort);
            node
        }
        // A sequence is a tuple at a sequence sort; the encoder reads the
        // sort off the node.
        (Value::Tuple(xs), SortKind::Datatype(_))
            if crate::sorts::seq_element(sort, tm).is_some() =>
        {
            let elem = crate::sorts::seq_element(sort, tm)?;
            let mut parts = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                parts.push(value_literal(x, elem, tm, encoder, fresh)?);
            }
            let node = Kera::Tuple(parts).rc();
            encoder.declare_node_sort(&node, sort);
            node
        }
        (Value::Fun(map), SortKind::Array { domain, range }) => {
            // `[k \in {k1, …} |-> IF k = k1 THEN v1 ELSE … ]`: the keys are
            // the whole domain, so the last `ELSE` is never read.
            *fresh += 1;
            let var = Name::from(format!("{AUX_PREFIX}k{fresh}"));
            let var_node = Kera::Var(var.clone()).rc();
            encoder.declare_node_sort(&var_node, *domain);
            let mut keys = Vec::with_capacity(map.len());
            let mut body: Option<KeraRef> = None;
            for (k, val) in map.iter().rev() {
                let kl = value_literal(k, *domain, tm, encoder, fresh)?;
                let vl = value_literal(val, *range, tm, encoder, fresh)?;
                keys.push(kl.clone());
                let test = Kera::Eq(var_node.clone(), kl).rc();
                body = Some(match body {
                    None => Kera::Ite(Arc::clone(&test), Arc::clone(&vl), vl).rc(),
                    Some(rest) => Kera::Ite(test, vl, rest).rc(),
                });
            }
            let body = body?;
            encoder.declare_node_sort(&body, *range);
            let set = Kera::SetEnum(keys).rc();
            encoder.declare_node_sort(&set, tm.sorts.set(*domain));
            let node = Kera::FunDef { var, set, body }.rc();
            encoder.declare_node_sort(&node, sort);
            node
        }
        (Value::Tuple(xs), SortKind::Datatype(_)) => {
            let fields = crate::sorts::struct_fields(sort, tm)?;
            let mut parts = Vec::with_capacity(xs.len());
            for (i, x) in xs.iter().enumerate() {
                let (_, fs) = fields.get(i)?;
                parts.push(value_literal(x, *fs, tm, encoder, fresh)?);
            }
            let node = Kera::Tuple(parts).rc();
            encoder.declare_node_sort(&node, sort);
            node
        }
        (Value::Record(fs), SortKind::Datatype(_)) => {
            let fields = crate::sorts::struct_fields(sort, tm)?;
            let mut parts = Vec::with_capacity(fs.len());
            for (name, x) in fs.iter() {
                let (_, fsort) = fields
                    .iter()
                    .find(|(f, _)| f.strip_prefix("@f") == Some(name.as_str()))?;
                parts.push((name.clone(), value_literal(x, *fsort, tm, encoder, fresh)?));
            }
            let node = Kera::Record(parts).rc();
            encoder.declare_node_sort(&node, sort);
            node
        }
        (Value::Variant(tag, payload), SortKind::Datatype(_)) => {
            let payload_sort = crate::sorts::variant_ctor_payload(sort, tag, tm)?;
            let value = value_literal(payload, payload_sort, tm, encoder, fresh)?;
            let node = Kera::Variant {
                tag: tag.clone().into(),
                value,
            }
            .rc();
            encoder.declare_node_sort(&node, sort);
            node
        }
        _ => return None,
    };
    Some(out)
}

/// The kernel literal of every name of a decoded state that the fairness
/// checks pin: the variables and the constants, not a skolem witness (which
/// stands for "some member at this step" – the existential is the query's to
/// answer anew) and not the lasso's or this module's own bookkeeping.
///
/// # Errors
///
/// The first value with no literal form, by name.
pub fn literals_of(
    state: &State,
    encoder: &mut Encoder,
    tm: &mut TermManager,
) -> Result<HashMap<Name, KeraRef>, String> {
    let mut lits: HashMap<Name, KeraRef> = HashMap::new();
    let mut fresh = 0u32;
    for (name, value) in state {
        let name = name.as_str();
        // A skolem witness is "some member at this step": the existential it
        // stands for is the query's to answer anew. The lasso's own
        // bookkeeping is not the specification's state.
        if nixie_tla::lower::is_skolem_witness(name)
            || name.starts_with(crate::temporal::SAVED)
            || name.starts_with(crate::temporal::TEMPORAL)
            || name.starts_with(crate::temporal::IN_LOOP)
            || name.starts_with(AUX_PREFIX)
        {
            continue;
        }
        let Some(var) = encoder.var_at(name, 0) else {
            continue;
        };
        let Some(sort) = tm.get(var).map(|d| d.sort) else {
            continue;
        };
        let Some(lit) = value_literal(value, sort, tm, encoder, &mut fresh) else {
            return Err(format!(
                "the value of `{name}` in a loop state has no literal form, so the state \
                 cannot be pinned into the fairness condition's action"
            ));
        };
        lits.insert(Name::from(name), lit);
    }
    Ok(lits)
}

/// What an `ENABLED` query needs beyond the state and the action: the
/// search's own skolem names, assumptions and budget, and its depth – the
/// query is encoded one step past it, where no variable of the unrolling
/// lives.
pub struct EnabledQuery<'a> {
    /// The symbolic set names a positive existential may be skolemized over.
    pub syms: Syms,
    /// The assumptions as encoded for the search in progress.
    pub assumed: &'a [nixie_core::TermId],
    /// The search's conflict budget, if any.
    pub limit: Option<u64>,
    /// How the solver for this query is built.
    pub settings: crate::settings::SolverSettings,
    /// The depth of the search this candidate came from.
    pub depth: u32,
}

/// The concrete half of a `WF` check: pin `state` into `action` and ask the
/// solver whether a next state satisfies it.
///
/// # Errors
///
/// A value with no literal form, an encoding failure, or a solver that
/// could not decide – each `Unknown`'s to report, never a guess.
pub fn enabled(
    encoder: &mut Encoder,
    action: &KeraRef,
    state: &State,
    query: &EnabledQuery<'_>,
    tm: &mut TermManager,
) -> Result<bool, String> {
    let step = query.depth.saturating_add(1);
    let lits = literals_of(state, encoder, tm)?;
    let pinned = nixie_tla::lower::pin_unprimed(action, &lits);
    // An existential inside the action is the question's to answer: positive
    // polarity, exactly as `Next` itself is skolemized.
    let pinned = skolemize_with_syms_at(&pinned, true, &query.syms);
    let term = encoder.encode_at(&pinned, step, tm).map_err(|e| {
        format!("the fairness condition's action does not encode on a loop state: {e}")
    })?;
    let mut solver = query.settings.solver();
    if let Some(limit) = query.limit {
        solver.set_conflict_limit(limit);
    }
    for a in query.assumed {
        solver.assert(*a, tm);
    }
    for c in encoder.side_constraints().to_vec() {
        solver.assert(c, tm);
    }
    solver.assert(term, tm);
    match solver.check(tm) {
        nixie_solver::SolverResult::Sat => Ok(true),
        nixie_solver::SolverResult::Unsat => Ok(false),
        nixie_solver::SolverResult::Unknown => Err(
            "the solver could not decide whether a fairness condition's action is enabled in a \
             loop state"
                .into(),
        ),
    }
}
