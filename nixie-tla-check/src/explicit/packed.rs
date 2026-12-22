//! A prepared [`Spec`] as a thread can be handed it.
//!
//! The specification is lowered once, by the calling thread, and the other
//! threads of the search each build their own copy of what it prepared:
//! the lowered terms as [`FlatTerm`]s, each node after its children, and
//! the rest as it is. A copy is the lowering's result at the cost of the
//! copies; a thread that lowered again paid the lowering a second time,
//! and at eight threads seven of them were four fifths of a small
//! specification's whole run.

use super::names;
use super::{Spec, Split};
use crate::fairness::{Instance, Kind};
use nixie_tla::Set;
use nixie_tla::Value;
use nixie_tla::flat::{Decoded, Encoder, FlatTemporals, FlatTerm};
use nixie_tla::kera::{Kera, KeraRef, Name, RecDef};
use std::rc::Rc;

/// A specification prepared, as one array of nodes and the rest as it is.
pub(crate) struct Packed {
    /// The state variables.
    pub vars: Vec<Name>,
    /// Per state invariant: the positions of what it reads.
    pub invariant_reads: Vec<Option<Vec<usize>>>,
    /// Per step conjunct: the positions of what it reads.
    pub step_reads: Vec<Option<Vec<usize>>>,
    /// Per property: where its step conjuncts start.
    pub property_step_slots: Vec<usize>,
    /// Per step conjunct: its property's name.
    pub step_names: Vec<String>,
    /// The state variables, as a set.
    pub var_set: Set<Name>,
    /// Every lowered term of the specification, in one array.
    pub terms: FlatTerm,
    /// Per memo node of `terms`, by index: the table the threads' copies
    /// of the node share ([`nixie_tla::memo::SharedMemo`]). A copy's own
    /// table is asked first; a key means the same in every copy, so one
    /// thread's miss is often another's hit.
    pub memos: Vec<(u32, std::sync::Arc<nixie_tla::memo::SharedMemo>)>,
    /// `Init`.
    pub init: u32,
    /// `Next`.
    pub next: u32,
    /// The state invariants.
    pub invariants: Vec<(String, u32)>,
    /// The action invariants.
    pub action_invariants: Vec<(String, u32)>,
    /// Every temporal property, in one array.
    pub temporals: FlatTemporals,
    /// The temporal properties.
    pub properties: Vec<(String, u32)>,
    /// Per property: its safety conjuncts, and the rest.
    pub split: Vec<PackedSplit>,
    /// The fairness clauses, instantiated.
    pub fairness: Vec<PackedInstance>,
    /// The state constraints.
    pub state_constraints: Vec<u32>,
    /// The action constraints.
    pub action_constraints: Vec<u32>,
    /// The recursive operators in scope.
    pub recursive: Vec<(String, PackedRecDef)>,
    /// TLC's split of `Next` into named actions: the role of each node the
    /// enumeration walks through, by the node's index.
    pub roles: Vec<(u32, PackedRole)>,
}

/// A property's safety conjuncts, and what is left of it for the graph.
pub(crate) struct PackedSplit {
    /// The `P` of each `[]P`: read in every state.
    pub states: Vec<u32>,
    /// The `[A]_v` of each `[][A]_v`: read on every step.
    pub steps: Vec<u32>,
    /// The other conjuncts, for the graph search.
    pub rest: Option<u32>,
}

/// A fairness clause instantiated ([`Instance`]).
pub(crate) struct PackedInstance {
    /// Weak or strong.
    pub kind: Kind,
    /// The clause, briefly rendered.
    pub rendered: String,
    /// The binders instantiated.
    pub bindings: Vec<(Name, Value)>,
    /// The domain memberships.
    pub guards: Vec<u32>,
    /// The action alone.
    pub action: u32,
    /// The subscript as a state function.
    pub subscript: u32,
    /// `⟨A⟩_v`.
    pub step: u32,
}

/// A recursive operator in scope ([`RecDef`]).
pub(crate) struct PackedRecDef {
    /// Its name.
    pub name: Name,
    /// Its parameters.
    pub params: Vec<Name>,
    /// Its body.
    pub body: u32,
    /// Whether it reads nothing beyond its parameters.
    pub closed: bool,
}

/// The role of a node in TLC's split of `Next` ([`names::Role`]).
pub(crate) enum PackedRole {
    /// The walk goes on below, under the definition's name when it entered
    /// one, else under the name in force.
    Split(Option<Name>),
    /// One action from here down, named so.
    Leaf(Name),
    /// An `\E` whose bound reads its enclosing binders: split where the
    /// bound can be enumerated with no state, one action where it cannot.
    Binder {
        /// The free names of the bound that are not state variables.
        binders: Vec<Name>,
        /// The name in force.
        name: Name,
    },
}

impl Spec {
    /// The specification as its threads are handed it.
    pub(crate) fn packed(&self) -> Result<Packed, String> {
        let mut enc = Encoder::new();
        let init = enc.push(&self.init)?;
        let next = enc.push(&self.next)?;
        let one = |enc: &mut Encoder,
                   (n, t): &(String, KeraRef)|
         -> Result<(String, u32), String> { Ok((n.clone(), enc.push(t)?)) };
        let invariants = self
            .invariants
            .iter()
            .map(|i| one(&mut enc, i))
            .collect::<Result<_, _>>()?;
        let action_invariants = self
            .action_invariants
            .iter()
            .map(|i| one(&mut enc, i))
            .collect::<Result<_, _>>()?;
        let mut temporals = FlatTemporals::default();
        let properties = self
            .properties
            .iter()
            .map(|(n, t)| Ok::<_, String>((n.clone(), temporals.push(t, &mut enc)?)))
            .collect::<Result<Vec<_>, _>>()?;
        let split = self
            .split
            .iter()
            .map(|sp| {
                Ok::<PackedSplit, String>(PackedSplit {
                    states: sp
                        .states
                        .iter()
                        .map(|t| enc.push(t))
                        .collect::<Result<_, _>>()?,
                    steps: sp
                        .steps
                        .iter()
                        .map(|t| enc.push(t))
                        .collect::<Result<_, _>>()?,
                    rest: sp
                        .rest
                        .as_ref()
                        .map(|t| temporals.push(t, &mut enc))
                        .transpose()?,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let instance = |enc: &mut Encoder, i: &Instance| -> Result<PackedInstance, String> {
            Ok(PackedInstance {
                kind: i.kind,
                rendered: i.rendered.clone(),
                bindings: i.bindings.clone(),
                guards: i
                    .guards
                    .iter()
                    .map(|t| enc.push(t))
                    .collect::<Result<_, _>>()?,
                action: enc.push(&i.action)?,
                subscript: enc.push(&i.subscript)?,
                step: enc.push(&i.step)?,
            })
        };
        let fairness = self
            .fairness
            .iter()
            .map(|i| instance(&mut enc, i))
            .collect::<Result<_, _>>()?;
        let state_constraints = self
            .state_constraints
            .iter()
            .map(|t| enc.push(t))
            .collect::<Result<_, _>>()?;
        let action_constraints = self
            .action_constraints
            .iter()
            .map(|t| enc.push(t))
            .collect::<Result<_, _>>()?;
        let recursive = self
            .recursive
            .iter()
            .map(|(n, d)| {
                Ok::<_, String>((
                    n.clone(),
                    PackedRecDef {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        body: enc.push(&d.body)?,
                        closed: d.closed,
                    },
                ))
            })
            .collect::<Result<_, _>>()?;
        // The roles of `Next`'s nodes, each by its node's index: a walk
        // over the term, with nothing rebuilt.
        let mut roles = Vec::new();
        let mut seen: nixie_tla::Set<*const Kera> = nixie_tla::Set::default();
        let mut stack: Vec<&KeraRef> = vec![&self.next];
        while let Some(t) = stack.pop() {
            if !seen.insert(Rc::as_ptr(t)) {
                continue;
            }
            if let Some(role) = self.actions.role(t) {
                let at = enc.push(t)?;
                roles.push((
                    at,
                    match role {
                        names::Role::Split(n) => PackedRole::Split(n.clone()),
                        names::Role::Leaf(n) => PackedRole::Leaf(n.clone()),
                        names::Role::Binder { binders, name } => PackedRole::Binder {
                            binders: binders.to_vec(),
                            name: name.clone(),
                        },
                    },
                ));
            }
            stack.extend(t.children());
        }
        let terms = enc.finish();
        let memos = terms
            .memo_nodes()
            .into_iter()
            .map(|i| (i, std::sync::Arc::new(nixie_tla::memo::SharedMemo::new())))
            .collect();
        Ok(Packed {
            vars: self.vars.clone(),
            invariant_reads: self.invariant_reads.clone(),
            step_reads: self
                .step_reads
                .iter()
                .map(|r| r.as_deref().map(<[usize]>::to_vec))
                .collect(),
            property_step_slots: self.property_step_slots.clone(),
            step_names: self.step_names.clone(),
            var_set: self.var_set.iter().cloned().collect(),
            terms,
            memos,
            init,
            next,
            invariants,
            action_invariants,
            temporals,
            properties,
            split,
            fairness,
            state_constraints,
            action_constraints,
            recursive,
            roles,
        })
    }

    /// A thread's own copy of a packed specification: its terms in its own
    /// `Rc`s with memo tables of its own, as the lowering would have made
    /// them, without the lowering.
    pub(crate) fn unpacked(p: &Packed) -> Result<Spec, String> {
        let terms: Decoded = p.terms.build_shared(&p.memos)?;
        let temporals = p.temporals.build(&terms)?;
        let term = |i: u32| terms.get(i);
        let var_set: Rc<Set<Name>> = Rc::new(p.var_set.iter().cloned().collect());
        let recursive: Rc<nixie_tla::Map<String, RecDef>> = Rc::new(
            p.recursive
                .iter()
                .map(|(n, d)| {
                    Ok((
                        n.clone(),
                        RecDef {
                            name: d.name.clone(),
                            params: d.params.clone(),
                            body: term(d.body)?,
                            closed: d.closed,
                        },
                    ))
                })
                .collect::<Result<nixie_tla::Map<_, _>, String>>()?,
        );
        let actions = Rc::new(names::Actions::unpacked(
            &p.roles,
            &terms,
            Rc::new(p.var_set.iter().cloned().collect()),
        )?);
        Ok(Spec {
            property_fairness: Vec::new(),
            vars: p.vars.clone(),
            invariant_reads: p.invariant_reads.clone(),
            step_reads: p
                .step_reads
                .iter()
                .map(|r| r.as_deref().map(Rc::from))
                .collect(),
            property_step_slots: p.property_step_slots.clone(),
            step_names: p.step_names.clone(),
            var_set,
            init: term(p.init)?,
            next: term(p.next)?,
            invariants: p
                .invariants
                .iter()
                .map(|(n, i)| Ok((n.clone(), term(*i)?)))
                .collect::<Result<_, String>>()?,
            action_invariants: p
                .action_invariants
                .iter()
                .map(|(n, i)| Ok((n.clone(), term(*i)?)))
                .collect::<Result<_, String>>()?,
            properties: p
                .properties
                .iter()
                .map(|(n, i)| Ok((n.clone(), FlatTemporals::get(&temporals, *i)?)))
                .collect::<Result<_, String>>()?,
            split: p
                .split
                .iter()
                .map(|sp| {
                    Ok(Split {
                        states: sp
                            .states
                            .iter()
                            .map(|&i| term(i))
                            .collect::<Result<_, _>>()?,
                        steps: sp
                            .steps
                            .iter()
                            .map(|&i| term(i))
                            .collect::<Result<_, _>>()?,
                        rest: sp
                            .rest
                            .map(|i| FlatTemporals::get(&temporals, i))
                            .transpose()?,
                    })
                })
                .collect::<Result<_, String>>()?,
            fairness: p
                .fairness
                .iter()
                .map(|i| {
                    Ok(Instance {
                        kind: i.kind,
                        rendered: i.rendered.clone(),
                        bindings: i.bindings.clone(),
                        guards: i
                            .guards
                            .iter()
                            .map(|&j| term(j))
                            .collect::<Result<_, _>>()?,
                        action: term(i.action)?,
                        subscript: term(i.subscript)?,
                        step: term(i.step)?,
                    })
                })
                .collect::<Result<_, String>>()?,
            state_constraints: p
                .state_constraints
                .iter()
                .map(|&i| term(i))
                .collect::<Result<_, _>>()?,
            action_constraints: p
                .action_constraints
                .iter()
                .map(|&i| term(i))
                .collect::<Result<_, _>>()?,
            recursive,
            actions,
            notes: Vec::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Packed;
    use crate::bmc::SpecRoles;
    use crate::explicit::Spec;
    use nixie_tla_syntax::BehaviorSpec;
    use std::rc::Rc;

    const SPEC: &str = r#"
---- MODULE Cell ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = {1}
Next == \/ (x < 3 /\ x' = x + 1 /\ UNCHANGED y)
        \/ \E i \in 1..3: x' = i /\ y' = y \cup {i}
        \/ \E j \in 1..2: x' = j /\ y' = y \cup {Cardinality(y) + j}
        \/ LET s == Cardinality(y) IN x' = s /\ UNCHANGED y
Spec == Init /\ [][Next]_<<x, y>>
FairSpec == Spec /\ WF_x(Next)
TypeOK == x \in Nat /\ y \subseteq Nat
Kept == \A i \in {1, 2, 3}: x # i + 100
NoStall == [][~(x' = x /\ y' = y)]_<<x, y>>
Visits == [](x = 0 ~> x = 1)
====
"#;
    const CFG: &str = "SPECIFICATION FairSpec\nINVARIANTS TypeOK Kept\nPROPERTIES NoStall Visits\n";

    /// A thread's copy of a prepared specification is the lowering's own,
    /// term for term, role for role – in nodes of its own.
    #[test]
    fn a_threads_copy_is_the_lowering_s_own() {
        let spec =
            nixie_tla_syntax::LoadedSpec::single(nixie_tla_syntax::parse_file(SPEC).unwrap());
        let module = spec.root_module().unwrap();
        let config = nixie_tla_syntax::parse_config(CFG).unwrap();
        let BehaviorSpec::Temporal(name) = &config.behavior else {
            panic!("the configuration names a SPECIFICATION");
        };
        let form = nixie_tla_syntax::safety_form_under(
            &spec,
            module,
            &nixie_tla_syntax::check_spec(&spec),
            name,
            &|_| None,
        )
        .unwrap();
        let roles = SpecRoles {
            init: form.init.clone(),
            next: form.next.clone(),
            inv: &[],
            constraints: &[],
            subscript: None,
        };
        let prepared = Spec::prepare(
            &spec,
            module,
            &roles,
            &config.invariants,
            &config.properties,
            &form.fairness,
            &config,
        )
        .unwrap();
        let copy = Spec::unpacked(&prepared.packed().unwrap()).unwrap();
        assert_eq!(copy.vars, prepared.vars);
        assert_eq!(copy.invariant_reads, prepared.invariant_reads);
        assert_eq!(copy.step_names, prepared.step_names);
        assert_eq!(copy.actions.len(), prepared.actions.len());
        assert_eq!(copy.fairness.len(), prepared.fairness.len());
        let same = |a: &nixie_tla::KeraRef, b: &nixie_tla::KeraRef| {
            assert_eq!(format!("{a:?}"), format!("{b:?}"));
            assert!(!Rc::ptr_eq(a, b), "the copy is the thread's own");
        };
        same(&copy.init, &prepared.init);
        same(&copy.next, &prepared.next);
        for ((na, a), (nb, b)) in copy.invariants.iter().zip(&prepared.invariants) {
            assert_eq!(na, nb);
            same(a, b);
        }
        for (a, b) in copy.properties.iter().zip(&prepared.properties) {
            assert_eq!(format!("{:?}", a.1), format!("{:?}", b.1));
        }
        for (a, b) in copy.split.iter().zip(&prepared.split) {
            assert_eq!(a.states.len(), b.states.len());
            assert_eq!(a.steps.len(), b.steps.len());
            for (x, y) in a.states.iter().zip(&b.states) {
                same(x, y);
            }
            for (x, y) in a.steps.iter().zip(&b.steps) {
                same(x, y);
            }
            assert_eq!(format!("{:?}", a.rest), format!("{:?}", b.rest));
        }
        for (a, b) in copy.fairness.iter().zip(&prepared.fairness) {
            assert_eq!(a.rendered, b.rendered);
            same(&a.action, &b.action);
            same(&a.step, &b.step);
            same(&a.subscript, &b.subscript);
        }
        for (n, d) in prepared.recursive.iter() {
            same(&d.body, &copy.recursive[n].body);
        }
        // Every role the lowering resolved is its node's role in the copy:
        // the two `Next`s walked together, node for node.
        let mut seen = nixie_tla::Set::default();
        let mut stack = vec![(&copy.next, &prepared.next)];
        let mut roles = 0;
        while let Some((c, o)) = stack.pop() {
            if !seen.insert(Rc::as_ptr(c)) {
                continue;
            }
            assert_eq!(copy.actions.role(c), prepared.actions.role(o));
            roles += usize::from(copy.actions.role(c).is_some());
            for (cc, oo) in c.children().zip(o.children()) {
                stack.push((cc, oo));
            }
        }
        assert_eq!(roles, prepared.actions.len());
        assert!(roles > 0, "the cell has actions to name");
    }

    /// Every term a specification holds, its properties' leaves aside:
    /// where a memo node may be.
    fn roots(spec: &Spec) -> Vec<nixie_tla::KeraRef> {
        let mut out = vec![Rc::clone(&spec.init), Rc::clone(&spec.next)];
        out.extend(spec.invariants.iter().map(|(_, t)| Rc::clone(t)));
        out.extend(spec.action_invariants.iter().map(|(_, t)| Rc::clone(t)));
        out.extend(spec.state_constraints.iter().cloned());
        out.extend(spec.action_constraints.iter().cloned());
        for sp in &spec.split {
            out.extend(sp.states.iter().cloned());
            out.extend(sp.steps.iter().cloned());
        }
        // The properties' leaves: a temporal property is a small tree.
        for (_, t) in &spec.properties {
            let mut stack = vec![t];
            while let Some(node) = stack.pop() {
                if let nixie_tla::Temporal::Node(k) = node {
                    out.push(Rc::clone(k));
                }
                match node {
                    nixie_tla::Temporal::Node(_) => {}
                    nixie_tla::Temporal::Always(a)
                    | nixie_tla::Temporal::Eventually(a)
                    | nixie_tla::Temporal::Not(a) => stack.push(a),
                    nixie_tla::Temporal::And(a, b)
                    | nixie_tla::Temporal::Or(a, b)
                    | nixie_tla::Temporal::Implies(a, b)
                    | nixie_tla::Temporal::Equiv(a, b) => {
                        stack.push(a);
                        stack.push(b);
                    }
                    nixie_tla::Temporal::Ite(a, b, c) => {
                        stack.push(a);
                        stack.push(b);
                        stack.push(c);
                    }
                }
            }
        }
        for inst in &spec.fairness {
            out.extend(inst.guards.iter().cloned());
            out.push(Rc::clone(&inst.action));
            out.push(Rc::clone(&inst.subscript));
            out.push(Rc::clone(&inst.step));
        }
        out
    }

    /// A specification with a loop-invariant heavy subterm has a memo node
    /// in its plan; the pack holds one shared table apiece for them, and a
    /// copy's node asks it: two copies evaluate the node, and the second
    /// finds the first's entry without keeping one of its own.
    #[test]
    fn a_copys_memo_node_asks_the_threads_table() {
        let spec =
            nixie_tla_syntax::LoadedSpec::single(nixie_tla_syntax::parse_file(SPEC).unwrap());
        let module = spec.root_module().unwrap();
        let config = nixie_tla_syntax::parse_config(CFG).unwrap();
        let BehaviorSpec::Temporal(name) = &config.behavior else {
            panic!("the configuration names a SPECIFICATION");
        };
        let form = nixie_tla_syntax::safety_form_under(
            &spec,
            module,
            &nixie_tla_syntax::check_spec(&spec),
            name,
            &|_| None,
        )
        .unwrap();
        let roles = SpecRoles {
            init: form.init.clone(),
            next: form.next.clone(),
            inv: &[],
            constraints: &[],
            subscript: None,
        };
        let prepared = Spec::prepare(
            &spec,
            module,
            &roles,
            &config.invariants,
            &config.properties,
            &form.fairness,
            &config,
        )
        .unwrap();
        let packed = prepared.packed().unwrap();
        assert_eq!(packed.memos.len(), packed.terms.memo_nodes().len());
        assert!(
            !packed.memos.is_empty(),
            "the plan memoises the loop-invariant subterm"
        );
        let first = Spec::unpacked(&packed).unwrap();
        let second = Spec::unpacked(&packed).unwrap();
        // The first memo node of the specification's terms, in both copies:
        // the same plan, so the same node in each.
        let mut seen = nixie_tla::Set::default();
        let (here, there) = (roots(&first), roots(&second));
        let mut stack: Vec<(&nixie_tla::KeraRef, &nixie_tla::KeraRef)> =
            here.iter().zip(there.iter()).collect();
        let (mut node, mut its_copy, mut table, mut copy_table) = (None, None, None, None);
        while let Some((a, b)) = stack.pop() {
            if !seen.insert(Rc::as_ptr(a)) {
                continue;
            }
            if let (
                nixie_tla::Kera::Memo { table: t, .. },
                nixie_tla::Kera::Memo { table: u, .. },
            ) = (a.as_ref(), b.as_ref())
            {
                node = Some(Rc::clone(a));
                its_copy = Some(Rc::clone(b));
                table = Some(Rc::clone(t));
                copy_table = Some(Rc::clone(u));
                break;
            }
            for (ca, cb) in a.children().zip(b.children()) {
                stack.push((ca, cb));
            }
        }
        let (node, its_copy, table, copy_table) = (
            node.unwrap(),
            its_copy.unwrap(),
            table.unwrap(),
            copy_table.unwrap(),
        );
        // What the node reads, bound: the state's variables as a state
        // has them, a loop's binder as a member of its domain.
        let nixie_tla::Kera::Memo { vars, .. } = node.as_ref() else {
            panic!("not a memo node");
        };
        let mut env = nixie_tla::Env::default();
        for name in vars.iter() {
            let value = match name.as_str() {
                "y" => nixie_tla::Value::set([nixie_tla::Value::Int(1)]),
                _ => nixie_tla::Value::Int(1),
            };
            env.insert(name.clone(), value);
        }
        let mut ev = nixie_tla::Evaluator::new();
        let here = ev.eval_in(&node, &mut env, None, &first.var_set).unwrap();
        let mut ev = nixie_tla::Evaluator::new();
        let there = ev
            .eval_in(&its_copy, &mut env, None, &second.var_set)
            .unwrap();
        assert_eq!(here, there);
        // The first copy's node kept the entry in its own table and in the
        // threads'; the second's found it in the threads' and kept nothing.
        assert_eq!(table.len(), 1);
        assert_eq!(copy_table.len(), 0);
        let kept: usize = packed.memos.iter().map(|(_, m)| m.len()).sum();
        assert_eq!(kept, 1);
    }

    /// A packed specification crosses a thread: nothing in it is an `Rc`.
    #[test]
    fn a_packed_specification_is_send_and_sync() {
        fn crosses<T: Send + Sync>() {}
        crosses::<Packed>();
    }
}
