//! `regular_support_tests`: the per-candidate check of a regular constraint
//! with distinct positions reads the forward/backward layers of the snapshot
//! (issue #115) instead of cloning every domain and re-walking the automaton.
//! Kept in a file of its own so the production module holds no test code
//! (issue #64).
#![allow(
    clippy::unwrap_used,
    reason = "test code: a failed expectation is the failure being reported"
)]
use super::feasibility::Feasibility;
use super::*;
use crate::user_propagator::UserPropagatorManager;

/// A small deterministic generator: xorshift64*, so a failing seed names its
/// case.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        self.0 = x;
        x ^ (x >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// Whether some word of `domains` – with `pinned` at position `pin` when
/// given – has an accepting run in the NFA, by subset construction over the
/// positions (an oracle with no layers in it).
fn accepts(
    transitions: &[Transition],
    initial: usize,
    accepting: &[usize],
    domains: &[Vec<BigInt>],
    pin: Option<(usize, &BigInt)>,
) -> bool {
    let mut current = vec![initial];
    for (i, domain) in domains.iter().enumerate() {
        let symbols: Vec<&BigInt> = match pin {
            Some((j, value)) if j == i => vec![value],
            _ => domain.iter().collect(),
        };
        let mut next = Vec::new();
        for &q in &current {
            for symbol in &symbols {
                for edge in transitions {
                    if edge.source == q && &edge.symbol == *symbol {
                        next.push(edge.destination);
                    }
                }
            }
        }
        next.sort_unstable();
        next.dedup();
        current = next;
    }
    current.iter().any(|q| accepting.contains(q))
}

/// Every random case: a random NFA (up to four states, up to three symbols,
/// random transitions, random initial and accepting sets, unreachable states
/// and dead ends included) over one to four distinct positions with random
/// subdomains of `0..3`; for every position and every symbol of `0..3`, in
/// the position's domain or out of it, the layers' answer to "may this
/// position take this symbol?" equals the oracle's enumeration, and equals
/// the former walk's.
#[test]
fn the_layers_answer_every_candidate_as_the_enumeration_does() {
    for seed in 0..3000u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let states = 1 + rng.below(4);
        let positions = rng.below(5);
        let transitions: Vec<Transition> = (0..rng.below(9))
            .map(|_| Transition {
                source: rng.below(states),
                symbol: BigInt::from(rng.below(3)),
                destination: rng.below(states),
            })
            .collect();
        let initial = rng.below(states);
        let accepting: Vec<usize> = (0..states).filter(|_| rng.below(2) == 0).collect();
        let domains: Vec<Vec<BigInt>> = (0..positions)
            .map(|_| {
                (0..3)
                    .filter(|_| rng.below(3) != 0)
                    .map(BigInt::from)
                    .collect()
            })
            .collect();
        let vars: Vec<CpVar> = (0..positions).map(CpVar).collect();
        let constraint = Constraint::Regular(
            vars.clone(),
            initial,
            accepting.clone(),
            transitions.clone(),
        );
        let feasibility = Feasibility::new(&domains);
        // The whole-constraint check is the walk, as before.
        assert_eq!(
            feasibility.feasible(&constraint, &[]),
            Some(accepts(&transitions, initial, &accepting, &domains, None)),
            "seed {seed}: whole"
        );
        for i in 0..domains.len() {
            for value in (0..3).map(BigInt::from) {
                // Values outside the position's domain too: the candidate
                // loop asks about them when another value is fixed, and the
                // answer must be the walk's under the pin.
                let expected = accepts(
                    &transitions,
                    initial,
                    &accepting,
                    &domains,
                    Some((i, &value)),
                );
                let mut candidate = domains.clone();
                candidate[i] = vec![value.clone()];
                let walked = Feasibility::new(&candidate)
                    .feasible(&constraint, &[])
                    .unwrap();
                assert_eq!(
                    walked, expected,
                    "seed {seed}: the walk, position {i} = {value}"
                );
                let layered = feasibility
                    .feasible_at(&constraint, &[], CpVar(i), &value)
                    .unwrap();
                assert_eq!(
                    layered, expected,
                    "seed {seed}: position {i} = {value}, transitions {transitions:?}, domains {domains:?}, initial {initial}, accepting {accepting:?}"
                );
            }
        }
    }
}

fn install(cp: CpModel) -> UserPropagatorManager {
    let (_, watches, callback) = cp.into_propagator();
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(callback);
    for watch in watches {
        manager.watch_term(watch);
    }
    manager
}

/// A chain automaton over `positions` positions and `symbols` symbols –
/// `i –(symbol i)→ i + 1`, plus every `i –(symbol i)→ i` self-loop – over
/// domains of all `symbols` symbols: only one word is accepted, and the
/// callback excludes `symbols − 1` values at every position.  Its edge
/// visits are bounded by the layers and the whole-constraint walks – a
/// constant per (position, edge) – whatever the number of candidates,
/// where the former per-candidate check walked the automaton once per
/// candidate over clones of every domain.
#[test]
fn the_chain_excludes_in_domain_order_from_one_layer_pass() {
    let positions = 8;
    let symbols = 16;
    let mut transitions = Vec::new();
    for i in 0..positions {
        transitions.push(Transition {
            source: i,
            symbol: BigInt::from(i % symbols),
            destination: i + 1,
        });
        transitions.push(Transition {
            source: i,
            symbol: BigInt::from(i % symbols),
            destination: i,
        });
    }
    let edges = transitions.len();
    let mut tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    let mut vars = Vec::new();
    let mut indicators = Vec::new();
    for i in 0..positions {
        let entries: Vec<_> = (0..symbols)
            .map(|j| {
                let atom = tm.mk_var(&format!("s{i}_{j}"), tm.sorts.bool_sort);
                (BigInt::from(j), atom)
            })
            .collect();
        indicators.push(entries.iter().map(|(_, atom)| *atom).collect::<Vec<_>>());
        vars.push(cp.variable(entries, &mut tm).unwrap());
    }
    cp.regular(vars, 0, vec![positions], transitions).unwrap();
    let (_, watches, callback) = cp.into_propagator();
    let mut manager = UserPropagatorManager::new();
    manager.register_propagator(callback);
    for watch in watches {
        manager.watch_term(watch);
    }
    manager.push();
    reset_regular_edge_visits();
    reset_domain_clones();
    let result = format!("{:?}", manager.final_check());
    let excluded: Vec<(usize, usize)> = manager
        .get_consequences()
        .iter()
        .filter_map(|consequence| {
            indicators.iter().enumerate().find_map(|(i, row)| {
                row.iter()
                    .position(|&atom| consequence.term == tm.mk_not(atom))
                    .map(|j| (i, j))
            })
        })
        .collect();
    let visits = regular_edge_visits();
    manager.pop(1);
    assert_eq!(result, "Unknown", "the chain's own word survives");
    // Domain order: at every position every symbol but its own.
    let expected: Vec<(usize, usize)> = (0..positions)
        .flat_map(|i| {
            (0..symbols)
                .filter(move |j| *j != i % symbols)
                .map(move |j| (i, j))
        })
        .collect();
    assert_eq!(excluded, expected);
    assert_eq!(domain_clones(), 0, "no clone on a regular-only model");
    // The layers (three sweeps over the edges per position) and the
    // whole-constraint walk, each at most once per position and edge; the
    // former check made one walk per candidate: `positions × symbols` of
    // them.
    assert!(
        visits <= 6 * positions * edges,
        "{visits} edge visits for {positions} positions and {edges} edges",
    );
}

/// A repeated position keeps the walk: `(x, x)` under the chain `0 –a→ 1
/// –b→ 2` must read `a` then `b` at its two positions, and no single value
/// satisfies both – the position supports of a snapshot are insufficient
/// for it.  With both values in the domain both are excluded; with one
/// value the domain is refuted.
#[test]
fn a_repeated_position_keeps_the_walk() {
    let a = BigInt::from(0);
    let b = BigInt::from(1);
    let transitions = vec![
        Transition {
            source: 0,
            symbol: a.clone(),
            destination: 1,
        },
        Transition {
            source: 1,
            symbol: b.clone(),
            destination: 2,
        },
    ];
    let build = |values: &[BigInt]| {
        let mut tm = TermManager::new();
        let mut cp = CpModel::new(&tm);
        let entries: Vec<_> = values
            .iter()
            .enumerate()
            .map(|(j, value)| {
                let atom = tm.mk_var(&format!("s{j}"), tm.sorts.bool_sort);
                (value.clone(), atom)
            })
            .collect();
        let var = cp.variable(entries, &mut tm).unwrap();
        cp.regular(vec![var, var], 0, vec![2], transitions.clone())
            .unwrap();
        let mut manager = install(cp);
        manager.push();
        let result = format!("{:?}", manager.final_check());
        let exclusions = manager.get_consequences().len();
        manager.pop(1);
        (result, exclusions)
    };
    assert_eq!(
        build(&[a.clone(), b.clone()]),
        ("Unknown".to_string(), 2),
        "no word aa or bb is accepted"
    );
    assert!(build(std::slice::from_ref(&a)).0.starts_with("Unsat"));
    assert!(build(std::slice::from_ref(&b)).0.starts_with("Unsat"));
    // No positions at all: the empty word, the initial state not accepting.
    let tm = TermManager::new();
    let mut cp = CpModel::new(&tm);
    cp.regular(vec![], 0, vec![2], transitions).unwrap();
    let mut manager = install(cp);
    manager.push();
    assert!(format!("{:?}", manager.final_check()).starts_with("Unsat"));
    manager.pop(1);
}

/// Scopes: a layer pass is a snapshot's.  With position 0 fixed to `a` the
/// snapshot is narrower and only position 1's `a` is excluded; after the
/// pop the fix is gone and the wide snapshot excludes `b` at position 0
/// again.
#[test]
fn the_layers_belong_to_the_snapshot() {
    let a = BigInt::from(0);
    let b = BigInt::from(1);
    let transitions = vec![
        Transition {
            source: 0,
            symbol: a.clone(),
            destination: 1,
        },
        Transition {
            source: 1,
            symbol: b.clone(),
            destination: 2,
        },
    ];
    let build = || {
        let mut tm = TermManager::new();
        let mut cp = CpModel::new(&tm);
        let mut vars = Vec::new();
        let mut indicators = Vec::new();
        let mut negations = Vec::new();
        for i in 0..2 {
            let entries: Vec<_> = [a.clone(), b.clone()]
                .into_iter()
                .enumerate()
                .map(|(j, value)| {
                    let atom = tm.mk_var(&format!("s{i}_{j}"), tm.sorts.bool_sort);
                    (value, atom)
                })
                .collect();
            indicators.push(entries.iter().map(|(_, atom)| *atom).collect::<Vec<_>>());
            negations.push(
                entries
                    .iter()
                    .map(|(_, atom)| tm.mk_not(*atom))
                    .collect::<Vec<_>>(),
            );
            vars.push(cp.variable(entries, &mut tm).unwrap());
        }
        cp.regular(vars, 0, vec![2], transitions.clone()).unwrap();
        (install(cp), indicators, negations, tm)
    };
    // Unfixed: `b` at position 0 and `a` at position 1 are excluded.
    let (mut manager, _, negations, _tm) = build();
    manager.push();
    let result = format!("{:?}", manager.final_check());
    let excluded: Vec<(usize, usize)> = manager
        .get_consequences()
        .iter()
        .filter_map(|c| {
            negations
                .iter()
                .enumerate()
                .find_map(|(i, row)| row.iter().position(|n| c.term == *n).map(|j| (i, j)))
        })
        .collect();
    manager.pop(1);
    assert_eq!(result, "Unknown");
    assert_eq!(excluded, vec![(0, 1), (1, 0)]);
    // Position 0 fixed to `a` inside a scope: the snapshot's first domain is
    // the singleton, the word `ab` survives, and the callback excludes the
    // other indicator of the fixed domain and `a` at position 1 – the
    // notification's own callback (drained here) and the final check read
    // the same narrow snapshot.
    let (mut manager, indicators, negations, tm) = build();
    let read = |manager: &mut UserPropagatorManager| {
        manager
            .get_consequences()
            .iter()
            .filter_map(|c| {
                negations
                    .iter()
                    .enumerate()
                    .find_map(|(i, row)| row.iter().position(|n| c.term == *n).map(|j| (i, j)))
            })
            .collect::<Vec<(usize, usize)>>()
    };
    manager.push();
    manager.notify_fixed(indicators[0][0], tm.mk_true());
    assert_eq!(read(&mut manager), vec![(0, 1), (1, 0)]);
    let result = format!("{:?}", manager.final_check());
    assert_eq!(result, "Unknown");
    assert_eq!(
        read(&mut manager),
        vec![(0, 1), (1, 0)],
        "position 0 fixed to a"
    );
    manager.pop(1);
    // Position 0 fixed to `b` inside a scope: no run starts with `b`, and
    // the narrow snapshot's whole-constraint check refutes it.
    let (mut manager, indicators, _, tm) = build();
    manager.push();
    manager.notify_fixed(indicators[0][1], tm.mk_true());
    assert!(format!("{:?}", manager.final_check()).starts_with("Unsat"));
    manager.pop(1);
    // After the pop the fix is gone: the wide snapshot excludes `b` at
    // position 0 again (the consequences drained inside the popped scope
    // are restored by the pop, so the wide set is read by inclusion).
    manager.push();
    let result = format!("{:?}", manager.final_check());
    let excluded: Vec<(usize, usize)> = manager
        .get_consequences()
        .iter()
        .filter_map(|c| {
            negations
                .iter()
                .enumerate()
                .find_map(|(i, row)| row.iter().position(|n| c.term == *n).map(|j| (i, j)))
        })
        .collect();
    manager.pop(1);
    assert_eq!(result, "Unknown");
    assert!(
        excluded.contains(&(0, 1)),
        "the wide snapshot again: {excluded:?}"
    );
    assert!(excluded.contains(&(1, 0)));
}
