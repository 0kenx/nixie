//! `tests`: tests for `nonlinear`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::chc::{ChcSystem, PredicateApp, RuleBody, RuleHead};
use nixie_core::TermManager;

/// Stack size and chain length for the long-chain Tarjan test below.
///
/// The two are scaled together on purpose: the DFS depth equals the chain
/// length, so what the test actually pins is the *ratio* -- about
/// 10 bytes of stack per graph node (128 KiB / 12_500). A natively
/// recursive Tarjan needs far more than that per frame and still
/// overflows, so the regression keeps every bit of its detection power.
/// The pair used to be 1 MiB / 100_000 -- the same 10 bytes -- and was
/// scaled down together with the rest of the crate's deep-nesting tests
/// to keep the suite's peak memory in check. Never raise `DEEP_DEPTH`
/// without raising `DEEP_STACK` by the same factor.
const DEEP_STACK: usize = 1 << 17;
const DEEP_DEPTH: u32 = 12_500;

#[test]
fn test_linear_rule_analysis() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    // Declare predicates
    let p = system.declare_predicate("P", [terms.sorts.int_sort]);

    // Linear rule: x = 0 => P(x)
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let constraint = terms.mk_eq(x, zero);

    let rule = Rule {
        id: crate::chc::RuleId(0),
        vars: vec![("x".to_string(), terms.sorts.int_sort)].into(),
        body: RuleBody::init(constraint),
        head: RuleHead::Predicate(PredicateApp::new(p, [x])),
        name: None,
    };

    let analysis = NonLinearRuleAnalysis::analyze(&rule);
    assert!(analysis.is_linear());
    assert_eq!(analysis.nonlinearity_degree, 0);
}

#[test]
fn test_binary_nonlinear_rule_analysis() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    // Declare predicates
    let p = system.declare_predicate("P", [terms.sorts.int_sort]);

    // Binary non-linear rule: P(x1) ∧ P(x2) => P(x1 + x2)
    let x1 = terms.mk_var("x1", terms.sorts.int_sort);
    let x2 = terms.mk_var("x2", terms.sorts.int_sort);

    let rule = Rule {
        id: crate::chc::RuleId(0),
        vars: vec![
            ("x1".to_string(), terms.sorts.int_sort),
            ("x2".to_string(), terms.sorts.int_sort),
        ]
        .into(),
        body: RuleBody::new(
            vec![PredicateApp::new(p, [x1]), PredicateApp::new(p, [x2])],
            terms.mk_true(),
        ),
        head: RuleHead::Predicate(PredicateApp::new(p, [terms.mk_add([x1, x2])])),
        name: None,
    };

    let analysis = NonLinearRuleAnalysis::analyze(&rule);
    assert!(!analysis.is_linear());
    assert!(analysis.is_binary_nonlinear());
    assert_eq!(analysis.nonlinearity_degree, 1);
    assert_eq!(analysis.body_pred_count, 2);
}

#[test]
fn test_nonlinear_analyzer() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();
    let p = system.declare_predicate("P", [terms.sorts.int_sort]);

    // Add a linear rule
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    system.add_rule(
        vec![("x".to_string(), terms.sorts.int_sort)],
        RuleBody::init(terms.mk_eq(x, zero)),
        RuleHead::Predicate(PredicateApp::new(p, [x])),
        None,
    );

    // Add a binary non-linear rule
    let x1 = terms.mk_var("x1", terms.sorts.int_sort);
    let x2 = terms.mk_var("x2", terms.sorts.int_sort);
    system.add_rule(
        vec![
            ("x1".to_string(), terms.sorts.int_sort),
            ("x2".to_string(), terms.sorts.int_sort),
        ],
        RuleBody::new(
            vec![PredicateApp::new(p, [x1]), PredicateApp::new(p, [x2])],
            terms.mk_true(),
        ),
        RuleHead::Predicate(PredicateApp::new(p, [terms.mk_add([x1, x2])])),
        None,
    );

    let mut analyzer = NonLinearAnalyzer::new();
    analyzer
        .analyze(&system)
        .expect("test operation should succeed");

    let stats = analyzer.statistics();
    assert_eq!(stats.total_rules, 2);
    assert_eq!(stats.linear_rules, 1);
    assert_eq!(stats.binary_nonlinear, 1);
    assert_eq!(stats.max_body_preds, 2);
    assert!(!analyzer.is_linear());
}

/// A [`DEEP_DEPTH`]-long predicate chain must not overflow the stack: the
/// DFS depth of Tarjan's algorithm equals the chain length, and the chain
/// length is decided by the input file.
#[test]
fn compute_sccs_survives_long_predicate_chain() {
    let handle = std::thread::Builder::new()
        .stack_size(DEEP_STACK)
        .spawn(|| {
            let mut analyzer = NonLinearAnalyzer::new();
            for i in 0..DEEP_DEPTH {
                analyzer
                    .dependencies
                    .entry(PredId(i))
                    .or_default()
                    .insert(PredId(i + 1));
            }
            analyzer.compute_sccs();
            // Every node is its own trivial SCC; the chain has one more
            // node than it has edges.
            assert_eq!(analyzer.sccs.len(), DEEP_DEPTH as usize + 1);
        })
        .expect("thread spawn should succeed");
    handle.join().expect("long-chain Tarjan must return");
}

/// A three-node cycle is one SCC, and the two nodes hanging off it are
/// their own – a semantic pin on the iterative Tarjan.
#[test]
fn compute_sccs_groups_a_cycle() {
    let mut analyzer = NonLinearAnalyzer::new();
    let (a, b, c, d) = (PredId(0), PredId(1), PredId(2), PredId(3));
    analyzer.dependencies.entry(a).or_default().insert(b);
    analyzer.dependencies.entry(b).or_default().insert(c);
    analyzer.dependencies.entry(c).or_default().insert(a);
    analyzer.dependencies.entry(c).or_default().insert(d);
    analyzer.compute_sccs();

    let cycle = analyzer
        .sccs
        .iter()
        .find(|scc| scc.len() == 3)
        .expect("the a->b->c->a cycle must form one SCC");
    assert!(cycle.contains(&a) && cycle.contains(&b) && cycle.contains(&c));
    assert!(
        analyzer
            .sccs
            .iter()
            .any(|scc| scc.len() == 1 && scc.contains(&d)),
        "`d` is not on the cycle and must be its own SCC"
    );
}
