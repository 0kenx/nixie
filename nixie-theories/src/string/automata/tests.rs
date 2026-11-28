//! `tests`: tests for `automata`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_nfa_epsilon() {
    let nfa = Nfa::epsilon();
    assert!(nfa.accepts(""));
    assert!(!nfa.accepts("a"));
}

#[test]
fn test_nfa_char() {
    let nfa = Nfa::char('a');
    assert!(nfa.accepts("a"));
    assert!(!nfa.accepts("b"));
    assert!(!nfa.accepts("aa"));
}

#[test]
fn test_nfa_concat() {
    let a = Nfa::char('a');
    let b = Nfa::char('b');
    let ab = a.concat(b);
    assert!(ab.accepts("ab"));
    assert!(!ab.accepts("a"));
    assert!(!ab.accepts("b"));
    assert!(!ab.accepts("ba"));
}

#[test]
fn test_nfa_union() {
    let a = Nfa::char('a');
    let b = Nfa::char('b');
    let ab = a.union(b);
    assert!(ab.accepts("a"));
    assert!(ab.accepts("b"));
    assert!(!ab.accepts("ab"));
}

#[test]
fn test_nfa_star() {
    let a = Nfa::char('a');
    let a_star = a.star();
    assert!(a_star.accepts(""));
    assert!(a_star.accepts("a"));
    assert!(a_star.accepts("aa"));
    assert!(a_star.accepts("aaa"));
    assert!(!a_star.accepts("b"));
}

#[test]
fn test_nfa_plus() {
    let a = Nfa::char('a');
    let a_plus = a.plus();
    assert!(!a_plus.accepts(""));
    assert!(a_plus.accepts("a"));
    assert!(a_plus.accepts("aa"));
}

#[test]
fn test_nfa_optional() {
    let a = Nfa::char('a');
    let a_opt = a.optional();
    assert!(a_opt.accepts(""));
    assert!(a_opt.accepts("a"));
    assert!(!a_opt.accepts("aa"));
}

#[test]
fn test_dfa_from_nfa() {
    let a = Nfa::char('a');
    let b = Nfa::char('b');
    let ab = a.union(b);
    let dfa = Dfa::from_nfa(&ab);
    assert!(dfa.accepts("a"));
    assert!(dfa.accepts("b"));
    assert!(!dfa.accepts("c"));
}

#[test]
fn test_dfa_accepts() {
    let mut dfa = Dfa::new();
    let s1 = dfa.add_state();
    dfa.add_transition(0, 'a', s1);
    dfa.accepting.insert(s1);

    assert!(dfa.accepts("a"));
    assert!(!dfa.accepts(""));
    assert!(!dfa.accepts("aa"));
}

#[test]
fn test_product_automaton() {
    // DFA accepting strings starting with 'a'
    let mut dfa1 = Dfa::new();
    let s1 = dfa1.add_state();
    dfa1.add_transition(0, 'a', s1);
    dfa1.add_default_transition(s1, s1);
    dfa1.accepting.insert(s1);

    // DFA accepting strings ending with 'b'
    let mut dfa2 = Dfa::new();
    let s1 = dfa2.add_state();
    dfa2.add_transition(0, 'b', s1);
    dfa2.add_transition(0, 'a', 0);
    dfa2.add_transition(s1, 'b', s1);
    dfa2.add_transition(s1, 'a', 0);
    dfa2.accepting.insert(s1);

    let product = ProductAutomaton::intersection(dfa1, dfa2);
    assert!(product.accepts("ab"));
    assert!(!product.accepts("a"));
    assert!(!product.accepts("b"));
}

#[test]
fn test_constraint_automaton() {
    let mut dfa = Dfa::new();
    let s1 = dfa.add_state();
    dfa.add_transition(0, 'a', s1);
    dfa.add_default_transition(s1, s1);
    dfa.accepting.insert(s1);

    let ca = ConstraintAutomaton::from_dfa(dfa)
        .with_length_bounds(2, Some(5))
        .with_prefix("a".to_string());

    assert!(!ca.accepts("a"));
    assert!(ca.accepts("ab"));
    assert!(!ca.accepts("ba"));
}

#[test]
fn test_label_matches() {
    assert!(Label::Char('a').matches('a'));
    assert!(!Label::Char('a').matches('b'));
    assert!(Label::Range('a', 'z').matches('m'));
    assert!(!Label::Range('a', 'z').matches('A'));
    assert!(Label::Any.matches('x'));
}

#[test]
fn test_label_overlaps() {
    assert!(Label::Char('a').overlaps(&Label::Char('a')));
    assert!(!Label::Char('a').overlaps(&Label::Char('b')));
    assert!(Label::Char('m').overlaps(&Label::Range('a', 'z')));
    assert!(Label::Range('a', 'e').overlaps(&Label::Range('c', 'h')));
    assert!(!Label::Range('a', 'e').overlaps(&Label::Range('f', 'z')));
}

#[test]
fn test_dfa_minimize() {
    // Create a DFA with redundant states
    let a = Nfa::char('a');
    let ab = a.star();
    let dfa = Dfa::from_nfa(&ab);
    let min = dfa.minimize();

    // Should accept same language
    assert!(min.accepts(""));
    assert!(min.accepts("a"));
    assert!(min.accepts("aaa"));
}

#[test]
fn test_nfa_range() {
    let nfa = Nfa::range('a', 'c');
    assert!(nfa.accepts("a"));
    assert!(nfa.accepts("b"));
    assert!(nfa.accepts("c"));
    assert!(!nfa.accepts("d"));
}

#[test]
fn test_constraint_automaton_sample() {
    let mut dfa = Dfa::new();
    let s1 = dfa.add_state();
    dfa.add_transition(0, 'h', s1);
    dfa.accepting.insert(s1);

    let ca = ConstraintAutomaton::from_dfa(dfa);
    let sample = ca.sample();
    assert!(sample.is_some());
    assert_eq!(sample.expect("test operation should succeed"), "h");
}
