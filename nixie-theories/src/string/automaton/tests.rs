//! `tests`: tests for `automaton`, kept in a file of their own so the
//! production module holds no test code (issue #64).

    use super::*;

    #[test]
    fn test_automaton_creation() {
        let nfa = Automaton::new(0);
        assert_eq!(nfa.initial, 0);
        assert!(nfa.accepting.is_empty());
    }

    #[test]
    fn test_single_char() {
        let mut builder = AutomatonBuilder::new();
        let nfa = builder.char_automaton('a');

        assert!(nfa.accepts("a"));
        assert!(!nfa.accepts("b"));
        assert!(!nfa.accepts("aa"));
    }

    #[test]
    fn test_union() {
        let mut builder = AutomatonBuilder::new();
        let a = builder.char_automaton('a');
        let b = builder.char_automaton('b');

        let union = a.union(&b);

        assert!(union.accepts("a"));
        assert!(union.accepts("b"));
        assert!(!union.accepts("c"));
    }

    #[test]
    fn test_concatenation() {
        let mut builder = AutomatonBuilder::new();
        let a = builder.char_automaton('a');
        let b = builder.char_automaton('b');

        let concat = a.concatenation(&b);

        assert!(concat.accepts("ab"));
        assert!(!concat.accepts("a"));
        assert!(!concat.accepts("b"));
        assert!(!concat.accepts("ba"));
    }

    #[test]
    fn test_kleene_star() {
        let mut builder = AutomatonBuilder::new();
        let a = builder.char_automaton('a');

        let star = a.kleene_star();

        assert!(star.accepts(""));
        assert!(star.accepts("a"));
        assert!(star.accepts("aa"));
        assert!(star.accepts("aaa"));
        assert!(!star.accepts("b"));
    }

    #[test]
    fn test_nfa_to_dfa() {
        let mut nfa = Automaton::new(0);
        nfa.add_transition(0, Symbol::Epsilon, 1);
        nfa.add_transition(1, Symbol::Char('a'), 2);
        nfa.mark_accepting(2);

        let dfa = nfa.to_dfa();

        assert!(dfa.is_deterministic);
        assert!(dfa.accepts("a"));
        assert!(!dfa.accepts("b"));
    }
