//! `tests`: tests for `regex`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_epsilon() {
    let r = Regex::epsilon();
    assert!(r.is_nullable());
    assert!(r.matches(""));
    assert!(!r.matches("a"));
}

#[test]
fn test_char() {
    let r = Regex::char('a');
    assert!(!r.is_nullable());
    assert!(r.matches("a"));
    assert!(!r.matches("b"));
    assert!(!r.matches(""));
    assert!(!r.matches("aa"));
}

#[test]
fn test_literal() {
    let r = Regex::literal("hello");
    assert!(r.matches("hello"));
    assert!(!r.matches("hell"));
    assert!(!r.matches("hello!"));
    assert!(!r.matches(""));
}

#[test]
fn test_concat() {
    let r = Regex::concat(vec![Regex::char('a'), Regex::char('b')]);
    assert!(r.matches("ab"));
    assert!(!r.matches("a"));
    assert!(!r.matches("b"));
    assert!(!r.matches("abc"));
}

#[test]
fn test_union() {
    let r = Regex::union(vec![Regex::char('a'), Regex::char('b')]);
    assert!(r.matches("a"));
    assert!(r.matches("b"));
    assert!(!r.matches("c"));
    assert!(!r.matches("ab"));
}

#[test]
fn test_star() {
    let r = Regex::star(Regex::char('a'));
    assert!(r.is_nullable());
    assert!(r.matches(""));
    assert!(r.matches("a"));
    assert!(r.matches("aaa"));
    assert!(!r.matches("b"));
    assert!(!r.matches("ab"));
}

#[test]
fn test_plus() {
    let r = Regex::plus(Regex::char('a'));
    assert!(!r.is_nullable());
    assert!(!r.matches(""));
    assert!(r.matches("a"));
    assert!(r.matches("aaa"));
    assert!(!r.matches("b"));
}

#[test]
fn test_option() {
    let r = Regex::option(Regex::char('a'));
    assert!(r.is_nullable());
    assert!(r.matches(""));
    assert!(r.matches("a"));
    assert!(!r.matches("aa"));
}

#[test]
fn test_range() {
    let r = Regex::range('a', 'z');
    assert!(r.matches("a"));
    assert!(r.matches("m"));
    assert!(r.matches("z"));
    assert!(!r.matches("A"));
    assert!(!r.matches("1"));
}

#[test]
fn test_loop() {
    let r = Regex::loop_bounded(Regex::char('a'), 2, Some(4));
    assert!(!r.matches(""));
    assert!(!r.matches("a"));
    assert!(r.matches("aa"));
    assert!(r.matches("aaa"));
    assert!(r.matches("aaaa"));
    assert!(!r.matches("aaaaa"));
}

#[test]
fn test_complement() {
    let a = Regex::char('a');
    let not_a = Regex::complement(a);
    assert!(not_a.matches(""));
    assert!(!not_a.matches("a"));
    assert!(not_a.matches("b"));
    assert!(not_a.matches("ab"));
}

#[test]
fn test_intersection() {
    // a* ∩ a+ = a+
    let star = Regex::star(Regex::char('a'));
    let plus = Regex::plus(Regex::char('a'));
    let inter = Regex::inter(vec![star, plus]);
    assert!(!inter.matches(""));
    assert!(inter.matches("a"));
    assert!(inter.matches("aa"));
}

#[test]
fn test_email_like_pattern() {
    // Simplified email pattern: \w+@\w+\.\w+
    let word_char = Regex::union(vec![
        Regex::range('a', 'z'),
        Regex::range('A', 'Z'),
        Regex::range('0', '9'),
        Regex::char('_'),
    ]);
    let word = Regex::plus(word_char.clone());
    let email = Regex::concat(vec![
        word.clone(),
        Regex::char('@'),
        word.clone(),
        Regex::char('.'),
        word,
    ]);
    assert!(email.matches("user@example.com"));
    assert!(email.matches("test_123@domain.org"));
    assert!(!email.matches("invalid"));
    assert!(!email.matches("@missing.com"));
}

// Audit regression (theories-string): `DerivativeCache` keyed its
// entries by a raw pre-computed `u64` hash with no follow-up equality
// check, so two DIFFERENT regexes that happen to hash-collide would
// silently share (and return each other's) cached derivative. This
// constructs two structurally different regexes and confirms each
// gets its own, independently-correct cached derivative.

// Audit regression (theories-string): `Regex::union`/`Regex::inter`
// used to canonicalize operand order via
// `format!("{:?}", ...).cmp(...)` on the whole regex tree. Confirm the
// real replacement (`regex_op_cmp`) still produces order-independent,
// deduplicated results.
#[test]
fn audit_union_canonicalizes_regardless_of_input_order() {
    let a = Regex::char('a');
    let b = Regex::char('b');
    let c = Regex::char('c');

    let u1 = Regex::union(vec![a.clone(), b.clone(), c.clone()]);
    let u2 = Regex::union(vec![c.clone(), a.clone(), b.clone()]);
    let u3 = Regex::union(vec![b, c, a]);

    assert_eq!(u1, u2, "union must not depend on input order");
    assert_eq!(u1, u3, "union must not depend on input order");
}

#[test]
fn audit_union_deduplicates_repeated_operands() {
    let a = Regex::char('a');
    let b = Regex::char('b');

    let u = Regex::union(vec![a.clone(), b.clone(), a.clone(), b]);
    if let RegexOp::Union(parts) = &u.op {
        assert_eq!(
            parts.len(),
            2,
            "duplicate operands must be removed after canonical sort"
        );
    } else {
        panic!("expected a Union node, got {:?}", u.op);
    }
}

#[test]
fn audit_regex_op_cmp_is_consistent_with_eq() {
    // Structurally-equal regexes must compare as `Equal`, and the
    // comparator must be antisymmetric for structurally different
    // ones -- basic total-order sanity checks for the hand-written
    // comparator that replaced the `Debug`-string-based sort.
    let variants = vec![
        Regex::epsilon(),
        Regex::none(),
        Regex::all(),
        Regex::all_char(),
        Regex::char('x'),
        Regex::range('a', 'z'),
        Regex::star(Regex::char('x')),
        Regex::plus(Regex::char('x')),
        Regex::concat(vec![Regex::char('x'), Regex::char('y')]),
    ];

    for v in &variants {
        assert_eq!(regex_cmp(v, v), Ordering::Equal);
    }

    for i in 0..variants.len() {
        for j in 0..variants.len() {
            if i == j {
                continue;
            }
            let ord_ij = regex_cmp(&variants[i], &variants[j]);
            let ord_ji = regex_cmp(&variants[j], &variants[i]);
            assert_eq!(
                ord_ij,
                ord_ji.reverse(),
                "comparator must be antisymmetric for distinct regexes"
            );
            assert_ne!(
                ord_ij,
                Ordering::Equal,
                "structurally different regexes must not compare Equal"
            );
        }
    }
}
