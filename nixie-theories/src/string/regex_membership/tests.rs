//! `tests`: tests for `regex_membership`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;

fn parse(m: &mut TermManager, src: &str) -> TermId {
    nixie_core::smtlib::parse_term(src, m).expect("parse regex term")
}

/// Compile the regex operand of an `str.in_re` term.
fn compile_from_in_re(m: &TermManager, in_re: TermId) -> Option<Arc<Regex>> {
    match &m.get(in_re).expect("term").kind {
        TermKind::StrInRe(_, re) => compile_regex(m, *re),
        _ => panic!("expected str.in_re"),
    }
}

#[test]
fn compile_and_match_range_star_concat() {
    let mut m = TermManager::new();
    // ".*[0-9]" – any string ending in a digit.
    let t = parse(
        &mut m,
        r#"(str.in_re s (re.++ (re.* re.allchar) (re.range "0" "9")))"#,
    );
    let re = compile_from_in_re(&m, t).expect("ground regex");
    assert!(re.matches("0"));
    assert!(re.matches("abc7"));
    assert!(!re.matches("abc"));
    assert!(!re.matches(""));
}

#[test]
fn compile_union_and_to_re() {
    let mut m = TermManager::new();
    let t = parse(
        &mut m,
        r#"(str.in_re s (re.union (str.to_re "cat") (str.to_re "dog")))"#,
    );
    let re = compile_from_in_re(&m, t).expect("ground");
    assert!(re.matches("cat"));
    assert!(re.matches("dog"));
    assert!(!re.matches("cow"));
}

#[test]
fn compile_power_and_loop() {
    let mut m = TermManager::new();
    let pow = parse(&mut m, r#"(str.in_re s ((_ re.^ 3) (str.to_re "ab")))"#);
    let re = compile_from_in_re(&m, pow).expect("ground");
    assert!(re.matches("ababab"));
    assert!(!re.matches("abab"));

    let lp = parse(&mut m, r#"(str.in_re s ((_ re.loop 1 2) (str.to_re "z")))"#);
    let re = compile_from_in_re(&m, lp).expect("ground");
    assert!(re.matches("z"));
    assert!(re.matches("zz"));
    assert!(!re.matches(""));
    assert!(!re.matches("zzz"));
}

#[test]
fn compile_complement_and_diff() {
    let mut m = TermManager::new();
    let comp = parse(&mut m, r#"(str.in_re s (re.comp (str.to_re "no")))"#);
    let re = compile_from_in_re(&m, comp).expect("ground");
    assert!(!re.matches("no"));
    assert!(re.matches("yes"));

    let diff = parse(
        &mut m,
        r#"(str.in_re s (re.diff (re.* re.allchar) (str.to_re "bad")))"#,
    );
    let re = compile_from_in_re(&m, diff).expect("ground");
    assert!(!re.matches("bad"));
    assert!(re.matches("good"));
    assert!(re.matches(""));
}

#[test]
fn non_ground_regex_is_none() {
    let mut m = TermManager::new();
    let sort = m.sorts.string_sort();
    let x = m.mk_var("x", sort);
    let re = m.mk_str_to_re(x);
    assert!(
        compile_regex(&m, re).is_none(),
        "str.to_re of a variable must be non-ground"
    );
}

#[test]
fn search_finds_shortest_word() {
    // ".*[0-9]": shortest accepted word is a single digit.
    let re = Regex::concat(vec![Regex::star(Regex::all_char()), Regex::range('0', '9')]);
    match search_word(&re, 0, None, 4000, 4096) {
        WordSearch::Found(w) => {
            assert_eq!(w.chars().count(), 1);
            assert!(re.matches(&w));
        }
        other => panic!("expected Found, got {other:?}"),
    }
}

#[test]
fn search_detects_empty_intersection() {
    // [0-9] ∩ [a-z] is empty.
    let re = Regex::inter(vec![Regex::range('0', '9'), Regex::range('a', 'z')]);
    assert_eq!(search_word(&re, 0, None, 4000, 4096), WordSearch::Empty);
}

#[test]
fn search_respects_length_lower_bound() {
    // All strings, but require length ≥ 3.
    let re = Regex::all();
    match search_word(&re, 3, None, 4000, 4096) {
        WordSearch::Found(w) => assert_eq!(w.chars().count(), 3),
        other => panic!("expected Found len 3, got {other:?}"),
    }
}

#[test]
fn search_complement_shortest_is_empty_string() {
    // complement of "a": the empty string is accepted (≠ "a").
    let re = Regex::complement(Regex::literal("a"));
    assert_eq!(
        search_word(&re, 0, None, 4000, 4096),
        WordSearch::Found(String::new())
    );
}

/// Exact values for `str.replace_re` (shortest **leftmost** match, empty
/// match included) and `str.replace_re_all` (every shortest **non-empty**
/// match, left to right).
fn first(s: &str, re: &Arc<Regex>, t: &str) -> String {
    replace_re(s, re, t, ReplaceReMode::First).expect("within the derivative budget")
}

fn all(s: &str, re: &Arc<Regex>, t: &str) -> String {
    replace_re(s, re, t, ReplaceReMode::All).expect("within the derivative budget")
}

#[test]
fn replace_re_takes_the_leftmost_shortest_match() {
    let b = Regex::literal("b");
    assert_eq!(first("abcabc", &b, "X"), "aXcabc");
    assert_eq!(all("abcabc", &b, "X"), "aXcaXc");

    // Leftmost wins over shortest: the match at position 1 is chosen even
    // though "bc" and "b" both start there – then the shortest of those.
    let bc_or_b = Regex::union(vec![Regex::literal("bc"), Regex::literal("b")]);
    assert_eq!(first("abcabc", &bc_or_b, "X"), "aXcabc");
}

#[test]
fn replace_re_handles_an_empty_matching_regex() {
    // "if the language of r contains the empty string, the result is to
    // prepend t to s" – because the empty match at position 0 *is* the
    // shortest leftmost match.
    let epsilon = Regex::literal("");
    assert_eq!(first("abc", &epsilon, "X"), "Xabc");
    assert_eq!(first("", &epsilon, "X"), "X");
    // `replace_re_all` only ever replaces non-empty matches.
    assert_eq!(all("abc", &epsilon, "X"), "abc");
    assert_eq!(all("", &epsilon, "X"), "");

    let a_star = Regex::star(Regex::literal("a"));
    assert_eq!(first("aaa", &a_star, "X"), "Xaaa");
    assert_eq!(first("", &a_star, "X"), "X");
    assert_eq!(all("aaa", &a_star, "X"), "XXX");

    // A union with `""` in it: the empty alternative is skipped by `_all`,
    // taken by the first-match form.
    let eps_or_b = Regex::union(vec![Regex::literal(""), Regex::literal("b")]);
    assert_eq!(first("abc", &eps_or_b, "X"), "Xabc");
    assert_eq!(all("abc", &eps_or_b, "X"), "aXc");
}

#[test]
fn replace_re_without_a_match_is_the_identity() {
    let z = Regex::literal("z");
    assert_eq!(first("abc", &z, "X"), "abc");
    assert_eq!(all("abc", &z, "X"), "abc");
    let none = Regex::none();
    assert_eq!(first("abc", &none, "X"), "abc");
    assert_eq!(all("abc", &none, "X"), "abc");
    assert_eq!(first("", &none, "X"), "");
}

#[test]
fn replace_re_non_nullable_matches_are_consumed_whole() {
    let a_plus = Regex::plus(Regex::literal("a"));
    assert_eq!(first("aaab", &a_plus, "X"), "Xaab");
    assert_eq!(all("aaab", &a_plus, "X"), "XXXb");

    // A two-character non-nullable match advances the scan by two.
    let ab = Regex::literal("ab");
    assert_eq!(all("ababc", &ab, "X"), "XXc");

    assert_eq!(all("abc", &Regex::all_char(), "X"), "XXX");
    assert_eq!(first("abc", &Regex::all(), "X"), "Xabc");
}

#[test]
fn replace_re_is_code_point_aware() {
    // A non-ASCII pattern and subject: positions are counted in `char`s,
    // never in UTF-8 bytes.
    let e_acute = Regex::literal("é");
    assert_eq!(first("aéb", &e_acute, "X"), "aXb");
    assert_eq!(all("éaé", &e_acute, "X"), "XaX");
    assert_eq!(
        all("abc", &Regex::range('a', 'b'), "\u{2ffff}"),
        "\u{2ffff}\u{2ffff}c"
    );
}
