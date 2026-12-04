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

// ========  ========
// The backward scan of `replace_re` tabulates the shortest match at every
// start position in one pass over the input, where the per-position scan
// restarted the regex at every position.
// ========  ========

/// A small deterministic generator: xorshift64*, so a failing seed names
/// its case.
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

const ALPHABET: [char; 5] = ['a', 'b', 'c', 'é', '字'];

/// A random regex over a three-letter alphabet, with stars, unions,
/// complements and bounded loops – the shapes whose derivative automata stay
/// small enough for the backward scan.
fn random_regex(rng: &mut Rng, depth: u32) -> Arc<Regex> {
    let leaf = |rng: &mut Rng| match rng.below(4) {
        0 => Regex::char(ALPHABET[rng.below(3)]),
        1 => Regex::range('a', 'b'),
        2 => Regex::literal(&random_word(rng, 2)),
        _ => Regex::all_char(),
    };
    if depth >= 3 {
        return leaf(rng);
    }
    let part = |rng: &mut Rng| random_regex(rng, depth + 1);
    match rng.below(9) {
        0 | 1 | 2 => leaf(rng),
        3 => Regex::concat((0..1 + rng.below(3)).map(|_| part(rng)).collect()),
        4 => Regex::union((0..2 + rng.below(2)).map(|_| part(rng)).collect()),
        5 => Regex::star(part(rng)),
        6 => Regex::plus(part(rng)),
        7 => Regex::option(part(rng)),
        _ => Regex::complement(part(rng)),
    }
}

fn random_word(rng: &mut Rng, max_len: usize) -> String {
    (0..rng.below(max_len + 1))
        .map(|_| ALPHABET[rng.below(ALPHABET.len())])
        .collect()
}

/// Every random case: the backward scan and the per-position scan give the
/// same replacement, for both operators, over random regexes and inputs
/// that include non-ASCII characters and matches that overlap.
#[test]
fn backward_scan_agrees_with_the_per_position_scan() {
    let mut table_path = 0usize;
    for seed in 0..4000u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
        let regex = random_regex(&mut rng, 0);
        let input = random_word(&mut rng, 10);
        let chars: Vec<char> = input.chars().collect();
        if shortest_match_endpoints(&regex, &chars).is_some() {
            table_path += 1;
        }
        for mode in [ReplaceReMode::First, ReplaceReMode::All] {
            let scanned = replace_re_by_scanning(&chars, &regex, "X", mode)
                .expect("the scan stays within its budget on these inputs");
            let tabulated = replace_re(&input, &regex, "X", mode)
                .expect("the work budget holds on these inputs");
            assert_eq!(
                tabulated, scanned,
                "seed {seed}, {mode:?}: {regex:?} on {input:?}"
            );
        }
    }
    // The differential is about the backward scan: nearly every case must
    // have taken it, or it compared the scan with itself.
    assert!(
        table_path > 3900,
        "only {table_path} of 4 000 cases took the backward scan"
    );
}

/// The issue's shape: `a* b` over `a^n` has no match, and the per-position
/// scan paid `n(n+1)/2` derivatives to find out – 1 047 728 at `n = 1 447`
/// against a budget of 1 048 576, and over it from `1 448` on, where the
/// term answered `unknown`.  The backward scan is linear in `n` whatever
/// `n` is, and the operators agree with the scan's answers at the boundary.
#[test]
fn a_star_b_over_a_long_run_of_a_is_decided_at_any_length() {
    let regex = Regex::concat(vec![Regex::star(Regex::char('a')), Regex::char('b')]);
    for n in [1usize, 2, 1_447, 1_448, 2_000, 20_000] {
        let input = "a".repeat(n);
        let expected = input.clone();
        assert_eq!(
            replace_re(&input, &regex, "X", ReplaceReMode::All),
            Some(expected.clone())
        );
        assert_eq!(
            replace_re(&input, &regex, "X", ReplaceReMode::First),
            Some(expected)
        );
    }
    // With the `b` present, the match is the whole prefix up to it: the
    // shortest leftmost match of `a* b` at position 0 is `a^n b`.
    let with_b = format!("{}b{}", "a".repeat(1_448), "a".repeat(3));
    assert_eq!(
        replace_re(&with_b, &regex, "X", ReplaceReMode::First),
        Some(format!("X{}", "a".repeat(3)))
    );
    // Replace-all: the first match consumes `a* b`, then `a* b` fails on
    // the tail and each remaining character is copied.
    assert_eq!(
        replace_re(&with_b, &regex, "X", ReplaceReMode::All),
        Some(format!("X{}", "a".repeat(3)))
    );
    // Repeated replacements: the shortest non-empty match of `a+` is one
    // character, so every `a` becomes an `X`, the `b`s are copied.
    let plus = Regex::plus(Regex::char('a'));
    assert_eq!(
        replace_re("aabaaab", &plus, "X", ReplaceReMode::All),
        Some("XXbXXXb".to_string())
    );
    // Non-ASCII: code points, not bytes, are the positions.
    let wide = Regex::concat(vec![Regex::star(Regex::char('é')), Regex::char('字')]);
    assert_eq!(
        replace_re(&"é".repeat(1_448), &wide, "X", ReplaceReMode::All),
        Some("é".repeat(1_448))
    );
}

/// A regex whose derivative automaton outgrows the backward scan's bound
/// (a literal longer than the state cap) takes the per-position scan, and
/// both operators answer the same as just under the bound.
#[test]
fn a_regex_past_the_state_cap_falls_back_to_the_scan() {
    let n = MAX_REPLACE_RE_STATES + 1;
    let literal = format!("{}b", "a".repeat(n));
    let regex = Regex::literal(&literal);
    let chars: Vec<char> = literal.chars().collect();
    assert!(
        shortest_match_endpoints(&regex, &chars).is_none(),
        "a literal of {} characters has {} states, over the cap",
        n + 1,
        n + 1
    );
    let under = format!("{}b", "a".repeat(MAX_REPLACE_RE_STATES - 1));
    let regex_under = Regex::literal(&under);
    for (re, word) in [(&regex, &literal), (&regex_under, &under)] {
        assert_eq!(
            replace_re(word, re, "X", ReplaceReMode::First),
            Some("X".to_string())
        );
        assert_eq!(
            replace_re(&format!("{word}c"), re, "X", ReplaceReMode::All),
            Some("Xc".to_string())
        );
        // No match: the scan copies every character.
        assert_eq!(
            replace_re(&format!("{}c", "a".repeat(n)), re, "X", ReplaceReMode::All),
            Some(format!("{}c", "a".repeat(n)))
        );
    }
}
