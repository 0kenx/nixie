//! A directly nested `and`/`or` joins its parent's operand list in the
//! parser (`Parser::close_or_absorb`, `nixie-core/src/smtlib/parser/terms.rs`).
//!
//! `mk_and`/`mk_or` splice small already-built same-connective operands inline
//! (up to `INLINE_FLATTEN_CAP`) and keep wider operands as children so chained
//! `let` conjunctions stay O(n) in child slots and arena memory instead of
//! Θ(n²). Directly nested syntactic `and` under `and` (`or` under `or`) is
//! absorbed in the parser so flat and nested spellings build one flat term.
//! These tests pin what that must preserve:
//!
//! 1. every directly nested spelling of one conjunction – right-nested,
//!    left-nested, flat – builds the same flat term, with the same ordered
//!    operands, and no intermediate connective nodes;
//! 2. directly nested random trees mixing `and`, `or`, `true`, `false` and
//!    single-operand levels build the exact flattened term;
//! 3. a `let`, an annotation, a `not` or the other operator between two
//!    levels keeps the inner term as a built term (small inner connectives
//!    still flatten into the outer node; wider ones stay as children);
//! 4. chained `let` conjunctions/disjunctions stay O(n) in arena slots and
//!    flattened depth even past `MAX_PARSE_DEPTH`, while alternating chains
//!    that genuinely grow depth are still rejected;
//! 5. the syntactic nesting depth of the input is still charged while the
//!    frames are open – the absorbed frame was on the stack, and counted.

use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::smtlib::{Command, parse_script, parse_term};

/// Parse a script, returning the manager plus the asserted term ids in order.
fn parse_asserts(script: &str) -> (TermManager, Vec<TermId>) {
    let mut manager = TermManager::new();
    let commands = parse_script(script, &mut manager).expect("script should parse");
    let asserts = commands
        .into_iter()
        .filter_map(|c| match c {
            Command::Assert(t) => Some(t),
            _ => None,
        })
        .collect();
    (manager, asserts)
}

fn declare_bools(n: usize) -> String {
    (0..n)
        .map(|i| format!("(declare-const p{i} Bool)\n"))
        .collect()
}

/// `(and p0 (and p1 (and p2 p3)))`.
fn right_nested(op: &str, leaves: &[String]) -> String {
    let mut out = leaves.last().cloned().expect("a leaf");
    for leaf in leaves[..leaves.len() - 1].iter().rev() {
        out = format!("({op} {leaf} {out})");
    }
    out
}

/// `(and (and (and p0 p1) p2) p3)`.
fn left_nested(op: &str, leaves: &[String]) -> String {
    let mut out = leaves[0].clone();
    for leaf in &leaves[1..] {
        out = format!("({op} {out} {leaf})");
    }
    out
}

/// `(and p0 p1 p2 p3)`.
fn flat(op: &str, leaves: &[String]) -> String {
    let names: Vec<&str> = leaves.iter().map(String::as_str).collect();
    format!("({op} {})", names.join(" "))
}

/// The operands of `t` when it is an `And`/`Or` node of the expected kind.
fn operands(manager: &TermManager, t: TermId, or: bool) -> Vec<TermId> {
    match &manager.get(t).expect("term").kind {
        TermKind::And(args) if !or => args.iter().copied().collect(),
        TermKind::Or(args) if or => args.iter().copied().collect(),
        other => panic!("expected a conjunction/disjunction, got {other:?}"),
    }
}

/// How many `And`/`Or` nodes the arena holds.
fn connective_nodes(manager: &TermManager) -> usize {
    (0..manager.len() as u32)
        .filter_map(|i| manager.get(TermId(i)))
        .filter(|t| matches!(t.kind, TermKind::And(_) | TermKind::Or(_)))
        .count()
}

/// A structural spelling of a Boolean term over variables and connectives –
/// the same text from two managers means the same term.
fn shape(manager: &TermManager, t: TermId) -> String {
    match &manager.get(t).expect("term").kind {
        TermKind::True => "true".to_string(),
        TermKind::False => "false".to_string(),
        TermKind::Var(name) => manager.resolve_str(*name).to_string(),
        TermKind::Not(inner) => format!("(not {})", shape(manager, *inner)),
        TermKind::And(args) => {
            let parts: Vec<String> = args.iter().map(|&a| shape(manager, a)).collect();
            format!("(and {})", parts.join(" "))
        }
        TermKind::Or(args) => {
            let parts: Vec<String> = args.iter().map(|&a| shape(manager, a)).collect();
            format!("(or {})", parts.join(" "))
        }
        other => panic!("unexpected term {other:?}"),
    }
}

/// The variable named `name` anywhere under `t`.
fn find_var(manager: &TermManager, t: TermId, name: &str) -> Option<TermId> {
    let kind = &manager.get(t).expect("term").kind;
    if let TermKind::Var(spur) = kind {
        return (manager.resolve_str(*spur) == name).then_some(t);
    }
    nixie_core::ast::get_children(kind)
        .into_iter()
        .find_map(|child| find_var(manager, child, name))
}

/// The shape of a script's single `(assert …)` over the declared `a`, `b`,
/// `c`; an assertion that folds to `true` produces no command at all, and
/// reads as that.
fn shape_of_assert(assertion: &str) -> String {
    let script = format!(
        "(declare-const a Bool) (declare-const b Bool) (declare-const c Bool) (assert {assertion})"
    );
    let (manager, asserts) = parse_asserts(&script);
    match asserts.as_slice() {
        [] => "true".to_string(),
        [only] => shape(&manager, *only),
        more => panic!("{} assertions, one expected", more.len()),
    }
}

#[test]
fn every_spelling_of_one_conjunction_builds_the_flat_term_and_no_other() {
    const MAX_PARSE_DEPTH: usize = 65536;
    for (op, or) in [("and", false), ("or", true)] {
        for n in [2usize, 3, 4, 7, 64, 1024, 4096, MAX_PARSE_DEPTH - 1] {
            let leaves: Vec<String> = (0..n).map(|i| format!("p{i}")).collect();
            let spellings = [
                right_nested(op, &leaves),
                left_nested(op, &leaves),
                flat(op, &leaves),
            ];
            let mut built = Vec::new();
            for spelling in &spellings {
                let script = format!("{}(assert {spelling})", declare_bools(n));
                let (manager, asserts) = parse_asserts(&script);
                let arena_len = manager.len();
                built.push((manager, asserts[0], arena_len));
            }
            let (flat_manager, flat_term, flat_len) = &built[2];
            for (_, term, arena_len) in &built[..2] {
                assert_eq!(
                    term, flat_term,
                    "{op}, n = {n}: a nested spelling of one {op}"
                );
                assert_eq!(
                    arena_len, flat_len,
                    "{op}, n = {n}: the arena of a nested spelling"
                );
            }
            let args = operands(flat_manager, *flat_term, or);
            assert_eq!(args.len(), n, "{op}, n = {n}");
            for (i, &leaf) in args.iter().enumerate() {
                let leaf_term = flat_manager.get(leaf).expect("operand");
                let name = match &leaf_term.kind {
                    TermKind::Var(name) => *name,
                    other => panic!("{op}, n = {n}: operand {i} is {other:?}"),
                };
                assert_eq!(
                    flat_manager.resolve_str(name),
                    format!("p{i}"),
                    "{op}, n = {n}: operand order"
                );
            }
            assert_eq!(
                connective_nodes(flat_manager),
                1,
                "{op}, n = {n}: exactly one {op} node is interned"
            );
        }
    }
}

/// A small deterministic generator – no dependency, reproducible everywhere.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }

    fn below(&mut self, n: u64) -> usize {
        (self.next() % n) as usize
    }
}

enum Tree {
    Leaf(bool),
    Var(u8),
    /// `true` for `or`; every node is spelled as a right-nested binary chain.
    Node(bool, Vec<Tree>),
}

impl Tree {
    fn grow(rng: &mut Lcg, depth: usize) -> Tree {
        if depth == 0 || rng.below(3) == 0 {
            match rng.below(5) {
                0 => Tree::Leaf(true),
                1 => Tree::Leaf(false),
                k => Tree::Var((k - 2) as u8),
            }
        } else {
            let count = 1 + rng.below(3);
            Tree::Node(
                rng.below(2) == 1,
                (0..count).map(|_| Tree::grow(rng, depth - 1)).collect(),
            )
        }
    }

    fn spell_nested(&self) -> String {
        match self {
            Tree::Leaf(true) => "true".to_string(),
            Tree::Leaf(false) => "false".to_string(),
            Tree::Var(i) => format!("q{i}"),
            Tree::Node(or, children) => {
                let op = if *or { "or" } else { "and" };
                let mut out = children.last().expect("a child").spell_nested();
                for child in children[..children.len() - 1].iter().rev() {
                    out = format!("({op} {} {out})", child.spell_nested());
                }
                out
            }
        }
    }

    /// The same tree with some levels spelled flat.
    fn spell_partly_flat(&self, rng: &mut Lcg) -> String {
        match self {
            Tree::Leaf(true) => "true".to_string(),
            Tree::Leaf(false) => "false".to_string(),
            Tree::Var(i) => format!("q{i}"),
            Tree::Node(or, children) => {
                let op = if *or { "or" } else { "and" };
                if children.len() > 1 && rng.below(2) == 0 {
                    let spelled: Vec<String> =
                        children.iter().map(|c| c.spell_partly_flat(rng)).collect();
                    format!("({op} {})", spelled.join(" "))
                } else {
                    let mut out = children.last().expect("a child").spell_partly_flat(rng);
                    for child in children[..children.len() - 1].iter().rev() {
                        out = format!("({op} {} {out})", child.spell_partly_flat(rng));
                    }
                    out
                }
            }
        }
    }
}

/// Reference builder mirroring syntactic same-connective absorption:
/// directly nested `Tree::Node` children of the same connective join their
/// parent's operand list, while a different connective that happens to
/// collapse to the parent's connective via constant folding is kept as a
/// child (matching `mk_and`/`mk_or` not splicing already-built nodes).
fn build_absorbed(manager: &mut TermManager, tree: &Tree) -> TermId {
    fn collect_same(manager: &mut TermManager, or: bool, node: &Tree, out: &mut Vec<TermId>) {
        match node {
            Tree::Node(_, children) if children.len() == 1 => {
                collect_same(manager, or, &children[0], out);
            }
            Tree::Node(child_or, grandchildren) if *child_or == or => {
                for g in grandchildren {
                    collect_same(manager, or, g, out);
                }
            }
            _ => out.push(build_absorbed(manager, node)),
        }
    }

    match tree {
        Tree::Leaf(true) => manager.mk_true(),
        Tree::Leaf(false) => manager.mk_false(),
        Tree::Var(i) => manager.mk_var(&format!("q{i}"), manager.sorts.bool_sort),
        Tree::Node(_, children) if children.len() == 1 => build_absorbed(manager, &children[0]),
        Tree::Node(or, children) => {
            let mut args = Vec::new();
            for child in children {
                collect_same(manager, *or, child, &mut args);
            }
            if *or {
                manager.mk_or(args)
            } else {
                manager.mk_and(args)
            }
        }
    }
}

/// Level-by-level builder with no absorption: each syntactic binary level
/// builds its own `mk_and`/`mk_or` node (the arena-bloat reference).
fn build_unabsorbed_binary(manager: &mut TermManager, tree: &Tree) -> TermId {
    match tree {
        Tree::Leaf(true) => manager.mk_true(),
        Tree::Leaf(false) => manager.mk_false(),
        Tree::Var(i) => manager.mk_var(&format!("q{i}"), manager.sorts.bool_sort),
        Tree::Node(or, children) => {
            let mut acc = build_unabsorbed_binary(manager, children.last().expect("a child"));
            for child in children[..children.len() - 1].iter().rev() {
                let lhs = build_unabsorbed_binary(manager, child);
                acc = if *or {
                    manager.mk_or([lhs, acc])
                } else {
                    manager.mk_and([lhs, acc])
                };
            }
            acc
        }
    }
}

#[test]
fn a_nested_tree_builds_what_the_level_by_level_construction_built() {
    let declared: String = (0..3)
        .map(|i| format!("(declare-const q{i} Bool)\n"))
        .collect();
    let mut rng = Lcg(0x5eed_1234_abcd);
    let mut fewer = 0;
    for round in 0..3000 {
        let tree = Tree::grow(&mut rng, 6);
        let script = format!("{declared}(assert {})", tree.spell_nested());
        let (mut manager, asserts) = parse_asserts(&script);
        let parsed = asserts[0];
        let parser_connectives = connective_nodes(&manager);

        // The absorbed oracle runs in the parser's own arena: hash-consing
        // answers the same `TermId` when syntactic absorption matched.
        let expected = build_absorbed(&mut manager, &tree);
        assert_eq!(parsed, expected, "round {round}: {}", tree.spell_nested());

        // Building every binary nesting level without absorption interns
        // strictly more connective nodes on multi-level trees.
        let _unabsorbed = build_unabsorbed_binary(&mut manager, &tree);
        assert!(
            connective_nodes(&manager) >= parser_connectives,
            "round {round}: unabsorbed binary build interned fewer connectives than the parser"
        );
        fewer += (connective_nodes(&manager) > parser_connectives) as usize;

        // A second spelling of the same tree, some levels flat, reads the
        // same term – the flat spelling was always the reference.
        let flat_script = format!("{declared}(assert {})", tree.spell_partly_flat(&mut rng));
        let (flat_manager, flat_asserts) = parse_asserts(&flat_script);
        assert_eq!(
            shape(&flat_manager, flat_asserts[0]),
            shape(&manager, parsed),
            "round {round}: a partly flat spelling"
        );
    }
    assert!(
        fewer > 1000,
        "the oracle must exercise trees of more than one level: {fewer}"
    );
}

#[test]
fn a_boundary_between_two_levels_keeps_the_inner_term() {
    // Directly nested: the inner conjunction is never a term.
    let (mut manager, asserts) = parse_asserts(
        "(declare-const a Bool)
         (declare-const b Bool)
         (declare-const c Bool)
         (assert (and a (and b c)))",
    );
    let len_after_parse = manager.len();
    let b = find_var(&manager, asserts[0], "b").expect("b under the assertion");
    let c = find_var(&manager, asserts[0], "c").expect("c under the assertion");
    assert_ne!(b, c, "two distinct variables");
    let inner = manager.mk_and([b, c]);
    assert!(
        inner.raw() as usize >= len_after_parse,
        "a directly nested `and` must not be interned"
    );
    assert_eq!(shape(&manager, asserts[0]), "(and a b c)");

    // A `let` around the inner level: its body is a term of its own – the
    // value the binding stands for – built as before; small inner conjunctions
    // (<= INLINE_FLATTEN_CAP) still flatten into the outer level.
    let (mut manager, asserts) = parse_asserts(
        "(declare-const a Bool)
         (declare-const b Bool)
         (declare-const c Bool)
         (assert (and a (let ((x b)) (and x c))))",
    );
    let len_after_parse = manager.len();
    let b = find_var(&manager, asserts[0], "b").expect("b under the assertion");
    let c = find_var(&manager, asserts[0], "c").expect("c under the assertion");
    assert_ne!(b, c, "two distinct variables");
    let inner = manager.mk_and([b, c]);
    assert!(
        (inner.raw() as usize) < len_after_parse,
        "the body of a `let` is built"
    );
    assert_eq!(shape(&manager, asserts[0]), "(and a b c)");

    // An annotation on the inner level: the annotated term is built (the
    // annotation is keyed by it) and a small inner conjunction still flattens.
    let (mut manager, asserts) = parse_asserts(
        "(declare-const a Bool)
         (declare-const b Bool)
         (declare-const c Bool)
         (assert (and a (! (and b c) :named inner)))",
    );
    let len_after_parse = manager.len();
    let b = find_var(&manager, asserts[0], "b").expect("b under the assertion");
    let c = find_var(&manager, asserts[0], "c").expect("c under the assertion");
    assert_ne!(b, c, "two distinct variables");
    let inner = manager.mk_and([b, c]);
    assert!(
        (inner.raw() as usize) < len_after_parse,
        "an annotated term is built"
    );
    assert_eq!(shape(&manager, asserts[0]), "(and a b c)");

    // A wide `let`-bound conjunction (> INLINE_FLATTEN_CAP = 8) is kept as a
    // child rather than spliced, bounding per-construction work to O(1).
    let wide_decls = declare_bools(10);
    let (manager, asserts) = parse_asserts(&format!(
        "{wide_decls}(assert (let ((w (and p0 p1 p2 p3 p4 p5 p6 p7 p8))) (and p9 w)))"
    ));
    assert_eq!(
        shape(&manager, asserts[0]),
        "(and p9 (and p0 p1 p2 p3 p4 p5 p6 p7 p8))"
    );
    assert_eq!(manager.flatten_connective_args(asserts[0], true).len(), 10);

    // `not` between the two: the negated conjunction is a term.
    let (mut manager, asserts) = parse_asserts(
        "(declare-const a Bool)
         (declare-const b Bool)
         (declare-const c Bool)
         (assert (and a (not (and b c))))",
    );
    let len_after_parse = manager.len();
    let b = find_var(&manager, asserts[0], "b").expect("b under the assertion");
    let c = find_var(&manager, asserts[0], "c").expect("c under the assertion");
    assert_ne!(b, c, "two distinct variables");
    let inner = manager.mk_and([b, c]);
    assert!(
        (inner.raw() as usize) < len_after_parse,
        "a negated `and` is built"
    );
    assert_eq!(shape(&manager, asserts[0]), "(and a (not (and b c)))");

    // The other operator: an `or` under an `and` is a term of its own, and
    // its own directly nested levels join it.
    let (manager, asserts) = parse_asserts(
        "(declare-const a Bool)
         (declare-const b Bool)
         (declare-const c Bool)
         (assert (and a (or b (or c a))))",
    );
    assert_eq!(shape(&manager, asserts[0]), "(and a (or b c a))");
    assert_eq!(connective_nodes(&manager), 2, "one `and`, one `or`");
}

#[test]
fn a_degenerate_level_reads_as_it_closed_before() {
    // (An empty `(and)` is a parse error in this parser, as it always was:
    // the driver reads an operand the moment a frame opens. Single-operand
    // levels, `true` and `false` are the degenerate cases that parse.)
    let cases = [
        ("(and a (and b))", "(and a b)"),
        ("(and (and a) b)", "(and a b)"),
        ("(and (and a) (and b))", "(and a b)"),
        ("(and true (and false b))", "(and true false b)"),
        ("(or false (or true b))", "(or false true b)"),
        (
            "(and a (and b true (and c false)))",
            "(and a b true c false)",
        ),
        ("(or (or a) (or (or b)))", "(or a b)"),
        (
            "(and (and true (and true a)) (and b (and true (and c true))))",
            "(and a b c)",
        ),
    ];
    for (nested, reference) in cases {
        let (nested, reference) = (shape_of_assert(nested), shape_of_assert(reference));
        assert_ne!(nested, "?", "a case that parsed to nothing");
        assert_eq!(nested, reference, "{nested}");
    }
    // What the degenerate levels fold to.
    // A repeated operand is kept, as `mk_and` keeps it.
    assert_eq!(shape_of_assert("(and (and a) (and a))"), "(and a a)");
    assert_eq!(shape_of_assert("(and (and a))"), "a");
    assert_eq!(shape_of_assert("(and true (and false b))"), "false");
    assert_eq!(shape_of_assert("(or false (or true b))"), "true");
}

#[test]
fn the_nesting_depth_of_the_input_is_still_charged() {
    // One level past the budget: the frames were open, and counted, even
    // though none of them built a term.
    let depth = 65537;
    let script = format!("{}true{}", "(and true ".repeat(depth), ")".repeat(depth));
    let mut manager = TermManager::new();
    let err = parse_term(&script, &mut manager).expect_err("one level past the budget");
    assert!(err.to_string().contains("term nesting too deep"), "{err}");

    // The deepest nesting the budget admits – 65,535 levels, the innermost
    // operand sitting one level below the outermost frame – parses to the
    // term it denotes, and one level more does not.
    let depth = 65535;
    let script = format!("{}true{}", "(and true ".repeat(depth), ")".repeat(depth));
    let mut manager = TermManager::new();
    let term = parse_term(&script, &mut manager).expect("at the budget");
    assert_eq!(term, manager.mk_true());
    assert_eq!(connective_nodes(&manager), 0, "every operand is `true`");
}

#[test]
fn chained_let_conjunctions_stay_linear_and_parse_past_depth_cap() {
    // 70,000 nested `let` bindings extending a conjunction (`$x_i = (and p_i $x_{i-1})`):
    // - stays O(n) in stored `And` operand slots (each binding holds 2 operands,
    //   not O(i));
    // - parses past `MAX_PARSE_DEPTH = 65536` because associative same-connective
    //   chains have flattened depth 2;
    // - flattens cleanly to all `n` leaves in left-to-right order.
    for (op, is_and, identity) in [("and", true, "true"), ("or", false, "false")] {
        let n = 70_000usize;
        let mut script = String::with_capacity(n * 48);
        for i in 0..n {
            script.push_str(&format!("(declare-const p{i} Bool)\n"));
        }
        script.push_str("(assert\n");
        for i in 0..n {
            let prev = if i == 0 {
                identity.to_string()
            } else {
                format!("$x{}", i - 1)
            };
            script.push_str(&format!(" (let (($x{i} ({op} p{i} {prev})))"));
        }
        script.push_str(&format!(" $x{}", n - 1));
        for _ in 0..n {
            script.push(')');
        }
        script.push(')');

        let (mut manager, asserts) = parse_asserts(&script);
        assert_eq!(asserts.len(), 1);
        let root = asserts[0];

        // Total stored operand slots across every connective node in the arena
        // must be linear in `n` (at most a small constant factor per binding,
        // never Θ(n²) ≈ 2.45e9).
        let total_slots: usize = (0..manager.len() as u32)
            .filter_map(|i| manager.get(TermId(i)))
            .map(|t| match &t.kind {
                TermKind::And(args) | TermKind::Or(args) => args.len(),
                _ => 0,
            })
            .sum();
        assert!(
            total_slots <= 10 * n,
            "{op}: each binding must store O(1) operands, got {total_slots} for n = {n}"
        );

        let flat = manager.flatten_connective_args(root, is_and);
        assert_eq!(flat.len(), n, "{op}: flattened fringe must hold all leaves");

        // `TermManager::simplify` flattens the chain once in O(n).
        let simplified = manager.simplify(root);
        let simp_args = operands(&manager, simplified, !is_and);
        assert_eq!(simp_args.len(), n, "{op}: simplified node must be flat");
    }
}

#[test]
fn alternating_let_and_or_chain_past_depth_cap_is_still_rejected() {
    // Alternating `and`/`or` genuinely nests distinct connectives and cannot
    // flatten to a single level, so 70,000 levels must still hit the depth cap.
    let n = 70_000usize;
    let mut script = String::with_capacity(n * 48);
    for i in 0..n {
        script.push_str(&format!("(declare-const p{i} Bool)\n"));
    }
    script.push_str("(assert\n");
    for i in 0..n {
        let op = if i % 2 == 0 { "and" } else { "or" };
        let prev = if i == 0 {
            "p0".to_string()
        } else {
            format!("$x{}", i - 1)
        };
        script.push_str(&format!(" (let (($x{i} ({op} p{i} {prev})))"));
    }
    script.push_str(&format!(" $x{}", n - 1));
    for _ in 0..n {
        script.push(')');
    }
    script.push(')');

    let mut manager = TermManager::new();
    let err = parse_script(&script, &mut manager)
        .expect_err("alternating and/or chain past MAX_PARSE_DEPTH must fail");
    assert!(
        err.to_string().contains("term nesting too deep"),
        "expected nesting error, got: {err}"
    );
}
