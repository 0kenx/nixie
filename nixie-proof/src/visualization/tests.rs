//! `tests`: tests for `visualization`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_visualizer_new() {
    let viz = ProofVisualizer::new();
    assert!(viz.show_ids);
    assert!(!viz.show_full_conclusions);
    assert_eq!(viz.max_conclusion_length, 40);
    assert!(viz.max_depth.is_none());
}

#[test]
fn test_visualizer_with_options() {
    let viz = ProofVisualizer::new()
        .with_max_depth(5)
        .with_show_ids(false)
        .with_full_conclusions(true);

    assert_eq!(viz.max_depth, Some(5));
    assert!(!viz.show_ids);
    assert!(viz.show_full_conclusions);
}

#[test]
fn test_visualize_dot() {
    let mut proof = Proof::new();
    proof.add_axiom("test");
    let viz = ProofVisualizer::new();

    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::Dot, &mut output)
        .expect("test operation should succeed");

    let dot = String::from_utf8(output).expect("test operation should succeed");
    assert!(dot.contains("digraph Proof"));
    assert!(dot.contains("axiom"));
    assert!(dot.contains("test"));
}

/// Direct unit test of the DOT label escaper: `\` and `"` are escaped
/// (they are DOT's own escape introducer and quoted-string terminator);
/// non-ASCII and control characters are left alone since they are not
/// special to DOT's quoted-string grammar.
#[test]
fn test_escape_dot_label() {
    assert_eq!(escape_dot_label("hello"), "hello");
    assert_eq!(escape_dot_label("a\"b"), "a\\\"b");
    assert_eq!(escape_dot_label("a\\b"), "a\\\\b");
    assert_eq!(escape_dot_label("caf\u{e9}"), "caf\u{e9}");
    assert_eq!(escape_dot_label("a\u{0}b"), "a\u{0}b");
}

/// Regression: `write_dot_nodes` used to interpolate the node label
/// (built from the free-form conclusion/rule text) straight into
/// `label="..."` with no escaping at all, so a `"` in a conclusion ended
/// the DOT attribute early and corrupted the rest of the graph
/// (dangling text, unbalanced brackets, or a truncated file depending on
/// what followed). Every `label="..."` attribute must now be a properly
/// terminated, balanced quoted string even when the conclusion contains
/// a quote and a backslash.
#[test]
fn test_visualize_dot_conclusion_with_quote_and_backslash_is_escaped() {
    let mut proof = Proof::new();
    proof.add_axiom("has \"quote\" and \\backslash");
    let viz = ProofVisualizer::new();

    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::Dot, &mut output)
        .expect("test operation should succeed");
    let dot = String::from_utf8(output).expect("test operation should succeed");

    assert!(
        dot.contains(r#"\"quote\""#),
        "the quote must be escaped, not raw, in: {dot}"
    );
    assert!(
        dot.contains(r"\\backslash"),
        "the backslash must be escaped, not raw, in: {dot}"
    );

    // Every `label="..."` attribute must terminate at an *unescaped*
    // quote before the line ends (i.e. escaping did not leave a bare
    // `"` that ends the attribute early).
    for line in dot.lines().filter(|l| l.contains("label=\"")) {
        let after_label = line
            .split_once("label=\"")
            .expect("filtered line contains label=\"")
            .1;
        let mut chars = after_label.chars();
        let mut terminated = false;
        while let Some(c) = chars.next() {
            if c == '\\' {
                chars.next(); // escaped character: does not terminate.
                continue;
            }
            if c == '"' {
                terminated = true;
                break;
            }
        }
        assert!(
            terminated,
            "label attribute never reaches an unescaped closing quote in: {line}"
        );
    }
}

/// Control: a conclusion with no special characters renders in the DOT
/// label completely unchanged.
#[test]
fn test_visualize_dot_plain_conclusion_unchanged() {
    let mut proof = Proof::new();
    proof.add_axiom("plain conclusion with no special chars");
    let viz = ProofVisualizer::new();

    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::Dot, &mut output)
        .expect("test operation should succeed");
    let dot = String::from_utf8(output).expect("test operation should succeed");

    assert!(dot.contains("plain conclusion with no special chars"));
    assert!(!dot.contains('\\'), "no character here needed escaping");
}

#[test]
fn test_visualize_ascii_tree() {
    let mut proof = Proof::new();
    let p = proof.add_axiom("p");
    let q = proof.add_axiom("q");
    let _and_node = proof.add_inference("and", vec![p, q], "(and p q)");

    let viz = ProofVisualizer::new();
    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::AsciiTree, &mut output)
        .expect("test operation should succeed");

    let tree = String::from_utf8(output).expect("test operation should succeed");
    assert!(tree.contains("and"));
    assert!(tree.contains("axiom"));
}

#[test]
fn test_visualize_indented() {
    let mut proof = Proof::new();
    proof.add_axiom("test");
    let viz = ProofVisualizer::new();

    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::IndentedText, &mut output)
        .expect("test operation should succeed");

    let text = String::from_utf8(output).expect("test operation should succeed");
    assert!(text.contains("axiom"));
    assert!(text.contains("test"));
}

#[test]
fn test_visualize_json() {
    let mut proof = Proof::new();
    proof.add_axiom("test");
    let viz = ProofVisualizer::new();

    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::Json, &mut output)
        .expect("test operation should succeed");

    let json = String::from_utf8(output).expect("test operation should succeed");
    assert!(json.contains("\"type\": \"proof\""));
    assert!(json.contains("\"type\": \"axiom\""));
    assert!(json.contains("test"));
}

#[test]
fn test_escape_json() {
    assert_eq!(escape_json("hello"), "hello");
    assert_eq!(escape_json("hello\"world"), "hello\\\"world");
    assert_eq!(escape_json("line1\nline2"), "line1\\nline2");
    assert_eq!(escape_json("path\\to\\file"), "path\\\\to\\\\file");
    // Non-ASCII passes through raw (valid inside a JSON string as-is);
    // a control character below 0x20 is not one of the five characters
    // `escape_json` special-cases, so it also passes through unescaped
    // here -- JSON's grammar technically requires *some* escape for
    // control characters, but that gap is pre-existing and out of scope
    // for this fix (this test exists to pin current behaviour, not
    // claim strict JSON conformance).
    assert_eq!(escape_json("caf\u{e9}"), "caf\u{e9}");
}

/// Confirmation (not a fix): `visualize_json` already routes `rule` and
/// `conclusion` through `escape_json` (unlike the DOT path, which did
/// not route its label through any escaper at all). A `"` in a
/// conclusion must not break the surrounding `"conclusion": "..."` JSON
/// string value.
#[test]
fn test_visualize_json_conclusion_with_quote_is_escaped() {
    let mut proof = Proof::new();
    proof.add_axiom("has \"quote\" inside");
    let viz = ProofVisualizer::new();

    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::Json, &mut output)
        .expect("test operation should succeed");
    let json = String::from_utf8(output).expect("test operation should succeed");

    assert!(
        json.contains(r#"has \"quote\" inside"#),
        "the quote must be escaped, not raw, in: {json}"
    );
    assert!(
        !json.contains("\"conclusion\": \"has \"quote\""),
        "a raw quote must not end the conclusion string value early in: {json}"
    );
}

#[test]
fn test_visualize_with_max_depth() {
    let mut proof = Proof::new();
    let p = proof.add_axiom("p");
    let q = proof.add_axiom("q");
    let r = proof.add_axiom("r");
    let and1 = proof.add_inference("and", vec![q, r], "(and q r)");
    let _and2 = proof.add_inference("and", vec![p, and1], "(and p (and q r))");

    let viz = ProofVisualizer::new().with_max_depth(1);
    let mut output = Vec::new();
    viz.visualize(&proof, VisualizationFormat::IndentedText, &mut output)
        .expect("test operation should succeed");

    let text = String::from_utf8(output).expect("test operation should succeed");
    // Should only show root and its immediate children
    assert!(text.contains("and"));
}

#[test]
fn test_format_conclusion_truncate() {
    let viz = ProofVisualizer::new();

    let short = "short";
    assert_eq!(viz.format_conclusion(short), "short");

    let long = "a".repeat(50);
    let formatted = viz.format_conclusion(&long);
    assert!(formatted.ends_with("..."));
    assert!(formatted.len() < long.len());
}

#[test]
fn test_format_conclusion_full() {
    let viz = ProofVisualizer::new().with_full_conclusions(true);

    let long = "a".repeat(50);
    let formatted = viz.format_conclusion(&long);
    assert_eq!(formatted, long);
    assert!(!formatted.contains("..."));
}

/// Render `proof` as JSON into a `String`, for the byte-exact goldens.
fn render_json(proof: &Proof, viz: &ProofVisualizer) -> String {
    let mut out = Vec::new();
    viz.visualize(proof, VisualizationFormat::Json, &mut out)
        .expect("test operation should succeed");
    String::from_utf8(out).expect("json output should be utf-8")
}

/// A three-level proof with a two-premise node at two different indents,
/// so every delimiter the writer can emit (`{`, `}`, `},`, `]`) appears at
/// more than one indent level.
fn nested_proof() -> Proof {
    let mut proof = Proof::new();
    let a = proof.add_axiom("a");
    let b = proof.add_axiom("b");
    let c = proof.add_axiom("c");
    let ab = proof.add_inference("and", vec![a, b], "(and a b)");
    let abc = proof.add_inference("and", vec![ab, c], "(and (and a b) c)");
    let _root = proof.add_inference("not", vec![abc], "(not (and (and a b) c))");
    proof
}

/// Byte-exact pin of the JSON rendering.
///
/// The delimiter frames used to be `String`s with the indent already baked
/// in; they now carry an indent *level* rendered at pop time. The whole
/// point of that change is that it is invisible in the output, and a
/// `contains`-style assertion would not notice an off-by-one in the indent
/// of a `}` or a `]`. Hence the full text.
#[test]
fn test_visualize_json_nested_output_is_byte_exact() {
    let expected = r#"{
  "type": "proof",
  "node_count": 6,
  "depth": 3,
  "root": {
    "id": "p5",
    "type": "inference",
    "rule": "not",
    "conclusion": "(not (and (and a b) c))",
    "premises": [
      {
        "id": "p4",
        "type": "inference",
        "rule": "and",
        "conclusion": "(and (and a b) c)",
        "premises": [
          {
            "id": "p3",
            "type": "inference",
            "rule": "and",
            "conclusion": "(and a b)",
            "premises": [
              {
                "id": "p0",
                "type": "axiom",
                "conclusion": "a"
              },
              {
                "id": "p1",
                "type": "axiom",
                "conclusion": "b"
              }
            ]
          },
          {
            "id": "p2",
            "type": "axiom",
            "conclusion": "c"
          }
        ]
      }
    ]
  }
}
"#;
    assert_eq!(
        render_json(&nested_proof(), &ProofVisualizer::new()),
        expected
    );
}

/// Byte-exact pin of the `max_depth` path: the truncation marker replaces
/// the node body but the surrounding braces and bracket are still emitted,
/// at the indents the untruncated node would have used.
#[test]
fn test_visualize_json_truncated_output_is_byte_exact() {
    let mut proof = Proof::new();
    let mut current = proof.add_axiom("p0");
    for level in 1..=5 {
        current = proof.add_inference("step", vec![current], format!("p{level}"));
    }

    let expected = r#"{
  "type": "proof",
  "node_count": 6,
  "depth": 5,
  "root": {
    "id": "p5",
    "type": "inference",
    "rule": "step",
    "conclusion": "p5",
    "premises": [
      {
        "id": "p4",
        "type": "inference",
        "rule": "step",
        "conclusion": "p4",
        "premises": [
          {
            "truncated": true
          }
        ]
      }
    ]
  }
}
"#;
    assert_eq!(
        render_json(&proof, &ProofVisualizer::new().with_max_depth(2)),
        expected
    );
}

/// Byte-exact pin of an inference with no premises at all: no `"premises"`
/// key and therefore none of the delimiter frames.
///
/// Note the trailing comma after `"conclusion"`, which makes this
/// particular output *not* valid JSON. That is a pre-existing defect of the
/// zero-premise case (the conclusion line is written with a comma on the
/// assumption that a `"premises"` key follows); it is pinned here as
/// current behaviour, not endorsed.
#[test]
fn test_visualize_json_inference_without_premises_is_byte_exact() {
    let mut proof = Proof::new();
    let _ = proof.add_inference("assume", vec![], "nothing");

    let expected = r#"{
  "type": "proof",
  "node_count": 1,
  "depth": 1,
  "root": {
    "id": "p0",
    "type": "inference",
    "rule": "assume",
    "conclusion": "nothing",
  }
}
"#;
    assert_eq!(render_json(&proof, &ProofVisualizer::new()), expected);
}

/// Byte-exact pin of the dangling-premise path: ids that resolve to no node
/// are dropped, and the comma bookkeeping runs over the surviving premises
/// only, so the single survivor gets a plain `}` rather than a `},`.
#[test]
fn test_visualize_json_dangling_premises_are_omitted_byte_exact() {
    let mut proof = Proof::new();
    let k = proof.add_axiom("k");
    let _ = proof.add_inference("mix", vec![ProofNodeId(999), k, ProofNodeId(998)], "mixed");

    let expected = r#"{
  "type": "proof",
  "node_count": 2,
  "depth": 1,
  "root": {
    "id": "p1",
    "type": "inference",
    "rule": "mix",
    "conclusion": "mixed",
    "premises": [
      {
        "id": "p0",
        "type": "axiom",
        "conclusion": "k"
      }
    ]
  }
}
"#;
    assert_eq!(render_json(&proof, &ProofVisualizer::new()), expected);
}

/// A `Write` sink that keeps counters instead of bytes.
///
/// The deep-rendering test below must not collect its output into a
/// `String` or a `Vec`: the JSON output is Theta(depth^2) bytes by design,
/// so buffering it would measure output volume rather than the live heap
/// the test is actually about (and would cost gigabytes).
#[derive(Debug, Default)]
struct CountingSink {
    /// Total bytes written.
    bytes: usize,
    /// Number of `\n` bytes written.
    lines: usize,
}

impl Write for CountingSink {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.bytes += buf.len();
        self.lines += buf.iter().filter(|&&b| b == b'\n').count();
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// A single-premise chain of `depth` inferences over one axiom, with
/// fixed-width conclusions so the rendered size is a closed form of the
/// depth alone.
fn fixed_width_chain(depth: usize) -> Proof {
    let mut proof = Proof::new();
    let mut current = proof.add_axiom("c000000");
    for level in 1..=depth {
        current = proof.add_inference("step", vec![current], format!("c{level:06}"));
    }
    proof
}

/// Exact (bytes, lines) of `fixed_width_chain(depth)` rendered as JSON with
/// ids suppressed.
///
/// Derived from the format, not from a recording, so it is sensitive to the
/// indent level of every line – including the delimiter lines, whose indent
/// is now computed at pop time. The `14 * indent` term is what a uniform
/// off-by-one in a delimiter's indent would perturb.
fn expected_chain_json_size(depth: usize) -> (usize, usize) {
    // Header emitted by `visualize_json` before the root node body.
    let header = format!(
        "{{\n  \"type\": \"proof\",\n  \"node_count\": {},\n  \"depth\": {},\n  \"root\": {{\n",
        depth + 1,
        depth
    )
    .len();
    // Closing `  }` and `}`.
    let footer = "  }\n}\n".len();

    let mut bytes = header + footer;
    let mut lines = 5 + 2;

    for level in 0..depth {
        // Inference node: 5 lines at this indent (`type`, `rule`,
        // `conclusion`, `"premises": [`, `]`) and 2 at one deeper (`{`,
        // `}`), for 14 indent characters per level plus 86 fixed bytes.
        let indent = 2 + 2 * level;
        bytes += 14 * indent + 86;
        lines += 7;
    }

    // Axiom leaf: `type` and `conclusion` only, no trailing comma.
    let leaf_indent = 2 + 2 * depth;
    bytes += 4 * leaf_indent + 41;
    lines += 2;

    (bytes, lines)
}

/// Cross-check of [`expected_chain_json_size`] against real renderings, so
/// the deep test below is pinned to the format rather than to arithmetic
/// that could drift with it.
#[test]
fn test_chain_json_size_formula_matches_rendering() {
    for depth in 1..=6 {
        let proof = fixed_width_chain(depth);
        let rendered = render_json(&proof, &ProofVisualizer::new().with_show_ids(false));
        assert_eq!(
            (rendered.len(), rendered.lines().count()),
            expected_chain_json_size(depth),
            "size formula disagrees with the rendering at depth {depth}:\n{rendered}"
        );
    }
}

/// Regression: the JSON writer must retain only Theta(depth), not
/// Theta(depth^2).
///
/// The closing `]` / `}` / `},` and the opening `{` used to be built as
/// fully-indented `String`s and pushed *below* the child frame, so a chain
/// of depth d kept three O(d)-length strings alive per ancestor level –
/// about 6*d^2 bytes, or ~15 GB at depth 60,000. That is live heap no sink
/// can avoid, and it is what drove a 32 GB test process.
///
/// The depth here is deliberately moderate. The *output* is inherently
/// Theta(depth^2) (about 1.4 GB at 10,000, streamed to the counting sink
/// and discarded), so a depth of 60,000 would take tens of gigabytes of
/// formatting work no matter how little is retained – the quadratic that
/// remains is documented at module level, not tested. What this test pins
/// is that the render completes, and that every line – delimiters included
/// – lands at exactly the indent the format calls for even 10,000 levels
/// down. The absence of an owning frame is pinned separately, at compile
/// time, by the `needs_drop` assertion on `JsonFrame`.
#[test]
fn test_visualize_json_deep_chain_is_linear_in_live_heap() {
    const DEPTH: usize = 10_000;

    let proof = fixed_width_chain(DEPTH);
    let mut sink = CountingSink::default();
    ProofVisualizer::new()
        .with_show_ids(false)
        .visualize(&proof, VisualizationFormat::Json, &mut sink)
        .expect("test operation should succeed");

    assert_eq!(
        (sink.bytes, sink.lines),
        expected_chain_json_size(DEPTH),
        "deep rendering does not match the format's closed-form size"
    );
}
