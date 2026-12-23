//! Values as TLC prints them: the text, and its layout over lines past
//! eighty columns (`tlc2.pprint`, which reads the text back and breaks it).

use nixie_tla::{MODEL_VALUE_PREFIX, Name, Value};

/// The columns a value is laid out in.
const WIDTH: usize = 80;

/// What a piece of printed text is to the layout.
enum Shape {
    /// Never broken.
    Atom,
    /// `{…}`.
    Set(Vec<Node>),
    /// `<<…>>`.
    Tuple(Vec<Node>),
    /// `[a |-> …]`.
    Record(Vec<(Node, Node)>),
    /// `(a :> … @@ …)`.
    Function(Vec<(Node, Node)>),
}

/// A value's text on one line, and its parts.
struct Node {
    text: String,
    shape: Shape,
}

impl Node {
    fn atom(text: String) -> Self {
        Self {
            text,
            shape: Shape::Atom,
        }
    }

    fn list(open: &str, xs: Vec<Self>, close: &str, shape: fn(Vec<Self>) -> Shape) -> Self {
        let parts: Vec<&str> = xs.iter().map(|x| x.text.as_str()).collect();
        Self {
            text: format!("{open}{}{close}", parts.join(", ")),
            shape: shape(xs),
        }
    }

    fn record(fields: Vec<(Self, Self)>) -> Self {
        let parts: Vec<String> = fields
            .iter()
            .map(|(k, v)| format!("{} |-> {}", k.text, v.text))
            .collect();
        Self {
            text: format!("[{}]", parts.join(", ")),
            shape: Shape::Record(fields),
        }
    }

    fn function(pairs: Vec<(Self, Self)>) -> Self {
        let parts: Vec<String> = pairs
            .iter()
            .map(|(k, v)| format!("{} :> {}", k.text, v.text))
            .collect();
        Self {
            text: format!("({})", parts.join(" @@ ")),
            shape: Shape::Function(pairs),
        }
    }
}

/// `v` as TLC's trace writes it.
pub(super) fn value(v: &Value) -> String {
    let mut out = String::new();
    layout(&node(v), WIDTH, 0, "", &mut out);
    out
}

fn string(s: &Name) -> String {
    let s = s.as_str();
    match s.strip_prefix(MODEL_VALUE_PREFIX) {
        Some(name) => name.to_string(),
        None => format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\"")),
    }
}

fn is_identifier(s: &str) -> bool {
    !s.starts_with(MODEL_VALUE_PREFIX)
        && s.chars().any(|c| c.is_ascii_alphabetic())
        && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// A value nests as deep as the specification makes it, and its text is
/// built from its parts': the recursion is guarded, and a value past the
/// guard is written on one line.
fn node(v: &Value) -> Node {
    nixie_core::stack_guard!(Node::atom(v.as_tlc().to_string()));
    match v {
        Value::Str(s) => Node::atom(string(s)),
        Value::Set(xs) => match xs.as_interval() {
            Some((lo, hi)) => Node::atom(format!("{lo}..{hi}")),
            None => Node::list("{", xs.iter().map(node).collect(), "}", Shape::Set),
        },
        Value::Tuple(xs) => Node::list("<<", xs.iter().map(node).collect(), ">>", Shape::Tuple),
        Value::Record(fields) => Node::record(
            fields
                .iter()
                .map(|(k, v)| (Node::atom(k.as_str().to_string()), node(v)))
                .collect(),
        ),
        Value::Fun(pairs) if pairs.is_empty() => Node::atom("<< >>".to_string()),
        Value::Fun(pairs) => {
            // A function on `1..n` is a sequence, one on names a record.
            let sequence = pairs
                .iter()
                .zip(1i128..)
                .all(|((k, _), i)| matches!(k, Value::Int(k) if *k == i));
            let names = pairs
                .keys()
                .all(|k| matches!(k, Value::Str(s) if is_identifier(s.as_str())));
            if sequence {
                Node::list("<<", pairs.values().map(node).collect(), ">>", Shape::Tuple)
            } else if names {
                Node::record(
                    pairs
                        .iter()
                        .map(|(k, v)| {
                            let name = match k {
                                Value::Str(s) => s.as_str().to_string(),
                                other => other.to_string(),
                            };
                            (Node::atom(name), node(v))
                        })
                        .collect(),
                )
            } else {
                Node::function(pairs.iter().map(|(k, v)| (node(k), node(v))).collect())
            }
        }
        Value::Bool(_) | Value::Int(_) | Value::Variant(..) => Node::atom(v.as_tlc().to_string()),
    }
}

/// How long a text is, as TLC counts it: in UTF-16 units.
fn len(s: &str) -> usize {
    s.encode_utf16().count()
}

/// How a bracketed value is broken: what opens and closes it, what indents
/// its members, what separates them, and what stands between the two sides
/// of a pair.
struct Style {
    open: &'static str,
    close: &'static str,
    pad: &'static str,
    separator: &'static str,
    arrow: &'static str,
}

const SET: Style = Style {
    open: "{ ",
    close: " }",
    pad: "  ",
    separator: ",",
    arrow: "",
};
const TUPLE: Style = Style {
    open: "<< ",
    close: " >>",
    pad: "   ",
    ..SET
};
const RECORD: Style = Style {
    open: "[ ",
    close: " ]",
    arrow: " |->",
    ..SET
};
const FUNCTION: Style = Style {
    open: "( ",
    close: " )",
    separator: " @@",
    arrow: " :>",
    ..SET
};
/// What indents the right side of a pair on a line of its own.
const ARROW_PAD: &str = "    ";

/// Lay `n` out in `width` columns, `after` of them taken by what follows it
/// on its last line, its further lines indented by `pad`.
fn layout(n: &Node, width: usize, after: usize, pad: &str, out: &mut String) {
    nixie_core::stack_guard!(out.push_str(&n.text));
    if len(&n.text) + after <= width {
        out.push_str(&n.text);
        return;
    }
    match &n.shape {
        Shape::Atom => out.push_str(&n.text),
        Shape::Set(xs) => members(&SET, xs, width, after, pad, out),
        Shape::Tuple(xs) => members(&TUPLE, xs, width, after, pad, out),
        Shape::Record(xs) => pairs(&RECORD, xs, width, after, pad, out),
        Shape::Function(xs) => pairs(&FUNCTION, xs, width, after, pad, out),
    }
}

fn members(s: &Style, xs: &[Node], width: usize, after: usize, pad: &str, out: &mut String) {
    let width = width.saturating_sub(s.open.len().max(s.pad.len()));
    let after = after + s.close.len();
    let pad = format!("{pad}{}", s.pad);
    out.push_str(s.open);
    for (i, x) in xs.iter().enumerate() {
        if i + 1 < xs.len() {
            layout(x, width, s.separator.len(), &pad, out);
            out.push_str(s.separator);
            out.push('\n');
            out.push_str(&pad);
        } else {
            layout(x, width, after, &pad, out);
        }
    }
    out.push_str(s.close);
}

fn pairs(s: &Style, xs: &[(Node, Node)], width: usize, after: usize, pad: &str, out: &mut String) {
    let width = width.saturating_sub(s.open.len().max(s.pad.len()));
    let after = after + s.close.len();
    let pad = format!("{pad}{}", s.pad);
    let inner = format!("{pad}{ARROW_PAD}");
    out.push_str(s.open);
    for (i, (k, v)) in xs.iter().enumerate() {
        let last = i + 1 == xs.len();
        let tail = if last { after } else { s.separator.len() };
        let left = len(&k.text) + s.arrow.len();
        if left + 1 + len(&v.text) + tail <= width {
            out.push_str(&k.text);
            out.push_str(s.arrow);
            out.push(' ');
            out.push_str(&v.text);
        } else {
            if left <= width {
                out.push_str(&k.text);
            } else {
                layout(k, width, after + s.arrow.len(), &pad, out);
            }
            out.push_str(s.arrow);
            out.push('\n');
            out.push_str(&inner);
            layout(v, width.saturating_sub(ARROW_PAD.len()), tail, &inner, out);
        }
        if !last {
            out.push_str(s.separator);
            out.push('\n');
            out.push_str(&pad);
        }
    }
    out.push_str(s.close);
}
