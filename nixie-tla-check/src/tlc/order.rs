//! The orders TLC reads a specification in, and what they decide: the order
//! of strings, record fields and model values – by when its parser first met
//! each – and the order of the variables in a state, which is that of a Java
//! hash table.

use super::standard::{self, BUILTIN};
use nixie_tla::MODEL_VALUE_PREFIX;
use nixie_tla_syntax::token::{Token, TokenKind};
use nixie_tla_syntax::{ConfigValue, LoadedSpec, Module, TlcConfig, UnitKind};
use std::collections::{BTreeMap, BTreeSet};

/// What `module` names in its `EXTENDS`, then in its `INSTANCE`s.
fn imports(spec: &LoadedSpec, module: &str) -> (Vec<String>, Vec<String>) {
    let names =
        |ids: Vec<&nixie_tla_syntax::ast::Ident>| ids.iter().map(|i| i.name.clone()).collect();
    if let Some(m) = super::module(spec, module) {
        return (names(m.extends()), names(m.instantiated()));
    }
    match standard::module(module) {
        Some(s) => (
            s.extends.iter().map(ToString::to_string).collect(),
            s.instances.iter().map(ToString::to_string).collect(),
        ),
        None => (Vec::new(), Vec::new()),
    }
}

/// The modules in the order TLC parses their files: all that is extended,
/// breadth first, before the next that is instantiated.
pub(super) fn parsed(spec: &LoadedSpec) -> Vec<String> {
    let mut out = vec![spec.root.clone()];
    let mut read: Vec<(Vec<String>, Vec<String>)> = vec![imports(spec, &spec.root)];
    loop {
        let missing = |names: &[String]| names.iter().find(|n| !out.contains(n)).cloned();
        let next = read
            .iter()
            .find_map(|(extends, _)| missing(extends))
            .or_else(|| read.iter().find_map(|(_, instances)| missing(instances)));
        let Some(next) = next else {
            return out;
        };
        read.push(imports(spec, &next));
        out.push(next);
    }
}

/// The modules in the order TLC analyses them: each after what it imports.
pub(super) fn analysed(spec: &LoadedSpec) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut stack = vec![(spec.root.clone(), false)];
    while let Some((name, done)) = stack.pop() {
        if done {
            out.push(name);
            continue;
        }
        if !seen.insert(name.clone()) {
            continue;
        }
        let (extends, instances) = imports(spec, &name);
        stack.push((name, true));
        for import in extends.into_iter().chain(instances).rev() {
            stack.push((import, false));
        }
    }
    out
}

fn atoms(v: &ConfigValue, out: &mut BTreeSet<String>) {
    let mut stack = vec![v];
    while let Some(v) = stack.pop() {
        match v {
            ConfigValue::ModelValue(s) | ConfigValue::Str(s) => {
                out.insert(s.clone());
            }
            ConfigValue::Set(xs) => stack.extend(xs),
            ConfigValue::Int(_) | ConfigValue::Bool(_) | ConfigValue::ModuleQualified { .. } => {}
        }
    }
}

/// The names of a run in the order TLC has them: the model values, which
/// come before any string, then every string and field, each by when it was
/// first read – the values of the configuration, the identifiers of the
/// modules as they are parsed, their strings as they are analysed.
pub(super) fn names(
    spec: &LoadedSpec,
    config: &TlcConfig,
    config_text: &str,
    tokens: &BTreeMap<String, Vec<Token>>,
) -> Vec<String> {
    let mut read: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut meet = |s: &str| {
        if seen.insert(s.to_string()) {
            read.push(s.to_string());
        }
    };
    let mut values = BTreeSet::new();
    for v in config.assignments.values() {
        atoms(v, &mut values);
    }
    if let Ok(lexed) = nixie_tla_syntax::lex(config_text) {
        // The left side of a line names a constant, and is no value.
        for (i, t) in lexed.tokens.iter().enumerate() {
            let named = lexed
                .tokens
                .get(i + 1)
                .is_some_and(|n| n.text == "=" || n.text == "<-");
            if !named && values.contains(&t.text) {
                meet(&t.text);
            }
        }
    }
    values.iter().for_each(|v| meet(v));
    for name in parsed(spec) {
        meet(&name);
        if let Some(tokens) = tokens.get(&name) {
            for t in tokens.iter().filter(|t| t.kind == TokenKind::Ident) {
                meet(&t.text);
            }
        } else if let Some(s) = standard::module(&name) {
            s.written.iter().for_each(|w| meet(w));
        }
    }
    for name in analysed(spec) {
        for t in tokens.get(&name).into_iter().flatten() {
            if t.kind == TokenKind::Str {
                meet(&t.text);
            }
        }
    }
    let mut out: Vec<String> = read
        .iter()
        .map(|s| format!("{MODEL_VALUE_PREFIX}{s}"))
        .collect();
    out.extend(read);
    out
}

/// The names `module` gives what imports it, in the order its scope holds
/// them, each with whether it is `LOCAL`; `operators` leaves its constants
/// and variables out, as an `INSTANCE` does.
fn scope(spec: &LoadedSpec, module: &str, operators: bool) -> Vec<(String, bool)> {
    let mut out: Vec<(String, bool)> = Vec::new();
    // An import cycle is refused before this; a module is entered once per
    // path that extends it, which adds nothing the second time.
    let mut entered: BTreeSet<String> = BTreeSet::new();
    let mut order: Vec<String> = Vec::new();
    let mut stack = vec![(module.to_string(), false)];
    while let Some((name, done)) = stack.pop() {
        if done {
            order.push(name);
        } else if entered.insert(name.clone()) {
            let (extends, _) = imports(spec, &name);
            stack.push((name, true));
            stack.extend(extends.into_iter().rev().map(|e| (e, false)));
        }
    }
    for name in order {
        let own = name == module;
        let Some(m) = super::module(spec, &name) else {
            let defines = standard::module(&name).map_or(&[][..], |s| s.defines);
            out.extend(defines.iter().map(|d| (d.to_string(), false)));
            continue;
        };
        for (n, local) in written(m, operators) {
            if own || !local {
                out.push((n, local));
            }
        }
    }
    out
}

/// The names `m` itself writes; an instance's as `I!op`, or `INSTANCE M`
/// for [`declared`] to open.
fn written(m: &Module, operators: bool) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    for unit in &m.units {
        match &unit.kind {
            UnitKind::ConstantDecl(ds) if !operators => {
                out.extend(ds.iter().map(|d| (d.name.name.clone(), false)));
            }
            UnitKind::VariableDecl(vs) if !operators => {
                out.extend(vs.iter().map(|v| (v.name.clone(), false)));
            }
            UnitKind::OpDef { name, local, .. } | UnitKind::FnDef { name, local, .. } => {
                out.push((name.name.clone(), *local));
            }
            UnitKind::ModuleDef {
                name,
                local,
                instance,
                ..
            } => {
                out.push((
                    format!("INSTANCE {} {}", instance.module.name, name.name),
                    *local,
                ));
                out.push((name.name.clone(), *local));
            }
            UnitKind::Instance { local, instance } => {
                out.push((format!("INSTANCE {}", instance.module.name), *local));
            }
            UnitKind::Assume { name: Some(n), .. } | UnitKind::Theorem { name: Some(n), .. } => {
                out.push((n.name.clone(), false));
            }
            _ => {}
        }
    }
    out
}

/// `String.hashCode`.
fn java_hash(s: &str) -> u32 {
    s.encode_utf16()
        .fold(0, |h, c| h.wrapping_mul(31).wrapping_add(u32::from(c)))
}

/// `java.util.Hashtable`, as far as the order of its elements: the buckets,
/// each with its newest entry first.
struct Hashtable {
    buckets: Vec<Vec<String>>,
    count: usize,
}

impl Hashtable {
    fn new() -> Self {
        Self {
            buckets: vec![Vec::new(); 11],
            count: 0,
        }
    }

    fn bucket(&self, s: &str) -> usize {
        (java_hash(s) & 0x7fff_ffff) as usize % self.buckets.len()
    }

    fn put(&mut self, s: String) {
        let at = self.bucket(&s);
        if self.buckets[at].contains(&s) {
            return;
        }
        if self.count >= self.buckets.len() * 3 / 4 {
            let larger = self.buckets.len() * 2 + 1;
            let old = std::mem::replace(&mut self.buckets, vec![Vec::new(); larger]);
            for s in old.into_iter().rev().flatten() {
                let at = self.bucket(&s);
                self.buckets[at].insert(0, s);
            }
        }
        let at = self.bucket(&s);
        self.buckets[at].insert(0, s);
        self.count += 1;
    }
}

/// The constants or the variables `wanted`, in the order TLC has them: the root
/// module's names go into a hash table one by one, and these come out of it
/// from its last bucket to its first, and are then reversed.
pub(super) fn declared(spec: &LoadedSpec, wanted: &BTreeSet<String>) -> Vec<String> {
    let mut table = Hashtable::new();
    for b in BUILTIN {
        table.put(b.to_string());
    }
    for (name, _) in scope(spec, &spec.root, false) {
        match name.strip_prefix("INSTANCE ") {
            Some(instance) => {
                let mut parts = instance.split(' ');
                let module = parts.next().unwrap_or_default();
                let prefix = parts.next().map_or_else(String::new, |i| format!("{i}!"));
                for (op, local) in scope(spec, module, true) {
                    if !local && !op.starts_with("INSTANCE ") {
                        table.put(format!("{prefix}{op}"));
                    }
                }
            }
            None => table.put(name),
        }
    }
    let mut out: Vec<String> = table
        .buckets
        .into_iter()
        .rev()
        .flatten()
        .filter(|s| wanted.contains(s))
        .collect();
    out.reverse();
    // One an instantiated module declares and the root does not name.
    let left: Vec<String> = wanted
        .iter()
        .filter(|v| !out.contains(v))
        .cloned()
        .collect();
    out.extend(left);
    out
}

#[cfg(test)]
mod tests {
    use super::{BUILTIN, Hashtable, java_hash};

    #[test]
    fn a_string_hashes_as_java_s_does() {
        assert_eq!(java_hash(""), 0);
        assert_eq!(java_hash("x"), 120);
        assert_eq!(java_hash("hello"), 99_162_322);
    }

    /// The table of TLC's own parser for a module of these names, read out
    /// of it (`tla2sany.semantic.Context`): its size, and the variables'
    /// order in it.
    #[test]
    fn the_variables_come_out_as_tlc_s_table_has_them() {
        let own = "Nat + - * ^ < > \\leq \\geq % \\div .. Seq Len \\o Append Head Tail SubSeq \
                   SelectSeq LibA n1 n2 N pc msgs zeta alpha count owner queue kk v Init Send \
                   Recv Rest Next Spec TypeOK Two Mono Down Live Pos Con";
        let mut table = Hashtable::new();
        for s in BUILTIN.iter().copied().chain(own.split_whitespace()) {
            table.put(s.to_string());
        }
        assert_eq!((table.count, table.buckets.len()), (118, 191));
        let vars = "pc msgs zeta alpha count owner queue kk";
        let mut out: Vec<String> = table
            .buckets
            .into_iter()
            .rev()
            .flatten()
            .filter(|s| vars.split(' ').any(|v| v == s))
            .collect();
        out.reverse();
        assert_eq!(out.join(" "), "msgs owner zeta alpha pc count queue kk");
    }
}
