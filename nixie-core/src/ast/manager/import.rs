//! Transfer a DAG between independent arenas without reusing local identifiers.
use super::*;
use crate::error::{NixieError, Result};
use crate::sort::{DataTypeConstructor, SortKind};
use smallvec::SmallVec;

struct Importer<'a> {
    source: &'a TermManager,
    target: &'a mut TermManager,
    terms: FxHashMap<TermId, TermId>,
    sorts: FxHashMap<SortId, SortId>,
}

impl TermManager {
    /// Copy a term DAG, its symbols, sorts, and datatype definitions from an
    /// independent manager. Existing structurally equal target terms are reused.
    ///
    /// # Errors
    /// Rejects missing references, malformed cycles, and conflicting datatype
    /// definitions. Importing may intern terms before an error is discovered.
    pub fn import_term(&mut self, source: &TermManager, root: TermId) -> Result<TermId> {
        let mut importer = Importer {
            source,
            target: self,
            terms: FxHashMap::default(),
            sorts: FxHashMap::default(),
        };
        let mut stack = vec![(root, false)];
        let mut active = FxHashSet::default();
        while let Some((term, finish)) = stack.pop() {
            if importer.terms.contains_key(&term) {
                continue;
            }
            let node = source
                .get(term)
                .ok_or(NixieError::InvalidTermId(term.raw()))?;
            if finish {
                let sort = importer.sort(node.sort)?;
                let mut kind = node.kind.clone();
                importer.remap(&mut kind)?;
                let imported = importer.target.intern_term(kind, sort);
                importer.terms.insert(term, imported);
                active.remove(&term);
            } else {
                if !active.insert(term) {
                    return Err(NixieError::Unsupported("cyclic term DAG in import".into()));
                }
                stack.push((term, true));
                let mut children = get_children(&node.kind);
                if let TermKind::Forall { patterns, .. } | TermKind::Exists { patterns, .. } =
                    &node.kind
                {
                    children.extend(patterns.iter().flatten().copied());
                }
                stack.extend(children.into_iter().rev().map(|child| (child, false)));
            }
        }
        importer.target.rounding_mode_used |= source.rounding_mode_used;
        importer.term(root)
    }
}

impl Importer<'_> {
    fn term(&self, term: TermId) -> Result<TermId> {
        self.terms
            .get(&term)
            .copied()
            .ok_or(NixieError::InvalidTermId(term.raw()))
    }

    fn field(&mut self, field: crate::sort::field::FieldId) -> Result<crate::sort::field::FieldId> {
        let desc = self
            .source
            .sorts
            .field_desc(field)
            .ok_or_else(|| NixieError::Unsupported("missing field in import".into()))?;
        let sort = match desc.binary() {
            Some(binary) => self.target.sorts.binary_field(binary.polynomial().clone()),
            None => self.target.sorts.finite_field(desc.modulus().clone()),
        }
        .map_err(|err| NixieError::Unsupported(err.to_string()))?;
        self.target
            .sorts
            .get(sort)
            .and_then(|s| s.finite_field())
            .ok_or(NixieError::InvalidSortId(sort.raw()))
    }

    fn sort(&mut self, root: SortId) -> Result<SortId> {
        let mut stack = vec![(root, false)];
        let mut datatypes = Vec::new();
        let mut active = FxHashSet::default();
        loop {
            while let Some((sort, finish)) = stack.pop() {
                if self.sorts.contains_key(&sort) {
                    continue;
                }
                let kind = self
                    .source
                    .sorts
                    .get(sort)
                    .ok_or(NixieError::InvalidSortId(sort.raw()))?
                    .kind
                    .clone();
                if let SortKind::Datatype(name) = kind {
                    let name = self.source.sorts.resolve_spur(name).to_string();
                    let decl = self.source.sorts.get_datatype(&name).ok_or_else(|| {
                        NixieError::Unsupported(format!("undefined datatype {name} in import"))
                    })?;
                    let imported = self.target.sorts.mk_datatype_sort(&name);
                    self.sorts.insert(sort, imported);
                    datatypes.push((name, decl.clone()));
                    continue;
                }
                if !finish {
                    if !active.insert(sort) {
                        return Err(NixieError::Unsupported("cyclic sort in import".into()));
                    }
                    stack.push((sort, true));
                    match &kind {
                        SortKind::Set(s) | SortKind::Bag(s) | SortKind::Seq(s) => {
                            stack.push((*s, false))
                        }
                        SortKind::Array { domain, range } => {
                            stack.push((*domain, false));
                            stack.push((*range, false));
                        }
                        SortKind::Parametric { args, .. } => {
                            stack.extend(args.iter().map(|s| (*s, false)))
                        }
                        SortKind::Bool
                        | SortKind::Int
                        | SortKind::Real
                        | SortKind::String
                        | SortKind::BitVec(_)
                        | SortKind::FloatingPoint { .. }
                        | SortKind::RoundingMode
                        | SortKind::Uninterpreted(_)
                        | SortKind::Parameter(_)
                        | SortKind::Datatype(_)
                        | SortKind::FiniteField(_) => {}
                    }
                    continue;
                }
                let mapped = |id: SortId| {
                    self.sorts
                        .get(&id)
                        .copied()
                        .ok_or(NixieError::InvalidSortId(id.raw()))
                };
                let kind = match kind {
                    SortKind::Set(s) => SortKind::Set(mapped(s)?),
                    SortKind::Bag(s) => SortKind::Bag(mapped(s)?),
                    SortKind::Seq(s) => SortKind::Seq(mapped(s)?),
                    SortKind::Array { domain, range } => SortKind::Array {
                        domain: mapped(domain)?,
                        range: mapped(range)?,
                    },
                    SortKind::Parametric { name, args } => {
                        let args = args.into_iter().map(mapped).collect::<Result<_>>()?;
                        let name = self
                            .target
                            .sorts
                            .intern_str(self.source.sorts.resolve_spur(name));
                        SortKind::Parametric { name, args }
                    }
                    SortKind::Uninterpreted(name) => SortKind::Uninterpreted(
                        self.target.intern_str(self.source.resolve_str(name)),
                    ),
                    SortKind::Parameter(name) => SortKind::Parameter(
                        self.target
                            .sorts
                            .intern_str(self.source.sorts.resolve_spur(name)),
                    ),
                    SortKind::FiniteField(field) => SortKind::FiniteField(self.field(field)?),
                    SortKind::Bool
                    | SortKind::Int
                    | SortKind::Real
                    | SortKind::String
                    | SortKind::BitVec(_)
                    | SortKind::FloatingPoint { .. }
                    | SortKind::RoundingMode => kind,
                    SortKind::Datatype(_) => {
                        return Err(NixieError::Unsupported("unresolved datatype import".into()));
                    }
                };
                let imported = self.target.sorts.intern(kind);
                self.sorts.insert(sort, imported);
                active.remove(&sort);
            }
            for (_, decl) in &datatypes {
                for constructor in &decl.constructors {
                    stack.extend(
                        constructor
                            .selectors
                            .iter()
                            .filter(|(_, s)| !self.sorts.contains_key(s))
                            .map(|(_, s)| (*s, false)),
                    );
                }
            }
            if stack.is_empty() {
                break;
            }
        }
        for (name, decl) in datatypes {
            let mut constructors = Vec::new();
            for constructor in decl.constructors {
                let constructor_name = self
                    .target
                    .sorts
                    .intern_str(self.source.sorts.resolve_spur(constructor.name));
                let mut selectors = SmallVec::new();
                for (selector, sort) in constructor.selectors {
                    let selector = self
                        .target
                        .sorts
                        .intern_str(self.source.sorts.resolve_spur(selector));
                    let sort = self
                        .sorts
                        .get(&sort)
                        .copied()
                        .ok_or(NixieError::InvalidSortId(sort.raw()))?;
                    selectors.push((selector, sort));
                }
                constructors.push(DataTypeConstructor {
                    name: constructor_name,
                    selectors,
                });
            }
            if let Some(existing) = self.target.sorts.get_datatype(&name) {
                if existing.constructors.len() != constructors.len()
                    || existing
                        .constructors
                        .iter()
                        .zip(&constructors)
                        .any(|(a, b)| a.name != b.name || a.selectors != b.selectors)
                {
                    return Err(NixieError::Unsupported(format!(
                        "conflicting datatype {name} in import"
                    )));
                }
            } else {
                self.target.sorts.declare_datatype(&name, constructors);
            }
        }
        self.sorts
            .get(&root)
            .copied()
            .ok_or(NixieError::InvalidSortId(root.raw()))
    }

    /// Remap one node's payload from the source manager's ids to the
    /// target's: every child term through [`Self::term`], and the names,
    /// sorts and fields a variant carries beside its children. The binders
    /// and `Sequence` are spelled out (their names and sorts interleave
    /// with their children, and a quantifier's `patterns` are children
    /// [`TermKind::try_visit_children_mut`] does not list); every other
    /// kind takes the generic child walk, then its extra payload.
    fn remap(&mut self, kind: &mut TermKind) -> Result<()> {
        match kind {
            TermKind::Forall {
                vars,
                body,
                patterns,
            }
            | TermKind::Exists {
                vars,
                body,
                patterns,
            } => {
                for (name, sort) in vars {
                    *name = self.target.intern_str(self.source.resolve_str(*name));
                    *sort = self.sort(*sort)?;
                }
                *body = self.term(*body)?;
                for pattern in patterns {
                    for value in pattern {
                        *value = self.term(*value)?;
                    }
                }
            }
            TermKind::Let { bindings, body } => {
                for (name, value) in bindings {
                    *name = self.target.intern_str(self.source.resolve_str(*name));
                    *value = self.term(*value)?;
                }
                *body = self.term(*body)?;
            }
            TermKind::Match { scrutinee, cases } => {
                *scrutinee = self.term(*scrutinee)?;
                for case in cases {
                    if let Some(name) = &mut case.constructor {
                        *name = self.target.intern_str(self.source.resolve_str(*name));
                    }
                    for name in &mut case.bindings {
                        *name = self.target.intern_str(self.source.resolve_str(*name));
                    }
                    case.body = self.term(case.body)?;
                }
            }
            TermKind::Sequence(op, args) => {
                if let crate::ast::sequence::SeqOp::Empty(sort) = op {
                    *sort = self.sort(*sort)?;
                }
                for value in args {
                    *value = self.term(*value)?;
                }
            }
            _ => {
                kind.try_visit_children_mut(|t| {
                    *t = self.term(*t)?;
                    Ok(())
                })?;
                match kind {
                    TermKind::Var(name)
                    | TermKind::Apply { func: name, .. }
                    | TermKind::DtConstructor {
                        constructor: name, ..
                    }
                    | TermKind::DtTester {
                        constructor: name, ..
                    }
                    | TermKind::DtSelector { selector: name, .. }
                    | TermKind::BagMap { func: name, .. }
                    | TermKind::BagFold { func: name, .. } => {
                        *name = self.target.intern_str(self.source.resolve_str(*name));
                    }
                    _ => {}
                }
                match kind {
                    TermKind::BagMap { ret, .. } => *ret = self.sort(*ret)?,
                    TermKind::SetEmpty(sort)
                    | TermKind::SetUniv(sort)
                    | TermKind::BagEmpty(sort) => {
                        *sort = self.sort(*sort)?;
                    }
                    TermKind::FfConst { field, .. } => *field = self.field(*field)?,
                    _ => {}
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
