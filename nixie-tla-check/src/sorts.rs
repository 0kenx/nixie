//! Turning inferred TLA+ types into SMT sorts.
//!
//! `nixie-tla`'s inferencer says what shape a name has; this says what the
//! solver should call it. The two are deliberately separate: inference is
//! about TLA+, and a type it cannot encode yet is still a correct type.
//!
//! # What is mapped, and what is not
//!
//! The scalar types map directly. Sets go to the solver's finite-set sort,
//! functions to an SMT array, and **tuples and records to single-constructor
//! datatypes** – each field keeping its own sort, which is the whole reason a
//! datatype works where an array does not. A sequence has no sort yet and is
//! declined by name rather than approximated.
//!
//! A type variable inference never constrained becomes an **uninterpreted
//! sort**, not a guess at a concrete one. That is the honest reading: the
//! specification says the values of this name are only ever compared for
//! equality, which is exactly what an uninterpreted sort means. The gradual
//! typing literature would call this `any` and insert a runtime cast; there is
//! no runtime here to check one, so the uninterpreted sort is both the
//! faithful and the only sound choice.

use nixie_core::{SortId, TermManager};
use nixie_tla::Type;

/// Why a type has no SMT sort yet.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{0} has no SMT sort yet")]
pub struct NoSort(pub String);

/// The SMT sort for an inferred TLA+ type.
///
/// # Errors
///
/// Returns the shape it cannot map, by name. Never substitutes a different
/// sort: a state variable encoded at the wrong sort is a wrong answer, not a
/// missing feature.
pub fn sort_of(ty: &Type, tm: &mut TermManager) -> Result<SortId, NoSort> {
    nixie_core::stack_guard!(Err(NoSort("stack budget exhausted".to_string())));
    match ty {
        Type::Bool => Ok(tm.sorts.bool_sort),
        Type::Int => Ok(tm.sorts.int_sort),
        Type::Str => Ok(tm.sorts.string_sort()),
        // An unconstrained type variable is a value the specification only ever
        // compares for equality. That is an uninterpreted sort, exactly.
        Type::Var(n) => {
            let spur = tm.intern_str(&format!("TlaOpaque{n}"));
            Ok(tm.sorts.intern(nixie_core::SortKind::Uninterpreted(spur)))
        }
        // A declared uninterpreted type from an `@type:` annotation: its own
        // base, one sort per NAME, so two occurrences of `T` are one type
        // (the annotation side interned them into one variable) and `T` is
        // never `Int` or `Str`. Literals of it are strings of the form
        // `"x_OF_T"`, which the string sort already keeps distinct.
        Type::Uninterpreted(name) => {
            let spur = tm.intern_str(&format!("TlaUninterpreted{name}"));
            Ok(tm.sorts.intern(nixie_core::SortKind::Uninterpreted(spur)))
        }
        // A TLA+ set maps onto the solver's finite-set sort, which is the one
        // place a *state variable* of set type can live: the arena encoding
        // needs a statically known candidate list, and `s@1` has nowhere to
        // get one from. The theory carries membership, the binary operations,
        // extensional equality and cardinality itself.
        // A function **as a member** of a set, a tuple, a record or a
        // sequence is the `@fun` datatype (domain and graph under one
        // constructor): a set's members must have one sort, and a function
        // variable's pair – a graph variable and a domain variable – is not
        // one term. A function in its own right (a variable, a constructor's
        // result) stays the pair, which is the exact form for its operators.
        Type::Set(e) => {
            let elem = member_sort_of(e, tm)?;
            Ok(tm.sorts.set(elem))
        }
        // A sequence is a **length and a graph**: a datatype holding an `Int`
        // and an array from `1..` to the element sort. That is Apalache's
        // proto-sequence in substance, and it is what TLA+ says a sequence is –
        // a function on `1..Len(s)` – with the length carried alongside,
        // because an array alone cannot say where the sequence stops.
        //
        // Equality is the datatype's, so it compares the array at *every*
        // index and not only below the length: stricter than TLA+. That is the
        // same trade `Type::Fun` makes above and it errs the same way round.
        // In a positive position it costs nothing, because every sequence this
        // encoder builds is a chain of stores over one shared base array
        // (`arena::fun_base`), so two sequences with the same elements agree
        // past the length by construction and the solver can always satisfy
        // the extra conjunct. Under a negation it can tell two TLA+-equal
        // sequences apart, which manufactures a counterexample and cannot hide
        // one.
        Type::Seq(e) => {
            let elem = member_sort_of(e, tm)?;
            Ok(seq_sort(elem, tm))
        }
        // A TLA+ function maps onto an SMT array, which is a theory the solver
        // already has. What an array does **not** carry is the domain, and
        // that shows up in two places. Both err in the same direction, which
        // is the one that matters:
        //
        // * `f[x]` outside `DOMAIN f` is *undefined* in TLA+ and gets some
        //   value from the array, admitting behaviours the specification does
        //   not have.
        // * TLA+ function equality compares domains and the values on them;
        //   SMT array equality compares every index. Array equality is
        //   therefore **stricter**. In a positive position that costs nothing –
        //   the out-of-domain entries are free variables, so the solver picks
        //   witnesses that agree – but under a negation it lets two
        //   TLA+-equal functions be told apart.
        //
        // So the encoding can manufacture a counterexample and cannot hide
        // one: `Violation` may be spurious, `NoViolationWithin` stays sound.
        // That is the same asymmetry as a dropped assumption, and it is the
        // right way round. `Encoder::domain_unmodelled` surfaces it.
        Type::Fun(d, r) => {
            // The domain's elements and the range's values are each one
            // term of the array, so a function among them is the `@fun`
            // datatype there too (a function **of** functions,
            // `Test1226.tla`): the domain variable's sort must agree with
            // the sort the keys reify to, or no equality between the
            // variable and a constructor can be stated.
            let dom = member_sort_of(d, tm)?;
            let rng = member_sort_of(r, tm)?;
            Ok(tm.sorts.array(dom, rng))
        }
        // A tuple and a record are **single-constructor datatypes**. The
        // objection that kept them structural was that an SMT array forces one
        // sort across every index, so `<<1, "a">>` could not be array-backed;
        // a datatype has no such problem, because each field carries its own
        // sort. This is how Z3 and CVC5 model them, and it is what a set of
        // tuples or a record-valued state variable needs in order to have a
        // sort at all.
        //
        // Structural values do not go away: the encoder still takes a tuple
        // apart for a literal index and still answers `DOMAIN` exactly. The
        // datatype is what it reifies *into* when a sort is needed.
        Type::Tuple(components) => {
            let mut fields = Vec::with_capacity(components.len());
            for (i, c) in components.iter().enumerate() {
                fields.push((tuple_field(i), member_sort_of(c, tm)?));
            }
            Ok(declare_struct(&fields, tm))
        }
        // An **open** record is refused. Inference marks one open when it only
        // ever saw field accesses, so the value may carry fields this type does
        // not list; a datatype over the known fields would make two records
        // that differ only in the rest compare *equal*, which hides a
        // counterexample rather than manufacturing one. A record literal closes
        // the row, so the ordinary case is closed.
        Type::Rec { open: true, .. } => Err(NoSort(
            "a record whose full set of fields is not known".into(),
        )),
        // A variant is a **multi-constructor datatype**: one constructor per
        // tag, each with one payload selector (issue #17). An open row is
        // closed at the tags inference found – sound here because inference
        // walks every term, so a value of a tag outside the row could only
        // come from a `Variant` node the row would then have absorbed; the
        // row *is* the connected component. What an open row still costs is
        // precision in the diagnostic, not soundness in the encoding.
        Type::Variant { tags, .. } => {
            let mut ctors = Vec::with_capacity(tags.len());
            for (tag, payload) in tags {
                let ps = sort_of(payload, tm)?;
                ctors.push((tag.clone(), ps));
            }
            Ok(declare_variant(&ctors, tm))
        }
        Type::Rec {
            fields: known,
            open: false,
        } => {
            // `BTreeMap`, so the field order is the same wherever the type is
            // built – two records written in a different order are one sort.
            let mut fields = Vec::with_capacity(known.len());
            for (name, t) in known {
                fields.push((record_field(name), member_sort_of(t, tm)?));
            }
            Ok(declare_struct(&fields, tm))
        }
    }
}

/// The sort of a value in a **member** position – a set's element, a
/// tuple's component, a record's field, a sequence's element: as
/// [`sort_of`], except that a function is the `@fun` datatype here (see the
/// note on `Type::Set`).
fn member_sort_of(ty: &Type, tm: &mut TermManager) -> Result<SortId, NoSort> {
    nixie_core::stack_guard!(Err(NoSort("stack budget exhausted".to_string())));
    match ty {
        Type::Fun(d, r) => {
            let dom = sort_of(d, tm)?;
            let rng = sort_of(r, tm)?;
            Ok(fun_sort(dom, rng, tm))
        }
        other => sort_of(other, tm),
    }
}

/// The selector holding a sequence's offset into its graph.
///
/// A sequence is a **window**: `s[i]` is `fun[off + i]`. Without the offset,
/// `Tail` would have to shift every element down one, which an array cannot
/// express without a quantifier. With it, `Tail` moves the window and touches
/// nothing else. Apalache carries a start and an end on its proto-sequence for
/// exactly this reason.
pub(crate) const SEQ_OFF: &str = "@so";
/// The selector holding a sequence's length.
pub(crate) const SEQ_LEN: &str = "@sl";
/// The selector holding a sequence's elements, as an array.
pub(crate) const SEQ_FUN: &str = "@sf";

/// The datatype sort of `Seq(elem)`.
///
/// Named by its fields like every other struct here, so two sequences of the
/// same element sort are the same sort wherever they are built.
pub(crate) fn seq_sort(elem: SortId, tm: &mut TermManager) -> SortId {
    let int = tm.sorts.int_sort;
    let arr = tm.sorts.array(int, elem);
    declare_struct(
        &[
            (SEQ_OFF.to_string(), int),
            (SEQ_LEN.to_string(), int),
            (SEQ_FUN.to_string(), arr),
        ],
        tm,
    )
}

/// The element sort of a sequence sort, if this is one.
///
/// Recognised by its selectors rather than by a flag: `@sl` and `@sf` are
/// reserved here exactly so a sequence cannot be confused with a record that
/// happens to have two fields.
#[must_use]
pub(crate) fn seq_element(sort: SortId, tm: &TermManager) -> Option<SortId> {
    let fields = struct_fields(sort, tm)?;
    let [(a, _), (b, _), (c, arr)] = fields.as_slice() else {
        return None;
    };
    if a != SEQ_OFF || b != SEQ_LEN || c != SEQ_FUN {
        return None;
    }
    match tm.sorts.get(*arr).map(|s| &s.kind) {
        Some(nixie_core::SortKind::Array { range, .. }) => Some(*range),
        _ => None,
    }
}

/// The selector holding a function's domain, as a set.
pub(crate) const FUN_DOM: &str = "@ad";
/// The selector holding a function's graph, as an array.
pub(crate) const FUN_ARR: &str = "@aa";

/// The datatype sort of a **function as a value**: its domain and its graph
/// under one constructor.
///
/// A function is carried through the encoder as a domain term and an array
/// – the pair every operator reads – and becomes this single term only where
/// one term is needed: a member of a set of functions, a record field, a
/// tuple component. The pair is exact for equality at the top level; under a
/// constructor the comparison is the datatype's, which decomposes into the
/// two equalities again – and the solver pairs set terms that sit under
/// another theory's term so that the domain's is extensional
/// (`nixie-solver`'s `set_under_datatype`).
pub(crate) fn fun_sort(dom_elem: SortId, rng: SortId, tm: &mut TermManager) -> SortId {
    let dom = tm.sorts.set(dom_elem);
    let arr = tm.sorts.array(dom_elem, rng);
    declare_struct(
        &[(FUN_DOM.to_string(), dom), (FUN_ARR.to_string(), arr)],
        tm,
    )
}

/// The element sort of a function value's domain and its range, if this is
/// a function sort – recognised by its reserved selectors, as a sequence is.
#[must_use]
pub(crate) fn fun_sorts(sort: SortId, tm: &TermManager) -> Option<(SortId, SortId)> {
    let fields = struct_fields(sort, tm)?;
    let [(a, dom), (b, arr)] = fields.as_slice() else {
        return None;
    };
    if a != FUN_DOM || b != FUN_ARR {
        return None;
    }
    let d = match tm.sorts.get(*dom).map(|s| &s.kind) {
        Some(nixie_core::SortKind::Set(d)) => *d,
        _ => return None,
    };
    match tm.sorts.get(*arr).map(|s| &s.kind) {
        Some(nixie_core::SortKind::Array { domain, range }) if *domain == d => Some((d, *range)),
        _ => None,
    }
}

/// The selector for component `i` of a tuple, zero-based.
#[must_use]
pub fn tuple_field(i: usize) -> String {
    format!("@t{}", i + 1)
}

/// The selector for a record field.
///
/// Prefixed so that a record whose field is literally called `@t1` cannot
/// collide with a tuple's first component.
#[must_use]
pub fn record_field(name: &str) -> String {
    format!("@f{name}")
}

/// Declare (once) a single-constructor datatype and return its sort.
///
/// The name is a function of the **field names and their sorts**, not of the
/// TLA+ type it came from. That is what lets the encoder rebuild it: the
/// encoder holds values and their sorts, never the inferred type, so a name
/// derived from the type would be one the encoder could not compute. It also
/// makes the sort genuinely structural – two types that map to the same fields
/// are the same datatype, which is what makes two such values comparable.
///
/// Declaring is idempotent: a second caller finds it and takes the sort rather
/// than redefining the name.
pub(crate) fn declare_struct(fields: &[(String, SortId)], tm: &mut TermManager) -> SortId {
    let name = struct_name(fields, tm);
    if let Some(def) = tm.sorts.get_datatype(&name) {
        return def.sort_id;
    }
    let sort = tm.sorts.mk_datatype_sort(&name);
    // This API accepts term-local names and normalizes them into the sort
    // manager when storing the declaration. Never compare cross-interner keys.
    let ctor = nixie_core::sort::DataTypeConstructor {
        name: tm.intern_str(&name),
        selectors: fields.iter().map(|(f, s)| (tm.intern_str(f), *s)).collect(),
    };
    tm.declare_datatype(&name, vec![ctor]);
    sort
}

/// Declare the datatype of a **variant row**: one constructor per tag, each
/// with one selector for its payload.
///
/// Named by the tags and their payload sorts like every struct here, so two
/// variants of the same tags are one sort wherever they are built. The
/// constructor names are the tags themselves, prefixed to keep them out of
/// the user's constructor namespace – the payload selector carries the
/// `@vp` marker.
#[must_use]
pub(crate) fn declare_variant(ctors: &[(String, SortId)], tm: &mut TermManager) -> SortId {
    let name = variant_name(ctors, tm);
    if let Some(def) = tm.sorts.get_datatype(&name) {
        return def.sort_id;
    }
    let sort = tm.sorts.mk_datatype_sort(&name);
    let declarations: Vec<nixie_core::sort::DataTypeConstructor> = ctors
        .iter()
        .map(|(tag, ps)| nixie_core::sort::DataTypeConstructor {
            name: tm.intern_str(&format!("@v_{tag}")),
            selectors: std::iter::once((tm.intern_str("@vp"), *ps)).collect(),
        })
        .collect();
    tm.declare_datatype(&name, declarations);
    sort
}

/// The tags of a **declared** variant datatype sort, in declaration order;
/// `None` when the sort is not a multi-constructor variant.
#[must_use]
pub(crate) fn variant_ctor_tags(sort: SortId, tm: &TermManager) -> Option<Vec<String>> {
    let name = tm.sorts.datatype_name(sort)?;
    let def = tm.sorts.get_datatype(name)?;
    let tags: Vec<String> = def
        .constructors
        .iter()
        .filter_map(|c| {
            tm.sorts
                .resolve_spur(c.name)
                .strip_prefix("@v_")
                .map(str::to_string)
        })
        .collect();
    (tags.len() == def.constructors.len()).then_some(tags)
}

/// The payload sort of one tag of a **declared** variant datatype.
#[must_use]
pub(crate) fn variant_ctor_payload(sort: SortId, tag: &str, tm: &TermManager) -> Option<SortId> {
    let name = tm.sorts.datatype_name(sort)?;
    let def = tm.sorts.get_datatype(name)?;
    let ctor = def
        .constructors
        .iter()
        .find(|c| tm.sorts.resolve_spur(c.name) == format!("@v_{tag}"))?;
    let [(_, ps)] = ctor.selectors.as_slice() else {
        return None;
    };
    Some(*ps)
}

/// The canonical name of a variant datatype over these tags: a simple
/// SMT-LIB symbol, so a dumped query that names it replays in the CLI.
#[must_use]
pub(crate) fn variant_name(ctors: &[(String, SortId)], tm: &TermManager) -> String {
    let mut out = String::from("@tlav{");
    for (i, (tag, ps)) in ctors.iter().enumerate() {
        if i > 0 {
            out.push('|');
        }
        out.push_str(tag);
        out.push(':');
        out.push_str(&render_sort(*ps, tm));
    }
    out.push('}');
    quote_structural(&out)
}

/// A structural name as a simple SMT-LIB symbol.
///
/// The structure is the name – two records with the same fields at the same
/// sorts are one datatype, two with a field apart are two – so it is kept
/// whole and quoted, not hashed or numbered: `_` becomes `__`, every other
/// character outside `A–Za–z0–9@` becomes `_x` and its code point in hex.
/// Reversible (every `_` starts an escape), so no two structures share a
/// name. The bars and braces of the raw spelling had no SMT-LIB spelling at
/// all, which kept every dumped query with a record or a variant from
/// replaying in the CLI.
#[must_use]
pub(crate) fn quote_structural(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() * 2);
    for c in raw.chars() {
        if c == '_' {
            out.push_str("__");
        } else if c.is_ascii_alphanumeric() || c == '@' {
            out.push(c);
        } else {
            out.push_str(&format!("_x{:02X}", u32::from(c)));
        }
    }
    out
}

/// The selectors of a single-constructor datatype sort, in declaration order.
///
/// Resolved through the **term** manager's interner; see [`declare_struct`].
#[must_use]
pub(crate) fn struct_fields(sort: SortId, tm: &TermManager) -> Option<Vec<(String, SortId)>> {
    let name = tm.sorts.datatype_name(sort)?;
    let ctor = tm.sorts.get_datatype(name)?.constructors.first()?;
    Some(
        ctor.selectors
            .iter()
            .map(|(f, s)| (tm.sorts.resolve_spur(*f).to_string(), *s))
            .collect(),
    )
}

/// The canonical name of a single-constructor datatype over these fields:
/// a simple SMT-LIB symbol ([`quote_structural`]).
pub(crate) fn struct_name(fields: &[(String, SortId)], tm: &TermManager) -> String {
    let mut out = String::from("@tla{");
    for (i, (f, s)) in fields.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(f);
        out.push(':');
        out.push_str(&render_sort(*s, tm));
    }
    out.push('}');
    quote_structural(&out)
}

/// The `declare-datatype` commands a dump needs for a sort: the datatype
/// itself and, first, every datatype its constructors mention – a record a
/// variant's payload is, a tuple a record's field is.
///
/// # Panics
///
/// Never: a datatype's constructor names are interned in the sort manager
/// by `declare_datatype`, and the walk follows declared sorts only.
#[must_use]
pub(crate) fn datatype_declarations(root: SortId, tm: &TermManager) -> Vec<String> {
    use nixie_core::SortKind;
    let mut out = Vec::new();
    let mut seen = std::collections::HashSet::new();
    // Explicit stack: a sort is a finite tree, and a datatype may name
    // itself (a recursive list); `seen` is set on the way down so a cycle
    // emits one declaration.
    let mut stack = vec![root];
    while let Some(sort) = stack.pop() {
        let Some(kind) = tm.sorts.get(sort).map(|s| s.kind.clone()) else {
            continue;
        };
        match kind {
            SortKind::Datatype(_) => {
                if !seen.insert(sort) {
                    continue;
                }
                let Some(name) = tm.sorts.datatype_name(sort) else {
                    continue;
                };
                let Some(def) = tm.sorts.get_datatype(name) else {
                    continue;
                };
                // A recursive datatype's constructor mentions the sort
                // itself: declared first, so the self-reference resolves.
                for c in &def.constructors {
                    stack.extend(c.selectors.iter().map(|(_, s)| *s));
                }
                let printer = nixie_core::smtlib::Printer::new(tm);
                let ctors: Vec<String> = def
                    .constructors
                    .iter()
                    .map(|c| {
                        let sels: Vec<String> = c
                            .selectors
                            .iter()
                            .map(|(f, s)| {
                                format!(
                                    "({} {})",
                                    nixie_core::smtlib::format_symbol(tm.sorts.resolve_spur(*f)),
                                    printer.print_sort(*s)
                                )
                            })
                            .collect();
                        if sels.is_empty() {
                            nixie_core::smtlib::format_symbol(tm.sorts.resolve_spur(c.name))
                        } else {
                            format!(
                                "({} {})",
                                nixie_core::smtlib::format_symbol(tm.sorts.resolve_spur(c.name)),
                                sels.join(" ")
                            )
                        }
                    })
                    .collect();
                out.push(format!(
                    "(declare-datatype {} ({}))",
                    nixie_core::smtlib::format_symbol(name),
                    ctors.join(" ")
                ));
            }
            SortKind::Set(e) | SortKind::Bag(e) | SortKind::Seq(e) => stack.push(e),
            SortKind::Array { domain, range } => {
                stack.push(domain);
                stack.push(range);
            }
            _ => {}
        }
    }
    // Dependencies first: the walk emits a datatype before the sorts it
    // mentions are walked, so the list is reversed.
    out.reverse();
    out
}

/// A sort rendered structurally.
///
/// `SortManager::sort_name` is not usable here: it renders every set as `Set`
/// and every array as `Array`, so `Set(Int)` and `Set(Str)` would name one
/// datatype and two unrelated tuples would share a sort. Written as an
/// explicit stack rather than a recursion because the sort it walks comes from
/// a user-written type.
pub(crate) fn render_sort(sort: SortId, tm: &TermManager) -> String {
    use nixie_core::SortKind;
    /// What to do when the frame comes back up.
    enum Step {
        Emit(SortId),
        Text(&'static str),
    }
    let mut out = String::new();
    let mut stack = vec![Step::Emit(sort)];
    // Bounded: a sort is a finite tree, but a malformed one must not spin.
    let mut budget = 100_000usize;
    while let Some(step) = stack.pop() {
        budget = match budget.checked_sub(1) {
            Some(b) => b,
            None => return out,
        };
        match step {
            Step::Text(t) => out.push_str(t),
            Step::Emit(id) => match tm.sorts.get(id).map(|s| &s.kind) {
                Some(SortKind::Bool) => out.push_str("Bool"),
                Some(SortKind::Int) => out.push_str("Int"),
                Some(SortKind::Real) => out.push_str("Real"),
                Some(SortKind::String) => out.push_str("Str"),
                Some(SortKind::BitVec(w)) => out.push_str(&format!("BV{w}")),
                Some(SortKind::Set(e)) => {
                    out.push_str("Set(");
                    stack.push(Step::Text(")"));
                    stack.push(Step::Emit(*e));
                }
                Some(SortKind::Array { domain, range }) => {
                    out.push_str("Arr(");
                    stack.push(Step::Text(")"));
                    stack.push(Step::Emit(*range));
                    stack.push(Step::Text(","));
                    stack.push(Step::Emit(*domain));
                }
                // The two name kinds live in *different* interners: an
                // uninterpreted sort's name is interned by whoever built it
                // through the term manager (this module included, matching the
                // SMT-LIB parser and printer), a datatype's by the sort
                // manager in `declare_datatype`. Resolving either through the
                // wrong one is an out-of-range index, which panics.
                Some(SortKind::Uninterpreted(spur)) => out.push_str(tm.resolve_str(*spur)),
                Some(SortKind::Datatype(spur)) => out.push_str(tm.sorts.resolve_spur(*spur)),
                // Anything else is named by its id, which is unique within
                // this `TermManager` – unambiguous, if unreadable. Never
                // omitted: two sorts sharing a rendering would share a
                // datatype.
                _ => out.push_str(&format!("S{}", id.0)),
            },
        }
    }
    out
}
