//! The library `nixie-tla` carries: Apalache's texts for the community
//! modules (issue #20), so that `EXTENDS SequencesExt` resolves without an
//! installed library, and the names Apalache binds in its own right are read
//! as what they are there, never as their dummy bodies.
use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, SetupError};
use nixie_tla_check::library;
use std::path::PathBuf;

/// A temporary directory with the spec written into it, as a user's would be.
fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("nixie-library-{}-{}", name, std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let path = dir.join(format!("{name}.tla"));
    std::fs::write(&path, src).expect("the spec");
    path
}

/// Check `inv` of a spec that extends a carried module, through the loader
/// the binary uses.
fn check(name: &str, src: &str, inv: &str) -> Result<Outcome, SetupError> {
    let path = scratch(name, src);
    let loader = nixie_tla_syntax::Loader::new().with_library(library::apalache());
    let spec = loader
        .load(&path)
        .unwrap_or_else(|e| panic!("{} loads: {e}", path.display()));
    assert!(
        spec.missing.is_empty(),
        "nothing missing: {:?}",
        spec.missing
    );
    let module = spec.root_module().expect("a root module");
    let mut tm = TermManager::new();
    let mut bmc = Bmc::prepare(&spec, module, "Init", "Next", inv, &[], &mut tm)?;
    bmc.check(0, &mut tm)
}

/// `SequencesExt!ToSet`, `SetToSeq`, `FoldSeq`: the carried text over the
/// fold the lowerer reads by name.
#[test]
fn the_carried_sequences_ext() {
    let src = r#"
---- MODULE UsesSeqExt ----
EXTENDS Integers, SequencesExt
Init == TRUE
Next == TRUE
TestToSet3 == ToSet(<<1, 2, 3>>) = { 1, 2, 3 }
TestSetToSeq2 == SetToSeq({1}) = <<1>>
TestFoldSeq ==
    FoldSeq(LAMBDA x, y: { x } \union y, {}, <<1, 2, 1>>) = { 1, 2 }
TestAppend == Append(<<1, 2>>, 3) = <<1, 2, 3>>
TestHead == Head(<<7, 8>>) = 7
TestLen == Len(<<1, 2, 3>>) = 3
====
"#;
    for inv in [
        "TestToSet3",
        "TestSetToSeq2",
        "TestFoldSeq",
        "TestAppend",
        "TestHead",
        "TestLen",
    ] {
        assert_eq!(
            check("UsesSeqExt", src, inv),
            Ok(Outcome::NoViolationWithin(0)),
            "{inv}"
        );
    }
}

/// `Functions!Restrict`, `Range`, `IsInjective`: the carried text is plain
/// TLA+ with polymorphic annotations, checked against its own body in its
/// own module – in the root module's text, the same offset is another
/// operator's.
#[test]
fn the_carried_functions() {
    let src = r#"
---- MODULE UsesFunctions ----
EXTENDS Integers, Functions
Init == TRUE
Next == TRUE
TestRestrict == LET f == [ x \in 2..6 |-> x + 1 ] IN Restrict(f, { 3, 5 }) = [ x \in { 3, 5 } |-> x + 1 ]
TestRange == Range([ x \in 1..3 |-> 2 * x ]) = { 2, 4, 6 }
TestIsInjective == IsInjective([ x \in 1..3 |-> x * x ])
TestExistsInjection == ExistsInjection({ 1, 2 }, { 1, 2, 3 })
====
"#;
    for inv in [
        "TestRestrict",
        "TestRange",
        "TestIsInjective",
        "TestExistsInjection",
    ] {
        assert_eq!(
            check("UsesFunctions", src, inv),
            Ok(Outcome::NoViolationWithin(0)),
            "{inv}"
        );
    }
}

/// `FiniteSetsExt!SumSet`, `Quantify`, `FoldSet` – the fold with its
/// arguments swapped, as Apalache's rewire has it.
#[test]
fn the_carried_finite_sets_ext() {
    let src = r#"
---- MODULE UsesFiniteSetsExt ----
EXTENDS Integers, FiniteSetsExt
Init == TRUE
Next == TRUE
TestSumSet == SumSet({ 1, 2, 3 }) = 6
TestQuantify == Quantify(1..9, LAMBDA n: n % 2 = 0) = 4
TestFoldSet == FoldSet(LAMBDA x, y: x + y, 10, { 1, 2 }) = 13
TestSymDiff == SymDiff({ 1, 2 }, { 2, 3 }) = { 1, 3 }
====
"#;
    for inv in ["TestSumSet", "TestQuantify", "TestFoldSet", "TestSymDiff"] {
        assert_eq!(
            check("UsesFiniteSetsExt", src, inv),
            Ok(Outcome::NoViolationWithin(0)),
            "{inv}"
        );
    }
}

/// `FiniteSetsExt!kSubset` – a **set of sets** as a value: a filter over
/// `SUBSET S` whose members are sets, compared with a literal of sets, read
/// as an element by an empty set, and quantified over (`TestFiniteSetsExt`'s
/// `TestKSubset*`). A member is the native set it is; the empty subset,
/// which a filter keeps under a false guard, takes its sort from a sibling.
#[test]
fn the_carried_k_subset_is_a_set_of_sets() {
    let src = r#"
---- MODULE UsesKSubset ----
EXTENDS Integers, FiniteSetsExt
Init == TRUE
Next == TRUE
TestKSubset1 == LET T == {1, 2, 3} IN kSubset(1, T) = {{1}, {2}, {3}}
TestKSubset2 ==
    LET T == {1, 2, 3} IN
    /\ kSubset(2, T) = {{1, 2}, {1, 3}, {2, 3}}
    /\ kSubset(3, T) = {T}
    /\ kSubset(0, T) = {{}}
    /\ kSubset(4, T) = {}
TestKSubset3 == {} \notin kSubset(1, {1, 2, 3}) /\ {1} \in kSubset(1, {1, 2, 3})
TestKSubset4 ==
    \A e \in { ss \in SUBSET {1, 2, 3} : Cardinality(ss) = 2 }: e \in kSubset(2, {1, 2, 3})
TestKSubsetBad == LET T == {1, 2, 3} IN kSubset(2, T) = {{1, 2}, {1, 3}}
====
"#;
    for inv in [
        "TestKSubset1",
        "TestKSubset2",
        "TestKSubset3",
        "TestKSubset4",
    ] {
        assert_eq!(
            check("UsesKSubset", src, inv),
            Ok(Outcome::NoViolationWithin(0)),
            "{inv}"
        );
    }
    assert_eq!(
        check("UsesKSubset", src, "TestKSubsetBad"),
        Ok(Outcome::Violation { step: 0 })
    );
}

/// `BagsExt!BagAdd`, `BagRemove`, `SumBag`: a bag is a function to `Int`,
/// and the carried text reads and writes it as one.
#[test]
fn the_carried_bags_ext() {
    let src = r#"
---- MODULE UsesBagsExt ----
EXTENDS Integers, Bags, BagsExt
\* @type: Str -> Int;
Empty == EmptyBag
Init == TRUE
Next == TRUE
TestBagAdd == BagAdd(Empty, "a")["a"] = 1
TestBagAddTwice == BagAdd(BagAdd(Empty, "a"), "a")["a"] = 2
TestBagRemove == "b" \notin DOMAIN BagRemove(BagAdd(Empty, "a"), "b")
TestBagIn == BagIn("a", BagAdd(Empty, "a")) /\ ~ BagIn("b", BagAdd(Empty, "a"))
\* @type: Int -> Int;
EmptyI == EmptyBag
\* `SumBag` sums the *elements*, each as many times as it occurs – a bag of
\* numbers, as Apalache's text types it (`__y * __B[__y]`).
TestSumBag == SumBag(BagAdd(BagAdd(EmptyI, 3), 5)) = 8
TestProductBag == ProductBag(BagAdd(BagAdd(EmptyI, 2), 3)) = 6
====
"#;
    for inv in [
        "TestBagAdd",
        "TestBagAddTwice",
        "TestBagRemove",
        "TestBagIn",
        "TestSumBag",
    ] {
        assert_eq!(
            check("UsesBagsExt", src, inv),
            Ok(Outcome::NoViolationWithin(0)),
            "{inv}"
        );
    }
    // `ProductBag` is `__y ^ __B[__y]`: a symbolic exponent, written out
    // as the chain it is (issue #20) – never folded as though it were a
    // product, and not declined either.
    assert_eq!(
        check("UsesBagsExt", src, "TestProductBag"),
        Ok(Outcome::NoViolationWithin(0))
    );
}

/// Apalache's own refusal, by its own words: `Folds!MapThenFoldSet` is
/// `__NotSupportedByModelChecker("MapThenFoldSet. Use FoldSet, FoldSeq,
/// FoldFunction.")`, and the dummy body – `CHOOSE x \in {}: TRUE` – must
/// never be what a caller sees (`TestFolds.tla`: refused by both tools).
#[test]
fn a_refusal_by_apalaches_words() {
    let src = r#"
---- MODULE UsesFolds ----
EXTENDS Integers, Folds
Init == TRUE
Next == TRUE
Test1 ==
    LET F(i) == <<1, 2>>[i] IN
    LET unite(S, T) == S \union T IN
    MapThenFoldSet(unite, {}, F, LAMBDA S: CHOOSE x \in S: TRUE, { 2 }) = { 1 }
====
"#;
    let err = check("UsesFolds", src, "Test1").expect_err("refused");
    let msg = err.to_string();
    assert!(
        msg.contains("MapThenFoldSet. Use FoldSet, FoldSeq, FoldFunction."),
        "{msg}"
    );
}

/// `__ApalacheMkSeq(N, F)` is `<<F(1), …, F(N)>>` and the capacity is the
/// length: `Reverse`, `ReplaceAll` and `SubSeq` of a literal sequence work
/// through them as the carried text spells them.
#[test]
fn mkseq_and_capacity() {
    let src = r#"
---- MODULE UsesReverse ----
EXTENDS Integers, SequencesExt
Init == TRUE
Next == TRUE
TestReverse1 == Reverse(<<1, 2, 3>>) = <<3, 2, 1>>
TestReverse2 == Reverse(<<>>) = <<>>
TestReplaceAll == ReplaceAll(<<1, 2, 1>>, 1, 9) = <<9, 2, 9>>
TestRemove == Remove(<<1, 2, 3>>, 2) = <<1, 3>>
\* `DOMAIN` of a sequence built at a literal length is `1..len`.
TestDomainOfReverse == DOMAIN Reverse(<<1, 2, 3>>) = 1..3
TestToSetOfReverse == ToSet(Reverse(<<1, 2, 3>>)) = { 1, 2, 3 }
TestDomainOfSubSeq == DOMAIN SubSeq(<<1, 2, 3>>, 2, 3) = 1..2
\* `SubSeq` of a literal at a symbolic bound: a window, nothing copied.
TestSubSeqSymbolic == \E m \in 1..3: SubSeq(<<1, 2, 3>>, m, 3) = <<2, 3>>
TestSubSeqLengths == \A m \in 1..3: Len(SubSeq(<<1, 2, 3>>, m, 3)) = 4 - m
====
"#;
    for inv in [
        "TestReverse1",
        "TestReverse2",
        "TestReplaceAll",
        "TestRemove",
        "TestDomainOfReverse",
        "TestToSetOfReverse",
        "TestDomainOfSubSeq",
        "TestSubSeqSymbolic",
        "TestSubSeqLengths",
    ] {
        assert_eq!(
            check("UsesReverse", src, inv),
            Ok(Outcome::NoViolationWithin(0)),
            "{inv}"
        );
    }
}
