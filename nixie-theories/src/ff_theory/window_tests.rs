//! `window_tests`: tests for `ff_theory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

//! Direct soundness pins for the §6.5 window decomposition (the
//! corruption-probe discipline of the oracle suites): a small
//! locality-structured corpus goal runs BOTH paths – the monolithic
//! cascade (cheap at this size) and the window decomposition – and
//! every merged window element must be a member of the component's
//! ideal (normal form ≡ 0 mod the full Gröbner basis). A window
//! that leaked a non-member would fabricate refutations downstream.
//! Routing cannot be forced at this scale (the monolithic cascade is
//! the cheapest strategy for small goals – the window split only
//! pays when the monolithic path budget-outs), so these tests pin
//! the MECHANISM's soundness, not the routing; the routing and
//! capacity pin is `bench/ff`'s chain corpus (see
//! agent/memory/studies/2026-09-17-ff-window-decomposition.md).

use super::*;

fn corpus_goal(name: &str) -> (TermManager, FieldId, Vec<TermId>) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../bench/ff")
        .join(name);
    let script = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("corpus file {} missing: {e}", path.display()));
    let mut manager = TermManager::new();
    let sort = manager
        .sorts
        .finite_field(
            BigUint::parse_bytes(
                b"21888242871839275222246405745257275088548364400416034343698204186575808495617",
                10,
            )
            .expect("bn254 modulus"),
        )
        .expect("prime");
    let field = match manager.sorts.get(sort).map(|s| s.kind.clone()) {
        Some(SortKind::FiniteField(id)) => id,
        other => panic!("expected a field sort, got {other:?}"),
    };
    let cmds = nixie_core::smtlib::parse_script(&script, &mut manager)
        .unwrap_or_else(|e| panic!("corpus script parses: {e}"));
    let assertions: Vec<TermId> = cmds
        .into_iter()
        .filter_map(|c| match c {
            nixie_core::smtlib::Command::Assert(t) => Some(t),
            _ => None,
        })
        .collect();
    assert!(!assertions.is_empty());
    (manager, field, assertions)
}

/// The full front-end pipeline up to per-component generators,
/// mirroring `grobner_path`'s steps 1–2.
fn front_end(
    manager: &TermManager,
    field: FieldId,
    assertions: &[TermId],
) -> (FieldCtx, Vec<Vec<FrontGen>>) {
    let modulus = manager
        .sorts
        .field_table()
        .modulus(field)
        .cloned()
        .expect("modulus");
    let f = FieldCtx::new(modulus).expect("field ctx");
    let (enc, generators) =
        encode_generators(manager, field, &f, assertions, 1 << 20).expect("encodes");
    drop(enc);
    let rewritten = match linear_core(&f, field, generators, true) {
        FrontResult::Rewritten(gens, _exprs) => gens,
        FrontResult::Inconsistent(..) => panic!("planted corpus goal is consistent"),
    };
    let components = connected_components(&rewritten);
    (
        f,
        components
            .into_iter()
            .map(|c| c.into_iter().cloned().collect())
            .collect(),
    )
}

#[test]
fn window_elements_are_members_of_the_full_ideal() {
    let (manager, field, assertions) = corpus_goal("bn254_chain_planted_16x24.smt2");
    let (f, components) = front_end(&manager, field, &assertions);
    assert_eq!(components.len(), 1, "the chain is one component");
    let component: Vec<FrontGen> = components.into_iter().next().unwrap();
    let comp_refs: Vec<&FrontGen> = component.iter().collect();
    // The full monolithic basis (cheap at this size, traced OFF –
    // membership is what is being probed, not certificates).
    let input_polys: Vec<MPoly> = comp_refs.iter().map(|g| g.poly.clone()).collect();
    let mut full = GrobnerBudget::new(1 << 24);
    let full_basis = grobner_basis_untraced(&f, &input_polys, &mut full)
        .expect("small chain completes monolithically");
    // The window decomposition of the same component.
    let win = window_grobner_basis(&f, &comp_refs, 1 << 24)
        .expect("windows complete at the default budget");
    assert!(!win.merged.basis.is_empty());
    // SOUNDNESS: every merged element reduces to zero modulo the
    // full ideal's basis (an element outside the ideal would let a
    // window fabricate a refutation or a wrong pin).
    for t in &win.merged.basis {
        let mut nb = GrobnerBudget::new(1 << 24);
        let nf = normal_form(&f, &t.poly, &full_basis, &mut nb)
            .expect("membership probe stays in budget");
        assert!(
            nf.is_zero(),
            "window element with {} terms is not a member of the component ideal",
            t.poly.n_terms()
        );
    }
}

#[test]
fn window_partition_covers_every_generator() {
    let (manager, field, assertions) = corpus_goal("bn254_chain_planted_32x48.smt2");
    let (f, components) = front_end(&manager, field, &assertions);
    let component: Vec<FrontGen> = components.into_iter().next().unwrap();
    let comp_refs: Vec<&FrontGen> = component.iter().collect();
    let windows = form_windows(&comp_refs, 8, 64);
    // Total coverage, no double assignment (the partition property
    // the ideal-containment soundness argument rests on).
    let mut seen = vec![false; comp_refs.len()];
    for w in &windows {
        for &gi in w {
            assert!(!seen[gi], "generator {gi} assigned twice");
            seen[gi] = true;
        }
    }
    assert!(
        seen.iter().copied().all(std::convert::identity),
        "every generator is windowed"
    );
    // The union of window variable sets covers every variable the
    // component mentions (else a variable would be unreachable by
    // exchange – the fast-refuse gate's precondition).
    let all_vars: FxHashSet<Var> = comp_refs.iter().flat_map(|g| g.poly.variables()).collect();
    let window_vars: FxHashSet<Var> = windows
        .iter()
        .flat_map(|w| w.iter().flat_map(|&gi| comp_refs[gi].poly.variables()))
        .collect();
    assert_eq!(all_vars, window_vars);
    let _ = f.modulus();
}
