//! `tests`: tests for `abduction`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_hypothesis_creation() {
    let hyp = Hypothesis::new(
        PredId(0),
        TermId(1),
        0.9,
        HypothesisOrigin::TemplateInstantiation,
    );

    assert_eq!(hyp.pred, PredId(0));
    assert_eq!(hyp.formula, TermId(1));
    assert_eq!(hyp.score, 0.9);
    assert_eq!(hyp.origin, HypothesisOrigin::TemplateInstantiation);
}

#[test]
fn test_invariant_synthesizer_examples() {
    let mut synth = InvariantSynthesizer::new();

    synth.add_positive_example(TermId(1));
    synth.add_positive_example(TermId(2));
    synth.add_negative_example(TermId(3));

    assert_eq!(synth.positive_examples.len(), 2);
    assert_eq!(synth.negative_examples.len(), 1);
}

#[test]
fn test_hypothesis_generator_with_templates() {
    let generator = HypothesisGenerator::with_common_templates();

    // Should have 3 templates: linear, octagon, interval
    assert_eq!(generator.template_count(), 3);

    // Check templates were added
    assert!(!generator.templates.is_empty());
}

#[test]
fn test_template_structure() {
    let template = HypothesisTemplate {
        name: "test_template".to_string(),
        params: vec![
            ("x".to_string(), TemplateParamKind::Variable),
            ("c".to_string(), TemplateParamKind::NumericConstant),
        ]
        .into(),
        structure: TemplateStructure::LinearArithmetic,
    };

    assert_eq!(template.name, "test_template");
    assert_eq!(template.params.len(), 2);
}
