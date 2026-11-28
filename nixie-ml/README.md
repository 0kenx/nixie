# nixie-ml

Learned heuristics and the tactic selector: the models (`DecisionTree`,
`LinearModel`, `NeuralNetwork`), the learners for branching, restarts and
clause deletion, the selector (`TacticSelector`, `MlTacticEngine`,
`Portfolio` over `FormulaFeatures`), and the training loop
(`DataCollector`, `OfflineTrainer`, `OnlineLearner`).

- Specification: [`spec/system/tooling.md`](../spec/system/tooling.md) §1,
  [`spec/system/measurement.md`](../spec/system/measurement.md).

```rust
use nixie_ml::Prediction;

let p: Prediction<u32> = Prediction::new(1, 0.9);
assert!(p.is_confident(0.5));          // below the threshold the default posture is used
```

A prediction never changes a verdict: it chooses a posture, an order or a
budget, and carries its confidence. The CLI's `--ml-tactic-selection`
(feature `ml`) is off by default; enabling a learned heuristic by default is
a measurement-protocol decision.

## Build

`cargo build -p nixie-ml`; `#![forbid(unsafe_code)]`.

## License

Apache-2.0.
