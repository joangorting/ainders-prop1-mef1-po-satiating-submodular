# Authors

- **Anders Houlberg**
  Ainders Math Lab, Copenhagen, Denmark
  Email: `anders@ainders.dk`
  ORCID: [0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957)

## AI-Assisted Research & Verification Disclosure

This work was conducted using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, incorporating frontier AI models from Google, OpenAI, and Anthropic for literature analysis, exploratory search, proof drafting, Lean 4 formalization, code synthesis, and independent adversarial auditing. All 15 exported main theorems, finite boundary witnesses, and the Simple Max-Cut reduction (Proposition 2) in `lean/Solution.lean` are independently machine-checked by three formal proof kernels (`Lean 4.36.0` / `leanchecker`, `nanoda_bin`, and `con-ron`); the monotone XOS enumeration, evaluated Lean-vs-Python consistency across all 11 witness valuation functions, small-graph Max-Cut checks, and exhaustive small-instance checks are verified by deterministic exact-rational arithmetic in `verifiers/verify_examples.py`, while the elementary tightness constructions in Remark 2 are proved directly in the paper. The human author takes full responsibility for the release.
