# Authors and AI Assistance Disclosure

## Sole Human Author

- **Anders Houlberg**
  - Affiliation: Ainders Math Lab, Copenhagen, Denmark
  - Email: `anders@ainders.dk`
  - ORCID: [0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957)

Anders Houlberg conceived, directed, reviewed, and bears full responsibility for all mathematical statements, Lean 4 formalizations, verification code, and manuscript text in this release bundle.

## AI Assistance Disclosure

Large language model systems from **Google**, **OpenAI**, and **Anthropic** assisted in proof exploration, adversarial proof auditing, Lean 4 formalization engineering, independent verifier implementation, and manuscript drafting.

Within this release bundle, (i) all 247 formalized Lean theorems and 95 definitions/inductives are independently checked end-to-end by **three independent proof kernels across four runs** (`lake --wfail build`, `leanchecker --fresh`, `nanoda_bin` 4,198 decls, and `con-ron --verified` 3,908 decls, with compiled-environment bijection across all 13 library modules), (ii) concrete numerical inequalities, finite tables, and finite-order benchmark instances are separately cross-checked by the standalone zero-float C++17 and Python computational verifiers against archived receipts, and (iii) deterministic manuscript builds and bundle integrity are checked by the 140-control adversarial tamper/hygiene suite and verification scripts.
