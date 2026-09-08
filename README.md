# Hansen Econometrics Applications

This repository contains application-level Lean formalizations and expository notes built on top of
[`mostlyharmfuleconometrics/lean-hansen-econometrics`](https://github.com/mostlyharmfuleconometrics/lean-hansen-econometrics).

The base Hansen repository is intended to hold reusable econometrics infrastructure and theorem
formalizations. This repository is for applied examples, paper-specific algebra, and longer
walkthrough documents.

## Contents

- [`applications/Angrist1998.lean`](applications/Angrist1998.lean): finite-sample regression algebra
  behind Angrist-style overlap weights.
- [`applications/angrist_1998_regression_weights.md`](applications/angrist_1998_regression_weights.md):
  detailed walkthrough of the Angrist 1998 regression-weights calculation.
- [`applications/MultipleTreatments.lean`](applications/MultipleTreatments.lean): multiple-treatment
  regression-weight identities for simultaneous and one-at-a-time regression adjustment.
- [`applications/ContaminationBias.lean`](applications/ContaminationBias.lean): the general causal
  contamination decomposition for an actual population squared-error minimizer, including both
  specification alternatives, auxiliary weights, normalization and own-weight nonnegativity.
- [`applications/ContaminationBias/FiniteCells.lean`](applications/ContaminationBias/FiniteCells.lean):
  bridges to the existing finite-cell and one-arm Angrist APIs.
- [`applications/ContaminationBias/Examples.lean`](applications/ContaminationBias/Examples.lean):
  probability models with nonzero contamination, boundary probabilities, and baseline-only specification.
- [`applications/multiple_treatments_regression_weights.md`](applications/multiple_treatments_regression_weights.md):
  detailed walkthrough of the multiple-treatment algebra.

PDF exports of the two notes are committed alongside the Markdown sources.

## Build

```sh
lake build
```

The package pins an immutable Hansen dependency revision in `lakefile.toml` and
`lake-manifest.json`. This revision includes the reusable population FWL and matrix
inverse support used by the contamination application. `lake build` uses that pin;
update the dependency deliberately when adopting a newer upstream revision.

