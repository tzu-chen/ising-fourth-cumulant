# Ising fourth cumulants

Companion to *A one-bubble inequality and non-Gaussian limits of the critical three-dimensional Ising model*.

This repository contains [seven exact finite checks](certificates/README.md)
and a [Lean 4 formalization](lean/README.md). Lean verifies
[Theorem 1.2](lean/HigherVoa/Ising/Conclusion.lean#L829) from
[three published two-point estimates](lean/README.md#scope).
These estimates are explicit hypotheses of the theorem.

## Verify this checkout

From the repository root, run

```sh
sha256sum --check SHA256SUMS
python3 -B certificates/verify.py
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The Python command uses only
the standard library and compares every output with the archived JSON
byte for byte. A successful run ends with seven matches. For Lean, with
Elan installed, run

```sh
cd lean
lake exe cache get
lake build
```

See [Lean build and axiom checks](lean/README.md) for the pinned versions
and how to inspect the declarations.

## What is covered

| Manuscript | Exact checks | Lean |
| --- | --- | --- |
| §2 · Random currents | Switching and component examples in the suites below | Parity expansion, switching, [visits and meetings through (10)](lean/HigherVoa/Ising/Exposure.lean), correlation inequalities and the free limit |
| §3 · Four colours | [Single-site signs](certificates/checks/colours.py), [examples](certificates/checks/examples.py), [multigraphs](certificates/checks/multigraphs.py), [transport](certificates/checks/transport.py) | [Proposition 3.1](lean/HigherVoa/Ising/FourColours.lean) and [Proposition 3.2 for spin sums](lean/HigherVoa/Ising/SpinSums.lean) |
| §4 · One-bubble inequality | [Spin sums and constants](certificates/checks/spin_sums.py) | Theorem 1.1 is outside the formalization |
| §§5–6 · Two-point function | — | [Record radii](lean/HigherVoa/Ising/Axial.lean), [block bound](lean/HigherVoa/Ising/Block.lean), [pair measure](lean/HigherVoa/Ising/PairExistence.lean), [spectral density](lean/HigherVoa/Ising/SpecLimit.lean) and [smoothing](lean/HigherVoa/Ising/Smoothing.lean) |
| §§7–10 · Prediction across a cut | [Bond responses](certificates/checks/response.py), [residuals and clocks](certificates/checks/residual.py) | [Exact comparison](lean/HigherVoa/Ising/ExactComparison.lean), [tightness](lean/HigherVoa/Ising/Atom.lean), [variance comparison](lean/HigherVoa/Ising/Variance.lean) and [orthogonality](lean/HigherVoa/Ising/SeparatorLimit.lean) |
| §11 · Theorem 1.2 | — | [Locality](lean/HigherVoa/Ising/Locality.lean), [polynomial inverse](lean/HigherVoa/Ising/InversePolynomial.lean), [pointwise bound (3)](lean/HigherVoa/Ising/Conclusion.lean) and [integrated bound (4)](lean/HigherVoa/Ising/Integrated.lean) |

The field limit in Corollary 1.3 is outside the formalization.

## Provenance and license

OpenAI language models assisted with the mathematics, code and documentation.
The material in this repository is released under the [Apache License 2.0](LICENSE).
Lean, Mathlib and the other dependencies are obtained separately under their
own licenses.
