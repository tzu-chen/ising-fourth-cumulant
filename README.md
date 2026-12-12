# Ising fourth cumulants

Companion to *A one-bubble inequality and non-Gaussian limits of the critical three-dimensional Ising model*.

This preliminary release contains [seven exact finite checks](certificates/README.md) and
[a partial Lean 4 formalization](lean/README.md). The paper gives an analytic and
combinatorial proof. The checks are independent tests on finite examples.
The Lean proofs cover several general statements, including the four-colour
inequality for **every finite labelled total** in Proposition 3.1.

## Reproduce the release

From the root of a checkout of `v0.1.0` run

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
| §2 · Random currents | Switching and component examples in the suites below | Parity expansion, switching, visits and meetings through (8), correlation inequalities and the free limit |
| §3 · Four colours | [Single-site signs](certificates/checks/colours.py), [examples](certificates/checks/examples.py), [multigraphs](certificates/checks/multigraphs.py), [transport](certificates/checks/transport.py) | [Proposition 3.1](lean/HigherVoa/Ising/FourColours.lean) and [the fixed-total step of Proposition 3.2](lean/HigherVoa/Ising/Transport.lean) |
| §4 · One-bubble inequality | [Spin sums and constants](certificates/checks/spin_sums.py) | Theorem 1.1 remains outside this release |
| §5 · Critical two-point function | — | [Linear lower bound](lean/HigherVoa/Ising/Susceptibility.lean) and [unboundedness of the selected radii](lean/HigherVoa/Ising/Radii.lean) |
| §§7–10 · Prediction across a cut | [Bond responses](certificates/checks/response.py), [residuals and clocks](certificates/checks/residual.py) | — |

[Theorem 1.2 is stated in Lean](lean/HigherVoa/Ising/Statement.lean). Its pointwise
and integrated fourth-cumulant lower bounds remain open in this formalization.
The argument for non-Gaussian field limits in Corollary 1.3 is outside the
formalization. No computation here decides an infinite-volume limit.

## Provenance and license

OpenAI language models assisted with the mathematics, code and documentation.
The material in this repository is released under the [Apache License 2.0](LICENSE).
Lean, Mathlib and the other dependencies are obtained separately under their
own licenses.
