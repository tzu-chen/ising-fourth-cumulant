# Lean 4 proof guide

## Build and inspect

[Elan](https://github.com/leanprover/elan) reads [lean-toolchain](lean-toolchain)
to select Lean 4.35.0. The [manifest](lake-manifest.json) pins Mathlib to
[56a005855ea1](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679)
and records all transitive revisions. From this directory, with Git and
Elan on the path, run

```sh
lake exe cache get
lake build
lake build HigherVoa.Ising.Axioms
```

The first command fetches prebuilt dependencies and needs several GB of
disk space. The last command displays the axiom lists, including on a
cached build. The [root module](HigherVoa.lean) imports
[Axioms.lean](HigherVoa/Ising/Axioms.lean), which prints the axiom
dependencies of 790 declarations. Each list is a subset of
`[propext, Classical.choice, Quot.sound]`. The three two-point hypotheses
appear in the [type of the final theorem](HigherVoa/Ising/Conclusion.lean#L829).

## Reading order

The main namespace is `HigherVoa.Ising`. A site is a vertex. Repeated
sites cancel in source sets by symmetric difference.

| Manuscript | Modules | Representative declarations |
| --- | --- | --- |
| §§1–2 · Finite sums | [Basic](HigherVoa/Ising/Basic.lean), [Switching](HigherVoa/Ising/Switching.lean) | `spinSum_eq_htSum`, `dcInner_switch`, `corr_mul_le` |
| §2 · Connectivity, (7)–(8) | [Connectivity](HigherVoa/Ising/Connectivity.lean), [Meeting](HigherVoa/Ising/Meeting.lean) | `dcMean_visit`, `J4_eq_dcMean`, `pair_simon` |
| §2 · Two visits, (9)–(10) | [Exposure](HigherVoa/Ising/Exposure.lean) | `dcMean_loss`, `twoVisit_eq`, `twoVisit_le` |
| §2 · Exhaustion | [Monotone](HigherVoa/Ising/Monotone.lean), [FreeState](HigherVoa/Ising/FreeState.lean), [Symmetry](HigherVoa/Ising/Symmetry.lean) | `corr_mono_region`, `tendsto_corr`, `corrInf_map` |
| §3 · Labelled copies and local signs | [Colourings](HigherVoa/Ising/Colourings.lean), [Walsh](HigherVoa/Ising/Walsh.lean) | `sum_colourings_switch`, `sum_prod_psi_nonneg` |
| Proposition 3.1 · (11)–(12) | [FourColours](HigherVoa/Ising/FourColours.lean) | `sq_lineCount_le`, `meetCount_swap`, `meetCount_rotate`, `pairCount_sum_sub`, `sum_pairCount_sub_mul_le`, `pairCount_mul_le` |
| Proposition 3.2 · One labelled total | [Transport](HigherVoa/Ising/Transport.lean) | `connCount_switch`, `transport_fixed_total` |
| Proposition 3.2 · Spin sums, (13) | [Totals](HigherVoa/Ising/Totals.lean), [TwoSites](HigherVoa/Ising/TwoSites.lean), [SpinSums](HigherVoa/Ising/SpinSums.lean) | `transport_inf` |
| §5 · Cubes and radii | [Susceptibility](HigherVoa/Ising/Susceptibility.lean), [Radii](HigherVoa/Ising/Radii.lean) | `X_ge_of_chi_eq_top`, `radii_unbounded`, `fourthCumulantStatement_iff` |
| §5 · The two cases | [Axial](HigherVoa/Ising/Axial.lean), [Block](HigherVoa/Ising/Block.lean) | `pointwiseOn_record_of_inputs`, `block_scale_of_inputs` |
| Lemma 5.1 · Vague limit and bounds | [PairExistence](HigherVoa/Ising/PairExistence.lean), [PairBounds](HigherVoa/Ising/PairBounds.lean) | `exists_pairLimit`, `PairLimit.ae_le_div_norm`, `PairLimit.cone_small`, `PairLimit.cone_large` |
| §§6–7 · Covariance and exact prediction | [PairMeasure](HigherVoa/Ising/PairMeasure.lean), [ExactComparison](HigherVoa/Ising/ExactComparison.lean), [CubeCut](HigherVoa/Ising/CubeCut.lean) | `PairLimit.tendsto_cross`, `exactForm_anti`, `two_mul_G_le_of_cube` |
| Lemmas 6.1–6.2 · Spectral density, smoothing and prediction | [SpecLimit](HigherVoa/Ising/SpecLimit.lean), [Smoothing](HigherVoa/Ising/Smoothing.lean), [PredictionLimit](HigherVoa/Ising/PredictionLimit.lean) | `exists_spectralDensity`, `smoothBound_of_inputs`, `projectLimit_of_inputs` |
| §§8–9 · Bond response and erasure | [BondResponse](HigherVoa/Ising/BondResponse.lean), [LossBulk](HigherVoa/Ising/LossBulk.lean), [Clock](HigherVoa/Ising/Clock.lean), [Tail](HigherVoa/Ising/Tail.lean) | `cutInt_loss_le_of_intact`, `abs_clockRow_sub_penRow_depleted_le`, `sum_tailRem_le` |
| §10 · Variance comparison | [Variance](HigherVoa/Ising/Variance.lean), [Separator](HigherVoa/Ising/Separator.lean) | `abs_penForm_sub_le_of_scale`, `eventually_abs_penForm_sub_le`, `eventually_cross_sq_le` |
| §11 · Local inverse | [Locality](HigherVoa/Ising/Locality.lean), [InversePolynomial](HigherVoa/Ising/InversePolynomial.lean) | `SpectralDensity.integral_mul_inv_eq_zero`, `SpectralDensity.exists_inv_eq_polyP` |
| Theorem 1.2 | [Conclusion](HigherVoa/Ising/Conclusion.lean), [Integrated](HigherVoa/Ising/Integrated.lean) | `pointwiseOn_scale_of_inputs`, `fourthCumulantStatement_of_inputs` |

For two currents the sums over edge multiplicities are performed first,
retaining the occupied edges and both sets of odd edges. For four colours
the copies of edges are individually labelled. The integer variables
`psi` are twice the single-vertex variables in the paper. Positivity holds
for the product indexed by any finite multiset, including repeated variables.

## Scope

[Statement.lean](HigherVoa/Ising/Statement.lean) defines
`FourthCumulantStatement` for the free state on the cubic lattice.
`IsCritical β` assumes a positive coupling, finite susceptibility below
it and infinite susceptibility at it. Existence of such a coupling is
outside this development.

[`fourthCumulantStatement_of_inputs`](HigherVoa/Ising/Conclusion.lean#L829)
takes three estimates from Section 5 of Aizenman and Duminil-Copin as
[explicit hypotheses](HigherVoa/Ising/Inputs.lean). For every critical
coupling `β` they are

- `SpatialComparison β` (Proposition 5.1),
- `TransferMoments β'` for every `0 ≤ β' < β` (Proposition 5.3),
- `SlidingBound β` (Theorem 5.6).

Lean derives an unbounded set of dyadic radii and both fourth-cumulant
bounds on that same set. The proof of (3) combines the [record case
(19)](HigherVoa/Ising/Axial.lean) and the [scale case (20)](HigherVoa/Ising/Conclusion.lean).
[Integrated](HigherVoa/Ising/Integrated.lean) derives (4) from (3).

[FieldBound](HigherVoa/Ising/FieldBound.lean) proves `FieldCovarianceBound`
for real fields by identifying the two Gibbs measures. The [four files](HigherVoa/External/OAI/Ising)
in `OAI.BufferedIsing.DSS` supply the Ding–Song–Sun inequality. They come from
[openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Probability/Ising).
Their headers document the changes and the [upstream license](HigherVoa/External/OAI/LICENSE).
