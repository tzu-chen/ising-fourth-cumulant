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
[Axioms.lean](HigherVoa/Ising/Axioms.lean), which imports both branches
of the proof and prints the dependencies of 43 declarations. The expected
list for each is `[propext, Classical.choice, Quot.sound]`. There are no
project axioms or proof placeholders.

## Reading order

All declarations are in `HigherVoa.Ising`. A site is a vertex. Repeated
sites cancel in source sets by symmetric difference.

| Manuscript | Modules | Representative declarations |
| --- | --- | --- |
| §§1–2 · Finite sums | [Basic](HigherVoa/Ising/Basic.lean), [Switching](HigherVoa/Ising/Switching.lean) | `spinSum_eq_htSum`, `dcInner_switch`, `corr_mul_le` |
| §2 · Connectivity, (7)–(8) | [Connectivity](HigherVoa/Ising/Connectivity.lean), [Meeting](HigherVoa/Ising/Meeting.lean) | `dcMean_visit`, `J4_eq_dcMean`, `pair_simon` |
| §2 · Exhaustion | [Monotone](HigherVoa/Ising/Monotone.lean), [FreeState](HigherVoa/Ising/FreeState.lean), [Symmetry](HigherVoa/Ising/Symmetry.lean) | `corr_mono_region`, `tendsto_corr`, `corrInf_map` |
| §3 · Labelled copies and local signs | [Colourings](HigherVoa/Ising/Colourings.lean), [Walsh](HigherVoa/Ising/Walsh.lean) | `sum_colourings_switch`, `sum_prod_psi_nonneg` |
| Proposition 3.1 · (11)–(12) | [FourColours](HigherVoa/Ising/FourColours.lean) | `sq_lineCount_le`, `meetCount_swap`, `meetCount_rotate`, `pairCount_sum_sub`, `sum_pairCount_sub_mul_le`, `pairCount_mul_le` |
| Proposition 3.2 · One labelled total | [Transport](HigherVoa/Ising/Transport.lean) | `connCount_switch`, `transport_fixed_total` |
| §5 · Cubes and radii | [Susceptibility](HigherVoa/Ising/Susceptibility.lean), [Radii](HigherVoa/Ising/Radii.lean) | `X_ge_of_chi_eq_top`, `radii_unbounded`, `fourthCumulantStatement_iff` |

For two currents the sums over edge multiplicities are performed first,
retaining the occupied edges and both sets of odd edges. For four colours
the copies of edges are individually labelled. The integer variables
`psi` are twice the single-vertex variables in the paper. Positivity holds
for the product indexed by any finite multiset, including repeated variables.

## Scope

The fixed-total comparison for the two observation sites stops before
summing over total currents and smearing the external marks. Formula (13)
in its full spin form, the component exposure identities (9)–(10) and the
integrated one-bubble theorem still require arguments outside this snapshot.

[Statement.lean](HigherVoa/Ising/Statement.lean) defines
`FourthCumulantStatement` for the free state on the cubic lattice.
`IsCritical β` assumes a positive coupling, finite susceptibility below
it and infinite susceptibility at it. Existence of such a coupling is
outside this development. At such a coupling the selected set of dyadic
radii is unbounded. The declaration `fourthCumulantStatement_iff` reduces
the remaining goal to `PointwiseBound` and `IntegratedBound`, the two
estimates (3)–(4) in Theorem 1.2. Both estimates and the field corollary
remain outside the verified results.
