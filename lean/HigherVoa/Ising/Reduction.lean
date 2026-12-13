module

public import HigherVoa.Ising.Axial
public import HigherVoa.Ising.Integrated

/-!
# Theorem 1.2 reduced to the scale radii

This file collects what the library proves about Theorem 1.2 of the manuscript
into one implication. The set of radii is unbounded (`Ising.radii_unbounded`),
the pointwise bound (3) holds on the radii that satisfy (19)
(`Ising.pointwiseOn_record_of_inputs`), and (3) implies the bound (4)
(`Ising.integratedBound_of_pointwiseBound`). What is left is the pointwise
bound (3) on the radii that satisfy (20), Sections 5–11 of the manuscript. It
is a hypothesis here.

Two of the published inputs appear as hypotheses: the spatial comparison at
the critical coupling and the transfer moments below it.

## Main statements

* `Ising.pointwiseBound_of_scale`: the pointwise bound (3) at a coupling,
  from its case on the radii that satisfy (20).
* `Ising.fourthCumulantStatement_of_scale`: Theorem 1.2 from the two inputs
  and the case of (3) on the radii that satisfy (20).
-/

@[expose] public section

namespace HigherVoa.Ising

/-- The pointwise bound (3) at a coupling `β > 0`, from the spatial
comparison at `β`, the transfer moments below `β` and the bound on the radii
that satisfy (20). -/
theorem pointwiseBound_of_scale {β : ℝ} (hβ : 0 < β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hscale : PointwiseOn β (IsScale β)) :
    PointwiseBound β :=
  (pointwiseBound_iff β).mpr ⟨pointwiseOn_record_of_inputs hβ hS hT, hscale⟩

/-- **Theorem 1.2 reduced to the scale radii.** If at every critical
coupling the spatial comparison holds, the transfer moments hold at the
smaller couplings, and the pointwise bound (3) holds on the radii that
satisfy (20), then Theorem 1.2 holds. -/
theorem fourthCumulantStatement_of_scale
    (hS : ∀ β : ℝ, IsCritical β → SpatialComparison β)
    (hT : ∀ β : ℝ, IsCritical β → ∀ β', 0 ≤ β' → β' < β → TransferMoments β')
    (hscale : ∀ β : ℝ, IsCritical β → PointwiseOn β (IsScale β)) : FourthCumulantStatement :=
  fourthCumulantStatement_of_pointwiseBound fun β hβ =>
    pointwiseBound_of_scale hβ.1 (hS β hβ) (hT β hβ) (hscale β hβ)

end HigherVoa.Ising
