module

public import HigherVoa.Ising.FourColours
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Two observation sites at a fixed total

The fixed-total step in Proposition 3.2, before summing over totals.

The four colours are `(0, 0), (0, 1), (1, 0), (1, 1)`, the colours one to
four of the manuscript. For marks `x₁, …, x₄` and observation sites `u, v`,
`connCount` is the manuscript's `C_{uv}`: the colourings with sources
`x₁u, x₂u, x₃v, x₄v` in which `u` and `v` are joined in the colours two and
three. Switching these two colours gives the sources `x₁u, x₂v, x₃u, x₄v`.
In either form the connection is dropped, and the two colours that share a
root are grouped: the root is removed against a visit of the group to it.
Cauchy–Schwarz over the colourings and equation (12) then give the
inequality `S_M² ≤ T (Q₀ + Q₁)`.

## Main statements

* `Ising.connCount_switch`: the switch of the colours two and three.
* `Ising.sum_one_colourings_root₀`, `Ising.sum_one_colourings_root₁`: the
  two groupings at the common roots.
* `Ising.transport_fixed_total`: `S_M² ≤ T (Q₀ + Q₁)`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

theorem symmDiff_cancel_right {α : Type*} [DecidableEq α] (X Y U : Finset α) :
    (X ∆ U) ∆ (Y ∆ U) = X ∆ Y := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ U <;>
    simp [Finset.mem_symmDiff, h1, h2, h3]

theorem symmDiff_cancel_right' {α : Type*} [DecidableEq α] (X Y U : Finset α) :
    (Y ∆ U) ∆ (X ∆ U) = X ∆ Y := by
  rw [symmDiff_cancel_right, symmDiff_comm]

theorem symmDiff_cancel_mid {α : Type*} [DecidableEq α] (X U W : Finset α) :
    (X ∆ U) ∆ (U ∆ W) = X ∆ W := by
  rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- If `S² ≤ R₀ Q₀`, `S² ≤ R₁ Q₁` and `R₀ R₁ ≤ T (R₀ + R₁)`, then
`S² ≤ T (Q₀ + Q₁)`. -/
theorem sq_le_of_two_bounds {S R₀ R₁ T Q₀ Q₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hT : 0 ≤ T)
    (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁) (h₀ : S ^ 2 ≤ R₀ * Q₀) (h₁ : S ^ 2 ≤ R₁ * Q₁)
    (hRT : R₀ * R₁ ≤ T * (R₀ + R₁)) : S ^ 2 ≤ T * (Q₀ + Q₁) := by
  rcases eq_or_lt_of_le (add_nonneg hR₀ hR₁) with h | h
  · have h0 : R₀ = 0 := by linarith
    rw [h0, zero_mul] at h₀
    have h2 : 0 ≤ T * (Q₀ + Q₁) := mul_nonneg hT (add_nonneg hQ₀ hQ₁)
    linarith
  · have e0 : S ^ 2 * R₁ ≤ R₀ * Q₀ * R₁ := mul_le_mul_of_nonneg_right h₀ hR₁
    have e1 : S ^ 2 * R₀ ≤ R₁ * Q₁ * R₀ := mul_le_mul_of_nonneg_right h₁ hR₀
    have e2 : R₀ * R₁ * (Q₀ + Q₁) ≤ T * (R₀ + R₁) * (Q₀ + Q₁) :=
      mul_le_mul_of_nonneg_right hRT (add_nonneg hQ₀ hQ₁)
    have key : S ^ 2 * (R₀ + R₁) ≤ T * (Q₀ + Q₁) * (R₀ + R₁) :=
      calc S ^ 2 * (R₀ + R₁) = S ^ 2 * R₁ + S ^ 2 * R₀ := by ring
        _ ≤ R₀ * Q₀ * R₁ + R₁ * Q₁ * R₀ := add_le_add e0 e1
        _ = R₀ * R₁ * (Q₀ + Q₁) := by ring
        _ ≤ T * (R₀ + R₁) * (Q₀ + Q₁) := e2
        _ = T * (Q₀ + Q₁) * (R₀ + R₁) := by ring
    exact le_of_mul_le_mul_right key h

variable {V : Type*} [DecidableEq V]

/-- The sources of the four colours, in the order `(0, 0), (0, 1), (1, 0),
(1, 1)`. -/
def src4 (X₁ X₂ X₃ X₄ : Finset V) : F2 → Finset V := fun q =>
  if q = (0, 0) then X₁ else if q = (0, 1) then X₂ else if q = (1, 0) then X₃ else X₄

section Fixed

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The number of colourings does not see a relabelling of the colours. -/
theorem card_colourings_comp {κ κ' : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq κ']
    [Fintype κ'] (ends : ι → Sym2 V) (e : κ ≃ κ') (A : κ' → Finset V) :
    #(colourings ends fun q => A (e q)) = #(colourings ends A) := by
  have h := sum_colourings_comp ends e A (fun _ => (1 : ℝ))
  have h' : (#(colourings ends fun q => A (e q)) : ℝ) = #(colourings ends A) := by
    simpa using h
  exact_mod_cast h'

/-- `C_{uv}`: the colourings with sources `x₁u, x₂u, x₃v, x₄v` in which `u`
and `v` are joined in the edges of the colours two and three. -/
def connCount (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ u v : V) : ℝ :=
  ∑ c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v})),
    connInd (occ ends c {(0, 1), (1, 0)}) u v

theorem connCount_nonneg (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ u v : V) :
    0 ≤ connCount ends x₁ x₂ x₃ x₄ u v :=
  Finset.sum_nonneg fun _ _ => connInd_nonneg _ _ _

/-- **Switching the colours two and three** along a chain from `u` to `v`
moves the roots: the sources `x₁u, x₂u, x₃v, x₄v` become
`x₁u, x₂v, x₃u, x₄v`. -/
theorem connCount_switch (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    connCount ends x₁ x₂ x₃ x₄ u v =
      ∑ c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v})),
        connInd (occ ends c {(0, 1), (1, 0)}) u v := by
  have h := sum_colourings_switch hnd (p := ((0, 1) : F2)) (p' := (1, 0)) (by decide) u v
    (A := src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    (A' := src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v}))
    (symmDiff_cancel_mid _ _ _).symm (symmDiff_cancel_right _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  unfold connCount
  simpa only [mul_one] using h

/-- **Grouping at the roots, pairing `12|34`.** The colourings with sources
`x₁u, x₂u, x₃v, x₄v` are the colourings with sources `x₁x₂` in the colour
two, `x₃x₄` in the colour four and none in the other two, in which `u` is
joined to `x₁` in the colours one and two and `v` is joined to `x₃` in the
colours three and four. -/
theorem sum_one_colourings_root₀ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    ∑ _c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v})),
        (1 : ℝ) =
      ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (0, 1)}) x₁ u *
          connInd (occ ends c {(1, 0), (1, 1)}) x₃ v := by
  have e1 := sum_colourings_pair hnd (p := ((0, 0) : F2)) (p' := (0, 1)) (by decide) x₁ u
    (A := src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ({x₁} ∆ {x₂}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  have e2 := sum_colourings_pair hnd (p := ((1, 0) : F2)) (p' := (1, 1)) (by decide) x₃ v
    (A := src4 ∅ ({x₁} ∆ {x₂}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun c => connInd (occ ends c {(0, 0), (0, 1)}) x₁ u)
    (by
      intro c I₀
      rw [occ_recolour ends (p := ((1, 0) : F2)) (p' := (1, 1)) (P := {(0, 0), (0, 1)})
        (by decide) I₀ c])
  rw [e1]
  simp only [mul_one]
  rw [e2]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- **Grouping at the roots, pairing `13|24`.** The colourings with sources
`x₁u, x₂v, x₃u, x₄v` are the colourings with sources `x₁x₃` in the colour
three, `x₂x₄` in the colour four and none in the other two, in which `u` is
joined to `x₁` in the colours one and three and `v` is joined to `x₂` in the
colours two and four. -/
theorem sum_one_colourings_root₁ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    ∑ _c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v})),
        (1 : ℝ) =
      ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (1, 0)}) x₁ u *
          connInd (occ ends c {(0, 1), (1, 1)}) x₂ v := by
  have e1 := sum_colourings_pair hnd (p := ((0, 0) : F2)) (p' := (1, 0)) (by decide) x₁ u
    (A := src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ({x₂} ∆ {v}) ({x₁} ∆ {x₃}) ({x₄} ∆ {v}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  have e2 := sum_colourings_pair hnd (p := ((0, 1) : F2)) (p' := (1, 1)) (by decide) x₂ v
    (A := src4 ∅ ({x₂} ∆ {v}) ({x₁} ∆ {x₃}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun c => connInd (occ ends c {(0, 0), (1, 0)}) x₁ u)
    (by
      intro c I₀
      rw [occ_recolour ends (p := ((0, 1) : F2)) (p' := (1, 1)) (P := {(0, 0), (1, 0)})
        (by decide) I₀ c])
  rw [e1]
  simp only [mul_one]
  rw [e2]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem connCount_le₀ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (0, 1)}) x₁ u *
          connInd (occ ends c {(1, 0), (1, 1)}) x₃ v := by
  rw [← sum_one_colourings_root₀ ends hnd x₁ x₂ x₃ x₄ u v]
  exact Finset.sum_le_sum fun _ _ => connInd_le_one _ _ _

theorem connCount_le₁ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (1, 0)}) x₁ u *
          connInd (occ ends c {(0, 1), (1, 1)}) x₂ v := by
  rw [connCount_switch ends hnd, ← sum_one_colourings_root₁ ends hnd x₁ x₂ x₃ x₄ u v]
  exact Finset.sum_le_sum fun _ _ => connInd_le_one _ _ _

/-- The colourings of the first grouping are counted by `pairCount` for the
pairing `12|34`. -/
theorem card_colourings_group₀ (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ : V) :
    (#(colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄}))) : ℝ) =
      pairCount ends x₁ x₂ x₃ x₄ := by
  have hA : src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄}) = fun q =>
      pairSrc ((0, 0) : F2) (0, 1) ({x₁} ∆ {x₂}) ({x₃} ∆ {x₄}) (fun _ => ∅)
        (((Equiv.prodComm (ZMod 2) (ZMod 2)).trans (Equiv.addRight ((1, 0) : F2))) q) := by
    funext q
    rcases F2_cases q with rfl | rfl | rfl | rfl <;> rfl
  unfold pairCount
  rw [hA, card_colourings_comp]

/-- The colourings of the second grouping are counted by `pairCount` for the
pairing `13|24`. -/
theorem card_colourings_group₁ (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ : V) :
    (#(colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}))) : ℝ) =
      pairCount ends x₁ x₃ x₂ x₄ := by
  have hA : src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}) = fun q =>
      pairSrc ((0, 0) : F2) (0, 1) ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}) (fun _ => ∅)
        ((Equiv.addRight ((1, 0) : F2)) q) := by
    funext q
    rcases F2_cases q with rfl | rfl | rfl | rfl <;> rfl
  unfold pairCount
  rw [hA, card_colourings_comp]

/-- The observable of the first grouping: the weight of the pairs of
observation sites visited by the two groups. -/
def obs₀ (ends : ι → Sym2 V) (x₁ x₃ : V) (U : Finset V) (b : V → V → ℝ) (c : ι → F2) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, b u v *
    (connInd (occ ends c {(0, 0), (0, 1)}) x₁ u * connInd (occ ends c {(1, 0), (1, 1)}) x₃ v)

/-- The observable of the second grouping. -/
def obs₁ (ends : ι → Sym2 V) (x₁ x₂ : V) (U : Finset V) (b : V → V → ℝ) (c : ι → F2) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, b u v *
    (connInd (occ ends c {(0, 0), (1, 0)}) x₁ u * connInd (occ ends c {(0, 1), (1, 1)}) x₂ v)

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] in
/-- A weighted sum over pairs of observation sites of sums over a set of
colourings, with the sums exchanged. -/
theorem sum_obs_comm (s : Finset (ι → F2)) (U : Finset V) (b : V → V → ℝ)
    (f : (ι → F2) → V → V → ℝ) :
    ∑ c ∈ s, ∑ u ∈ U, ∑ v ∈ U, b u v * f c u v =
      ∑ u ∈ U, ∑ v ∈ U, b u v * ∑ c ∈ s, f c u v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]

/-- **Two observation sites at a fixed total.** With `S_M` the weighted sum
of the counts `C_{uv}`, `T` the meeting count and `Q₀, Q₁` the second moments
of the observables of the two groupings: `S_M² ≤ T (Q₀ + Q₁)`. -/
theorem transport_fixed_total (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ : V) (U : Finset V) (b : V → V → ℝ) (hb : ∀ u v, 0 ≤ b u v) :
    (∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v) ^ 2 ≤
      meetCount ends x₁ x₂ x₃ x₄ *
        (∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
            obs₀ ends x₁ x₃ U b c ^ 2 +
          ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
            obs₁ ends x₁ x₂ U b c ^ 2) := by
  have hS : 0 ≤ ∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hb u v) (connCount_nonneg ends x₁ x₂ x₃ x₄ u v)
  have hS₀ : ∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})), obs₀ ends x₁ x₃ U b c := by
    unfold obs₀
    rw [sum_obs_comm _ U b fun c u v =>
      connInd (occ ends c {(0, 0), (0, 1)}) x₁ u * connInd (occ ends c {(1, 0), (1, 1)}) x₃ v]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (connCount_le₀ ends hnd x₁ x₂ x₃ x₄ u v) (hb u v)
  have hS₁ : ∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})), obs₁ ends x₁ x₂ U b c := by
    unfold obs₁
    rw [sum_obs_comm _ U b fun c u v =>
      connInd (occ ends c {(0, 0), (1, 0)}) x₁ u * connInd (occ ends c {(0, 1), (1, 1)}) x₂ v]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (connCount_le₁ ends hnd x₁ x₂ x₃ x₄ u v) (hb u v)
  have h₀ : (∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v) ^ 2 ≤
      pairCount ends x₁ x₂ x₃ x₄ *
        ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
          obs₀ ends x₁ x₃ U b c ^ 2 := by
    rw [← card_colourings_group₀]
    exact (pow_le_pow_left₀ hS hS₀ 2).trans sq_sum_le_card_mul_sum_sq
  have h₁ : (∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v) ^ 2 ≤
      pairCount ends x₁ x₃ x₂ x₄ *
        ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
          obs₁ ends x₁ x₂ U b c ^ 2 := by
    rw [← card_colourings_group₁]
    exact (pow_le_pow_left₀ hS hS₁ 2).trans sq_sum_le_card_mul_sum_sq
  have hR₀ : 0 ≤ pairCount ends x₁ x₂ x₃ x₄ :=
    (meetCount_nonneg ends x₁ x₂ x₃ x₄).trans (meetCount_le_pairCount ends x₁ x₂ x₃ x₄)
  have hR₁ : 0 ≤ pairCount ends x₁ x₃ x₂ x₄ :=
    (meetCount_nonneg ends x₁ x₃ x₂ x₄).trans (meetCount_le_pairCount ends x₁ x₃ x₂ x₄)
  exact sq_le_of_two_bounds hR₀ hR₁ (meetCount_nonneg ends x₁ x₂ x₃ x₄)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    h₀ h₁ (pairCount_mul_le ends hnd x₁ x₂ x₃ x₄)

end Fixed

end HigherVoa.Ising
