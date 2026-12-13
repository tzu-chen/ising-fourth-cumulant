module

public import HigherVoa.Ising.Axial
public import HigherVoa.Ising.DirichletSum
public import HigherVoa.Ising.SpectralCompare
public import HigherVoa.Ising.Variance

/-!
# A lower bound for the transform of the pair function at the scale `R`

This is the lower bound of Lemma 6.1 of the manuscript, at a finite radius and
below the critical coupling: there is `c > 0` such that for every `R ≥ 2` and
every coupling `β' < β` close enough to the critical coupling `β`,

`c X_R ≤ Ĝ_{β'}(θ) ∏ᵢ (1 + R² sin² (θᵢ/2))` for every frequency `θ`.

In the variable `q = R θ` this is `w_{β', R}(q) ≥ c ∏ᵢ (1 + qᵢ²)⁻¹` up to a
constant, the bound (spec) for the weights of the text before the limit.

The inputs are the published ones of `Ising.Inputs`: the spatial comparison
and the sliding-scale bound at `β`, and the transfer moments below `β`. The
proof applies `kerForm_sub_segments_le` to the indicator of the cube of
radius `R`.

* The form of the indicator is at least `R³ X_R / (9 C)` at `β`, by the
  sliding-scale bound (`cube_mass_le`), and the form at `β'` tends to it.
* The form of the pair function averaged over a segment of length
  `(K + 2)(K + 3)² K R` along an axis is at most `20000 C R³ X_R / K`
  (`kerForm_segment_scale_le`). This is the step of the text in which the
  limit measure gives no mass to a coordinate plane: the shifts up to
  `(K + 2) R` are few among all shifts, and at the others the pair function
  is at most its axial value at distance `K R`, which the bound
  `a_n n³ ≤ 27 X_n` and the sliding-scale bound make small.

## Main statements

* `sum_line_le`, `kerForm_avgKer_segZ_le`, `kerForm_segment_scale_le`: the
  averaged form on the indicator of a cube.
* `cube_mass_le`: the form of the indicator of a cube.
* `tendsto_gCross_left`: the pair form is left continuous in the coupling.
* `exists_transform_lower`: **the lower bound for the transform.**
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace HigherVoa.Ising

/-! ### Sums of the pair function over shifted cubes -/

theorem X_le_of_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (s : ℕ) : X β' s ≤ X β s :=
  Finset.sum_le_sum fun x _ => G_mono hβ' hle 0 x

/-- The sum of the pair function over a translate of a cube. -/
theorem sum_G_shift_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) {ℓ P : ℕ} {x v : Site}
    (hx : x ∈ box ℓ) (hv : v ∈ box P) :
    ∑ y ∈ box ℓ, G β' 0 (y - x + v) ≤ X β (2 * (ℓ + P)) := by
  have hmem : x - v ∈ box (ℓ + P) := by
    rw [mem_box] at hx hv ⊢
    intro j
    have h1 := abs_le.mp (hx j)
    have h2 := abs_le.mp (hv j)
    have h3 : (x - v) j = x j - v j := rfl
    rw [h3, abs_le]
    push_cast
    constructor <;> omega
  calc ∑ y ∈ box ℓ, G β' 0 (y - x + v)
      = ∑ y ∈ box ℓ, G β' (x - v) y := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [G_eq_zero_sub β' (x - v) y]
        congr 1
        abel
    _ ≤ ∑ y ∈ box (ℓ + P), G β' (x - v) y :=
        Finset.sum_le_sum_of_subset_of_nonneg (box_subset (Nat.le_add_right _ _))
          fun y _ _ => G_nonneg hβ' _ _
    _ ≤ X β' (2 * (ℓ + P)) := sum_G_box_le hβ' hmem
    _ ≤ X β (2 * (ℓ + P)) := X_le_of_le hβ' hle _

/-- Far along an axis the pair function is at most its axial value. -/
theorem G_shift_le_ax {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (i : Fin 3) {ℓ P : ℕ} {x y : Site} (hx : x ∈ box ℓ)
    (hy : y ∈ box ℓ) {d : ℤ} (hd : (P : ℤ) < |d|) :
    G β' 0 (y - x + Pi.single i d) ≤ ax β (P - 2 * ℓ) := by
  refine (G_mono hβ' hle 0 _).trans (G_le_ax hS hA ?_)
  have h1 := le_nrm (y - x + Pi.single i d) i
  have h2 : (y - x + Pi.single i d : Site) i = y i - x i + d := by
    rw [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
  rw [h2] at h1
  rw [mem_box] at hx hy
  have h3 := abs_le.mp (hx i)
  have h4 := abs_le.mp (hy i)
  rcases lt_abs.mp hd with h5 | h5 <;> omega

/-- The number of integers of an interval within `P` of a given one. -/
theorem sum_ite_abs_sub_le (M P : ℕ) (a : ℤ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ a' ∈ Finset.Icc (-(M : ℤ)) M, (if |a' - a| ≤ (P : ℤ) then c else 0) ≤
      (2 * (P : ℝ) + 1) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have hsub : (Finset.Icc (-(M : ℤ)) M).filter (fun a' => |a' - a| ≤ (P : ℤ)) ⊆
      Finset.Icc (a - P) (a + P) := by
    intro a' ha'
    rw [Finset.mem_filter] at ha'
    rw [Finset.mem_Icc]
    have h := abs_le.mp ha'.2
    constructor <;> omega
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have h2 : (a + P + 1 - (a - P)).toNat = 2 * P + 1 := by omega
  rw [h2] at hcard
  have h3 : (((Finset.Icc (-(M : ℤ)) M).filter fun a' => |a' - a| ≤ (P : ℤ)).card : ℝ) ≤
      ((2 * P + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [cast_two_mul_add_one] at h3
  exact h3

/-- The sum of the pair function over a cube shifted along an axis: a shift
up to `P` costs the sum over a larger cube, another the axial value at
distance `P - 2ℓ`. -/
theorem sum_shift_le_ite {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (i : Fin 3) {ℓ : ℕ} {x : Site} (hx : x ∈ box ℓ) (d : ℤ) (P : ℕ) :
    ∑ y ∈ box ℓ, G β' 0 (y - x + Pi.single i d) ≤
      (if |d| ≤ (P : ℤ) then X β (2 * (ℓ + P)) else 0) +
        (2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ) := by
  have hβ : 0 ≤ β := hβ'.trans hle
  by_cases hd : |d| ≤ (P : ℤ)
  · rw [ite_eq_left hd]
    have hv : (Pi.single i d : Site) ∈ box P := by
      rw [mem_box]
      intro j
      by_cases hj : j = i
      · rw [hj, Pi.single_eq_same]
        exact hd
      · rw [Pi.single_eq_of_ne hj, abs_zero]
        positivity
    have h1 := sum_G_shift_le hβ' hle hx hv
    have h2 : 0 ≤ (2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ) :=
      mul_nonneg (by positivity) (ax_nonneg hβ _)
    linarith
  · rw [ite_eq_right hd, zero_add]
    have h1 : ∀ y ∈ box ℓ, G β' 0 (y - x + Pi.single i d) ≤ ax β (P - 2 * ℓ) :=
      fun y hy => G_shift_le_ax hβ' hle hS hA i hx hy (not_le.mp hd)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul, card_box_cast] at h2
    exact h2

/-- The sum of the pair function over a cube and over the shifts along an
axis: the shifts up to `P` cost the sum over a larger cube, the others the
axial value at distance `P - 2ℓ`. -/
theorem sum_line_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (i : Fin 3) {ℓ : ℕ} {x : Site} (hx : x ∈ box ℓ) (a : ℤ) (M P : ℕ) :
    ∑ a' ∈ Finset.Icc (-(M : ℤ)) M, ∑ y ∈ box ℓ, G β' 0 (y - x + Pi.single i (a' - a)) ≤
      (2 * (P : ℝ) + 1) * X β (2 * (ℓ + P)) +
        (2 * (M : ℝ) + 1) * ((2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ)) := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have hX : 0 ≤ X β (2 * (ℓ + P)) := (X_pos hβ _).le
  have hterm : ∀ a' ∈ Finset.Icc (-(M : ℤ)) M,
      ∑ y ∈ box ℓ, G β' 0 (y - x + Pi.single i (a' - a)) ≤
        (if |a' - a| ≤ (P : ℤ) then X β (2 * (ℓ + P)) else 0) +
          (2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ) := fun a' _ =>
    sum_shift_le_ite hβ' hle hS hA i hx (a' - a) P
  have hcount := sum_ite_abs_sub_le M P a hX
  have hsplit : ∑ a' ∈ Finset.Icc (-(M : ℤ)) M,
      ((if |a' - a| ≤ (P : ℤ) then X β (2 * (ℓ + P)) else 0) +
        (2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ)) =
      ∑ a' ∈ Finset.Icc (-(M : ℤ)) M,
        (if |a' - a| ≤ (P : ℤ) then X β (2 * (ℓ + P)) else 0) +
        (2 * (M : ℝ) + 1) * ((2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, card_Icc_neg, nsmul_eq_mul,
      cast_two_mul_add_one]
  have hle' := Finset.sum_le_sum hterm
  rw [hsplit] at hle'
  linarith

/-! ### The averaged form on the indicator of a cube -/

/-- The form of the pair function averaged over a segment, on the indicator
of a cube. -/
theorem kerForm_avgKer_segZ_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) (i : Fin 3) (ℓ M P : ℕ) :
    kerForm (avgKer (segZ i M) (gK β')) (box ℓ) (fun _ => 1) * (2 * (M : ℝ) + 1) ≤
      (2 * (ℓ : ℝ) + 1) ^ 3 * ((2 * (P : ℝ) + 1) * X β (2 * (ℓ + P)) +
        (2 * (M : ℝ) + 1) * ((2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ))) := by
  have hN : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = (2 * (P : ℝ) + 1) * X β (2 * (ℓ + P)) +
      (2 * (M : ℝ) + 1) * ((2 * (ℓ : ℝ) + 1) ^ 3 * ax β (P - 2 * ℓ)) := ⟨_, rfl⟩
  rw [← hBd]
  have havg : ∀ z : Site, avgKer (segZ i M) (gK β') z =
      ((2 * (M : ℝ) + 1)⁻¹) ^ 2 * ∑ a ∈ Finset.Icc (-(M : ℤ)) M,
        ∑ a' ∈ Finset.Icc (-(M : ℤ)) M, gK β' (z + Pi.single i (a' - a)) := by
    intro z
    rw [avgKer, card_segZ, cast_two_mul_add_one, sum_segZ]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_segZ]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Pi.single_sub]
  have hsum : kerForm (avgKer (segZ i M) (gK β')) (box ℓ) (fun _ => 1) =
      ((2 * (M : ℝ) + 1)⁻¹) ^ 2 * ∑ x ∈ box ℓ, ∑ a ∈ Finset.Icc (-(M : ℤ)) M,
        ∑ a' ∈ Finset.Icc (-(M : ℤ)) M, ∑ y ∈ box ℓ,
          gK β' (y - x + Pi.single i (a' - a)) := by
    rw [kerForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ y ∈ box ℓ, (1 : ℝ) * 1 * avgKer (segZ i M) (gK β') (y - x) =
        ((2 * (M : ℝ) + 1)⁻¹) ^ 2 * ∑ a ∈ Finset.Icc (-(M : ℤ)) M,
          ∑ a' ∈ Finset.Icc (-(M : ℤ)) M,
            gK β' (y - x + Pi.single i (a' - a)) := fun y _ => by
      rw [one_mul, one_mul, havg]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have hbd : ∀ x ∈ box ℓ, ∀ a ∈ Finset.Icc (-(M : ℤ)) M,
      ∑ a' ∈ Finset.Icc (-(M : ℤ)) M, ∑ y ∈ box ℓ,
        gK β' (y - x + Pi.single i (a' - a)) ≤ Bd := fun x hx a _ => by
    rw [hBd]
    exact sum_line_le hβ' hle hS hA i hx a M P
  have h1 : ∑ x ∈ box ℓ, ∑ a ∈ Finset.Icc (-(M : ℤ)) M,
        ∑ a' ∈ Finset.Icc (-(M : ℤ)) M, ∑ y ∈ box ℓ,
          gK β' (y - x + Pi.single i (a' - a)) ≤
      (2 * (ℓ : ℝ) + 1) ^ 3 * ((2 * (M : ℝ) + 1) * Bd) := by
    have h6 := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun a ha => hbd x hx a ha
    rw [Finset.sum_const, Finset.sum_const, card_Icc_neg, nsmul_eq_mul, nsmul_eq_mul,
      card_box_cast, cast_two_mul_add_one] at h6
    exact h6
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((2 * (M : ℝ) + 1)⁻¹))
  have h3 := mul_le_mul_of_nonneg_right h2 hN.le
  have h5 : ((2 * (M : ℝ) + 1)⁻¹) ^ 2 * (2 * (M : ℝ) + 1) ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]
  rw [hsum]
  refine h3.trans_eq ?_
  calc ((2 * (M : ℝ) + 1)⁻¹) ^ 2 * ((2 * (ℓ : ℝ) + 1) ^ 3 * ((2 * (M : ℝ) + 1) * Bd)) *
        (2 * (M : ℝ) + 1)
      = ((2 * (M : ℝ) + 1)⁻¹) ^ 2 * (2 * (M : ℝ) + 1) ^ 2 * ((2 * (ℓ : ℝ) + 1) ^ 3 * Bd) := by
        ring
    _ = (2 * (ℓ : ℝ) + 1) ^ 3 * Bd := by rw [h5, one_mul]

/-- At the scale `R`, with segments of half-length `(K + 2)(K + 3)² K R`, the
averaged form on the indicator of the cube of radius `R` is at most
`20000 C R³ X_R / K`. -/
theorem kerForm_segment_scale_le {β β' C : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    (i : Fin 3) {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    kerForm (avgKer (segZ i ((K + 2) * (K + 3) ^ 2 * K * R)) (gK β')) (box R) (fun _ => 1) *
        (K : ℝ) ≤ 20000 * C * ((R : ℝ) ^ 3 * X β R) := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have hC1 : 1 ≤ C := one_le_sliding hβ hC
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hκ : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hXr : 0 < X β R := X_pos hβ R
  have hCX : 0 ≤ C * X β R := mul_nonneg hC0 hXr.le
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (K + 2) * (K + 3) ^ 2 * K * R := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = (K + 2) * R := ⟨_, rfl⟩
  rw [← hM]
  have hmain := kerForm_avgKer_segZ_le hβ' hle hS hA i R M P
  have hp : (P : ℝ) = ((K : ℝ) + 2) * R := by exact_mod_cast hP
  have hm : (M : ℝ) = ((K : ℝ) + 2) * ((K : ℝ) + 3) ^ 2 * K * R := by exact_mod_cast hM
  have hN : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hr3 : (2 * (R : ℝ) + 1) ^ 3 ≤ 27 * (R : ℝ) ^ 3 := by
    have h1 : 2 * (R : ℝ) + 1 ≤ 3 * R := by linarith
    calc (2 * (R : ℝ) + 1) ^ 3 ≤ (3 * (R : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = 27 * (R : ℝ) ^ 3 := by ring
  -- the sum over the larger cube
  have hXb : X β (2 * (R + P)) ≤ C * (2 * ((K : ℝ) + 3)) ^ 2 * X β R := by
    have h1 : 2 * (R + P) = 2 * (K + 3) * R := by rw [hP]; ring
    rw [h1]
    have h2 := X_mul_le_of_sliding hC hR (2 * (K + 3)) (by omega)
    have h3 : ((2 * (K + 3) : ℕ) : ℝ) = 2 * ((K : ℝ) + 3) := by norm_cast
    rw [h3] at h2
    exact h2
  -- the axial value
  have hax : ax β (P - 2 * R) * ((K : ℝ) * (R : ℝ)) ^ 3 ≤ 27 * (C * (K : ℝ) ^ 2 * X β R) := by
    have h1 : P - 2 * R = K * R := by rw [hP, Nat.add_mul, Nat.add_sub_cancel]
    rw [h1]
    have h2 := ax_mul_cube_le hβ hS hA (K * R)
    have h3 := X_mul_le_of_sliding hC hR K hK
    rw [Nat.cast_mul] at h2
    linarith
  have hA1 : (2 * (P : ℝ) + 1) * X β (2 * (R + P)) * K ≤
      6 * C * X β R * (2 * (M : ℝ) + 1) := by
    have h1 : 2 * (P : ℝ) + 1 ≤ 3 * P := by
      rw [hp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (sub_nonneg.mpr hr)]
    have hXb0 : 0 ≤ X β (2 * (R + P)) := (X_pos hβ _).le
    have h2 := mul_le_mul h1 hXb hXb0 (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hκ)
    calc (2 * (P : ℝ) + 1) * X β (2 * (R + P)) * K
        ≤ 3 * (P : ℝ) * (C * (2 * ((K : ℝ) + 3)) ^ 2 * X β R) * K := h3
      _ = 6 * C * X β R * (2 * (M : ℝ)) := by rw [hp, hm]; ring
      _ ≤ 6 * C * X β R * (2 * (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hB1 : (2 * (R : ℝ) + 1) ^ 3 * ax β (P - 2 * R) * K ≤ 729 * C * X β R := by
    have hax0 : 0 ≤ ax β (P - 2 * R) := ax_nonneg hβ _
    have hκ2 : (0 : ℝ) < (K : ℝ) ^ 2 := pow_pos (by linarith) 2
    have hκ3 : (0 : ℝ) ≤ (K : ℝ) * (K : ℝ) ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr3 hax0) hκ3
    refine le_of_mul_le_mul_right ?_ hκ2
    calc (2 * (R : ℝ) + 1) ^ 3 * ax β (P - 2 * R) * K * (K : ℝ) ^ 2
        = (2 * (R : ℝ) + 1) ^ 3 * ax β (P - 2 * R) * ((K : ℝ) * (K : ℝ) ^ 2) := by ring
      _ ≤ 27 * (R : ℝ) ^ 3 * ax β (P - 2 * R) * ((K : ℝ) * (K : ℝ) ^ 2) := h3
      _ = 27 * (ax β (P - 2 * R) * ((K : ℝ) * R) ^ 3) := by ring
      _ ≤ 27 * (27 * (C * (K : ℝ) ^ 2 * X β R)) := by linarith
      _ = 729 * C * X β R * (K : ℝ) ^ 2 := by ring
  have h27 : (0 : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 3 := by positivity
  have h735 : (0 : ℝ) ≤ 735 * (C * X β R) * (2 * (M : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) hCX) hN.le
  have h0 : 0 ≤ C * X β R * (R : ℝ) ^ 3 * (2 * (M : ℝ) + 1) :=
    mul_nonneg (mul_nonneg hCX (by positivity)) hN.le
  refine le_of_mul_le_mul_right ?_ hN
  calc kerForm (avgKer (segZ i M) (gK β')) (box R) (fun _ => 1) * (K : ℝ) * (2 * (M : ℝ) + 1)
      = kerForm (avgKer (segZ i M) (gK β')) (box R) (fun _ => 1) * (2 * (M : ℝ) + 1) * K := by
        ring
    _ ≤ (2 * (R : ℝ) + 1) ^ 3 * ((2 * (P : ℝ) + 1) * X β (2 * (R + P)) +
          (2 * (M : ℝ) + 1) * ((2 * (R : ℝ) + 1) ^ 3 * ax β (P - 2 * R))) * K :=
        mul_le_mul_of_nonneg_right hmain (zero_le_one.trans hκ)
    _ = (2 * (R : ℝ) + 1) ^ 3 * ((2 * (P : ℝ) + 1) * X β (2 * (R + P)) * K +
          (2 * (M : ℝ) + 1) * ((2 * (R : ℝ) + 1) ^ 3 * ax β (P - 2 * R) * K)) := by ring
    _ ≤ (2 * (R : ℝ) + 1) ^ 3 * (6 * C * X β R * (2 * (M : ℝ) + 1) +
          (2 * (M : ℝ) + 1) * (729 * C * X β R)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hA1 (mul_le_mul_of_nonneg_left hB1 hN.le)) h27
    _ = (2 * (R : ℝ) + 1) ^ 3 * (735 * (C * X β R) * (2 * (M : ℝ) + 1)) := by ring
    _ ≤ 27 * (R : ℝ) ^ 3 * (735 * (C * X β R) * (2 * (M : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hr3 h735
    _ ≤ 20000 * C * ((R : ℝ) ^ 3 * X β R) * (2 * (M : ℝ) + 1) := by nlinarith [h0]

/-! ### The form of the indicator of a cube -/

/-- The pair form of the indicator of the cube of radius `R` is at least
`R³ X_R / (9 C)`, by the sliding-scale bound. -/
theorem cube_mass_le {β C : ℝ} (hβ : 0 ≤ β)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    {R : ℕ} (hR : 2 ≤ R) :
    (R : ℝ) ^ 3 * X β R ≤ 9 * C * gCross β (box R) (fun _ => 1) (fun _ => 1) := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = R / 2 := ⟨_, rfl⟩
  have h1 : 1 ≤ h := by omega
  have h2 : 2 * h ≤ R := by omega
  have h3 : R ≤ 2 * h + 1 := by omega
  have hC1 : 1 ≤ C := one_le_sliding hβ hC
  have hXh : 0 < X β h := X_pos hβ h
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h1
  have hRh : (R : ℝ) ≤ 2 * (h : ℝ) + 1 := by exact_mod_cast h3
  -- each row from the smaller cube contains a full sum of radius `h`
  have hrow : ∀ a ∈ box h, X β h ≤ ∑ z ∈ box R, G β a z := by
    intro a ha
    calc X β h = ∑ w ∈ box h, G β a (a + w) :=
          Finset.sum_congr rfl fun w _ => by
            rw [G_eq_zero_sub β a (a + w), add_sub_cancel_left]
      _ = ∑ z ∈ (box h).map (Equiv.addLeft a).toEmbedding, G β a z :=
          (Finset.sum_map (box h) (Equiv.addLeft a).toEmbedding fun z => G β a z).symm
      _ ≤ ∑ z ∈ box R, G β a z := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_)
            fun z _ _ => G_nonneg hβ a z
          rw [Finset.mem_map] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          rw [mem_box] at ha hw ⊢
          intro j
          have h4 := abs_le.mp (ha j)
          have h5 := abs_le.mp (hw j)
          have h6 : (Equiv.addLeft a).toEmbedding w j = a j + w j := rfl
          rw [h6, abs_le]
          constructor <;> omega
  have hsum : (2 * (h : ℝ) + 1) ^ 3 * X β h ≤
      gCross β (box R) (fun _ => 1) (fun _ => 1) := by
    calc (2 * (h : ℝ) + 1) ^ 3 * X β h = ∑ _a ∈ box h, X β h := by
          rw [Finset.sum_const, nsmul_eq_mul, card_box_cast]
      _ ≤ ∑ a ∈ box h, ∑ z ∈ box R, G β a z := Finset.sum_le_sum hrow
      _ ≤ ∑ a ∈ box R, ∑ z ∈ box R, G β a z :=
          Finset.sum_le_sum_of_subset_of_nonneg (box_subset (by omega))
            fun a _ _ => Finset.sum_nonneg fun z _ => G_nonneg hβ a z
      _ = gCross β (box R) (fun _ => 1) (fun _ => 1) := by
          simp only [gCross, one_mul]
  have hslide : X β R ≤ 9 * C * X β h := by
    have h4 := hC h R h1 (by omega)
    have hh0 : (0 : ℝ) < (h : ℝ) ^ 2 := pow_pos (by linarith) 2
    have h5 : (R : ℝ) ≤ 3 * h := by linarith
    have h6 : (R : ℝ) ^ 2 ≤ 9 * (h : ℝ) ^ 2 := by
      have h7 := pow_le_pow_left₀ (Nat.cast_nonneg R) h5 2
      nlinarith [h7]
    refine le_of_mul_le_mul_right ?_ hh0
    calc X β R * (h : ℝ) ^ 2 ≤ C * X β h * (R : ℝ) ^ 2 := h4
      _ ≤ C * X β h * (9 * (h : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h6 (mul_nonneg (by linarith) hXh.le)
      _ = 9 * C * X β h * (h : ℝ) ^ 2 := by ring
  have hR3 : (R : ℝ) ^ 3 ≤ (2 * (h : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg R) hRh 3
  calc (R : ℝ) ^ 3 * X β R ≤ (2 * (h : ℝ) + 1) ^ 3 * (9 * C * X β h) :=
        mul_le_mul hR3 hslide (X_pos hβ R).le (by positivity)
    _ = 9 * C * ((2 * (h : ℝ) + 1) ^ 3 * X β h) := by ring
    _ ≤ 9 * C * gCross β (box R) (fun _ => 1) (fun _ => 1) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)

/-- The pair form on a finite set is left continuous in the coupling. -/
theorem tendsto_gCross_left {β : ℝ} (hβ : 0 < β) (U : Finset Site) (u w : Site → ℝ) :
    Tendsto (fun β' => gCross β' U u w) (𝓝[<] β) (𝓝 (gCross β U u w)) := by
  unfold gCross
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun z _ =>
    (tendsto_G_left hβ a z).const_mul (u a * w z)

/-! ### The lower bound -/

/-- **The lower bound for the transform of the pair function.** At a
critical coupling `β` with the published inputs there is `c > 0` such that,
for every `R ≥ 2` and every `β' < β` close enough to `β`,
`c X_R ≤ Ĝ_{β'}(θ) ∏ᵢ (1 + R² sin² (θᵢ/2))` for all `θ`. -/
theorem exists_transform_lower {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 2 ≤ R → ∀ᶠ β' in 𝓝[<] β, ∀ θ : Fin 3 → ℝ,
      c * X β R ≤ cosTr (gK β') θ * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i)) := by
  obtain ⟨C, hC⟩ := hSl
  have hβ0 : 0 < β := hcrit.1
  have hβ : 0 ≤ β := hβ0.le
  have hA : AxialRegular β := AxialRegular.of_transferMoments_below hβ0 hT
  have hC1 : 1 ≤ C := one_le_sliding hβ hC
  have hC2 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 4320000 * C ^ 2 ≤ K := ⟨⌈4320000 * C ^ 2⌉₊, Nat.le_ceil _⟩
  have hκ1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
  have hK1 : 1 ≤ K := by exact_mod_cast hκ1
  have hκ : (0 : ℝ) < (K : ℝ) := by linarith
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = (K + 2) * (K + 3) ^ 2 * K := ⟨_, rfl⟩
  have hm₀1 : (1 : ℝ) ≤ (m₀ : ℝ) := by
    have h1 : 0 < m₀ := by
      rw [hm₀]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) hK1
    exact_mod_cast h1
  have hm₀2 : (1 : ℝ) ≤ (m₀ : ℝ) ^ 2 := by nlinarith
  have hD : (0 : ℝ) < 972 * C * (8 * (m₀ : ℝ) ^ 2) ^ 3 :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos (by linarith) 3)
  refine ⟨(972 * C * (8 * (m₀ : ℝ) ^ 2) ^ 3)⁻¹, inv_pos.mpr hD, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := by omega
  have hr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hr3 : (0 : ℝ) < (R : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hXr : 0 < X β R := X_pos hβ R
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (R : ℝ) ^ 3 * X β R := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; exact mul_pos hr3 hXr
  have h18 : (0 : ℝ) < 18 * C := by linarith
  -- the form of the indicator near the critical coupling
  have hmassβ : W ≤ 9 * C * gCross β (box R) (fun _ => 1) (fun _ => 1) := by
    rw [hW]
    exact cube_mass_le hβ hC hR
  have hlt : W / (18 * C) < gCross β (box R) (fun _ => 1) (fun _ => 1) := by
    rw [div_lt_iff₀ h18]
    nlinarith
  have hev1 : ∀ᶠ β' in 𝓝[<] β,
      W / (18 * C) < gCross β' (box R) (fun _ => 1) (fun _ => 1) :=
    (tendsto_gCross_left hβ0 (box R) _ _).eventually_const_lt hlt
  have hev2 : ∀ᶠ β' in 𝓝[<] β, β' ∈ Set.Ioo 0 β := Ioo_mem_nhdsLT hβ0
  filter_upwards [hev1, hev2] with β' hmass hmem θ
  have hβ'0 : 0 ≤ β' := hmem.1.le
  have hβ'lt : β' < β := hmem.2
  have hs : Summable (gK β') := summable_gK_of_chi_lt_top hβ'0 (hcrit.2.1 β' hβ'0 hβ'lt)
  have hĜ : 0 ≤ cosTr (gK β') θ := cosTr_gK_nonneg hβ'0 hs θ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (K + 2) * (K + 3) ^ 2 * K * R := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : Fin 3 → ℝ,
      Pm = fun i => kerForm (avgKer (segZ i M) (gK β')) (box R) (fun _ => 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∏ i, (1 + 8 * (M : ℝ) ^ 2 * hsin (θ i)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Finset.prod_nonneg fun i _ =>
      add_nonneg zero_le_one (mul_nonneg (by positivity) (hsin_nonneg _))
  -- the comparison of forms on the indicator of the cube
  have hcard : ∑ x ∈ box R, ((fun _ : Site => (1 : ℝ)) x) ^ 2 = (2 * (R : ℝ) + 1) ^ 3 := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact card_box_cast R
  have hFS : gCross β' (box R) (fun _ => 1) (fun _ => 1) - 2 * (Pm 0 + Pm 1 + Pm 2) ≤
      E * cosTr (gK β') θ * (2 * (R : ℝ) + 1) ^ 3 := by
    have h := kerForm_sub_segments_le hs (gK_neg β') (cosTr_gK_nonneg hβ'0 hs)
      (cosTr_gK_compare hs (hT β' hβ'0 hβ'lt)) M θ (box R) (fun _ => 1)
    rw [kerForm_gK, Fin.sum_univ_three, hcard] at h
    rw [hPm, hE]
    exact h
  have hpl : ∀ i, Pm i * (K : ℝ) ≤ 20000 * C * W := fun i => by
    rw [hPm, hM, hW]
    exact kerForm_segment_scale_le hβ'0 hβ'lt.le hS hA hC i hK1 hR1
  have hsumK : (Pm 0 + Pm 1 + Pm 2) * (K : ℝ) ≤ 60000 * C * W := by
    linarith [hpl 0, hpl 1, hpl 2]
  have hP : 72 * C * (Pm 0 + Pm 1 + Pm 2) ≤ W := by
    refine le_of_mul_le_mul_right ?_ hκ
    have e1 := mul_le_mul_of_nonneg_left hsumK (by linarith : (0 : ℝ) ≤ 72 * C)
    have e2 := mul_le_mul_of_nonneg_right hK hW0.le
    nlinarith [e1, e2]
  have hT' : W < gCross β' (box R) (fun _ => 1) (fun _ => 1) * (18 * C) :=
    (div_lt_iff₀ h18).mp hmass
  have h36 := mul_le_mul_of_nonneg_left hFS (by linarith : (0 : ℝ) ≤ 36 * C)
  have h3 : W ≤ 36 * C * (E * cosTr (gK β') θ * (2 * (R : ℝ) + 1) ^ 3) := by
    nlinarith [h36, hT', hP]
  have hr27 : (2 * (R : ℝ) + 1) ^ 3 ≤ 27 * (R : ℝ) ^ 3 := by
    have h1 : 2 * (R : ℝ) + 1 ≤ 3 * R := by linarith
    calc (2 * (R : ℝ) + 1) ^ 3 ≤ (3 * (R : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = 27 * (R : ℝ) ^ 3 := by ring
  have hEĜ : 0 ≤ E * cosTr (gK β') θ := mul_nonneg hE0 hĜ
  have h4 : W ≤ 36 * C * (E * cosTr (gK β') θ * (27 * (R : ℝ) ^ 3)) :=
    h3.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr27 hEĜ) (by linarith))
  have h5 : X β R ≤ 972 * C * (E * cosTr (gK β') θ) := by
    refine le_of_mul_le_mul_right ?_ hr3
    rw [hW] at h4
    linarith
  -- the weight at the scale `R`
  have hMr : (M : ℝ) = (m₀ : ℝ) * R := by
    have h1 : M = m₀ * R := by rw [hM, hm₀]
    exact_mod_cast h1
  have hEle : E ≤ (8 * (m₀ : ℝ) ^ 2) ^ 3 * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i)) := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 1 + 8 * (M : ℝ) ^ 2 * hsin (θ i) ≤
        8 * (m₀ : ℝ) ^ 2 * (1 + (R : ℝ) ^ 2 * hsin (θ i)) := fun i _ => by
      rw [hMr]
      nlinarith [hm₀2, mul_nonneg (sq_nonneg (R : ℝ)) (hsin_nonneg (θ i))]
    rw [hE]
    calc ∏ i, (1 + 8 * (M : ℝ) ^ 2 * hsin (θ i))
        ≤ ∏ i : Fin 3, 8 * (m₀ : ℝ) ^ 2 * (1 + (R : ℝ) ^ 2 * hsin (θ i)) :=
          Finset.prod_le_prod₀ (fun i _ =>
            add_nonneg zero_le_one (mul_nonneg (by positivity) (hsin_nonneg _))) h1
      _ = (8 * (m₀ : ℝ) ^ 2) ^ 3 * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [inv_mul_le_iff₀ hD]
  calc X β R ≤ 972 * C * (E * cosTr (gK β') θ) := h5
    _ ≤ 972 * C * (((8 * (m₀ : ℝ) ^ 2) ^ 3 * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i))) *
          cosTr (gK β') θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEle hĜ) (by linarith)
    _ = 972 * C * (8 * (m₀ : ℝ) ^ 2) ^ 3 *
          (cosTr (gK β') θ * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i))) := by ring

end HigherVoa.Ising
