module

public import HigherVoa.Ising.PairMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth partition of unity on a grid and the interpolation of lattice functions

The proof of Lemma 6.2 of the manuscript turns a smoothed lattice predictor
into a smooth function of the continuum and extracts a limit by compactness.
Here the lattice function is interpolated on a grid of fixed mesh `1 / M`,

`gridInterp R M s u = ∑_j u(⌊R j / M⌋) ψ_j`,

with the bumps `ψ_j(x) = ∏_k τ(M x_k − j_k)` of a smooth partition of unity.
The interpolants lie in the span of finitely many fixed smooth functions, so
no compactness argument is needed, and they differ from `u` by at most its
oscillation over distances `R / M + 1`.

## Main definitions

* `Ising.bump1`: `τ(t) = s(1 + t) s(1 − t)` for the smooth step `s` of Mathlib.
* `Ising.gridBump M j`: the bump `ψ_j` at the grid point `j / M`.
* `Ising.gridSite R M j`: the site `⌊R j / M⌋`.
* `Ising.gridInterp R M s u`: the interpolant.

## Main statements

* `sum_bump1`, `sum_gridBump`: the bumps sum to one.
* `abs_gridInterp_sub_le`: the interpolant at a scaled site differs from `u`
  there by at most the oscillation of `u`.
* `gridInterp_ne_zero`, `abs_sub_sitePoint_gridSite_lt`: the interpolant
  vanishes away from the scaled support of `u`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace HigherVoa.Ising

/-! ### A smooth partition of unity on the integers -/

/-- `τ(t) = s(1 + t) s(1 - t)` for the smooth step `s`: a smooth function with
values in `[0, 1]` that vanishes for `|t| ≥ 1` and whose integer translates
sum to one. -/
def bump1 (t : ℝ) : ℝ := Real.smoothTransition (1 + t) * Real.smoothTransition (1 - t)

theorem bump1_nonneg (t : ℝ) : 0 ≤ bump1 t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bump1_eq_zero {t : ℝ} (h : 1 ≤ |t|) : bump1 t = 0 := by
  unfold bump1
  rcases le_abs.mp h with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 1 - t ≤ 0), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 1 + t ≤ 0), zero_mul]

theorem abs_lt_one_of_bump1_ne_zero {t : ℝ} (h : bump1 t ≠ 0) : |t| < 1 :=
  lt_of_not_ge fun hge => h (bump1_eq_zero hge)

theorem contDiff_bump1 : ContDiff ℝ ∞ bump1 :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem smoothTransition_add_one_sub (u : ℝ) :
    Real.smoothTransition u + Real.smoothTransition (1 - u) = 1 := by
  have h := Real.smoothTransition.pos_denom u
  unfold Real.smoothTransition
  have e : (1 : ℝ) - (1 - u) = u := by ring
  rw [e, add_comm (expNegInvGlue (1 - u)) (expNegInvGlue u), ← add_div, div_self h.ne']

theorem bump1_add_bump1 {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : bump1 u + bump1 (u - 1) = 1 := by
  unfold bump1
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + u),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 - (u - 1)), one_mul, mul_one]
  have e : (1 : ℝ) + (u - 1) = u := by ring
  rw [e, add_comm]
  exact smoothTransition_add_one_sub u

/-- **The integer translates of `τ` sum to one.** -/
theorem sum_bump1 {t : ℝ} {s : ℕ} (h1 : -(s : ℝ) ≤ t) (h2 : t < s) :
    ∑ l ∈ Finset.Icc (-(s : ℤ)) s, bump1 (t - l) = 1 := by
  have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hfl2 : t < ⌊t⌋ + 1 := Int.lt_floor_add_one t
  have hlo : -(s : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have hhi : ⌊t⌋ + 1 ≤ (s : ℤ) := by
    have h3 : ⌊t⌋ < (s : ℤ) := Int.floor_lt.mpr (by exact_mod_cast h2)
    omega
  have hsub : ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ) ⊆ Finset.Icc (-(s : ℤ)) s := by
    intro l hl
    rw [Finset.mem_insert, Finset.mem_singleton] at hl
    rw [Finset.mem_Icc]
    rcases hl with rfl | rfl <;> constructor <;> omega
  have hrest : ∀ l ∈ Finset.Icc (-(s : ℤ)) s, l ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ) →
      bump1 (t - l) = 0 := by
    intro l _ hl
    rw [Finset.mem_insert, Finset.mem_singleton] at hl
    push Not at hl
    obtain ⟨hl1, hl2⟩ := hl
    refine bump1_eq_zero ?_
    rcases lt_or_gt_of_ne hl1 with h | h
    · have h3 : l + 1 ≤ ⌊t⌋ := by omega
      have h4 : (l : ℝ) + 1 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast h3
      rw [le_abs]
      left
      linarith
    · have h3 : ⌊t⌋ + 2 ≤ l := by omega
      have h4 : (⌊t⌋ : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast h3
      rw [le_abs]
      right
      linarith
  rw [← Finset.sum_subset hsub hrest, Finset.sum_pair (by omega : ⌊t⌋ ≠ ⌊t⌋ + 1)]
  have e : t - ((⌊t⌋ + 1 : ℤ) : ℝ) = t - (⌊t⌋ : ℝ) - 1 := by
    push_cast
    ring
  rw [e]
  exact bump1_add_bump1 (by linarith) (by linarith)

/-! ### The partition of unity on the grid -/

/-- The bump at the grid point `j / M`. -/
def gridBump (M : ℕ) (j : Site) (x : Space) : ℝ := ∏ k, bump1 ((M : ℝ) * x k - j k)

theorem gridBump_nonneg (M : ℕ) (j : Site) (x : Space) : 0 ≤ gridBump M j x :=
  Finset.prod_nonneg fun _ _ => bump1_nonneg _

theorem contDiff_gridBump (M : ℕ) (j : Site) : ContDiff ℝ ∞ (gridBump M j) := by
  unfold gridBump
  exact contDiff_prod fun k _ => contDiff_bump1.comp
    ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k)).sub contDiff_const)

theorem gridBump_ne_zero {M : ℕ} {j : Site} {x : Space} (h : gridBump M j x ≠ 0) (k : Fin 3) :
    |(M : ℝ) * x k - j k| < 1 :=
  abs_lt_one_of_bump1_ne_zero fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ k) h0)

/-- **The bumps sum to one** at the points of the cube covered by the
grid. -/
theorem sum_gridBump {M s : ℕ} {x : Space}
    (hx : ∀ k, -(s : ℝ) ≤ (M : ℝ) * x k ∧ (M : ℝ) * x k < s) :
    ∑ j ∈ box s, gridBump M j x = 1 := by
  unfold gridBump box
  rw [← Finset.prod_univ_sum (fun _ : Fin 3 => Finset.Icc (-(s : ℤ)) s)
    (fun k l => bump1 ((M : ℝ) * x k - l))]
  exact Finset.prod_eq_one fun k _ => sum_bump1 (hx k).1 (hx k).2

/-- A bump of the grid of the cube of radius `s` vanishes outside the cube
of radius `L` when `s + 1 ≤ L M`. -/
theorem suppIn_gridBump {M s L : ℕ} (hM : 0 < M) {j : Site} (hj : j ∈ box s)
    (hL : (s : ℝ) + 1 ≤ (L : ℝ) * M) : SuppIn L (gridBump M j) := fun x hx k => by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 := abs_lt.mp (gridBump_ne_zero hx k)
  have h2 := abs_le.mp (mem_box.mp hj k)
  have h3 : -(s : ℝ) ≤ ((j k : ℤ) : ℝ) := by exact_mod_cast h2.1
  have h4 : ((j k : ℤ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast h2.2
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ hMr
    linarith [h1.1]
  · refine le_of_mul_le_mul_left ?_ hMr
    linarith [h1.2]

/-! ### The interpolation of a lattice function -/

/-- The site `⌊R j / M⌋` of the fine lattice next to the grid point `j / M`. -/
def gridSite (R M : ℕ) (j : Site) : Site := fun k => ⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋

/-- The interpolation of the lattice function `u` on the grid of mesh
`1 / M` in the cube of radius `s / M`. -/
def gridInterp (R M s : ℕ) (u : Site → ℝ) (x : Space) : ℝ :=
  ∑ j ∈ box s, u (gridSite R M j) * gridBump M j x

theorem contDiff_gridInterp (R M s : ℕ) (u : Site → ℝ) :
    ContDiff ℝ ∞ (gridInterp R M s u) := by
  unfold gridInterp
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_gridBump M j)

theorem gridInterp_ne_zero {R M s : ℕ} {u : Site → ℝ} {x : Space}
    (h : gridInterp R M s u x ≠ 0) :
    ∃ j ∈ box s, u (gridSite R M j) ≠ 0 ∧ gridBump M j x ≠ 0 := by
  by_contra hne
  push Not at hne
  refine h (Finset.sum_eq_zero fun j hj => ?_)
  by_cases hu : u (gridSite R M j) = 0
  · rw [hu, zero_mul]
  · rw [hne j hj hu, mul_zero]

/-- A scaled site in the support of a bump is within `R / M + 1` of the site
of the grid point. -/
theorem abs_sub_gridSite_lt {R M : ℕ} (hM : 0 < M) (hR : 0 < R) {j i : Site} {k : Fin 3}
    (h : |(M : ℝ) * ((i k : ℝ) / R) - j k| < 1) :
    |((i k - gridSite R M j k : ℤ) : ℝ)| < (R : ℝ) / M + 1 := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hM1 : (M : ℝ)⁻¹ * M = 1 := inv_mul_cancel₀ hMr.ne'
  have hR1 : (R : ℝ)⁻¹ * R = 1 := inv_mul_cancel₀ hRr.ne'
  have e : (i k : ℝ) - (R : ℝ) * (j k : ℝ) / M =
      (R : ℝ) / M * ((M : ℝ) * ((i k : ℝ) / R) - j k) := by
    linear_combination (-(i k : ℝ)) * hM1 + (-(i k : ℝ) * ((M : ℝ)⁻¹ * M)) * hR1
  have h1 : |(i k : ℝ) - (R : ℝ) * (j k : ℝ) / M| < (R : ℝ) / M := by
    rw [e, abs_mul, abs_of_pos (div_pos hRr hMr)]
    calc (R : ℝ) / M * |(M : ℝ) * ((i k : ℝ) / R) - j k| < (R : ℝ) / M * 1 :=
          mul_lt_mul_of_pos_left h (div_pos hRr hMr)
      _ = (R : ℝ) / M := mul_one _
  have h2 : ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ) ≤ (R : ℝ) * (j k : ℝ) / M :=
    Int.floor_le _
  have h3 : (R : ℝ) * (j k : ℝ) / M < (⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) + 1 :=
    Int.lt_floor_add_one _
  have h4 := abs_lt.mp h1
  have e2 : ((i k - gridSite R M j k : ℤ) : ℝ) =
      (i k : ℝ) - ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ) := Int.cast_sub _ _
  rw [e2, abs_lt]
  constructor <;> linarith [h4.1, h4.2]

/-- **The interpolant is near the lattice function.** If `u` changes by at
most `osc` between sites at distance at most `d ≥ R / M + 1`, then at a scaled
site covered by the grid the interpolant differs from `u` by at most `osc`. -/
theorem abs_gridInterp_sub_le {R M s : ℕ} (hM : 0 < M) (hR : 0 < R) {u : Site → ℝ} {osc : ℝ}
    {d : ℕ} (hd : (R : ℝ) / M + 1 ≤ d)
    (hu : ∀ x y : Site, (∀ k, |x k - y k| ≤ (d : ℤ)) → |u x - u y| ≤ osc) {i : Site}
    (hi : ∀ k, -(s : ℝ) ≤ (M : ℝ) * ((i k : ℝ) / R) ∧ (M : ℝ) * ((i k : ℝ) / R) < s) :
    |gridInterp R M s u (sitePoint R i) - u i| ≤ osc := by
  have hsum : ∑ j ∈ box s, gridBump M j (sitePoint R i) = 1 := sum_gridBump hi
  have e : gridInterp R M s u (sitePoint R i) - u i =
      ∑ j ∈ box s, (u (gridSite R M j) - u i) * gridBump M j (sitePoint R i) := by
    unfold gridInterp
    simp only [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
  rw [e]
  have hterm : ∀ j ∈ box s, |(u (gridSite R M j) - u i) * gridBump M j (sitePoint R i)| ≤
      osc * gridBump M j (sitePoint R i) := by
    intro j _
    rw [abs_mul, abs_of_nonneg (gridBump_nonneg M j _)]
    by_cases h0 : gridBump M j (sitePoint R i) = 0
    · rw [h0, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right (hu _ _ fun k => ?_) (gridBump_nonneg M j _)
      have h1 := abs_sub_gridSite_lt hM hR (gridBump_ne_zero h0 k)
      have h2 : |((i k - gridSite R M j k : ℤ) : ℝ)| < (d : ℝ) := lt_of_lt_of_le h1 hd
      have h3 : |i k - gridSite R M j k| < (d : ℤ) := by exact_mod_cast h2
      rw [abs_sub_comm]
      exact h3.le
  calc |∑ j ∈ box s, (u (gridSite R M j) - u i) * gridBump M j (sitePoint R i)|
      ≤ ∑ j ∈ box s, |(u (gridSite R M j) - u i) * gridBump M j (sitePoint R i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ box s, osc * gridBump M j (sitePoint R i) := Finset.sum_le_sum hterm
    _ = osc := by rw [← Finset.mul_sum, hsum, mul_one]

/-- A point in the support of a bump is within `1 / M + 1 / R` of the scaled
site of the grid point. -/
theorem abs_sub_sitePoint_gridSite_lt {R M : ℕ} (hM : 0 < M) (hR : 0 < R) {j : Site} {x : Space}
    (h : gridBump M j x ≠ 0) (k : Fin 3) :
    |x k - sitePoint R (gridSite R M j) k| < (M : ℝ)⁻¹ + (R : ℝ)⁻¹ := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hM1 : (M : ℝ)⁻¹ * M = 1 := inv_mul_cancel₀ hMr.ne'
  have hR1 : (R : ℝ)⁻¹ * R = 1 := inv_mul_cancel₀ hRr.ne'
  have h1 := gridBump_ne_zero h k
  have ea : x k - (j k : ℝ) / M = (M : ℝ)⁻¹ * ((M : ℝ) * x k - j k) := by
    linear_combination (-(x k)) * hM1
  have ha : |x k - (j k : ℝ) / M| < (M : ℝ)⁻¹ := by
    rw [ea, abs_mul, abs_of_pos (inv_pos.mpr hMr)]
    calc (M : ℝ)⁻¹ * |(M : ℝ) * x k - j k| < (M : ℝ)⁻¹ * 1 :=
          mul_lt_mul_of_pos_left h1 (inv_pos.mpr hMr)
      _ = (M : ℝ)⁻¹ := mul_one _
  have h2 : ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ) ≤ (R : ℝ) * (j k : ℝ) / M :=
    Int.floor_le _
  have h3 : (R : ℝ) * (j k : ℝ) / M < (⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) + 1 :=
    Int.lt_floor_add_one _
  have eb : (j k : ℝ) / M - ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ) / R =
      (R : ℝ)⁻¹ * ((R : ℝ) * (j k : ℝ) / M - ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ)) := by
    linear_combination (-((j k : ℝ) * (M : ℝ)⁻¹)) * hR1
  have hb : |(j k : ℝ) / M - ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ) / R| ≤ (R : ℝ)⁻¹ := by
    rw [eb, abs_mul, abs_of_pos (inv_pos.mpr hRr), abs_of_nonneg (sub_nonneg.mpr h2)]
    calc (R : ℝ)⁻¹ * ((R : ℝ) * (j k : ℝ) / M - ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ))
        ≤ (R : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hRr).le
      _ = (R : ℝ)⁻¹ := mul_one _
  have es : x k - sitePoint R (gridSite R M j) k = (x k - (j k : ℝ) / M) +
      ((j k : ℝ) / M - ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ) / R) := by
    show x k - ((⌊(R : ℝ) * (j k : ℝ) / (M : ℝ)⌋ : ℤ) : ℝ) / R = _
    ring
  rw [es]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

end HigherVoa.Ising
