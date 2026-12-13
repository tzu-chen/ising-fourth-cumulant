module

public import HigherVoa.Ising.Density
public import HigherVoa.Ising.VagueCompact

/-!
# Existence of the limiting pair measure

Lemma 5.1 of the manuscript says that along a subsequence of radii `R = 2^j`
that satisfy (20) the measures

`μ_R = X_R⁻¹ ∑_x G(0, x) δ_{x / R}`

converge vaguely to a measure `α δ₀ + k(x) dx` with `k` locally integrable
and positive almost everywhere. This file proves that part of the lemma:
every sequence of such radii with `j → ∞` has a subsequence with
`PairLimit` (`exists_pairLimit`). The hypotheses are the spatial comparison,
the regularity of the axial pair function and the sliding bound.

The proof is that of the text.

* The masses of `μ_R` on cubes are bounded, by the sliding bound
  (`isVagueBounded_pairAvg`). So a subsequence converges to a regular
  measure `ν` (`IsVagueBounded.exists_measure_tendsto`).
* Outside the cube of radius `ρ` the pair function is at most
  `a_{⌊ρ R⌋} ≤ C X_R / (ρ R)³`, by the upper spatial comparison, the last
  bound of (16) and the sliding bound. So `∫ f dμ_R` is at most a constant
  times the Riemann sum of `f` when `f ≥ 0` vanishes on that cube
  (`pairAvg_le_riemann`).
* In the cube of radius `r` the pair function is at least `c X_R / R³`, by
  the lower spatial comparison and the floor (17) on a scale radius
  (`floor_scale`). So `∫ f dμ_R` is at least a constant times the Riemann sum
  of `f` when `f ≥ 0` vanishes outside that cube (`riemann_le_pairAvg`).
* The Riemann sums converge to the integral (`tendsto_riemann`), so the two
  bounds pass to `ν`, and `exists_density_of_bounds` gives `α` and `k`.

The upper bound has the constant `216 C ⌈ρ⌉² / ρ³` with `C` the constant of
the sliding bound; it is the source of the bounds on `k` on annuli and at
infinity in Lemma 5.1, which `PairLimit` does not record.

## Main statements

* `isVagueBounded_pairAvg`: the functionals `∫ · dμ_R` are additive,
  homogeneous, positive and bounded on cubes.
* `tendsto_riemann`: Riemann sums over the lattices of mesh `1 / R`
  converge.
* `pairAvg_le_riemann`, `riemann_le_pairAvg`: the two bounds.
* `exists_pairLimit`: **the limiting pair measure exists along a
  subsequence**.
* `exists_pairLimit_of_not_pointwiseOn`: the sequence of the argument by
  contradiction, with small block sums and a limiting pair measure.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace HigherVoa.Ising

/-! ### The functional `∫ · dμ_R` -/

theorem pairAvg_add (β : ℝ) {R : ℕ} (hR : 0 < R) {f g : Space → ℝ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) :
    pairAvg β R (fun x => f x + g x) = pairAvg β R f + pairAvg β R g := by
  obtain ⟨Lf, hLf⟩ := exists_suppIn hf
  obtain ⟨Lg, hLg⟩ := exists_suppIn hg
  have hf' : SuppIn ((max Lf Lg : ℕ) : ℝ) f := hLf.mono (Nat.cast_le.mpr (le_max_left Lf Lg))
  have hg' : SuppIn ((max Lf Lg : ℕ) : ℝ) g := hLg.mono (Nat.cast_le.mpr (le_max_right Lf Lg))
  rw [pairAvg_eq_sum β (hf'.add hg') hR, pairAvg_eq_sum β hf' hR, pairAvg_eq_sum β hg' hR,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  show G β 0 x * (f (sitePoint R x) + g (sitePoint R x)) =
    G β 0 x * f (sitePoint R x) + G β 0 x * g (sitePoint R x)
  rw [mul_add]

theorem pairAvg_const_mul (β : ℝ) {R : ℕ} (hR : 0 < R) (c : ℝ) {f : Space → ℝ}
    (hf : HasCompactSupport f) : pairAvg β R (fun x => c * f x) = c * pairAvg β R f := by
  obtain ⟨L, hL⟩ := exists_suppIn hf
  have hL' : SuppIn L fun x => c * f x := fun x hx => hL x (right_ne_zero_of_mul hx)
  have e : ∑ x ∈ box (L * R), G β 0 x * scaled (fun x => c * f x) R x =
      c * ∑ x ∈ box (L * R), G β 0 x * scaled f R x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show G β 0 x * (c * f (sitePoint R x)) = c * (G β 0 x * f (sitePoint R x))
    ring
  rw [pairAvg_eq_sum β hL' hR, pairAvg_eq_sum β hL hR, e]
  ring

theorem pairAvg_nonneg {β : ℝ} (hβ : 0 ≤ β) (R : ℕ) {f : Space → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ pairAvg β R f := by
  unfold pairAvg
  exact mul_nonneg (inv_nonneg.mpr (X_pos hβ R).le)
    (tsum_nonneg fun x => mul_nonneg (G_nonneg hβ 0 x) (hf (sitePoint R x)))

/-- `|∫ f dμ_R| ≤ sup |f| · X_{L R} / X_R` for `f` supported in the cube of
radius `L`. -/
theorem abs_pairAvg_le {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} {f : Space → ℝ} (hL : SuppIn L f) {R : ℕ}
    (hR : 0 < R) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |pairAvg β R f| ≤ (X β R)⁻¹ * (X β (L * R) * M) := by
  have hX := X_pos hβ R
  rw [pairAvg_eq_sum β hL hR, abs_mul, abs_of_pos (inv_pos.mpr hX)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hX).le
  calc |∑ x ∈ box (L * R), G β 0 x * scaled f R x|
      ≤ ∑ x ∈ box (L * R), |G β 0 x * scaled f R x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ box (L * R), G β 0 x * M := Finset.sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (G_nonneg hβ 0 x)]
        exact mul_le_mul_of_nonneg_left (hM (sitePoint R x)) (G_nonneg hβ 0 x)
    _ = X β (L * R) * M := by rw [X, Finset.sum_mul]

/-- The sliding bound at a multiple of the radius: `X_{m R} ≤ C m² X_R`. -/
theorem X_mul_le {β : ℝ} {C : ℝ}
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2) {m R : ℕ}
    (hm : 1 ≤ m) (hR : 1 ≤ R) : X β (m * R) ≤ C * (m : ℝ) ^ 2 * X β R := by
  have h := hC R (m * R) hR (Nat.le_mul_of_pos_left R hm)
  have hR2 : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hR) 2
  refine le_of_mul_le_mul_right ?_ hR2
  calc X β (m * R) * (R : ℝ) ^ 2 ≤ C * X β R * ((m * R : ℕ) : ℝ) ^ 2 := h
    _ = C * (m : ℝ) ^ 2 * X β R * (R : ℝ) ^ 2 := by
        rw [Nat.cast_mul]
        ring

/-- **Bounded masses.** With the sliding bound, the functionals `∫ · dμ_R`
along any radii are additive, homogeneous, positive and bounded on each cube
by a constant times the supremum. -/
theorem isVagueBounded_pairAvg {β : ℝ} (hβ : 0 ≤ β) (hSl : SlidingBound β) {R : ℕ → ℕ}
    (hR : ∀ n, 0 < R n) : IsVagueBounded fun n => pairAvg β (R n) where
  add := fun n f g _ hf _ hg => pairAvg_add β (hR n) hf hg
  smul := fun n c f _ hf => pairAvg_const_mul β (hR n) c hf
  nonneg := fun n f _ _ hf0 => pairAvg_nonneg hβ (R n) hf0
  bound := fun L => by
    obtain ⟨C, hC⟩ := hSl
    refine ⟨C * ((L : ℝ) + 1) ^ 2, fun n f M _ hL hM => ?_⟩
    have hX := X_pos hβ (R n)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have h1 := abs_pairAvg_le hβ hL (hR n) hM
    have h2 : X β (L * R n) ≤ X β ((L + 1) * R n) :=
      X_mono hβ (Nat.mul_le_mul_right _ (Nat.le_succ L))
    have h3 : X β ((L + 1) * R n) ≤ C * ((L : ℝ) + 1) ^ 2 * X β (R n) := by
      have h := X_mul_le hC (m := L + 1) (Nat.succ_pos L) (hR n)
      rwa [Nat.cast_add, Nat.cast_one] at h
    calc |pairAvg β (R n) f| ≤ (X β (R n))⁻¹ * (X β (L * R n) * M) := h1
      _ ≤ (X β (R n))⁻¹ * (C * ((L : ℝ) + 1) ^ 2 * X β (R n) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h2.trans h3) hM0)
            (inv_pos.mpr hX).le
      _ = (X β (R n))⁻¹ * X β (R n) * (C * ((L : ℝ) + 1) ^ 2 * M) := by ring
      _ = C * ((L : ℝ) + 1) ^ 2 * M := by rw [inv_mul_cancel₀ hX.ne', one_mul]

/-! ### Riemann sums along a sequence of radii -/

/-- **Riemann sums converge.** For a continuous function that vanishes
outside a cube, the Riemann sums over the lattices of mesh `1 / R n` converge
to the integral when `R n → ∞`. -/
theorem tendsto_riemann {F : Space → ℝ} (hF : Continuous F) {L : ℕ} (hL : SuppIn L F)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => (R n : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R n), F (sitePoint (R n) a)) atTop
      (𝓝 (∫ x, F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * (L : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (2 * c) := ⟨_, rfl⟩
  have h2c : 0 < 2 * c := by linarith
  have hδpos : 0 < δ := by
    rw [hδ]
    exact div_pos hε h2c
  have e : δ * (2 * c) = ε := by
    rw [hδ]
    exact div_mul_cancel₀ ε h2c.ne'
  obtain ⟨R₀, hR₀⟩ := exists_modulus hF hL.hasCompactSupport hδpos
  filter_upwards [hR.eventually_ge_atTop (max R₀ 1)] with n hn
  have hRn : 0 < R n := lt_of_lt_of_le Nat.one_pos ((le_max_right R₀ 1).trans hn)
  have h := abs_riemann_sub_integral_le hF hRn hL (hR₀ (R n) ((le_max_left R₀ 1).trans hn))
  rw [← hc] at h
  have hcδ : 0 < c * δ := mul_pos hcpos hδpos
  rw [Real.dist_eq]
  linarith

/-! ### The bound above, away from the origin -/

/-- **The bound above.** With the upper spatial comparison, the last bound
of (16) and the sliding bound with constant `C`: if `f ≥ 0` vanishes on the
cube of radius `ρ` and `ρ R ≥ 2`, then `∫ f dμ_R` is at most
`216 C ⌈ρ⌉² / ρ³` times the Riemann sum of `f` on the lattice of mesh
`1 / R`. -/
theorem pairAvg_le_riemann {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {C : ℝ} (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    {ρ : ℝ} (hρ : 0 < ρ) {R : ℕ} (hR : 2 ≤ ρ * R) {L : ℕ} {f : Space → ℝ} (hL : SuppIn L f)
    (hf0 : ∀ x, 0 ≤ f x) (hfρ : ∀ x, ‖x‖ ≤ ρ → f x = 0) :
    pairAvg β R f ≤ 216 * C * (⌈ρ⌉₊ : ℝ) ^ 2 / ρ ^ 3 *
      ((R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), f (sitePoint R a)) := by
  have hRpos : 0 < R := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, Nat.cast_zero, mul_zero] at hR
    linarith
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hRpos
  have hX := X_pos hβ R
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈ρ⌉₊ := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊ρ * (R : ℝ)⌋₊ := ⟨_, rfl⟩
  have hρR : 0 ≤ ρ * R := mul_nonneg hρ.le hRr.le
  have hs_le : (s : ℝ) ≤ ρ * R := by
    rw [hs]
    exact Nat.floor_le hρR
  have hs_gt : ρ * R < (s : ℝ) + 1 := by
    rw [hs]
    exact Nat.lt_floor_add_one _
  have hs_half : ρ * R / 2 ≤ s := by linarith
  have hm1 : 1 ≤ m := by
    rw [hm]
    exact Nat.ceil_pos.mpr hρ
  have hρm : ρ ≤ m := by
    rw [hm]
    exact Nat.le_ceil ρ
  -- outside the cube of radius `ρ R` the pair function is at most `a_s`
  have hterm : ∀ x ∈ box (L * R), G β 0 x * scaled f R x ≤ ax β s * scaled f R x := by
    intro x _
    by_cases h0 : scaled f R x = 0
    · rw [h0, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right (G_le_ax hS hA ?_) (hf0 (sitePoint R x))
      by_contra hlt
      have hlt' : nrm x < s := not_le.mp hlt
      have hnorm : ‖sitePoint (R : ℝ) x‖ ≤ ρ := by
        refine (pi_norm_le_iff_of_nonneg hρ.le).mpr fun i => ?_
        have h1 : ((x i).natAbs : ℝ) ≤ nrm x := Nat.cast_le.mpr (le_nrm x i)
        have h2 : (nrm x : ℝ) ≤ s := Nat.cast_le.mpr hlt'.le
        rw [Nat.cast_natAbs, Int.cast_abs] at h1
        show ‖(x i : ℝ) / R‖ ≤ ρ
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hRr, div_le_iff₀ hRr]
        linarith
      exact h0 (hfρ (sitePoint R x) hnorm)
  have hsumle : ∑ x ∈ box (L * R), G β 0 x * scaled f R x ≤
      ax β s * ∑ x ∈ box (L * R), scaled f R x :=
    (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
  -- `a_s ≤ 216 C m² X_R / (ρ R)³`
  have hT : (0 : ℝ) < (ρ * R / 2) ^ 3 := pow_pos (div_pos (mul_pos hρ hRr) (by norm_num)) 3
  have hax : ax β s * (ρ * R / 2) ^ 3 ≤ 27 * (C * (m : ℝ) ^ 2 * X β R) := by
    have h1 := ax_mul_cube_le hβ hS hA s
    have hsm : s ≤ m * R := by
      have h : (s : ℝ) ≤ ((m * R : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        exact hs_le.trans (mul_le_mul_of_nonneg_right hρm hRr.le)
      exact Nat.cast_le.mp h
    have h2 : X β s ≤ X β (m * R) := X_mono hβ hsm
    have h3 := X_mul_le hC hm1 hRpos
    have h4 : ax β s * (ρ * R / 2) ^ 3 ≤ ax β s * (s : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hρR (by norm_num)) hs_half 3) (ax_nonneg hβ s)
    linarith
  have hA2 : (X β R)⁻¹ * ax β s ≤ 216 * C * (m : ℝ) ^ 2 / ρ ^ 3 * (R : ℝ)⁻¹ ^ 3 := by
    have e : X β R * (216 * C * (m : ℝ) ^ 2 / ρ ^ 3 * (R : ℝ)⁻¹ ^ 3) * (ρ * R / 2) ^ 3 =
        27 * (C * (m : ℝ) ^ 2 * X β R) := by
      have e1 : X β R * (216 * C * (m : ℝ) ^ 2 / ρ ^ 3 * (R : ℝ)⁻¹ ^ 3) * (ρ * R / 2) ^ 3 =
          27 * (C * (m : ℝ) ^ 2 * X β R) * ((ρ⁻¹ * ρ) ^ 3 * ((R : ℝ)⁻¹ * R) ^ 3) := by ring
      rw [e1, inv_mul_cancel₀ hρ.ne', inv_mul_cancel₀ hRr.ne']
      ring
    refine (inv_mul_le_iff₀ hX).mpr (le_of_mul_le_mul_right ?_ hT)
    rw [e]
    exact hax
  have hsum0 : 0 ≤ ∑ x ∈ box (L * R), scaled f R x :=
    Finset.sum_nonneg fun x _ => hf0 (sitePoint R x)
  calc pairAvg β R f = (X β R)⁻¹ * ∑ x ∈ box (L * R), G β 0 x * scaled f R x :=
        pairAvg_eq_sum β hL hRpos
    _ ≤ (X β R)⁻¹ * (ax β s * ∑ x ∈ box (L * R), scaled f R x) :=
        mul_le_mul_of_nonneg_left hsumle (inv_pos.mpr hX).le
    _ = (X β R)⁻¹ * ax β s * ∑ x ∈ box (L * R), scaled f R x := (mul_assoc _ _ _).symm
    _ ≤ 216 * C * (m : ℝ) ^ 2 / ρ ^ 3 * (R : ℝ)⁻¹ ^ 3 * ∑ x ∈ box (L * R), scaled f R x :=
        mul_le_mul_of_nonneg_right hA2 hsum0
    _ = 216 * C * (m : ℝ) ^ 2 / ρ ^ 3 *
          ((R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), f (sitePoint R a)) := mul_assoc _ _ _

/-! ### The bound below, on cubes -/

/-- **The bound below.** With the lower spatial comparison and the floor
(17) at a scale radius `R = 2^j`, `j ≥ 1`: if `f ≥ 0` vanishes outside the
cube of radius `r` and `k ≥ 6 r`, then `∫ f dμ_R` is at least
`(1/729)^{k+1} / 216^k` times the Riemann sum of `f` on the lattice of mesh
`1 / R`. -/
theorem riemann_le_pairAvg {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hj : 1 ≤ j) (hsc : IsScale β j) {R : ℕ} (hRj : R = 2 ^ j) {r : ℝ} {k : ℕ}
    (hk : 6 * r ≤ k) {L : ℕ} {f : Space → ℝ} (hL : SuppIn L f) (hf0 : ∀ x, 0 ≤ f x)
    (hfr : ∀ x, r ≤ ‖x‖ → f x = 0) :
    (1 / 729) ^ (k + 1) / 216 ^ k *
        ((R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), f (sitePoint R a)) ≤ pairAvg β R f := by
  have hRpos : 0 < R := by
    rw [hRj]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hRpos
  have hX := X_pos hβ R
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 / 729) ^ (k + 1) / 216 ^ k := ⟨_, rfl⟩
  rw [← hc]
  have hR3 : (R : ℝ) ^ 3 = 8 ^ j := by
    rw [hRj]
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hR2 : (R : ℝ) = 2 * 2 ^ (j - 1) := by
    rw [hRj]
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hp : (0 : ℝ) < 2 ^ (j - 1) := by positivity
  -- in the cube of radius `r R` the pair function is at least `c X_R / R³`
  have hterm : ∀ x ∈ box (L * R),
      c * (X β R * (R : ℝ)⁻¹ ^ 3) * scaled f R x ≤ G β 0 x * scaled f R x := by
    intro x _
    by_cases h0 : scaled f R x = 0
    · rw [h0, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (hf0 (sitePoint R x))
      have hlt : ‖sitePoint (R : ℝ) x‖ < r := by
        by_contra hge
        exact h0 (hfr (sitePoint R x) (not_lt.mp hge))
      have hcoord : ∀ i, |(x i : ℝ)| < r * R := fun i => by
        have h1 : ‖(x i : ℝ) / R‖ < r := (norm_le_pi_norm (sitePoint (R : ℝ) x) i).trans_lt hlt
        rwa [Real.norm_eq_abs, abs_div, abs_of_pos hRr, div_lt_iff₀ hRr] at h1
      have hsum : (norm1 x : ℝ) = |(x 0 : ℝ)| + |(x 1 : ℝ)| + |(x 2 : ℝ)| := by
        simp only [norm1, Fin.sum_univ_three, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
      have hn1 : norm1 x ≤ (k + 2) * 2 ^ (j - 1) := by
        have h : (norm1 x : ℝ) ≤ (((k + 2) * 2 ^ (j - 1) : ℕ) : ℝ) := by
          rw [hsum]
          push_cast
          have h0' := hcoord 0
          have h1' := hcoord 1
          have h2' := hcoord 2
          have h3 : 6 * r * 2 ^ (j - 1) ≤ k * 2 ^ (j - 1) := mul_le_mul_of_nonneg_right hk hp.le
          rw [hR2] at h0' h1' h2'
          nlinarith
        exact Nat.cast_le.mp h
      have hfl := floor_scale hβ hS hA hj hsc k hn1
      rw [← hc] at hfl
      have e : c * (X β R * (R : ℝ)⁻¹ ^ 3) = c * (X β (2 ^ j) / 8 ^ j) := by
        rw [inv_pow, hR3, hRj, div_eq_mul_inv]
      rw [e]
      exact hfl.trans (hS x).1
  have hsumeq : ∑ x ∈ box (L * R), c * (X β R * (R : ℝ)⁻¹ ^ 3) * scaled f R x =
      c * (X β R * (R : ℝ)⁻¹ ^ 3) * ∑ x ∈ box (L * R), scaled f R x :=
    (Finset.mul_sum _ _ _).symm
  calc c * ((R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), f (sitePoint R a))
      = (X β R)⁻¹ * X β R * (c * ((R : ℝ)⁻¹ ^ 3 * ∑ x ∈ box (L * R), scaled f R x)) := by
        show c * ((R : ℝ)⁻¹ ^ 3 * ∑ x ∈ box (L * R), scaled f R x) = _
        rw [inv_mul_cancel₀ hX.ne', one_mul]
    _ = (X β R)⁻¹ * ∑ x ∈ box (L * R), c * (X β R * (R : ℝ)⁻¹ ^ 3) * scaled f R x := by
        rw [hsumeq]
        ring
    _ ≤ (X β R)⁻¹ * ∑ x ∈ box (L * R), G β 0 x * scaled f R x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_pos.mpr hX).le
    _ = pairAvg β R f := (pairAvg_eq_sum β hL hRpos).symm

/-! ### The limit -/

/-- **The limiting pair measure exists along a subsequence** (Lemma 5.1, the
part that Corollaries 7.2 and 10.2 use). Nearest-neighbour model at `β ≥ 0`
with the spatial comparison, the regularity of the axial pair function and
the sliding bound. Every sequence of radii `2^{j_n}` that satisfy (20), with
`j_n → ∞`, has a subsequence along which the measures `μ_R` converge vaguely
to `α δ₀ + k(x) dx`, with `α ≥ 0` and `k` measurable, nonnegative, locally
integrable and positive almost everywhere. -/
theorem exists_pairLimit {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    (hSl : SlidingBound β) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hsc : ∀ n, IsScale β (j n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (α : ℝ) (k : Space → ℝ),
      PairLimit β (fun n => 2 ^ j (φ n)) α k := by
  have hpos : ∀ n, 0 < 2 ^ j n := fun n => Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  obtain ⟨φ, hφ, ν, hν, hlim⟩ :=
    (isVagueBounded_pairAvg hβ hSl (R := fun n => 2 ^ j n) hpos).exists_measure_tendsto
  have hjφ : Tendsto (fun n => j (φ n)) atTop atTop := hj.comp hφ.tendsto_atTop
  have hRφ : Tendsto (fun n => 2 ^ j (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_of_lt (j (φ n)).lt_two_pow_self) hjφ
  obtain ⟨C₀, hC₀⟩ := hSl
  -- the bound above passes to the limit
  have hU : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) → (∀ x, ‖x‖ ≤ ρ → f x = 0) →
        ∫ x, f x ∂ν ≤ C * ∫ x, f x := by
    intro ρ hρ
    have hC₁ : ∀ s t : ℕ, 1 ≤ s → s ≤ t →
        X β t * (s : ℝ) ^ 2 ≤ max C₀ 0 * X β s * (t : ℝ) ^ 2 := fun s t hs hst =>
      (hC₀ s t hs hst).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (X_pos hβ s).le) (sq_nonneg _))
    have hmax : (0 : ℝ) ≤ max C₀ 0 := le_max_right C₀ 0
    refine ⟨216 * max C₀ 0 * (⌈ρ⌉₊ : ℝ) ^ 2 / ρ ^ 3, by positivity,
      fun f hf hfc hf0 hfρ => ?_⟩
    obtain ⟨L, hLf⟩ := exists_suppIn hfc
    refine le_of_tendsto_of_tendsto (hlim f hf hfc)
      ((tendsto_riemann hf hLf hRφ).const_mul _) ?_
    filter_upwards [hRφ.eventually_ge_atTop ⌈2 / ρ⌉₊] with n hn
    refine pairAvg_le_riemann hβ hS hA hC₁ hρ ?_ hLf hf0 hfρ
    have h1 : 2 / ρ ≤ ((2 ^ j (φ n) : ℕ) : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    exact (div_le_iff₀' hρ).mp h1
  -- the bound below passes to the limit
  have hL : ∀ r : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ f : Space → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → (∀ x, r ≤ ‖x‖ → f x = 0) → c * ∫ x, f x ≤ ∫ x, f x ∂ν := by
    intro r
    refine ⟨(1 / 729) ^ (⌈6 * r⌉₊ + 1) / 216 ^ ⌈6 * r⌉₊, by positivity,
      fun f hf hfc hf0 hfr => ?_⟩
    obtain ⟨L, hLf⟩ := exists_suppIn hfc
    refine le_of_tendsto_of_tendsto ((tendsto_riemann hf hLf hRφ).const_mul _)
      (hlim f hf hfc) ?_
    filter_upwards [hjφ.eventually_ge_atTop 1] with n hn
    exact riemann_le_pairAvg hβ hS hA hn (hsc (φ n)) rfl (Nat.le_ceil _) hLf hf0 hfr
  obtain ⟨α, k, hα, hkm, hk0, hkpos, hkint, hrep⟩ := exists_density_of_bounds ν hU hL
  refine ⟨φ, hφ, α, k, ⟨hα, hkm, hk0, hkpos, hkint, fun f hf hfc => ?_⟩⟩
  have h := hlim f hf hfc
  rw [hrep f hf hfc] at h
  exact h

/-- **The sequence of the argument by contradiction, with its limiting pair
measure** (start of Section 6). At a coupling `β > 0` with the inputs
(I1)–(I3): if the pointwise bound (3) fails on the radii that satisfy (20),
there are such radii `2^{j_n}`, `j_n → ∞`, along which the block sums of
every fixed multiple of the radius are `o((N X)²)` and the measures `μ_R`
converge vaguely to `α δ₀ + k(x) dx`. This is the sequence on which Sections
6 to 11 of the text work. -/
theorem exists_pairLimit_of_not_pointwiseOn {β : ℝ} (hβ : 0 < β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β)
    (h : ¬ PointwiseOn β (IsScale β)) :
    ∃ (j : ℕ → ℕ) (α : ℝ) (k : Space → ℝ), Tendsto j atTop atTop ∧ (∀ n, IsScale β (j n)) ∧
      BlockSmallAlong β (fun n => 2 ^ j n) ∧ PairLimit β (fun n => 2 ^ j n) α k := by
  obtain ⟨j, hj, hsc, hB⟩ := exists_blockSmallAlong_of_not_pointwiseOn hβ hS hT hSl h
  obtain ⟨φ, hφ, α, k, hμ⟩ := exists_pairLimit hβ.le hS
    (AxialRegular.of_transferMoments_below hβ hT) hSl hj hsc
  exact ⟨fun n => j (φ n), α, k, hj.comp hφ.tendsto_atTop, fun n => hsc (φ n),
    hB.comp hφ.tendsto_atTop, hμ⟩

end HigherVoa.Ising
