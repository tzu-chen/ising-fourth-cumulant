module

public import HigherVoa.Ising.PairExistence

/-!
# Bounds on the limiting pair measure

Lemma 5.1 of the manuscript says of the limit `μ = α δ₀ + k(x) dx` of the
measures `μ_R` along radii that satisfy (20): `k` is bounded on compact annuli,
`k(x) ≤ C / |x|` when `|x| ≥ 1`, and for dyadic `s`

`μ([-s, s]³) ≥ s^{7/4}` (`0 < s ≤ 1`), `μ([-s, s]³) ≥ s^{1/2}` (`s ≥ 1`),

which is (cone). This file proves these conclusions for every limiting pair
measure, that is, from `PairLimit` and not from the way the limit was
obtained in `PairExistence`.

* The bound above of `pairAvg_le_riemann` passes to the limit: for `f ≥ 0`
  that vanishes on the cube of radius `ρ`,
  `∫ k f ≤ 216 C ⌈ρ⌉² ρ⁻³ ∫ f`, with `C` the constant of the sliding bound
  (`PairLimit.integral_mul_le`). A locally integrable `k ≥ 0` with such a
  bound on the tests supported in an open set is bounded there almost
  everywhere (`ae_le_of_integral_mul_le`); the proof applies the lemmas of
  `Density` to the measure `k dx`.
* (cone) is proved in the form in which it is used: if a test `f ≥ 0` is at
  least `c` on the cube of radius `2^{-l}`, then `∫ f dμ ≥ c 2^{-7l/4}`, and
  if on the cube of radius `2^l`, then `∫ f dμ ≥ c 2^{l/2}`. On the lattice
  `∫ f dμ_R ≥ c X_m / X_R` when `f ≥ c` on the cube of radius `m / R`, and
  (20) bounds the ratio. The statement for the mass of the closed cube
  follows by letting the test decrease to its indicator; that step is not
  formalized.

## Main statements

* `PairLimit.ae_le`: `k ≤ 216 C ⌈ρ⌉² / ρ³` almost everywhere on `|x| > ρ`.
* `PairLimit.ae_le_div_norm`: `k(x) ≤ 3456 C / |x|` for almost every `x`
  with `|x| ≥ 1`.
* `PairLimit.cone_small`, `PairLimit.cone_large`: **(cone)**.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology ENNReal

namespace HigherVoa.Ising

/-! ### The bound above on the density -/

/-- A locally integrable function `k ≥ 0` such that `∫ k f ≤ C ∫ f` for the
nonnegative continuous `f` of compact support that vanish outside an open
set is at most `C` almost everywhere on that set. -/
theorem ae_le_of_integral_mul_le {k : Space → ℝ} (hkm : Measurable k) (hk0 : ∀ x, 0 ≤ k x)
    (hkint : LocallyIntegrable k) {V : Set Space} (hV : IsOpen V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : Space → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∀ x, x ∉ V → f x = 0) → ∫ x, k x * f x ≤ C * ∫ x, f x) :
    ∀ᵐ x, x ∈ V → k x ≤ C := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure Space, ν = volume.withDensity fun x => ENNReal.ofReal (k x) :=
    ⟨_, rfl⟩
  have hdm : Measurable fun x => ENNReal.ofReal (k x) := hkm.ennreal_ofReal
  have hloc : IsLocallyFiniteMeasure ν := ⟨fun x => by
    obtain ⟨U, hU, hUint⟩ := hkint x
    refine ⟨U, hU, ?_⟩
    rw [hν, withDensity_apply' _ U]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hk0)).mp hUint.2⟩
  have hint : ∀ f : Space → ℝ, ∫ x, f x ∂ν = ∫ x, k x * f x := fun f => by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hdm
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (ENNReal.ofReal (k x)).toReal • f x = k x * f x
    rw [ENNReal.toReal_ofReal (hk0 x), smul_eq_mul]
  have hreg : ν.Regular := inferInstance
  have hset : ∀ A : Set Space, MeasurableSet A → A ⊆ V → ∀ r : ℝ,
      A ⊆ Metric.closedBall 0 r → ν A ≤ ENNReal.ofReal C * volume A := fun A hA hAV r hAr => by
    have h1 := measureReal_le_of_measurableSet hV hC
      (fun f hf hfc hf0 hfV => by
        rw [hint f]
        exact h f hf hfc hf0 hfV) hA hAV hAr
    have hνA : ν A ≠ ∞ :=
      measure_ne_top_of_subset hAr (isCompact_closedBall _ _).measure_lt_top.ne
    have hvA : volume A ≠ ∞ :=
      measure_ne_top_of_subset hAr (isCompact_closedBall _ _).measure_lt_top.ne
    calc ν A = ENNReal.ofReal (ν.real A) := (ofReal_measureReal hνA).symm
      _ ≤ ENNReal.ofReal (C * volume.real A) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal C * volume A := by rw [ENNReal.ofReal_mul hC, ofReal_measureReal hvA]
  have hball : ∀ n : ℕ, ∀ᵐ x, x ∈ V ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) → k x ≤ C :=
    fun n => by
    have hW : MeasurableSet (V ∩ Metric.ball (0 : Space) ((n : ℝ) + 1)) :=
      hV.measurableSet.inter measurableSet_ball
    have hae : (fun x => ENNReal.ofReal (k x))
        ≤ᵐ[volume.restrict (V ∩ Metric.ball (0 : Space) ((n : ℝ) + 1))]
          fun _ => ENNReal.ofReal C := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hdm fun s hs _ => ?_
      rw [Measure.restrict_restrict hs, setLIntegral_const,
        ← withDensity_apply _ (hs.inter hW), ← hν]
      exact hset _ (hs.inter hW) (fun x hx => hx.2.1) ((n : ℝ) + 1)
        fun x hx => Metric.ball_subset_closedBall hx.2.2
    filter_upwards [(ae_restrict_iff' hW).mp hae] with x hx hxW
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp (hx hxW)
  filter_upwards [ae_all_iff.mpr hball] with x hx hxV
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact hx n ⟨hxV, mem_ball_zero_iff.mpr (hn.trans (lt_add_one _))⟩

section Limit

variable {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}

/-- The bound above in the limit: for `f ≥ 0` that vanishes on the cube of
radius `ρ`, `∫ k f ≤ 216 C ⌈ρ⌉² ρ⁻³ ∫ f`, with `C` the constant of the
sliding bound. -/
theorem PairLimit.integral_mul_le (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) {C : ℝ}
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    (hR : Tendsto R atTop atTop) {ρ : ℝ} (hρ : 0 < ρ) {f : Space → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) (hfρ : ∀ x, ‖x‖ ≤ ρ → f x = 0) :
    ∫ x, k x * f x ≤ 216 * C * (⌈ρ⌉₊ : ℝ) ^ 2 / ρ ^ 3 * ∫ x, f x := by
  obtain ⟨L, hLf⟩ := exists_suppIn hfc
  have h0 : f 0 = 0 := hfρ 0 (by
    rw [norm_zero]
    exact hρ.le)
  have hlim := hμ.vague f hf hfc
  have e : limitAvg α k f = ∫ x, k x * f x := by
    rw [limitAvg, h0, mul_zero, zero_add]
  rw [e] at hlim
  refine le_of_tendsto_of_tendsto hlim ((tendsto_riemann hf hLf hR).const_mul _) ?_
  filter_upwards [hR.eventually_ge_atTop ⌈2 / ρ⌉₊] with n hn
  refine pairAvg_le_riemann hβ hS hA hC hρ ?_ hLf hf0 hfρ
  have h1 : 2 / ρ ≤ ((R n : ℕ) : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  exact (div_le_iff₀' hρ).mp h1

/-- **The density is bounded away from the origin** (Lemma 5.1, "bounded on
compact annuli"): `k ≤ 216 C ⌈ρ⌉² / ρ³` almost everywhere on `|x| > ρ`, with
`C` the constant of the sliding bound. -/
theorem PairLimit.ae_le (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    (hR : Tendsto R atTop atTop) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ x, ρ < ‖x‖ → k x ≤ 216 * C * (⌈ρ⌉₊ : ℝ) ^ 2 / ρ ^ 3 := by
  refine ae_le_of_integral_mul_le hμ.measurable hμ.nonneg hμ.locallyIntegrable
    (V := {x : Space | ρ < ‖x‖}) (isOpen_lt continuous_const continuous_norm) (by positivity)
    fun f hf hfc hf0 hfV => ?_
  exact hμ.integral_mul_le hβ hS hA hC hR hρ hf hfc hf0 fun x hx => hfV x (not_lt.mpr hx)

/-- The bound on the density beyond half of a natural radius. -/
theorem PairLimit.ae_le_of_half (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    (hR : Tendsto R atTop atTop) {p : ℝ} (hp : 0 < p) {m : ℕ} (hm : p ≤ m) (hmp : (m : ℝ) ≤ p) :
    ∀ᵐ x, p / 2 < ‖x‖ → k x ≤ 1728 * C / p := by
  have hρ : 0 < p / 2 := by positivity
  filter_upwards [hμ.ae_le hβ hS hA hC0 hC hR hρ] with x hx hxp
  refine (hx hxp).trans ?_
  have hceil : ((⌈p / 2⌉₊ : ℕ) : ℝ) ≤ p := by
    have h : ⌈p / 2⌉₊ ≤ m := Nat.ceil_le.mpr (by linarith)
    exact (Nat.cast_le.mpr h).trans hmp
  have e : 1728 * C / p = 216 * C * p ^ 2 / (p / 2) ^ 3 := by
    rw [eq_div_iff (pow_pos hρ 3).ne']
    have e1 : 1728 * C / p * (p / 2) ^ 3 = 216 * C * p ^ 2 * (p / p) := by ring
    rw [e1, div_self hp.ne', mul_one]
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 2) (by positivity)) (pow_pos hρ 3).le

/-- **The decay of the density** (Lemma 5.1, `k(x) ≤ C / |x|` when
`|x| ≥ 1`): `k(x) ≤ 3456 C / |x|` for almost every `x` with `|x| ≥ 1`, with
`C` the constant of the sliding bound. -/
theorem PairLimit.ae_le_div_norm (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    (hR : Tendsto R atTop atTop) : ∀ᵐ x, 1 ≤ ‖x‖ → k x ≤ 3456 * C / ‖x‖ := by
  have hall : ∀ n : ℕ, ∀ᵐ x, (2 : ℝ) ^ n / 2 < ‖x‖ → k x ≤ 1728 * C / 2 ^ n := fun n =>
    hμ.ae_le_of_half hβ hS hA hC0 hC hR (p := (2 : ℝ) ^ n) (by positivity) (m := 2 ^ n)
      (by rw [Nat.cast_pow, Nat.cast_ofNat]) (by rw [Nat.cast_pow, Nat.cast_ofNat])
  filter_upwards [ae_all_iff.mpr hall] with x hx hx1
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (one_lt_two : (1 : ℝ) < 2)
  have hq : (0 : ℝ) < 2 ^ n := by positivity
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le one_pos hx1
  have h1 := hx n (by linarith)
  calc k x ≤ 1728 * C / 2 ^ n := h1
    _ = 3456 * C / (2 ^ n * 2) := by ring
    _ ≤ 3456 * C / ‖x‖ := div_le_div_of_nonneg_left (by positivity) hxpos (by
        rw [← pow_succ]
        exact hn2.le)

end Limit

/-! ### (cone) -/

/-- The mass of `μ_R` in a cube is at most its integral of a function that
is large on the cube: if `f ≥ 0` and `f ≥ c` on the cube of radius `m / R`,
then `c X_m ≤ X_R ∫ f dμ_R`. -/
theorem mul_X_le_pairAvg {β : ℝ} (hβ : 0 ≤ β) {m R : ℕ} (hR : 0 < R) {c : ℝ} {f : Space → ℝ}
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hfs : ∀ x, ‖x‖ ≤ (m : ℝ) / R → c ≤ f x) : c * X β m ≤ X β R * pairAvg β R f := by
  have hX := X_pos hβ R
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  obtain ⟨L₀, hL₀⟩ := exists_suppIn hfc
  have hL : SuppIn ((max L₀ m : ℕ) : ℝ) f := hL₀.mono (Nat.cast_le.mpr (le_max_left L₀ m))
  rw [pairAvg_eq_sum β hL hR, ← mul_assoc, mul_inv_cancel₀ hX.ne', one_mul, X, Finset.mul_sum]
  have hsub : box m ⊆ box (max L₀ m * R) :=
    box_subset ((le_max_right L₀ m).trans (Nat.le_mul_of_pos_right _ hR))
  calc ∑ x ∈ box m, c * G β 0 x ≤ ∑ x ∈ box m, G β 0 x * scaled f R x := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (hfs (sitePoint R x) ?_) (G_nonneg hβ 0 x)
        refine (pi_norm_le_iff_of_nonneg (div_nonneg (Nat.cast_nonneg m) hRr.le)).mpr fun i => ?_
        have h1 := abs_le_of_mem_box hx i
        show ‖(x i : ℝ) / R‖ ≤ (m : ℝ) / R
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hRr]
        exact div_le_div_of_nonneg_right h1 hRr.le
    _ ≤ ∑ x ∈ box (max L₀ m * R), G β 0 x * scaled f R x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
          mul_nonneg (G_nonneg hβ 0 x) (hf0 (sitePoint R x))

section Cone

variable {β : ℝ} {j : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}

/-- **(cone) on small scales.** Along radii `2^{j_n}` that satisfy (20),
`j_n → ∞`, with a limiting pair measure `μ`: if a continuous `f ≥ 0` of
compact support is at least `c ≥ 0` on the cube of radius `2^{-l}`, then
`∫ f dμ ≥ c 2^{-7l/4}`. -/
theorem PairLimit.cone_small (hμ : PairLimit β (fun n => 2 ^ j n) α k) (hβ : 0 ≤ β)
    (hj : Tendsto j atTop atTop) (hsc : ∀ n, IsScale β (j n)) (l : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hfs : ∀ x, ‖x‖ ≤ ((2 : ℝ) ^ l)⁻¹ → c ≤ f x) :
    c * (2 : ℝ) ^ (-(7 / 4 : ℝ) * (l : ℝ)) ≤ limitAvg α k f := by
  refine ge_of_tendsto (hμ.vague f hf hfc) ?_
  filter_upwards [hj.eventually_ge_atTop l] with n hn
  have hX := X_pos hβ (2 ^ j n)
  have hRpos : 0 < 2 ^ j n := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hrad : (((2 ^ (j n - l) : ℕ) : ℝ)) / ((2 ^ j n : ℕ) : ℝ) = ((2 : ℝ) ^ l)⁻¹ := by
    have hsplit : (2 : ℝ) ^ j n = 2 ^ (j n - l) * 2 ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hsplit, div_mul_eq_div_div,
      div_self (pow_ne_zero _ (by norm_num)), one_div]
  have h1 := mul_X_le_pairAvg hβ (m := 2 ^ (j n - l)) hRpos hfc hf0
    fun x hx => hfs x (hx.trans_eq hrad)
  have h2 := (hsc n).1 (j n - l) (Nat.sub_le _ _)
  have e : ((j n : ℝ) - ((j n - l : ℕ) : ℝ)) = l := by
    rw [Nat.cast_sub hn]
    ring
  rw [e] at h2
  have h3 : c * (2 : ℝ) ^ (-(7 / 4 : ℝ) * (l : ℝ)) * X β (2 ^ j n) ≤
      pairAvg β (2 ^ j n) f * X β (2 ^ j n) := by
    rw [mul_assoc, mul_comm (pairAvg β (2 ^ j n) f)]
    exact (mul_le_mul_of_nonneg_left h2 hc).trans h1
  exact le_of_mul_le_mul_right h3 hX

/-- **(cone) on large scales.** Along radii `2^{j_n}` that satisfy (20) with
a limiting pair measure `μ`: if a continuous `f ≥ 0` of compact support is
at least `c ≥ 0` on the cube of radius `2^l`, then `∫ f dμ ≥ c 2^{l/2}`. -/
theorem PairLimit.cone_large (hμ : PairLimit β (fun n => 2 ^ j n) α k) (hβ : 0 ≤ β)
    (hsc : ∀ n, IsScale β (j n)) (l : ℕ) {c : ℝ} (hc : 0 ≤ c) {f : Space → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hfs : ∀ x, ‖x‖ ≤ (2 : ℝ) ^ l → c ≤ f x) :
    c * (2 : ℝ) ^ ((1 / 2 : ℝ) * (l : ℝ)) ≤ limitAvg α k f := by
  refine ge_of_tendsto (hμ.vague f hf hfc) (Eventually.of_forall fun n => ?_)
  have hX := X_pos hβ (2 ^ j n)
  have hRpos : 0 < 2 ^ j n := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hrad : (((2 ^ (j n + l) : ℕ) : ℝ)) / ((2 ^ j n : ℕ) : ℝ) = (2 : ℝ) ^ l := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  have h1 := mul_X_le_pairAvg hβ (m := 2 ^ (j n + l)) hRpos hfc hf0
    fun x hx => hfs x (hx.trans_eq hrad)
  have h2 := (hsc n).2 l
  have h3 : c * (2 : ℝ) ^ ((1 / 2 : ℝ) * (l : ℝ)) * X β (2 ^ j n) ≤
      pairAvg β (2 ^ j n) f * X β (2 ^ j n) := by
    rw [mul_assoc, mul_comm (pairAvg β (2 ^ j n) f)]
    exact (mul_le_mul_of_nonneg_left h2 hc).trans h1
  exact le_of_mul_le_mul_right h3 hX

end Cone

end HigherVoa.Ising
