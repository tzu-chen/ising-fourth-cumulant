module

public import HigherVoa.Ising.InversePolynomial
public import HigherVoa.Ising.Locality
public import HigherVoa.Ising.PairBounds
public import HigherVoa.Ising.Reduction
public import HigherVoa.Ising.Smoothing

/-!
# The limiting covariance has no local inverse; Theorem 1.2

This file formalizes the final argument of Section 11 and assembles Theorem
1.2.

Along radii that satisfy (20), with a limiting pair measure `μ` whose
transform has the density `w`: if `1 / w` agrees almost everywhere with a
polynomial `P = ∑_b C_b ∏ᵢ qᵢ^{2 bᵢ}`, then (cone) fails.

* `P ≥ 0` everywhere, so every coefficient is nonnegative
  (`coef_nonneg_of_polyP_nonneg`).
* If `C_∅ > 0`, then `w ≤ 1 / C_∅`, and the covariance of the product of
  three splines at the scale `s` is at most a constant times `s⁻³`. By (cone)
  at infinity it is at least `2^m s⁻³` at `s = 2^{2m+1}`
  (`PairLimit.false_of_spectral_bounded`).
* If `C_∅ = 0`, each coefficient of `qᵢ²` is positive: otherwise
  `w ≥ 1 / (M (q_j² + q_l²))` near a segment of the `i`-th axis, and `w` is
  not locally integrable (`SpectralDensity.coef_axis_pos`). So
  `w(q) ≤ 1 / (c |q|²)`, the integral of `w` over the cube of radius `2^n` is
  at most a constant times `2^n` (`SpectralDensity.setIntegral_ball_le`), and
  the covariance of the product of three splines at the scale `s ≤ 1` is at
  most a constant times `s⁻¹`. By (cone) on small scales it is at least a
  constant times `s^{-5/4}` (`PairLimit.false_of_spectral_decay`).

The manuscript uses a Gaussian in place of the spline and all 48 symmetries
of the cube in place of the three reflections.

## Main statements

* `PairLimit.false_of_inv_eq_polyP`: no polynomial is `1 / w`.
* `pointwiseOn_scale_of_inputs`: the pointwise bound (3) on the radii that
  satisfy (20), at a critical coupling, from the three published inputs.
* `pointwiseBound_of_inputs`: the pointwise bound (3) on all radii of the
  set.
* `fourthCumulantStatement_of_inputs`: **Theorem 1.2** from the three
  published inputs.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

variable {α : ℝ} {k w : Space → ℝ}

/-! ### The signs of the coefficients -/

/-- The point with the coordinate `t` where `b` holds and `0` elsewhere. -/
def ray (b : Fin 3 → Bool) (t : ℝ) : Space := fun i => if b i then t else 0

theorem monoP_ray_pos (b : Fin 3 → Bool) {t : ℝ} (ht : 0 < t) : 0 < monoP b (ray b t) := by
  unfold monoP
  refine Finset.prod_pos fun i _ => ?_
  cases hb : b i
  · simp only [mono, Bool.false_eq_true, ↓reduceIte]
    exact one_pos
  · simp only [mono, ray, hb, ↓reduceIte]
    positivity

/-- Along the ray of `b` the monomial of `b` dominates every other monomial
by the factor `t²`. -/
theorem monoP_ray_le {b b' : Fin 3 → Bool} (hne : b' ≠ b) {t : ℝ} (ht : 1 ≤ t) :
    monoP b' (ray b t) * t ^ 2 ≤ monoP b (ray b t) := by
  have ht2 : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht
  by_cases hsub : ∃ i, b' i = true ∧ b i = false
  · obtain ⟨i, h1, h2⟩ := hsub
    have h0 : monoP b' (ray b t) = 0 := by
      unfold monoP
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [mono, ray, h1, h2]
    rw [h0, zero_mul]
    exact monoP_nonneg _ _
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have e : ∏ i : Fin 3, (if i = i₀ then t ^ 2 else 1) = t ^ 2 := by simp
    unfold monoP
    rw [← e, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (mono_nonneg _ _) (by positivity))
      fun i _ => ?_
    cases hb' : b' i <;> cases hb : b i
    · have hi : i ≠ i₀ := fun h => hi₀ (by rw [← h, hb', hb])
      simp [mono, hi]
    · have e2 : ray b t i = t := by simp [ray, hb]
      rw [e2]
      by_cases hi : i = i₀
      · simp [mono, hi]
      · simpa [mono, hi] using ht2
    · exact absurd ⟨i, hb', hb⟩ hsub
    · have hi : i ≠ i₀ := fun h => hi₀ (by rw [← h, hb', hb])
      simp [mono, ray, hb, hi]

/-- **A nonnegative polynomial of this form has nonnegative coefficients.** -/
theorem coef_nonneg_of_polyP_nonneg {C : (Fin 3 → Bool) → ℝ} (h : ∀ q, 0 ≤ polyP C q)
    (b : Fin 3 → Bool) : 0 ≤ C b := by
  by_contra hneg
  have hneg' : C b < 0 := not_le.mp hneg
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ b', |C b'| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨t, ht1, htM⟩ : ∃ t : ℝ, 1 ≤ t ∧ M < -C b * t := by
    refine ⟨1 + M * (-C b)⁻¹, ?_, ?_⟩
    · have : 0 ≤ M * (-C b)⁻¹ := mul_nonneg hM0 (inv_nonneg.mpr (by linarith))
      linarith
    · have hne : -C b ≠ 0 := neg_ne_zero.mpr hneg'.ne
      have e : -C b * (1 + M * (-C b)⁻¹) = -C b + M * (-C b * (-C b)⁻¹) := by ring
      rw [e, mul_inv_cancel₀ hne, mul_one]
      linarith
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have hm := monoP_ray_pos b ht0
  have hterm : ∀ b' : Fin 3 → Bool, C b' * monoP b' (ray b t) * t ^ 2 ≤
      ((if b' = b then C b * t ^ 2 else 0) + |C b'|) * monoP b (ray b t) := fun b' => by
    by_cases hb' : b' = b
    · rw [hb', ite_eq_left rfl]
      nlinarith [mul_nonneg (abs_nonneg (C b)) hm.le]
    · rw [ite_eq_right hb', zero_add]
      have h1 := monoP_ray_le hb' ht1
      have h2 : 0 ≤ monoP b' (ray b t) * t ^ 2 :=
        mul_nonneg (monoP_nonneg _ _) (by positivity)
      calc C b' * monoP b' (ray b t) * t ^ 2
          = C b' * (monoP b' (ray b t) * t ^ 2) := by ring
        _ ≤ |C b'| * (monoP b' (ray b t) * t ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h2
        _ ≤ |C b'| * monoP b (ray b t) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hsum : polyP C (ray b t) * t ^ 2 ≤ (C b * t ^ 2 + M) * monoP b (ray b t) := by
    have e1 : polyP C (ray b t) * t ^ 2 = ∑ b', C b' * monoP b' (ray b t) * t ^ 2 := by
      rw [polyP, Finset.sum_mul]
    have e2 : (C b * t ^ 2 + M) * monoP b (ray b t) =
        ∑ b', ((if b' = b then C b * t ^ 2 else 0) + |C b'|) * monoP b (ray b t) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← hM]
      simp
    rw [e1, e2]
    exact Finset.sum_le_sum fun b' _ => hterm b'
  have h3 : C b * t ^ 2 ≤ C b * t := mul_le_mul_of_nonpos_left ht2 hneg'.le
  have hneg2 : (C b * t ^ 2 + M) * monoP b (ray b t) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hm
  have hpos : 0 ≤ polyP C (ray b t) * t ^ 2 := mul_nonneg (h _) (by positivity)
  linarith

/-! ### From the identity almost everywhere to every point -/

theorem SpectralDensity.polyP_nonneg_of_ae (hw : SpectralDensity α k w)
    {C : (Fin 3 → Bool) → ℝ} (hP : ∀ᵐ q, (w q)⁻¹ = polyP C q) (q : Space) : 0 ≤ polyP C q := by
  by_contra hq
  have hopen : IsOpen {q : Space | polyP C q < 0} :=
    isOpen_lt (continuous_polyP C) continuous_const
  have hsub : {q : Space | polyP C q < 0} ⊆ {q : Space | ¬ (w q)⁻¹ = polyP C q} := by
    intro q hq heq
    have h1 : 0 ≤ (w q)⁻¹ := inv_nonneg.mpr (hw.nonneg q)
    rw [heq] at h1
    have hq' : polyP C q < 0 := hq
    exact absurd hq' (not_lt.mpr h1)
  have hnull : volume {q : Space | polyP C q < 0} = 0 :=
    measure_mono_null hsub (ae_iff.mp hP)
  have hempty := (hopen.measure_eq_zero_iff volume).mp hnull
  have hmem : q ∈ {q : Space | polyP C q < 0} := not_le.mp hq
  rw [hempty] at hmem
  exact hmem

theorem SpectralDensity.ae_eq_inv_polyP (hw : SpectralDensity α k w)
    {C : (Fin 3 → Bool) → ℝ} (hP : ∀ᵐ q, (w q)⁻¹ = polyP C q) :
    ∀ᵐ q, 0 < polyP C q ∧ w q = (polyP C q)⁻¹ := by
  obtain ⟨c, hc, hlow⟩ := hw.lower
  filter_upwards [hP, hlow] with q h1 h2
  have hwq : 0 < w q := lt_of_lt_of_le (mul_pos hc (lorentz_pos q)) h2
  rw [← h1]
  exact ⟨inv_pos.mpr hwq, (inv_inv _).symm⟩

/-! ### The product of three splines -/

theorem prod_sinc4_nonneg (s : ℝ) (q : Space) : 0 ≤ ∏ i, sinc4 (s * q i) :=
  Finset.prod_nonneg fun _ _ => sinc4_nonneg _

theorem prod_sinc4_le_one (s : ℝ) (q : Space) : ∏ i, sinc4 (s * q i) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => sinc4_nonneg _) fun _ _ => sinc4_le_one _

theorem prod_sinc4_sq_le (s : ℝ) (q : Space) :
    (∏ i, sinc4 (s * q i)) ^ 2 ≤ ∏ i, sinc4 (s * q i) := by
  have h0 := prod_sinc4_nonneg s q
  have h1 := prod_sinc4_le_one s q
  nlinarith

theorem continuous_prod_sinc4 (s : ℝ) : Continuous fun q : Space => ∏ i, sinc4 (s * q i) :=
  continuous_finsetProd _ fun i _ =>
    continuous_sinc4.comp (continuous_const.mul (continuous_apply i))

theorem integral_sinc4_scale {s : ℝ} (hs : 0 < s) :
    ∫ t, sinc4 (s * t) = 4 * Real.pi / 3 * s⁻¹ := by
  have h := (invPair_splineAt hs).integral_eq
  have e : splineAt s 0 = 2 / 3 * s⁻¹ := by
    rw [splineAt, zero_div, spline_of_abs_le_one (by simp), abs_zero]
    ring
  rw [h, e]
  ring

theorem integrable_prod_sinc4 {s : ℝ} (hs : 0 < s) :
    Integrable fun q : Space => ∏ i, sinc4 (s * q i) :=
  integrable_prod_fin3 (φ := fun _ t => sinc4 (s * t)) fun _ => (invPair_splineAt hs).integrable

theorem integral_prod_sinc4 {s : ℝ} (hs : 0 < s) :
    ∫ q : Space, ∏ i, sinc4 (s * q i) = (4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹ := by
  rw [integral_prod_fin3 fun _ t => sinc4 (s * t)]
  simp only [integral_sinc4_scale hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow, inv_pow]

/-- The covariance of the probe is `(2π)⁻³ ∫ w ∏ᵢ sinc4(s qᵢ)²`. -/
theorem SpectralDensity.covForm_probe (hw : SpectralDensity α k w) {s : ℝ} (hs : 0 < s) :
    covForm α k (probe s) (probe s) =
      ((2 * Real.pi) ^ 3)⁻¹ * ∫ q, w q * (∏ i, sinc4 (s * q i)) ^ 2 := by
  obtain ⟨⟨K, hK⟩, hc⟩ := isTest_probe hs
  rw [hw.form (probe s) K hK hc]
  simp only [specT_probe hs]

theorem SpectralDensity.integrable_mul_probe (hw : SpectralDensity α k w) {s : ℝ}
    (hs : 0 < s) : Integrable fun q => w q * (∏ i, sinc4 (s * q i)) ^ 2 := by
  obtain ⟨⟨K, hK⟩, hc⟩ := isTest_probe hs
  have h := hw.integrable (probe s) K hK hc
  simp only [specT_probe hs] at h
  exact h

theorem volume_real_closedBall {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : Space) r) = (2 * r) ^ 3 := by
  rw [measureReal_def, Real.volume_pi_closedBall _ hr, ENNReal.toReal_ofReal (by positivity),
    Fintype.card_fin]

/-- The correlation of the probe with itself is continuous, of compact
support and nonnegative. -/
theorem crossCorr_probe_facts {s : ℝ} (hs : 0 < s) :
    Continuous (crossCorr (probe s) (probe s)) ∧
      HasCompactSupport (crossCorr (probe s) (probe s)) ∧
        ∀ z, 0 ≤ crossCorr (probe s) (probe s) z := by
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * s)
  have hsupp : SuppIn (L : ℝ) (probe s) := (suppIn_probe hs).mono hL
  exact ⟨continuous_crossCorr (continuous_probe s) (continuous_probe s) hsupp hsupp,
    (suppIn_crossCorr hsupp hsupp).hasCompactSupport,
    fun z => integral_nonneg fun x => mul_nonneg (probe_nonneg hs _) (probe_nonneg hs _)⟩

/-- The correlation of the probe with itself is at least `6⁻⁶ s⁻³` on the
cube of radius `s / 2`. -/
theorem crossCorr_probe_ge {s : ℝ} (hs : 0 < s) {z : Space} (hz : ‖z‖ ≤ s / 2) :
    (6 ^ 6 * s ^ 3)⁻¹ ≤ crossCorr (probe s) (probe s) z := by
  have hpc := continuous_probe s
  have hI : Integrable fun x => probe s x * probe s (x + z) :=
    (hpc.mul (hpc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (suppIn_probe hs).hasCompactSupport.mul_right
  have hball : ∀ x ∈ Metric.closedBall (0 : Space) (s / 2),
      (1 / 6 / s) ^ 6 ≤ probe s x * probe s (x + z) := fun x hx => by
    have hx' : ‖x‖ ≤ s / 2 := mem_closedBall_zero_iff.mp hx
    have h1 : ∀ i, |x i| ≤ s := fun i => by
      have h := norm_le_pi_norm x i
      rw [Real.norm_eq_abs] at h
      linarith
    have h2 : ∀ i, |(x + z) i| ≤ s := fun i => by
      have h := norm_le_pi_norm x i
      have h' := norm_le_pi_norm z i
      rw [Real.norm_eq_abs] at h h'
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by linarith)
    have e : (1 / 6 / s) ^ 6 = (1 / 6 / s) ^ 3 * (1 / 6 / s) ^ 3 := by ring
    rw [e]
    exact mul_le_mul (probe_ge hs h1) (probe_ge hs h2) (by positivity) (probe_nonneg hs _)
  have hfin : volume (Metric.closedBall (0 : Space) (s / 2)) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have h3 := setIntegral_ge_of_const_le measurableSet_closedBall hfin hball hI.integrableOn
  have h4 : ∫ x in Metric.closedBall (0 : Space) (s / 2), probe s x * probe s (x + z) ≤
      ∫ x, probe s x * probe s (x + z) :=
    setIntegral_le_integral hI (Eventually.of_forall fun x =>
      mul_nonneg (probe_nonneg hs _) (probe_nonneg hs _))
  rw [volume_real_closedBall (by positivity), smul_eq_mul] at h3
  have e : (6 ^ 6 * s ^ 3)⁻¹ = (2 * (s / 2)) ^ 3 * (1 / 6 / s) ^ 6 := by
    have hs' : s ≠ 0 := hs.ne'
    field_simp
  rw [e]
  exact h3.trans h4

theorem two_rpow_half_mul (m : ℕ) : (2 : ℝ) ^ ((1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ)) = 2 ^ m := by
  have e : (1 / 2 : ℝ) * ((2 * m : ℕ) : ℝ) = (m : ℝ) := by
    push_cast
    ring
  rw [e, Real.rpow_natCast]

theorem two_rpow_neg_seven_fourths_mul (m : ℕ) :
    (2 : ℝ) ^ (-(7 / 4 : ℝ) * ((4 * m : ℕ) : ℝ)) = ((2 : ℝ) ^ (7 * m))⁻¹ := by
  have e : -(7 / 4 : ℝ) * ((4 * m : ℕ) : ℝ) = -((7 * m : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e, Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-! ### A bounded density contradicts (cone) at infinity -/

section Cone

variable {β : ℝ} {j : ℕ → ℕ}

theorem SpectralDensity.covForm_probe_le_of_bounded (hw : SpectralDensity α k w) {K₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hb : ∀ᵐ q, w q ≤ K₀) {s : ℝ} (hs : 0 < s) :
    covForm α k (probe s) (probe s) ≤
      ((2 * Real.pi) ^ 3)⁻¹ * (K₀ * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹)) := by
  rw [hw.covForm_probe hs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_prod_sinc4 hs, ← integral_const_mul]
  refine integral_mono_ae (hw.integrable_mul_probe hs)
    ((integrable_prod_sinc4 hs).const_mul K₀) ?_
  filter_upwards [hb] with q hq
  calc w q * (∏ i, sinc4 (s * q i)) ^ 2 ≤ K₀ * (∏ i, sinc4 (s * q i)) ^ 2 :=
        mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    _ ≤ K₀ * ∏ i, sinc4 (s * q i) := mul_le_mul_of_nonneg_left (prod_sinc4_sq_le s q) hK₀

/-- **A bounded spectral density is excluded by (cone) at infinity.** -/
theorem PairLimit.false_of_spectral_bounded (hμ : PairLimit β (fun n => 2 ^ j n) α k)
    (hβ : 0 ≤ β) (hsc : ∀ n, IsScale β (j n)) (hw : SpectralDensity α k w) {K₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (hb : ∀ᵐ q, w q ≤ K₀) : False := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (6 ^ 6 * (8 / 27) * K₀) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 2 * 2 ^ (2 * m) := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hs_def]
    positivity
  obtain ⟨hf, hfc, hf0⟩ := crossCorr_probe_facts hs
  have hcone := hμ.cone_large hβ hsc (2 * m) (c := (6 ^ 6 * s ^ 3)⁻¹) (by positivity) hf hfc hf0
    fun x hx => crossCorr_probe_ge hs (by
      rw [hs_def]
      linarith)
  rw [two_rpow_half_mul] at hcone
  have h : (6 ^ 6 * s ^ 3)⁻¹ * 2 ^ m ≤
      ((2 * Real.pi) ^ 3)⁻¹ * (K₀ * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹)) :=
    hcone.trans (hw.covForm_probe_le_of_bounded hK₀ hb hs)
  have hs3 : (0 : ℝ) < 6 ^ 6 * s ^ 3 := by positivity
  have h' := mul_le_mul_of_nonneg_left h hs3.le
  have e1 : 6 ^ 6 * s ^ 3 * ((6 ^ 6 * s ^ 3)⁻¹ * 2 ^ m) = (2 : ℝ) ^ m := by
    rw [← mul_assoc, mul_inv_cancel₀ hs3.ne', one_mul]
  have e2 : 6 ^ 6 * s ^ 3 * (((2 * Real.pi) ^ 3)⁻¹ *
      (K₀ * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹))) = 6 ^ 6 * (8 / 27) * K₀ := by
    have hs' : s ≠ 0 := hs.ne'
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [e1, e2] at h'
  linarith

/-! ### Monomials and boxes around an axis -/

/-- The exponent of `qᵢ²`. -/
def unitB (i : Fin 3) : Fin 3 → Bool := fun l => decide (l = i)

theorem monoP_unitB (i : Fin 3) (q : Space) : monoP (unitB i) q = q i ^ 2 := by
  unfold monoP
  rw [Finset.prod_eq_single i]
  · simp [mono, unitB]
  · intro l _ hl
    simp [mono, unitB, hl]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem monoP_false (q : Space) : monoP (fun _ => false) q = 1 := by
  simp [monoP, mono]

theorem coef_le_polyP {C : (Fin 3 → Bool) → ℝ} (hC : ∀ b, 0 ≤ C b) (b : Fin 3 → Bool)
    (q : Space) : C b * monoP b q ≤ polyP C q :=
  Finset.single_le_sum (f := fun b => C b * monoP b q)
    (fun b' _ => mul_nonneg (hC b') (monoP_nonneg _ _)) (Finset.mem_univ b)

theorem mono_le_one (b : Bool) {x : ℝ} (hx : |x| ≤ 1) : mono b x ≤ 1 := by
  cases b
  · simp [mono]
  · simp only [mono, ↓reduceIte]
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hx

/-- In the unit cube a monomial that contains `q_l²` is at most `q_l²`. -/
theorem monoP_le_sq {b : Fin 3 → Bool} {l : Fin 3} (hl : b l = true) {q : Space}
    (hq : ∀ i, |q i| ≤ 1) : monoP b q ≤ q l ^ 2 := by
  have e : mono (b l) (q l) * ∏ i ∈ Finset.univ.erase l, mono (b i) (q i) =
      ∏ i, mono (b i) (q i) :=
    Finset.mul_prod_erase Finset.univ (fun i => mono (b i) (q i)) (Finset.mem_univ l)
  have h1 : mono (b l) (q l) = q l ^ 2 := by simp [mono, hl]
  have h2 : ∏ i ∈ Finset.univ.erase l, mono (b i) (q i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => mono_nonneg _ _) fun i _ => mono_le_one _ (hq i)
  unfold monoP
  rw [← e, h1]
  exact mul_le_of_le_one_right (sq_nonneg _) h2

/-- The radii of a box around a segment of the `i`-th axis. -/
def axisRad (i : Fin 3) (n : ℕ) : Space := fun l => if l = i then 1 else (2⁻¹ : ℝ) ^ n

/-- A box around a segment of the `i`-th axis, of width `2 · 2⁻ⁿ` across. -/
def axisBox (i : Fin 3) (n : ℕ) : Set Space := Set.Icc (-axisRad i n) (axisRad i n)

theorem axisRad_nonneg (i : Fin 3) (n : ℕ) (l : Fin 3) : 0 ≤ axisRad i n l := by
  unfold axisRad
  split_ifs <;> positivity

theorem axisRad_le_one (i : Fin 3) (n : ℕ) (l : Fin 3) : axisRad i n l ≤ 1 := by
  unfold axisRad
  split_ifs
  · exact le_rfl
  · exact pow_le_one₀ (by norm_num) (by norm_num)

theorem axisRad_of_ne {i l : Fin 3} (hl : l ≠ i) (n : ℕ) : axisRad i n l = (2⁻¹ : ℝ) ^ n := by
  unfold axisRad
  exact ite_eq_right hl

theorem abs_le_of_mem_axisBox {i : Fin 3} {n : ℕ} {q : Space} (hq : q ∈ axisBox i n)
    (l : Fin 3) : |q l| ≤ axisRad i n l := by
  have h1 := hq.1 l
  have h2 := hq.2 l
  rw [Pi.neg_apply] at h1
  exact abs_le.mpr ⟨h1, h2⟩

theorem measurableSet_axisBox (i : Fin 3) (n : ℕ) : MeasurableSet (axisBox i n) :=
  measurableSet_Icc

theorem antitone_axisBox (i : Fin 3) : Antitone (axisBox i) := by
  intro n m hnm
  have h : axisRad i m ≤ axisRad i n := fun l => by
    unfold axisRad
    split_ifs
    · exact le_rfl
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
  exact Set.Icc_subset_Icc (neg_le_neg h) h

theorem volume_real_axisBox (i : Fin 3) (n : ℕ) :
    volume.real (axisBox i n) = 8 * ((2⁻¹ : ℝ) ^ n) ^ 2 := by
  have hle : -axisRad i n ≤ axisRad i n := fun l => by
    have := axisRad_nonneg i n l
    rw [Pi.neg_apply]
    linarith
  rw [measureReal_def, axisBox, Real.volume_Icc_pi_toReal hle]
  fin_cases i <;> simp [axisRad, Fin.prod_univ_three] <;> ring

theorem volume_hyperplane_zero (l : Fin 3) : (volume : Measure Space) {q | q l = 0} = 0 :=
  Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) l _

theorem iInter_axisBox_subset (i : Fin 3) {l₀ : Fin 3} (hl : l₀ ≠ i) :
    ⋂ n, axisBox i n ⊆ {q : Space | q l₀ = 0} := by
  intro q hq
  rw [Set.mem_iInter] at hq
  by_contra hne
  have hne' : q l₀ ≠ 0 := hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr hne') (by norm_num : (2⁻¹ : ℝ) < 1)
  have h := abs_le_of_mem_axisBox (hq n) l₀
  rw [axisRad_of_ne hl] at h
  linarith

/-- Near the `i`-th axis a polynomial without constant term and without
`qᵢ²` is at most a constant times the squared distance to the axis. -/
theorem polyP_le_near_axis {C : (Fin 3 → Bool) → ℝ} (hC : ∀ b, 0 ≤ C b)
    (h0 : C (fun _ => false) = 0) {i : Fin 3} (hi : C (unitB i) = 0) {n : ℕ} {q : Space}
    (hq : q ∈ axisBox i n) : polyP C q ≤ (∑ b, C b) * ((2⁻¹ : ℝ) ^ n) ^ 2 := by
  have hq1 : ∀ l, |q l| ≤ 1 := fun l =>
    (abs_le_of_mem_axisBox hq l).trans (axisRad_le_one i n l)
  unfold polyP
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : ∃ l, l ≠ i ∧ b l = true
  · obtain ⟨l, hli, hl⟩ := hb
    have h1 : |q l| ≤ (2⁻¹ : ℝ) ^ n := by
      have h := abs_le_of_mem_axisBox hq l
      rw [axisRad_of_ne hli] at h
      exact h
    have h2 : q l ^ 2 ≤ ((2⁻¹ : ℝ) ^ n) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_left ((monoP_le_sq hl hq1).trans h2) (hC b)
  · have hfalse : ∀ l, l ≠ i → b l = false := fun l hl => by
      cases hbl : b l
      · rfl
      · exact absurd ⟨l, hl, hbl⟩ hb
    have hb' : b = (fun _ => false) ∨ b = unitB i := by
      cases hbi : b i
      · left
        funext l
        by_cases hl : l = i
        · rw [hl, hbi]
        · exact hfalse l hl
      · right
        funext l
        by_cases hl : l = i
        · rw [hl, hbi]
          simp [unitB]
        · rw [hfalse l hl]
          simp [unitB, hl]
    rcases hb' with rfl | rfl
    · rw [h0, zero_mul, zero_mul]
    · rw [hi, zero_mul, zero_mul]

/-- Outside the cube of radius `R` the polynomial is at least `c R²`, when
`c` bounds the coefficients of the three squares from below. -/
theorem le_polyP_of_lt_norm {C : (Fin 3 → Bool) → ℝ} (hC : ∀ b, 0 ≤ C b) {c₁ : ℝ}
    (hc : ∀ i, c₁ ≤ C (unitB i)) {R : ℝ} (hR : 0 ≤ R) {q : Space}
    (hq : R < ‖q‖) : c₁ * R ^ 2 ≤ polyP C q := by
  obtain ⟨i, hi⟩ : ∃ i, R < |q i| := by
    by_contra h
    have h' : ∀ i, |q i| ≤ R := fun i => not_lt.mp fun hi => h ⟨i, hi⟩
    exact absurd ((pi_norm_le_iff_of_nonneg hR).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact h' i) (not_le.mpr hq)
  have h1 : R ^ 2 ≤ q i ^ 2 := by
    rw [← sq_abs (q i)]
    exact pow_le_pow_left₀ hR hi.le 2
  calc c₁ * R ^ 2 ≤ C (unitB i) * q i ^ 2 := mul_le_mul (hc i) h1 (by positivity) (hC _)
    _ = C (unitB i) * monoP (unitB i) q := by rw [monoP_unitB]
    _ ≤ polyP C q := coef_le_polyP hC _ q

/-! ### The coefficients of the three squares -/

/-- **If the constant term vanishes, the coefficient of each `qᵢ²` is
positive.** Otherwise `w ≥ 1 / (M d²)` near a segment of the `i`-th axis,
`d` the distance to the axis, and `w` is not locally integrable. -/
theorem SpectralDensity.coef_axis_pos (hw : SpectralDensity α k w)
    {C : (Fin 3 → Bool) → ℝ} (hC : ∀ b, 0 ≤ C b)
    (hae : ∀ᵐ q, 0 < polyP C q ∧ w q = (polyP C q)⁻¹) (h0 : C (fun _ => false) = 0)
    (i : Fin 3) : 0 < C (unitB i) := by
  by_contra hi'
  have hi : C (unitB i) = 0 := le_antisymm (not_lt.mp hi') (hC _)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ b, C b + 1 := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ b, C b := Finset.sum_nonneg fun b _ => hC b
  have hM0 : 0 < M := by
    rw [hM]
    linarith
  have hMne : M ≠ 0 := hM0.ne'
  have hint : ∀ n, IntegrableOn w (axisBox i n) := fun n =>
    hw.locallyIntegrable.integrableOn_isCompact isCompact_Icc
  have hfin : ∀ n, volume (axisBox i n) ≠ ⊤ := fun n => isCompact_Icc.measure_lt_top.ne
  have hlow : ∀ n, 8 / M ≤ ∫ q in axisBox i n, w q := fun n => by
    have hε : (0 : ℝ) < ((2⁻¹ : ℝ) ^ n) ^ 2 := by positivity
    have hconst : ∫ _ in axisBox i n, (M * ((2⁻¹ : ℝ) ^ n) ^ 2)⁻¹ = 8 / M := by
      rw [setIntegral_const, volume_real_axisBox, smul_eq_mul]
      field_simp
    rw [← hconst]
    refine setIntegral_mono_ae_restrict
      (integrableOn_const (C := (M * ((2⁻¹ : ℝ) ^ n) ^ 2)⁻¹) (hfin n)) (hint n) ?_
    refine (ae_restrict_iff' (measurableSet_axisBox i n)).mpr ?_
    filter_upwards [hae] with q ⟨hq0, hq⟩ hmem
    rw [hq]
    refine inv_anti₀ hq0 ((polyP_le_near_axis hC h0 hi hmem).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    rw [hM]
    linarith
  obtain ⟨l₀, hl₀⟩ := exists_ne i
  have hnull : volume (⋂ n, axisBox i n) = 0 :=
    measure_mono_null (iInter_axisBox_subset i hl₀) (volume_hyperplane_zero l₀)
  have hlim := tendsto_setIntegral_of_antitone (μ := volume) (f := w)
    (measurableSet_axisBox i) (antitone_axisBox i) ⟨0, hint 0⟩
  rw [setIntegral_measure_zero w hnull] at hlim
  have h8 : 8 / M ≤ 0 := ge_of_tendsto' hlim hlow
  have h8' : 0 < 8 / M := by positivity
  linarith

/-! ### The integral of the density over cubes -/

/-- One step: a bound `K` outside the cube of radius `R` controls the
integral over a larger cube. -/
theorem SpectralDensity.setIntegral_ball_le_step (hw : SpectralDensity α k w) {R R' K : ℝ}
    (hRR' : R ≤ R') (hR' : 0 ≤ R') (hK : 0 ≤ K) (hb : ∀ᵐ q, R < ‖q‖ → w q ≤ K) :
    ∫ q in Metric.closedBall (0 : Space) R', w q ≤
      (∫ q in Metric.closedBall (0 : Space) R, w q) + K * (2 * R') ^ 3 := by
  have hB : MeasurableSet (Metric.closedBall (0 : Space) R) := measurableSet_closedBall
  have hint' : IntegrableOn w (Metric.closedBall (0 : Space) R') :=
    hw.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
  have hfin : volume (Metric.closedBall (0 : Space) R') ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hI1 : IntegrableOn ((Metric.closedBall (0 : Space) R).indicator w)
      (Metric.closedBall (0 : Space) R') := hint'.indicator hB
  have hI2 : IntegrableOn (fun _ : Space => K) (Metric.closedBall (0 : Space) R') :=
    integrableOn_const (C := K) hfin
  have h1 : ∫ q in Metric.closedBall (0 : Space) R', w q ≤
      ∫ q in Metric.closedBall (0 : Space) R',
        ((Metric.closedBall (0 : Space) R).indicator w q + K) := by
    refine setIntegral_mono_ae_restrict hint' (hI1.add hI2) (ae_restrict_of_ae ?_)
    filter_upwards [hb] with q hq
    by_cases hmem : q ∈ Metric.closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hmem]
      linarith
    · rw [Set.indicator_of_notMem hmem, zero_add]
      exact hq (not_le.mp fun h => hmem (mem_closedBall_zero_iff.mpr h))
  have h2 : ∫ q in Metric.closedBall (0 : Space) R',
      ((Metric.closedBall (0 : Space) R).indicator w q + K) =
      (∫ q in Metric.closedBall (0 : Space) R, w q) + K * (2 * R') ^ 3 := by
    rw [integral_add hI1 hI2, setIntegral_indicator hB,
      Set.inter_eq_self_of_subset_right (Metric.closedBall_subset_closedBall hRR'),
      setIntegral_const, volume_real_closedBall hR', smul_eq_mul]
    ring
  exact h1.trans h2.le

/-- **The integral of a density with `w(q) ≤ 1 / (c |q|²)` over the cube of
radius `2ⁿ` is at most a constant times `2ⁿ`.** -/
theorem SpectralDensity.setIntegral_ball_le (hw : SpectralDensity α k w) {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hb : ∀ᵐ q, ∀ R : ℝ, 0 < R → R < ‖q‖ → w q ≤ (c₁ * R ^ 2)⁻¹) (n : ℕ) :
    ∫ q in Metric.closedBall (0 : Space) (2 ^ n), w q ≤
      (∫ q in Metric.closedBall (0 : Space) 1, w q) + 64 * c₁⁻¹ * 2 ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h : 0 ≤ 64 * c₁⁻¹ * 1 := by positivity
    linarith
  | succ n ih =>
    have hstep := hw.setIntegral_ball_le_step (R := 2 ^ n) (R' := 2 ^ (n + 1))
      (K := (c₁ * ((2 : ℝ) ^ n) ^ 2)⁻¹) (pow_le_pow_right₀ one_le_two (Nat.le_succ n))
      (by positivity) (by positivity)
      (by filter_upwards [hb] with q hq using hq _ (by positivity))
    have e : (c₁ * ((2 : ℝ) ^ n) ^ 2)⁻¹ * (2 * 2 ^ (n + 1)) ^ 3 = 64 * c₁⁻¹ * 2 ^ n := by
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hc : c₁ ≠ 0 := hc₁.ne'
      rw [pow_succ]
      field_simp
      ring
    have e2 : (64 : ℝ) * c₁⁻¹ * 2 ^ (n + 1) = 64 * c₁⁻¹ * 2 ^ n + 64 * c₁⁻¹ * 2 ^ n := by
      rw [pow_succ]
      ring
    rw [e] at hstep
    rw [e2]
    linarith

/-- The integral of `w` against the squared transform of the probe, from a
bound `K` on `w` outside the cube of radius `R`. -/
theorem SpectralDensity.integral_mul_probe_le (hw : SpectralDensity α k w) {R K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ᵐ q, R < ‖q‖ → w q ≤ K) {s : ℝ} (hs : 0 < s) :
    ∫ q, w q * (∏ i, sinc4 (s * q i)) ^ 2 ≤
      (∫ q in Metric.closedBall (0 : Space) R, w q) +
        K * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹) := by
  have hB : MeasurableSet (Metric.closedBall (0 : Space) R) := measurableSet_closedBall
  have hint : IntegrableOn w (Metric.closedBall (0 : Space) R) :=
    hw.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
  have hI1 : Integrable ((Metric.closedBall (0 : Space) R).indicator w) :=
    hint.integrable_indicator hB
  have hI2 : Integrable fun q : Space => K * ∏ i, sinc4 (s * q i) :=
    (integrable_prod_sinc4 hs).const_mul K
  have h1 : ∫ q, w q * (∏ i, sinc4 (s * q i)) ^ 2 ≤
      ∫ q, ((Metric.closedBall (0 : Space) R).indicator w q + K * ∏ i, sinc4 (s * q i)) := by
    refine integral_mono_ae (hw.integrable_mul_probe hs) (hI1.add hI2) ?_
    filter_upwards [hb] with q hq
    have hp0 := prod_sinc4_nonneg s q
    have hp1 := prod_sinc4_le_one s q
    have hsq := prod_sinc4_sq_le s q
    by_cases hmem : q ∈ Metric.closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hmem]
      have ha : w q * (∏ i, sinc4 (s * q i)) ^ 2 ≤ w q :=
        mul_le_of_le_one_right (hw.nonneg q) (hsq.trans hp1)
      have hc : 0 ≤ K * ∏ i, sinc4 (s * q i) := mul_nonneg hK hp0
      linarith
    · rw [Set.indicator_of_notMem hmem, zero_add]
      have hwK : w q ≤ K := hq (not_le.mp fun h => hmem (mem_closedBall_zero_iff.mpr h))
      calc w q * (∏ i, sinc4 (s * q i)) ^ 2 ≤ K * (∏ i, sinc4 (s * q i)) ^ 2 :=
            mul_le_mul_of_nonneg_right hwK (sq_nonneg _)
        _ ≤ K * ∏ i, sinc4 (s * q i) := mul_le_mul_of_nonneg_left hsq hK
  have h2 : ∫ q, ((Metric.closedBall (0 : Space) R).indicator w q +
      K * ∏ i, sinc4 (s * q i)) =
      (∫ q in Metric.closedBall (0 : Space) R, w q) +
        K * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹) := by
    rw [integral_add hI1 hI2, integral_indicator hB, integral_const_mul,
      integral_prod_sinc4 hs]
  exact h1.trans h2.le

/-! ### A density that decays like `|q|⁻²` contradicts (cone) on small scales -/

/-- The arithmetic of the last step: at `s = 2 u⁻⁴` the two bounds give a
bound on `u` that does not depend on `u`. -/
theorem small_scale_algebra {u s W₀ c₁ : ℝ} (hu : 1 ≤ u) (hs : s = 2 / u ^ 4)
    (hW : 0 ≤ W₀) (hc : 0 < c₁)
    (h : (6 ^ 6 * s ^ 3)⁻¹ * (u ^ 7)⁻¹ ≤ ((2 * Real.pi) ^ 3)⁻¹ *
      (W₀ + 64 * c₁⁻¹ * u ^ 4 +
        (c₁ * (u ^ 4) ^ 2)⁻¹ * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹))) :
    u ≤ 8 * 6 ^ 6 * (W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27)) := by
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu
  have hune : u ≠ 0 := hu0.ne'
  have hπ : 0 < Real.pi := Real.pi_pos
  have hπne : Real.pi ≠ 0 := hπ.ne'
  have hcne : c₁ ≠ 0 := hc.ne'
  have e1 : (6 ^ 6 * s ^ 3)⁻¹ * (u ^ 7)⁻¹ = u ^ 5 / (8 * 6 ^ 6) := by
    rw [hs]
    field_simp
    ring
  have e2 : ((2 * Real.pi) ^ 3)⁻¹ * (W₀ + 64 * c₁⁻¹ * u ^ 4 +
      (c₁ * (u ^ 4) ^ 2)⁻¹ * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹)) =
      W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27) * u ^ 4 := by
    rw [hs]
    field_simp
    ring
  rw [e1, e2] at h
  have hA : 0 ≤ W₀ / (8 * Real.pi ^ 3) := by positivity
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have hu4pos : 0 < u ^ 4 := by positivity
  have h' : W₀ / (8 * Real.pi ^ 3) ≤ W₀ / (8 * Real.pi ^ 3) * u ^ 4 :=
    le_mul_of_one_le_right hA hu4
  have h3 : u ^ 5 / (8 * 6 ^ 6) ≤
      (W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27)) * u ^ 4 := by
    calc u ^ 5 / (8 * 6 ^ 6)
        ≤ W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27) * u ^ 4 := h
      _ ≤ W₀ / (8 * Real.pi ^ 3) * u ^ 4 +
          c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27) * u ^ 4 := by linarith
      _ = (W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27)) * u ^ 4 := by ring
  have h4 := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * 6 ^ 6)).mp h3
  have h5 : u * u ^ 4 ≤
      8 * 6 ^ 6 * (W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27)) * u ^ 4 := by
    calc u * u ^ 4 = u ^ 5 := by ring
      _ ≤ (W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27)) * u ^ 4 *
          (8 * 6 ^ 6) := h4
      _ = 8 * 6 ^ 6 * (W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27)) *
          u ^ 4 := by ring
  exact le_of_mul_le_mul_right h5 hu4pos

/-- **A spectral density with `w(q) ≤ 1 / (c |q|²)` is excluded by (cone) on
small scales.** -/
theorem PairLimit.false_of_spectral_decay (hμ : PairLimit β (fun n => 2 ^ j n) α k)
    (hβ : 0 ≤ β) (hj : Tendsto j atTop atTop) (hsc : ∀ n, IsScale β (j n))
    (hw : SpectralDensity α k w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hb : ∀ᵐ q, ∀ R : ℝ, 0 < R → R < ‖q‖ → w q ≤ (c₁ * R ^ 2)⁻¹) : False := by
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = ∫ q in Metric.closedBall (0 : Space) 1, w q := ⟨_, rfl⟩
  have hW₀0 : 0 ≤ W₀ := by
    rw [hW₀]
    exact setIntegral_nonneg measurableSet_closedBall fun q _ => hw.nonneg q
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (8 * 6 ^ 6 * (W₀ / (8 * Real.pi ^ 3) + c₁⁻¹ * (8 / Real.pi ^ 3 + 1 / 27)))
    (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 ^ m := ⟨_, rfl⟩
  rw [← hu] at hm
  have hu1 : 1 ≤ u := by
    rw [hu]
    exact one_le_pow₀ one_le_two
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hune : u ≠ 0 := hu0.ne'
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = 2 / u ^ 4 := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hs_def]
    positivity
  have hpow4 : (2 : ℝ) ^ (4 * m) = u ^ 4 := by rw [hu, ← pow_mul, mul_comm]
  have hpow7 : (2 : ℝ) ^ (7 * m) = u ^ 7 := by rw [hu, ← pow_mul, mul_comm]
  have hhalf : s / 2 = ((2 : ℝ) ^ (4 * m))⁻¹ := by
    rw [hs_def, hpow4]
    field_simp
  obtain ⟨hf, hfc, hf0⟩ := crossCorr_probe_facts hs
  have hcone := hμ.cone_small hβ hj hsc (4 * m) (c := (6 ^ 6 * s ^ 3)⁻¹) (by positivity)
    hf hfc hf0 fun x hx => crossCorr_probe_ge hs (by
      rw [hhalf]
      exact hx)
  rw [two_rpow_neg_seven_fourths_mul, hpow7] at hcone
  have hupper : covForm α k (probe s) (probe s) ≤ ((2 * Real.pi) ^ 3)⁻¹ *
      (W₀ + 64 * c₁⁻¹ * u ^ 4 +
        (c₁ * (u ^ 4) ^ 2)⁻¹ * ((4 * Real.pi / 3) ^ 3 * (s ^ 3)⁻¹)) := by
    rw [hw.covForm_probe hs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hw.integral_mul_probe_le (R := u ^ 4) (K := (c₁ * (u ^ 4) ^ 2)⁻¹)
      (by positivity) (by filter_upwards [hb] with q hq using hq _ (by positivity)) hs
    have h2 := hw.setIntegral_ball_le hc₁ hb (4 * m)
    rw [hpow4, ← hW₀] at h2
    linarith
  exact absurd (small_scale_algebra hu1 hs_def hW₀0 hc₁ (hcone.trans hupper)) (not_le.mpr hm)

/-! ### No polynomial is the inverse of the density -/

/-- **The last paragraph of Section 11.** Along radii that satisfy (20), the
inverse of the spectral density of a limiting pair measure does not agree
almost everywhere with a polynomial that is even and of degree at most two in
each coordinate. -/
theorem PairLimit.false_of_inv_eq_polyP (hμ : PairLimit β (fun n => 2 ^ j n) α k)
    (hβ : 0 ≤ β) (hj : Tendsto j atTop atTop) (hsc : ∀ n, IsScale β (j n))
    (hw : SpectralDensity α k w) {C : (Fin 3 → Bool) → ℝ}
    (hP : ∀ᵐ q, (w q)⁻¹ = polyP C q) : False := by
  have hC := coef_nonneg_of_polyP_nonneg (hw.polyP_nonneg_of_ae hP)
  have hae := hw.ae_eq_inv_polyP hP
  rcases (hC fun _ => false).eq_or_lt with h0 | h0
  · have hpos : ∀ i, 0 < C (unitB i) := fun i => hw.coef_axis_pos hC hae h0.symm i
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 3 => C (unitB i))
      Finset.univ_nonempty
    refine hμ.false_of_spectral_decay hβ hj hsc hw (hpos i₀) ?_
    filter_upwards [hae] with q ⟨hq0, hq⟩ R hR hRq
    rw [hq]
    exact inv_anti₀ (mul_pos (hpos i₀) (by positivity))
      (le_polyP_of_lt_norm hC (fun i => hi₀ i (Finset.mem_univ i)) hR.le hRq)
  · refine hμ.false_of_spectral_bounded hβ hsc hw (K₀ := (C fun _ => false)⁻¹)
      (inv_nonneg.mpr h0.le) ?_
    filter_upwards [hae] with q ⟨hq0, hq⟩
    rw [hq]
    refine inv_anti₀ h0 ?_
    have h := coef_le_polyP hC (fun _ => false) q
    rw [monoP_false, mul_one] at h
    exact h

end Cone

/-! ### Theorem 1.2 -/

/-- **The pointwise bound (3) on the radii that satisfy (20), from the three
published inputs.** At a critical coupling, if the spatial comparison (I1)
holds there, the transfer moments (I2) hold below it and the sliding bound
(I3) holds there, then the bound (3) holds on the radii `2^j` with (20). -/
theorem pointwiseOn_scale_of_inputs {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) :
    PointwiseOn β (IsScale β) := by
  by_contra hne
  obtain ⟨j, α, k, hj, hsc, hB, hμ, -, hP, -⟩ :=
    exists_tight_of_not_pointwiseOn hcrit hS hT hSl hne
  have hβ := hcrit.nonneg
  have hA : AxialRegular β := AxialRegular.of_transferMoments_below hcrit.1 hT
  have hR : Tendsto (fun n => 2 ^ j n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_of_lt (j n).lt_two_pow_self) hj
  obtain ⟨w, hw, hsymm⟩ := exists_symm_spectralDensity hcrit hS hT hSl hμ hR
  have hsym : ∀ q, w (-q) = w q := fun q => by rw [neg_eq_reflS, hsymm, hsymm, hsymm]
  have hloc : LocalInverse w := fun ρ hρ Ψb Φb Ψd Φd hb hd hbs hds =>
    hw.integral_mul_inv_eq_zero hsym hμ hβ hS hA hSl hR hP hB hρ hb hd hbs hds
  obtain ⟨C, hC⟩ := hw.exists_inv_eq_polyP hloc hsymm
  exact hμ.false_of_inv_eq_polyP hβ hj hsc hw hC

/-- **The pointwise bound (3) at a critical coupling, from the three
published inputs**: on the radii that satisfy (19) by
`pointwiseOn_record_of_inputs` and on those that satisfy (20) by
`pointwiseOn_scale_of_inputs`. -/
theorem pointwiseBound_of_inputs {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) :
    PointwiseBound β :=
  pointwiseBound_of_scale hcrit.1 hS hT (pointwiseOn_scale_of_inputs hcrit hS hT hSl)

/-- **Theorem 1.2 from the three published inputs.** If, at every critical
coupling, the spatial comparison (I1) and the sliding bound (I3) hold and the
transfer moments (I2) hold at the smaller couplings, then the fourth cumulant
of the critical model is bounded as in Theorem 1.2. -/
theorem fourthCumulantStatement_of_inputs
    (hS : ∀ β : ℝ, IsCritical β → SpatialComparison β)
    (hT : ∀ β : ℝ, IsCritical β → ∀ β', 0 ≤ β' → β' < β → TransferMoments β')
    (hSl : ∀ β : ℝ, IsCritical β → SlidingBound β) : FourthCumulantStatement :=
  fourthCumulantStatement_of_scale hS hT fun β hβ =>
    pointwiseOn_scale_of_inputs hβ (hS β hβ) (hT β hβ) (hSl β hβ)

end HigherVoa.Ising
