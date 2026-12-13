module

public import HigherVoa.Ising.SpectralSpace
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The inverse of the spectral density is a polynomial

This file formalizes the second step of Section 11 of the manuscript: from
(inverse),

`∫ b̂(q) d̂(q) / w(q) dq = 0` for `b` and `d` with separated supports,

the inverse transform of `1 / w` is supported at the origin, and `1 / w`
grows at most like `∏ᵢ (1 + qᵢ²)`, so `1 / w` is a polynomial.

The manuscript quotes the structure of distributions supported at a point.
Here the step is proved with the cubic B-spline of `SplineProbe` in place of
Schwartz tests, and the conclusion is the form that the growth bound gives
at once: `1 / w` agrees almost everywhere with a polynomial of degree at most
two in each coordinate, even in each coordinate.

The steps are these.

* (inverse) is taken as a hypothesis on `w` (`LocalInverse`). Letting the
  inner function shrink to a point gives `∫ ∏ᵢ φᵢ(qᵢ) / w(q) dq = 0` for a
  product whose inverse transform vanishes near a coordinate hyperplane
  through the origin (`SpectralDensity.integral_inv_mul_prod_eq_zero`).
* A polynomial `P` with coefficients `coef w` is chosen so that `1 / w − P`
  integrates to zero against the eight products of the units of
  `SplineProbe`.
* A translate of the spline is its jet at zero, written with the units, plus
  a function that vanishes near zero. So `1 / w − P` integrates to zero
  against `∏ᵢ sinc4(qᵢ) cos(aᵢ qᵢ)` for `a` off the knots, hence for all `a`
  by continuity.
* `w` is even in each coordinate, so these are all the Fourier coefficients
  of the integrable function `(1 / w − P) ∏ᵢ sinc4(qᵢ)`, which vanishes
  almost everywhere.

## Main statements

* `LocalInverse`: (inverse) as a property of `w`.
* `SpectralDensity.integral_inv_mul_prod_eq_zero`: (inverse) for products.
* `SpectralDensity.exists_inv_eq_polyP`: `1 / w = polyP C` almost everywhere.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

variable {α : ℝ} {k w : Space → ℝ}

/-- **(inverse) as a property of `w`.** `∫ Φ_b Φ_d / w = 0` whenever
`(Ψ_b, Φ_b)` and `(Ψ_d, Φ_d)` are pairs of a function and its transform,
`Ψ_b` is supported in the cube of radius `ρ / 2` and `Ψ_d` vanishes on the
cube of radius `2ρ`. -/
def LocalInverse (w : Space → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ Ψb Φb Ψd Φd : Space → ℝ, Rep Ψb Φb → Rep Ψd Φd →
    (∀ x, ρ / 2 < ‖x‖ → Ψb x = 0) → (∀ x, ‖x‖ ≤ 2 * ρ → Ψd x = 0) →
    ∫ q, Φb q * Φd q * (w q)⁻¹ = 0

/-! ### Growth and integrability -/

/-- A function of growth `∏ᵢ (1 + qᵢ²)` times a function of decay
`∏ᵢ (1 + qᵢ²)⁻²` is integrable. -/
theorem integrable_mul_of_growth {S Φ : Space → ℝ} (hSm : AEStronglyMeasurable S volume)
    {C : ℝ} (hSb : ∀ᵐ q, |S q| * lorentz q ≤ C) (hΦ : Continuous Φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q, |Φ q| ≤ M * lorentz q ^ 2) : Integrable fun q => S q * Φ q := by
  refine Integrable.mono' (integrable_lorentz.const_mul (C * M))
    (hSm.mul hΦ.aestronglyMeasurable) ?_
  filter_upwards [hSb] with q hq
  have hl := lorentz_pos q
  rw [Real.norm_eq_abs, abs_mul]
  calc |S q| * |Φ q| ≤ |S q| * (M * lorentz q ^ 2) :=
        mul_le_mul_of_nonneg_left (hM q) (abs_nonneg _)
    _ = |S q| * lorentz q * (M * lorentz q) := by ring
    _ ≤ C * (M * lorentz q) := mul_le_mul_of_nonneg_right hq (mul_nonneg hM0 hl.le)
    _ = C * M * lorentz q := by ring

/-- `1 / w` grows at most like `∏ᵢ (1 + qᵢ²)`: the lower bound (spec). -/
theorem SpectralDensity.ae_abs_inv_mul_lorentz_le (hw : SpectralDensity α k w) :
    ∃ C : ℝ, ∀ᵐ q, |(w q)⁻¹| * lorentz q ≤ C := by
  obtain ⟨c, hc, hlow⟩ := hw.lower
  refine ⟨c⁻¹, ?_⟩
  filter_upwards [hlow] with q hq
  have hl := lorentz_pos q
  have hwq : 0 < w q := lt_of_lt_of_le (mul_pos hc hl) hq
  rw [abs_of_nonneg (inv_nonneg.mpr hwq.le), inv_mul_le_iff₀ hwq, ← div_eq_mul_inv,
    le_div_iff₀ hc]
  linarith

theorem SpectralDensity.integrable_inv_mul_prod (hw : SpectralDensity α k w)
    {ψ φ : Fin 3 → ℝ → ℝ} (h : ∀ i, InvPair (ψ i) (φ i)) :
    Integrable fun q : Space => (w q)⁻¹ * ∏ i, φ i (q i) := by
  obtain ⟨C, hC⟩ := hw.ae_abs_inv_mul_lorentz_le
  obtain ⟨M, hM0, hM⟩ := (Rep.of_invPair h).exists_bound
  exact integrable_mul_of_growth hw.measurable.inv.aestronglyMeasurable hC
    (Rep.of_invPair h).continuous hM0 hM

/-! ### (inverse) for products -/

/-- Scales below `δ / 8` that tend to zero. -/
def probeScale (δ : ℝ) (n : ℕ) : ℝ := δ / 8 * (1 / ((n : ℝ) + 1))

theorem probeScale_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : 0 < probeScale δ n := by
  unfold probeScale
  positivity

theorem probeScale_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : probeScale δ n ≤ δ / 8 := by
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc probeScale δ n = δ / 8 * (1 / ((n : ℝ) + 1)) := rfl
    _ ≤ δ / 8 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = δ / 8 := mul_one _

theorem tendsto_probeScale (δ : ℝ) : Tendsto (probeScale δ) atTop (𝓝 0) := by
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 8)
  rw [mul_zero] at h1
  exact h1

theorem tendsto_prod_sinc4 (δ : ℝ) (q : Space) :
    Tendsto (fun n => ∏ i, sinc4 (probeScale δ n * q i)) atTop (𝓝 1) := by
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Tendsto (fun n => sinc4 (probeScale δ n * q i)) atTop (𝓝 1) := fun i _ => by
    have h2 : Tendsto (fun n => probeScale δ n * q i) atTop (𝓝 (0 * q i)) :=
      (tendsto_probeScale δ).mul_const (q i)
    have h3 := (continuous_sinc4.tendsto (0 * q i)).comp h2
    rw [zero_mul, sinc4_zero] at h3
    exact h3
  have h4 := tendsto_finsetProd (Finset.univ : Finset (Fin 3)) h1
  rw [Finset.prod_const_one] at h4
  exact h4

theorem abs_prod_sinc4_le_one (s : ℝ) (q : Space) : |∏ i, sinc4 (s * q i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => by
    rw [abs_sinc4]
    exact sinc4_le_one _

/-- **(inverse) for products.** If the inverse transform `∏ᵢ ψᵢ(xᵢ)` of
`∏ᵢ φᵢ(qᵢ)` vanishes for `|x_{i₀}| ≤ δ`, then `∫ ∏ᵢ φᵢ(qᵢ) / w(q) dq = 0`:
this is (inverse) with the inner function shrunk to a point. -/
theorem SpectralDensity.integral_inv_mul_prod_eq_zero (hw : SpectralDensity α k w)
    (hloc : LocalInverse w) {ψ φ : Fin 3 → ℝ → ℝ} (h : ∀ i, InvPair (ψ i) (φ i))
    {i₀ : Fin 3} {δ : ℝ} (hδ : 0 < δ) (hz : ∀ x, |x| ≤ δ → ψ i₀ x = 0) :
    ∫ q : Space, (w q)⁻¹ * ∏ i, φ i (q i) = 0 := by
  have hd : Rep (fun x : Space => ∏ i, ψ i (x i)) fun q => ∏ i, φ i (q i) := Rep.of_invPair h
  have hds : ∀ x : Space, ‖x‖ ≤ 2 * (δ / 2) → ∏ i, ψ i (x i) = 0 := fun x hx => by
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) (hz _ ?_)
    have h1 := norm_le_pi_norm x i₀
    rw [Real.norm_eq_abs] at h1
    linarith
  have hzero : ∀ n, ∫ q : Space,
      (∏ i, sinc4 (probeScale δ n * q i)) * (∏ i, φ i (q i)) * (w q)⁻¹ = 0 := fun n =>
    hloc (δ / 2) (half_pos hδ) (probe (probeScale δ n))
      (fun q => ∏ i, sinc4 (probeScale δ n * q i)) _ _ (rep_probe (probeScale_pos hδ n)) hd
      (fun x hx => by
        by_contra hne
        have h1 := suppIn_probe (probeScale_pos hδ n) x hne
        have h2 : ‖x‖ ≤ δ / 2 / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
          rw [Real.norm_eq_abs]
          linarith [h1 i, probeScale_le hδ n]
        linarith) hds
  have hint := hw.integrable_inv_mul_prod h
  have hlim : Tendsto (fun n => ∫ q : Space,
      (∏ i, sinc4 (probeScale δ n * q i)) * (∏ i, φ i (q i)) * (w q)⁻¹) atTop
      (𝓝 (∫ q : Space, (w q)⁻¹ * ∏ i, φ i (q i))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun q => |(w q)⁻¹ * ∏ i, φ i (q i)|) (fun n => ?_) hint.abs
      (fun n => Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
    · exact ((continuous_finsetProd _ fun i _ => continuous_sinc4.comp
        (continuous_const.mul (continuous_apply i))).mul
          hd.continuous).aestronglyMeasurable.mul hw.measurable.inv.aestronglyMeasurable
    · have e : (∏ i, sinc4 (probeScale δ n * q i)) * (∏ i, φ i (q i)) * (w q)⁻¹ =
          (∏ i, sinc4 (probeScale δ n * q i)) * ((w q)⁻¹ * ∏ i, φ i (q i)) := by ring
      rw [Real.norm_eq_abs, e, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_prod_sinc4_le_one _ q)
    · have h5 := (tendsto_prod_sinc4 δ q).mul_const ((w q)⁻¹ * ∏ i, φ i (q i))
      rw [one_mul] at h5
      refine h5.congr fun n => ?_
      ring
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Polynomials of degree at most two in each coordinate -/

theorem mono_nonneg (b : Bool) (x : ℝ) : 0 ≤ mono b x := by
  cases b
  · simp only [mono, Bool.false_eq_true, ↓reduceIte]
    exact zero_le_one
  · simp only [mono, ↓reduceIte]
    exact sq_nonneg x

theorem mono_le (b : Bool) (x : ℝ) : mono b x ≤ 1 + x ^ 2 := by
  cases b
  · simp only [mono, Bool.false_eq_true, ↓reduceIte]
    linarith [sq_nonneg x]
  · simp only [mono, ↓reduceIte]
    linarith

theorem mono_neg (b : Bool) (x : ℝ) : mono b (-x) = mono b x := by
  cases b
  · simp only [mono, Bool.false_eq_true, ↓reduceIte]
  · simp only [mono, ↓reduceIte, neg_sq]

theorem continuous_mono (b : Bool) : Continuous (mono b) := by
  cases b
  · have e : mono false = fun _ => 1 := by
      funext x
      simp only [mono, Bool.false_eq_true, ↓reduceIte]
    rw [e]
    exact continuous_const
  · have e : mono true = fun x => x ^ 2 := by
      funext x
      simp only [mono, ↓reduceIte]
    rw [e]
    exact continuous_pow 2

/-- The monomial `∏ᵢ qᵢ^{2 bᵢ}`. -/
def monoP (b : Fin 3 → Bool) (q : Space) : ℝ := ∏ i, mono (b i) (q i)

/-- The polynomial `∑_b C_b ∏ᵢ qᵢ^{2 bᵢ}`, of degree at most two in each
coordinate and even in each coordinate. -/
def polyP (C : (Fin 3 → Bool) → ℝ) (q : Space) : ℝ := ∑ b, C b * monoP b q

theorem monoP_nonneg (b : Fin 3 → Bool) (q : Space) : 0 ≤ monoP b q :=
  Finset.prod_nonneg fun _ _ => mono_nonneg _ _

theorem continuous_monoP (b : Fin 3 → Bool) : Continuous (monoP b) := by
  unfold monoP
  exact continuous_finsetProd _ fun i _ => (continuous_mono (b i)).comp (continuous_apply i)

theorem continuous_polyP (C : (Fin 3 → Bool) → ℝ) : Continuous (polyP C) := by
  unfold polyP
  exact continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_monoP b)

theorem monoP_mul_lorentz_le (b : Fin 3 → Bool) (q : Space) : monoP b q * lorentz q ≤ 1 := by
  unfold monoP lorentz
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun i _ => mul_nonneg (mono_nonneg _ _) (by positivity))
    fun i _ => ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact mono_le _ _

theorem abs_polyP_mul_lorentz_le (C : (Fin 3 → Bool) → ℝ) (q : Space) :
    |polyP C q| * lorentz q ≤ ∑ b, |C b| := by
  have hl := lorentz_pos q
  have h1 : |polyP C q| ≤ ∑ b, |C b * monoP b q| := Finset.abs_sum_le_sum_abs _ _
  calc |polyP C q| * lorentz q ≤ (∑ b, |C b * monoP b q|) * lorentz q :=
        mul_le_mul_of_nonneg_right h1 hl.le
    _ = ∑ b, |C b| * (monoP b q * lorentz q) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (monoP_nonneg b q), mul_assoc]
    _ ≤ ∑ b, |C b| * 1 := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (monoP_mul_lorentz_le b q) (abs_nonneg _)
    _ = ∑ b, |C b| := by simp only [mul_one]

theorem integrable_polyP_mul_prod (C : (Fin 3 → Bool) → ℝ) {ψ φ : Fin 3 → ℝ → ℝ}
    (h : ∀ i, InvPair (ψ i) (φ i)) :
    Integrable fun q : Space => polyP C q * ∏ i, φ i (q i) := by
  obtain ⟨M, hM0, hM⟩ := (Rep.of_invPair h).exists_bound
  exact integrable_mul_of_growth (continuous_polyP C).aestronglyMeasurable
    (Eventually.of_forall fun q => abs_polyP_mul_lorentz_le C q)
    (Rep.of_invPair h).continuous hM0 hM

theorem InvPair.integrable_mono_mul {ψ φ : ℝ → ℝ} (h : InvPair ψ φ) (b : Bool) :
    Integrable fun t => mono b t * φ t := by
  cases b
  · simp only [mono, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact h.integrable
  · simp only [mono, ↓reduceIte]
    exact h.integrable_sq_mul

/-- The integral of a polynomial against a product is a combination of
products of moments. -/
theorem integral_polyP_mul_prod (C : (Fin 3 → Bool) → ℝ) {ψ φ : Fin 3 → ℝ → ℝ}
    (h : ∀ i, InvPair (ψ i) (φ i)) :
    ∫ q : Space, polyP C q * ∏ i, φ i (q i) =
      ∑ b, C b * ∏ i, ∫ t, mono (b i) t * φ i t := by
  have e : ∀ q : Space, polyP C q * ∏ i, φ i (q i) =
      ∑ b : Fin 3 → Bool, C b * ∏ i, mono (b i) (q i) * φ i (q i) := fun q => by
    rw [polyP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [monoP, mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [e]
  rw [integral_finsetSum _ fun b _ => (integrable_prod_fin3 fun i =>
    (h i).integrable_mono_mul (b i)).const_mul (C b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, integral_prod_fin3 fun i t => mono (b i) t * φ i t]

/-- The moments of the units: `∫ t^{2β'} u_β(t) dt = κ_β δ_{β β'}`. -/
theorem integral_mono_mul_unitPhi (β β' : Bool) :
    ∫ t, mono β' t * unitPhi β t = if β' = β then kappa β' else 0 := by
  obtain ⟨δ, hδ, hloc⟩ := exists_unitPsi_local β
  have h := (invPair_unit β).integral_mono_mul (c := fun β'' => if β'' = β then 1 else 0) hδ
    (fun x hx => by
      rw [hloc x hx]
      cases β <;> simp [mono]) β'
  rw [h]
  simp only [mul_ite, mul_one, mul_zero]

/-- The integral of a polynomial against a product of units is a
coefficient. -/
theorem integral_polyP_mul_unit (C : (Fin 3 → Bool) → ℝ) (b : Fin 3 → Bool) :
    ∫ q : Space, polyP C q * ∏ i, unitPhi (b i) (q i) = C b * ∏ i, kappa (b i) := by
  rw [integral_polyP_mul_prod C (ψ := fun i => unitPsi (b i)) (φ := fun i => unitPhi (b i))
    fun i => invPair_unit (b i), Finset.sum_eq_single b]
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [integral_mono_mul_unitPhi, ite_eq_left rfl]
  · intro b' _ hb'
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb'
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rw [integral_mono_mul_unitPhi, ite_eq_right hi]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-! ### The coefficients -/

/-- The coefficients of the polynomial: `1 / w` tested against the units. -/
def coef (w : Space → ℝ) (b : Fin 3 → Bool) : ℝ :=
  (∫ q : Space, (w q)⁻¹ * ∏ i, unitPhi (b i) (q i)) / ∏ i, kappa (b i)

theorem sub_mul_prod_eq (C : (Fin 3 → Bool) → ℝ) (φ : Fin 3 → ℝ → ℝ) :
    (fun q : Space => ((w q)⁻¹ - polyP C q) * ∏ i, φ i (q i)) =
      fun q => (w q)⁻¹ * ∏ i, φ i (q i) - polyP C q * ∏ i, φ i (q i) := by
  funext q
  ring

theorem SpectralDensity.integrable_sub_polyP_mul_prod (hw : SpectralDensity α k w)
    (C : (Fin 3 → Bool) → ℝ) {ψ φ : Fin 3 → ℝ → ℝ} (h : ∀ i, InvPair (ψ i) (φ i)) :
    Integrable fun q : Space => ((w q)⁻¹ - polyP C q) * ∏ i, φ i (q i) := by
  rw [sub_mul_prod_eq]
  exact (hw.integrable_inv_mul_prod h).sub (integrable_polyP_mul_prod C h)

theorem SpectralDensity.integral_sub_polyP_mul_prod (hw : SpectralDensity α k w)
    (C : (Fin 3 → Bool) → ℝ) {ψ φ : Fin 3 → ℝ → ℝ} (h : ∀ i, InvPair (ψ i) (φ i)) :
    ∫ q : Space, ((w q)⁻¹ - polyP C q) * ∏ i, φ i (q i) =
      (∫ q : Space, (w q)⁻¹ * ∏ i, φ i (q i)) -
        ∑ b, C b * ∏ i, ∫ t, mono (b i) t * φ i t := by
  rw [sub_mul_prod_eq, integral_sub (hw.integrable_inv_mul_prod h)
    (integrable_polyP_mul_prod C h), integral_polyP_mul_prod C h]

/-- `1 / w − P` integrates to zero against the products of units. -/
theorem SpectralDensity.integral_sub_polyP_mul_unit (hw : SpectralDensity α k w)
    (b : Fin 3 → Bool) :
    ∫ q : Space, ((w q)⁻¹ - polyP (coef w) q) * ∏ i, unitPhi (b i) (q i) = 0 := by
  have hκ : ∏ i, kappa (b i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => kappa_ne_zero _
  rw [sub_mul_prod_eq, integral_sub
    (hw.integrable_inv_mul_prod (ψ := fun i => unitPsi (b i)) (φ := fun i => unitPhi (b i))
      fun i => invPair_unit (b i))
    (integrable_polyP_mul_prod _ (ψ := fun i => unitPsi (b i)) (φ := fun i => unitPhi (b i))
      fun i => invPair_unit (b i)), integral_polyP_mul_unit, coef, div_mul_cancel₀ _ hκ,
    sub_self]

/-- `1 / w − P` integrates to zero against a product whose inverse transform
vanishes near a coordinate hyperplane through the origin, for every
polynomial `P`. -/
theorem SpectralDensity.integral_sub_polyP_mul_prod_eq_zero (hw : SpectralDensity α k w)
    (hloc : LocalInverse w) (C : (Fin 3 → Bool) → ℝ) {ψ φ : Fin 3 → ℝ → ℝ}
    (h : ∀ i, InvPair (ψ i) (φ i)) {i₀ : Fin 3} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ x, |x| ≤ δ → ψ i₀ x = 0) :
    ∫ q : Space, ((w q)⁻¹ - polyP C q) * ∏ i, φ i (q i) = 0 := by
  rw [hw.integral_sub_polyP_mul_prod C h, hw.integral_inv_mul_prod_eq_zero hloc h hδ hz,
    zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h0 : ∫ t, mono (b i₀) t * φ i₀ t = 0 := by
    rw [(h i₀).integral_mono_mul (c := fun _ => 0) hδ (fun x hx => by
      rw [hz x hx]
      simp) (b i₀)]
    exact mul_zero _
  rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]

/-! ### The three parts of a translate -/

/-- The parts of `splineShift a`: the defect (`none`) and the two terms of
its jet at zero (`some β`). -/
def partPsi (c : Option Bool) (a x : ℝ) : ℝ :=
  match c with
  | none => defectPsi a x
  | some β => jetc β a * unitPsi β x

/-- The transforms of the parts. -/
def partPhi (c : Option Bool) (a t : ℝ) : ℝ :=
  match c with
  | none => defectPhi a t
  | some β => jetc β a * unitPhi β t

theorem invPair_part (c : Option Bool) (a : ℝ) : InvPair (partPsi c a) (partPhi c a) := by
  cases c with
  | none => exact (invPair_defect a).congr (fun _ => rfl) fun _ => rfl
  | some β =>
    exact ((invPair_unit β).const_mul (jetc β a)).congr (fun _ => rfl) fun _ => rfl

theorem sum_partPhi (a t : ℝ) : ∑ c, partPhi c a t = sincShift a t := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [partPhi, defectPhi]
  ring

/-- **Translates off the knots.** `1 / w − P` integrates to zero against
`∏ᵢ 2 cos(aᵢ qᵢ) sinc4(qᵢ)` when no `aᵢ` is one of `0, ±1, ±2`. -/
theorem SpectralDensity.integral_sub_polyP_mul_sincShift (hw : SpectralDensity α k w)
    (hloc : LocalInverse w) {a : Fin 3 → ℝ} (ha0 : ∀ i, a i ≠ 0) (ha1 : ∀ i, |a i| ≠ 1)
    (ha2 : ∀ i, |a i| ≠ 2) :
    ∫ q : Space, ((w q)⁻¹ - polyP (coef w) q) * ∏ i, sincShift (a i) (q i) = 0 := by
  have e : ∀ q : Space, ((w q)⁻¹ - polyP (coef w) q) * ∏ i, sincShift (a i) (q i) =
      ∑ c : Fin 3 → Option Bool,
        ((w q)⁻¹ - polyP (coef w) q) * ∏ i, partPhi (c i) (a i) (q i) := fun q => by
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun i c => partPhi c (a i) (q i)]
    simp only [sum_partPhi]
  simp_rw [e]
  rw [integral_finsetSum _ fun c _ => hw.integrable_sub_polyP_mul_prod (coef w)
    (ψ := fun i => partPsi (c i) (a i)) (φ := fun i => partPhi (c i) (a i))
    fun i => invPair_part (c i) (a i)]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : ∃ i, c i = none
  · obtain ⟨i₀, hi₀⟩ := hc
    obtain ⟨δ, hδ, hz⟩ := exists_defectPsi_local (ha0 i₀) (ha1 i₀) (ha2 i₀)
    exact hw.integral_sub_polyP_mul_prod_eq_zero hloc (coef w)
      (ψ := fun i => partPsi (c i) (a i)) (φ := fun i => partPhi (c i) (a i))
      (fun i => invPair_part (c i) (a i)) (i₀ := i₀) hδ fun x hx => by
        show partPsi (c i₀) (a i₀) x = 0
        rw [hi₀]
        exact hz x hx
  · have hc' : ∀ i, c i ≠ none := fun i hi => hc ⟨i, hi⟩
    choose b hb using fun i => Option.ne_none_iff_exists'.mp (hc' i)
    have e2 : (fun q : Space =>
        ((w q)⁻¹ - polyP (coef w) q) * ∏ i, partPhi (c i) (a i) (q i)) =
        fun q => (∏ i, jetc (b i) (a i)) *
          (((w q)⁻¹ - polyP (coef w) q) * ∏ i, unitPhi (b i) (q i)) := by
      funext q
      have e3 : ∏ i, partPhi (c i) (a i) (q i) =
          (∏ i, jetc (b i) (a i)) * ∏ i, unitPhi (b i) (q i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hb i]
        rfl
      rw [e3]
      ring
    rw [e2, integral_const_mul, hw.integral_sub_polyP_mul_unit b, mul_zero]

/-! ### All frequencies -/

/-- `1 / w` minus the polynomial, times the transform of the spline. -/
def defectFun (w : Space → ℝ) (q : Space) : ℝ :=
  ((w q)⁻¹ - polyP (coef w) q) * ∏ i, sinc4 (q i)

theorem SpectralDensity.integrable_defectFun (hw : SpectralDensity α k w) :
    Integrable (defectFun w) :=
  hw.integrable_sub_polyP_mul_prod (coef w) (ψ := fun _ => spline) (φ := fun _ => sinc4)
    fun _ => invPair_spline

theorem prod_sincShift (a q : Space) :
    ∏ i, sincShift (a i) (q i) = 8 * ((∏ i, sinc4 (q i)) * ∏ i, Real.cos (a i * q i)) := by
  simp only [sincShift, Fin.prod_univ_three]
  ring

theorem continuous_integral_mul_prod_cos {F : Space → ℝ} (hF : Integrable F) :
    Continuous fun a : Space => ∫ q : Space, F q * ∏ i, Real.cos (a i * q i) := by
  refine continuous_of_dominated (F := fun (a q : Space) => F q * ∏ i, Real.cos (a i * q i))
    (bound := fun q => |F q|)
    (fun a => hF.aestronglyMeasurable.mul (continuous_finsetProd _ fun i _ =>
      Real.continuous_cos.comp (continuous_const.mul (continuous_apply i))).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun q => ?_) hF.abs
    (Eventually.of_forall fun q => continuous_const.mul (continuous_finsetProd _ fun i _ =>
      Real.continuous_cos.comp ((continuous_apply i).mul continuous_const)))
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => Real.abs_cos_le_one _

/-- The frequencies off the knots are dense. -/
theorem dense_generic : Dense {a : Space | ∀ i, a i ≠ 0 ∧ |a i| ≠ 1 ∧ |a i| ≠ 2} := by
  have hT : Dense ({0, 1, -1, 2, -2} : Set ℝ)ᶜ :=
    Set.Countable.dense_compl ℝ (Set.toFinite _).countable
  refine (dense_pi Set.univ fun (_ : Fin 3) _ => hT).mono fun a ha i => ?_
  have h := ha i (Set.mem_univ i)
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  refine ⟨h.1, fun h1 => ?_, fun h2 => ?_⟩
  · rcases eq_or_eq_neg_of_abs_eq h1 with h3 | h3
    · exact h.2.1 h3
    · exact h.2.2.1 h3
  · rcases eq_or_eq_neg_of_abs_eq h2 with h3 | h3
    · exact h.2.2.2.1 h3
    · exact h.2.2.2.2 h3

/-- `(1 / w − P) ∏ᵢ sinc4(qᵢ)` integrates to zero against every product of
cosines. -/
theorem SpectralDensity.integral_defectFun_mul_prod_cos (hw : SpectralDensity α k w)
    (hloc : LocalInverse w) (a : Space) :
    ∫ q : Space, defectFun w q * ∏ i, Real.cos (a i * q i) = 0 := by
  have hgen : ∀ a : Space, (∀ i, a i ≠ 0 ∧ |a i| ≠ 1 ∧ |a i| ≠ 2) →
      ∫ q : Space, defectFun w q * ∏ i, Real.cos (a i * q i) = 0 := fun a ha => by
    have h := hw.integral_sub_polyP_mul_sincShift hloc (fun i => (ha i).1)
      (fun i => (ha i).2.1) fun i => (ha i).2.2
    have e : (fun q : Space => ((w q)⁻¹ - polyP (coef w) q) * ∏ i, sincShift (a i) (q i)) =
        fun q => 8 * (defectFun w q * ∏ i, Real.cos (a i * q i)) := by
      funext q
      rw [prod_sincShift, defectFun]
      ring
    rw [e, integral_const_mul] at h
    linarith
  have h := Continuous.ext_on dense_generic
    (continuous_integral_mul_prod_cos hw.integrable_defectFun)
    (continuous_const (y := (0 : ℝ))) fun a ha => hgen a ha
  exact congrFun h a

/-! ### Evenness in each coordinate -/

theorem reflS_apply_self (i : Fin 3) (q : Space) : reflS i q i = -q i := by
  simp [reflS]

theorem reflS_apply_of_ne {i j : Fin 3} (h : j ≠ i) (q : Space) : reflS i q j = q j := by
  simp [reflS, h]

theorem prod_comp_reflS {g : Fin 3 → ℝ → ℝ} (hg : ∀ j t, g j (-t) = g j t) (i : Fin 3)
    (q : Space) : ∏ j, g j (reflS i q j) = ∏ j, g j (q j) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  show g j (if j = i then -q j else q j) = g j (q j)
  split_ifs
  · exact hg j _
  · rfl

theorem monoP_reflS (b : Fin 3 → Bool) (i : Fin 3) (q : Space) :
    monoP b (reflS i q) = monoP b q :=
  prod_comp_reflS (g := fun j => mono (b j)) (fun j t => mono_neg (b j) t) i q

theorem polyP_reflS (C : (Fin 3 → Bool) → ℝ) (i : Fin 3) (q : Space) :
    polyP C (reflS i q) = polyP C q := by
  unfold polyP
  simp only [monoP_reflS]

theorem defectFun_reflS (hsymm : ∀ (i : Fin 3) (q : Space), w (reflS i q) = w q) (i : Fin 3)
    (q : Space) : defectFun w (reflS i q) = defectFun w q := by
  unfold defectFun
  rw [hsymm, polyP_reflS, prod_comp_reflS (g := fun _ => sinc4) (fun _ t => sinc4_neg t)]

theorem abs_mul3_le_one {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x * y * z| ≤ 1 := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 := (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy
  exact (mul_le_of_le_one_left (abs_nonneg _) hxy).trans hz

/-- For `F` even in each coordinate, the cosine transform is the transform
against the product of cosines. -/
theorem integral_mul_cos_dotR_of_even {F : Space → ℝ} (hF : Integrable F)
    (hsym : ∀ (i : Fin 3) (q : Space), F (reflS i q) = F q) (a : Space) :
    ∫ q, F q * Real.cos (dotR q a) = ∫ q : Space, F q * ∏ i, Real.cos (a i * q i) := by
  have hI : ∀ t : Space → ℝ, Continuous t → (∀ q, |t q| ≤ 1) →
      Integrable fun q => F q * t q := fun t ht h1 =>
    integrable_mul_of_abs_le_one hF ht.aestronglyMeasurable h1
  have hc : ∀ (i : Fin 3) (q : Space), |Real.cos (a i * q i)| ≤ 1 := fun i q =>
    Real.abs_cos_le_one _
  have hs : ∀ (i : Fin 3) (q : Space), |Real.sin (a i * q i)| ≤ 1 := fun i q =>
    Real.abs_sin_le_one _
  have e : ∀ q : Space, F q * Real.cos (dotR q a) =
      F q * (Real.cos (a 0 * q 0) * Real.cos (a 1 * q 1) * Real.cos (a 2 * q 2))
        - F q * (Real.cos (a 0 * q 0) * Real.sin (a 1 * q 1) * Real.sin (a 2 * q 2))
        - F q * (Real.sin (a 0 * q 0) * Real.cos (a 1 * q 1) * Real.sin (a 2 * q 2))
        - F q * (Real.sin (a 0 * q 0) * Real.sin (a 1 * q 1) * Real.cos (a 2 * q 2)) :=
    fun q => by
      rw [dotR_comm]
      simp only [dotR, Fin.sum_univ_three]
      rw [Real.cos_add, Real.cos_add, Real.sin_add]
      ring
  have i0 : Integrable fun q : Space =>
      F q * (Real.cos (a 0 * q 0) * Real.cos (a 1 * q 1) * Real.cos (a 2 * q 2)) :=
    hI _ (by fun_prop) fun q => abs_mul3_le_one (hc 0 q) (hc 1 q) (hc 2 q)
  have i1 : Integrable fun q : Space =>
      F q * (Real.cos (a 0 * q 0) * Real.sin (a 1 * q 1) * Real.sin (a 2 * q 2)) :=
    hI _ (by fun_prop) fun q => abs_mul3_le_one (hc 0 q) (hs 1 q) (hs 2 q)
  have i2 : Integrable fun q : Space =>
      F q * (Real.sin (a 0 * q 0) * Real.cos (a 1 * q 1) * Real.sin (a 2 * q 2)) :=
    hI _ (by fun_prop) fun q => abs_mul3_le_one (hs 0 q) (hc 1 q) (hs 2 q)
  have i3 : Integrable fun q : Space =>
      F q * (Real.sin (a 0 * q 0) * Real.sin (a 1 * q 1) * Real.cos (a 2 * q 2)) :=
    hI _ (by fun_prop) fun q => abs_mul3_le_one (hs 0 q) (hs 1 q) (hc 2 q)
  have z1 : ∫ q : Space,
      F q * (Real.cos (a 0 * q 0) * Real.sin (a 1 * q 1) * Real.sin (a 2 * q 2)) = 0 :=
    integral_eq_zero_of_reflS_odd 1 fun q => by
      rw [hsym, reflS_apply_of_ne (by decide : (0 : Fin 3) ≠ 1), reflS_apply_self,
        reflS_apply_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_neg, Real.sin_neg]
      ring
  have z2 : ∫ q : Space,
      F q * (Real.sin (a 0 * q 0) * Real.cos (a 1 * q 1) * Real.sin (a 2 * q 2)) = 0 :=
    integral_eq_zero_of_reflS_odd 0 fun q => by
      rw [hsym, reflS_apply_self, reflS_apply_of_ne (by decide : (1 : Fin 3) ≠ 0),
        reflS_apply_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_neg, Real.sin_neg]
      ring
  have z3 : ∫ q : Space,
      F q * (Real.sin (a 0 * q 0) * Real.sin (a 1 * q 1) * Real.cos (a 2 * q 2)) = 0 :=
    integral_eq_zero_of_reflS_odd 0 fun q => by
      rw [hsym, reflS_apply_self, reflS_apply_of_ne (by decide : (1 : Fin 3) ≠ 0),
        reflS_apply_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_neg, Real.sin_neg]
      ring
  simp_rw [e]
  rw [integral_sub3 i0 i1 i2 i3, z1, z2, z3, sub_zero, sub_zero, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Fin.prod_univ_three]

/-- For `F` even in each coordinate, the sine transform vanishes. -/
theorem integral_mul_sin_dotR_of_even {F : Space → ℝ}
    (hsym : ∀ (i : Fin 3) (q : Space), F (reflS i q) = F q) (a : Space) :
    ∫ q, F q * Real.sin (dotR q a) = 0 := by
  have hneg : ∀ q : Space, F (-q) = F q := fun q => by
    rw [neg_eq_reflS, hsym, hsym, hsym]
  exact integral_eq_zero_of_odd_space fun q => by
    rw [hneg, dotR_neg_left, Real.sin_neg, mul_neg]

/-! ### The conclusion -/

theorem sinc4_ne_zero {t : ℝ} (h : ∀ n : ℤ, t ≠ 2 * (n : ℝ) * Real.pi) : sinc4 t ≠ 0 := by
  unfold sinc4
  refine pow_ne_zero 4 ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have ht2 : t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
    rw [Real.sinc_of_ne_zero ht2]
    refine div_ne_zero (fun hs => ?_) ht2
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    exact h n (by linarith)

/-- The transform of the spline vanishes only on a null set. -/
theorem ae_prod_sinc4_ne_zero : ∀ᵐ q : Space, ∏ i, sinc4 (q i) ≠ 0 := by
  have h : ∀ (i : Fin 3) (n : ℤ), ∀ᵐ q : Space, q i ≠ 2 * (n : ℝ) * Real.pi := fun i n => by
    have h0 : (volume : Measure Space) {q | q i = 2 * (n : ℝ) * Real.pi} = 0 :=
      Measure.pi_hyperplane (fun _ => (volume : Measure ℝ)) i _
    exact measure_eq_zero_iff_ae_notMem.mp h0
  have h' : ∀ᵐ q : Space, ∀ (i : Fin 3) (n : ℤ), q i ≠ 2 * (n : ℝ) * Real.pi :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => h i n
  filter_upwards [h'] with q hq
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sinc4_ne_zero (hq i)

/-- **`1 / w` is a polynomial.** Under (inverse), and for `w` even in each
coordinate, `1 / w` agrees almost everywhere with a polynomial of degree at
most two in each coordinate and even in each coordinate. -/
theorem SpectralDensity.exists_inv_eq_polyP (hw : SpectralDensity α k w)
    (hloc : LocalInverse w) (hsymm : ∀ (i : Fin 3) (q : Space), w (reflS i q) = w q) :
    ∃ C : (Fin 3 → Bool) → ℝ, ∀ᵐ q, (w q)⁻¹ = polyP C q := by
  have hF := hw.integrable_defectFun
  have hsym : ∀ (i : Fin 3) (q : Space), defectFun w (reflS i q) = defectFun w q :=
    defectFun_reflS hsymm
  have hzero : defectFun w =ᵐ[volume] 0 :=
    ae_eq_zero_of_trig_transform_eq_zero hF
      (fun a => by
        rw [integral_mul_cos_dotR_of_even hF hsym]
        exact hw.integral_defectFun_mul_prod_cos hloc a)
      fun a => integral_mul_sin_dotR_of_even hsym a
  refine ⟨coef w, ?_⟩
  filter_upwards [hzero, ae_prod_sinc4_ne_zero] with q h0 h1
  have h2 : ((w q)⁻¹ - polyP (coef w) q) * ∏ i, sinc4 (q i) = 0 := h0
  rcases mul_eq_zero.mp h2 with h3 | h3
  · linarith
  · exact absurd h3 h1

end HigherVoa.Ising
