module

public import HigherVoa.Ising.ProductProbe
public import HigherVoa.Ising.Reflection
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# The covariance Hilbert space in frequency variables

This file serves Section 11 of the manuscript: "in Fourier variables the
covariance Hilbert space is `L²(w(q) dq / (2π)³)`, with the usual conjugation
symmetry for real tests", and "for each real `b` the linear functional
`f ↦ ∫ b f` has representative `v_b` with `v̂_b = b̂ / w`".

The real Hilbert space used here is the plain `L²(ℝ³)` of real functions.
A test `f` is sent to the function

`embFun w f = √w · (cosT f + sinT f)`,

which is the real form of `√w · f̂`: since `w` is even, `cosT f` is even and
`sinT f` is odd, the cross term integrates to zero and
`‖emb w f‖² = ∫ w |f̂|² = (2π)³ (f, f)_μ` (`SpectralDensity.norm_emb_sq`).

## Main statements

* `ae_eq_zero_of_trig_transform_eq_zero`: an integrable function on `ℝ³`
  whose cosine and sine transforms vanish is zero almost everywhere.
* `SpectralDensity.norm_emb_sq`, `SpectralDensity.emb_add`,
  `SpectralDensity.emb_const_mul`: the embedding is linear on tests and is
  an isometry for the covariance form, up to the factor `(2π)³`.
* `SpectralDensity.inner_repVec_emb`: for a pair `Rep Ψ Φ` the vector
  `repVec w Φ = Φ / √w` represents `f ↦ (2π)³ ∫ Ψ f`.
* `SpectralDensity.inner_repVec_repVec`: `⟪v_b, v_d⟫ = ∫ Φ_b Φ_d / w`.
* `SpectralDensity.exists_emb_near`: the smooth tests of compact support
  are dense.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace HigherVoa.Ising

/-! ### Uniqueness for the transform of an integrable function -/

theorem integral_smul_cexp_dotR {G : Space → ℝ} (hG : Integrable G) (a : Space) :
    ∫ x, G x • Complex.exp (((dotR x a : ℝ) : ℂ) * Complex.I) =
      ((∫ x, G x * Real.cos (dotR x a) : ℝ) : ℂ) +
        ((∫ x, G x * Real.sin (dotR x a) : ℝ) : ℂ) * Complex.I := by
  have hc : Integrable fun x => G x * Real.cos (dotR x a) :=
    integrable_mul_of_abs_le_one hG
      (Real.continuous_cos.comp (continuous_dotR_left a)).aestronglyMeasurable
      fun _ => Real.abs_cos_le_one _
  have hs : Integrable fun x => G x * Real.sin (dotR x a) :=
    integrable_mul_of_abs_le_one hG
      (Real.continuous_sin.comp (continuous_dotR_left a)).aestronglyMeasurable
      fun _ => Real.abs_sin_le_one _
  have e : ∀ x, G x • Complex.exp (((dotR x a : ℝ) : ℂ) * Complex.I) =
      ((G x * Real.cos (dotR x a) : ℝ) : ℂ) +
        ((G x * Real.sin (dotR x a) : ℝ) : ℂ) * Complex.I := fun x => by
    rw [Complex.exp_mul_I, Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [integral_congr_ae (Eventually.of_forall e),
    integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]

/-- **Uniqueness.** An integrable function on `ℝ³` whose cosine and sine
transforms vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_trig_transform_eq_zero {F : Space → ℝ} (hF : Integrable F)
    (hcos : ∀ a : Space, ∫ q, F q * Real.cos (dotR q a) = 0)
    (hsin : ∀ a : Space, ∫ q, F q * Real.sin (dotR q a) = 0) : F =ᵐ[volume] 0 := by
  obtain ⟨Fp, hFp⟩ : ∃ Fp : Space → ℝ, Fp = fun q => max (F q) 0 := ⟨_, rfl⟩
  obtain ⟨Fn, hFn⟩ : ∃ Fn : Space → ℝ, Fn = fun q => max (-F q) 0 := ⟨_, rfl⟩
  have hIp : Integrable Fp := by
    rw [hFp]
    exact hF.pos_part
  have hIn : Integrable Fn := by
    rw [hFn]
    exact hF.neg_part
  have hsplit : ∀ q, F q = Fp q - Fn q := fun q => by
    rw [hFp, hFn]
    exact (max_zero_sub_eq_self (F q)).symm
  have : IsFiniteMeasure
      ((volume : Measure Space).withDensity fun q => ENNReal.ofReal (F q)) :=
    isFiniteMeasure_withDensity_ofReal hF.2
  have : IsFiniteMeasure
      ((volume : Measure Space).withDensity fun q => ENNReal.ofReal (-F q)) :=
    isFiniteMeasure_withDensity_ofReal hF.neg.2
  have hmp : AEMeasurable (fun q => ENNReal.ofReal (F q)) (volume : Measure Space) :=
    hF.aemeasurable.ennreal_ofReal
  have hmn : AEMeasurable (fun q => ENNReal.ofReal (-F q)) (volume : Measure Space) :=
    hF.neg.aemeasurable.ennreal_ofReal
  have hpair : ∀ {t : ℝ → ℝ}, Continuous t → (∀ u, |t u| ≤ 1) → ∀ a : Space,
      ∫ q, F q * t (dotR q a) = 0 →
      ∫ q, Fp q * t (dotR q a) = ∫ q, Fn q * t (dotR q a) := by
    intro t ht ht1 a h0
    have h1 : Integrable fun q => Fp q * t (dotR q a) :=
      integrable_mul_of_abs_le_one hIp
        (ht.comp (continuous_dotR_left a)).aestronglyMeasurable fun _ => ht1 _
    have h2 : Integrable fun q => Fn q * t (dotR q a) :=
      integrable_mul_of_abs_le_one hIn
        (ht.comp (continuous_dotR_left a)).aestronglyMeasurable fun _ => ht1 _
    have h3 : ∫ q, (Fp q * t (dotR q a) - Fn q * t (dotR q a)) = 0 := by
      rw [← h0]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      show Fp q * t (dotR q a) - Fn q * t (dotR q a) = F q * t (dotR q a)
      rw [hsplit q]
      ring
    rw [integral_sub h1 h2] at h3
    linarith
  have hchar : charFunDual
        ((volume : Measure Space).withDensity fun q => ENNReal.ofReal (F q)) =
      charFunDual ((volume : Measure Space).withDensity fun q => ENNReal.ofReal (-F q)) := by
    funext L
    obtain ⟨a, ha⟩ : ∃ a : Space, ∀ v : Space, L v = dotR v a := by
      refine ⟨fun i => L fun j => if i = j then 1 else 0, fun v => ?_⟩
      have h := LinearMap.pi_apply_eq_sum_univ (L : Space →ₗ[ℝ] ℝ) v
      simpa [dotR, smul_eq_mul] using h
    have e1 : ∀ q : Space, (ENNReal.ofReal (F q)).toReal •
        Complex.exp (((L q : ℝ) : ℂ) * Complex.I) =
        Fp q • Complex.exp (((dotR q a : ℝ) : ℂ) * Complex.I) := fun q => by
      rw [ENNReal.toReal_ofReal', ha q, hFp]
    have e2 : ∀ q : Space, (ENNReal.ofReal (-F q)).toReal •
        Complex.exp (((L q : ℝ) : ℂ) * Complex.I) =
        Fn q • Complex.exp (((dotR q a : ℝ) : ℂ) * Complex.I) := fun q => by
      rw [ENNReal.toReal_ofReal', ha q, hFn]
    rw [charFunDual_apply, charFunDual_apply,
      integral_withDensity_eq_integral_toReal_smul₀ hmp
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hmn
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_congr_ae (Eventually.of_forall e1), integral_congr_ae (Eventually.of_forall e2),
      integral_smul_cexp_dotR hIp, integral_smul_cexp_dotR hIn,
      hpair Real.continuous_cos Real.abs_cos_le_one a (hcos a),
      hpair Real.continuous_sin Real.abs_sin_le_one a (hsin a)]
  have hae := (withDensity_eq_iff_of_sigmaFinite hmp hmn).mp (Measure.ext_of_charFunDual hchar)
  filter_upwards [hae] with q hq
  show F q = 0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0 : ENNReal.ofReal (F q) = 0 := ENNReal.ofReal_of_nonpos hlt.le
    have h1 : 0 < ENNReal.ofReal (-F q) := ENNReal.ofReal_pos.mpr (by linarith)
    rw [← hq, h0] at h1
    exact lt_irrefl _ h1
  · have h0 : ENNReal.ofReal (-F q) = 0 := ENNReal.ofReal_of_nonpos (by linarith)
    have h1 : 0 < ENNReal.ofReal (F q) := ENNReal.ofReal_pos.mpr hgt
    rw [hq, h0] at h1
    exact lt_irrefl _ h1

/-! ### Tests -/

/-- A test: a Lipschitz function of compact support. -/
def IsTest (f : Space → ℝ) : Prop := (∃ K : ℝ≥0, LipschitzWith K f) ∧ HasCompactSupport f

namespace IsTest

variable {f g : Space → ℝ}

theorem continuous (hf : IsTest f) : Continuous f := by
  obtain ⟨⟨K, hK⟩, -⟩ := hf
  exact hK.continuous

theorem add (hf : IsTest f) (hg : IsTest g) : IsTest fun x => f x + g x := by
  obtain ⟨⟨K₁, h₁⟩, hc₁⟩ := hf
  obtain ⟨⟨K₂, h₂⟩, hc₂⟩ := hg
  exact ⟨⟨K₁ + K₂, h₁.add h₂⟩, hc₁.add hc₂⟩

theorem const_mul (hf : IsTest f) (c : ℝ) : IsTest fun x => c * f x := by
  obtain ⟨⟨K, hK⟩, hc⟩ := hf
  refine ⟨⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    hc.mono fun x hx => right_ne_zero_of_mul hx⟩
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  have h := hK.dist_le_mul x y
  rwa [Real.dist_eq] at h

theorem sub (hf : IsTest f) (hg : IsTest g) : IsTest fun x => f x - g x := by
  have h := hf.add (hg.const_mul (-1))
  have e : (fun x => f x + -1 * g x) = fun x => f x - g x := by
    funext x
    ring
  rwa [e] at h

end IsTest

/-- A smooth function of compact support is a test. -/
theorem isTest_of_contDiff {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    IsTest f :=
  ⟨ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp), hfc⟩

theorem isTest_probe {s : ℝ} (hs : 0 < s) : IsTest (probe s) :=
  ⟨(rep_probe hs).lipschitz, (suppIn_probe hs).hasCompactSupport⟩

/-! ### The transforms of tests -/

theorem integrable_mul_trig {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    {t : ℝ → ℝ} (ht : Continuous t) (q : Space) : Integrable fun x => f x * t (dotR q x) :=
  (hf.mul (ht.comp (continuous_dotR_right q))).integrable_of_hasCompactSupport hfc.mul_right

theorem continuous_cosT {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (cosT f) :=
  continuous_trigT Real.continuous_cos Real.abs_cos_le_one hf hfc

theorem continuous_sinT {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (sinT f) :=
  continuous_trigT Real.continuous_sin Real.abs_sin_le_one hf hfc

theorem cosT_add {f g : Space → ℝ} (hf : IsTest f) (hg : IsTest g) (q : Space) :
    cosT (fun x => f x + g x) q = cosT f q + cosT g q := by
  show ∫ x, (f x + g x) * Real.cos (dotR q x) =
    (∫ x, f x * Real.cos (dotR q x)) + ∫ x, g x * Real.cos (dotR q x)
  rw [← integral_add (integrable_mul_trig hf.continuous hf.2 Real.continuous_cos q)
    (integrable_mul_trig hg.continuous hg.2 Real.continuous_cos q)]
  exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)

theorem sinT_add {f g : Space → ℝ} (hf : IsTest f) (hg : IsTest g) (q : Space) :
    sinT (fun x => f x + g x) q = sinT f q + sinT g q := by
  show ∫ x, (f x + g x) * Real.sin (dotR q x) =
    (∫ x, f x * Real.sin (dotR q x)) + ∫ x, g x * Real.sin (dotR q x)
  rw [← integral_add (integrable_mul_trig hf.continuous hf.2 Real.continuous_sin q)
    (integrable_mul_trig hg.continuous hg.2 Real.continuous_sin q)]
  exact integral_congr_ae (Eventually.of_forall fun x => add_mul _ _ _)

theorem cosT_const_mul (c : ℝ) (f : Space → ℝ) (q : Space) :
    cosT (fun x => c * f x) q = c * cosT f q := by
  show ∫ x, c * f x * Real.cos (dotR q x) = c * ∫ x, f x * Real.cos (dotR q x)
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

theorem sinT_const_mul (c : ℝ) (f : Space → ℝ) (q : Space) :
    sinT (fun x => c * f x) q = c * sinT f q := by
  show ∫ x, c * f x * Real.sin (dotR q x) = c * ∫ x, f x * Real.sin (dotR q x)
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

theorem dotR_neg_left (q x : Space) : dotR (-q) x = -dotR q x := by
  simp [dotR]

theorem cosT_neg (f : Space → ℝ) (q : Space) : cosT f (-q) = cosT f q := by
  show ∫ x, f x * Real.cos (dotR (-q) x) = ∫ x, f x * Real.cos (dotR q x)
  simp only [dotR_neg_left, Real.cos_neg]

theorem sinT_neg (f : Space → ℝ) (q : Space) : sinT f (-q) = -sinT f q := by
  show ∫ x, f x * Real.sin (dotR (-q) x) = -∫ x, f x * Real.sin (dotR q x)
  simp only [dotR_neg_left, Real.sin_neg, mul_neg, integral_neg]

theorem dotR_neg_right (q x : Space) : dotR q (-x) = -dotR q x := by
  simp [dotR]

theorem dotR_add_right (q x y : Space) : dotR q (x + y) = dotR q x + dotR q y := by
  simp [dotR, mul_add, Finset.sum_add_distrib]

theorem dotR_zero_right (q : Space) : dotR q 0 = 0 := by
  simp [dotR]

theorem continuous_dotR : Continuous fun z : Space × Space => dotR z.1 z.2 := by
  unfold dotR
  fun_prop

theorem abs_dotR_le (q x : Space) : |dotR q x| ≤ 3 * ‖q‖ * ‖x‖ := by
  have h := abs_dotR_sub_le q (x := x) (y := 0) (δ := ‖x‖) fun k => by
    have h2 := norm_le_pi_norm x k
    rwa [Real.norm_eq_abs, ← sub_zero (x k)] at h2
  rwa [dotR_zero_right, sub_zero] at h

/-- The integral over `ℝ³` is invariant under `q ↦ -q`. -/
theorem integral_comp_neg_space (g : Space → ℝ) : ∫ q, g (-q) = ∫ q, g q := by
  have e : ∀ q : Space, g (-q) = g (reflS 0 (reflS 1 (reflS 2 q))) := fun q => by
    rw [neg_eq_reflS]
  rw [integral_congr_ae (Eventually.of_forall e)]
  exact (integral_comp_reflS 2 fun q => g (reflS 0 (reflS 1 q))).trans
    ((integral_comp_reflS 1 fun q => g (reflS 0 q)).trans (integral_comp_reflS 0 g))

theorem integral_eq_zero_of_odd_space {g : Space → ℝ} (hg : ∀ q, g (-q) = -g q) :
    ∫ q, g q = 0 := by
  have h := integral_comp_neg_space g
  simp only [hg] at h
  rw [integral_neg] at h
  linarith

/-- The sine transform of an even function vanishes. -/
theorem sinT_eq_zero_of_even {h : Space → ℝ} (he : ∀ x, h (-x) = h x) (q : Space) :
    sinT h q = 0 :=
  integral_eq_zero_of_odd_space fun x => by
    rw [he, dotR_neg_right, Real.sin_neg, mul_neg]

theorem cosT_translate {h : Space → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h)
    (a q : Space) : cosT (fun x => h (x - a)) q =
      Real.cos (dotR q a) * cosT h q - Real.sin (dotR q a) * sinT h q := by
  have e : cosT (fun x => h (x - a)) q = ∫ y, h y * Real.cos (dotR q (y + a)) := by
    have h0 := integral_sub_right_eq_self (μ := (volume : Measure Space))
      (fun y => h y * Real.cos (dotR q (y + a))) a
    simp only [sub_add_cancel] at h0
    exact h0
  have e2 : ∀ y, h y * Real.cos (dotR q (y + a)) =
      Real.cos (dotR q a) * (h y * Real.cos (dotR q y)) -
        Real.sin (dotR q a) * (h y * Real.sin (dotR q y)) := fun y => by
    rw [dotR_add_right, Real.cos_add]
    ring
  rw [e, integral_congr_ae (Eventually.of_forall e2),
    integral_sub ((integrable_mul_trig hh hhc Real.continuous_cos q).const_mul _)
      ((integrable_mul_trig hh hhc Real.continuous_sin q).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

theorem sinT_translate {h : Space → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h)
    (a q : Space) : sinT (fun x => h (x - a)) q =
      Real.cos (dotR q a) * sinT h q + Real.sin (dotR q a) * cosT h q := by
  have e : sinT (fun x => h (x - a)) q = ∫ y, h y * Real.sin (dotR q (y + a)) := by
    have h0 := integral_sub_right_eq_self (μ := (volume : Measure Space))
      (fun y => h y * Real.sin (dotR q (y + a))) a
    simp only [sub_add_cancel] at h0
    exact h0
  have e2 : ∀ y, h y * Real.sin (dotR q (y + a)) =
      Real.cos (dotR q a) * (h y * Real.sin (dotR q y)) +
        Real.sin (dotR q a) * (h y * Real.cos (dotR q y)) := fun y => by
    rw [dotR_add_right, Real.sin_add]
    ring
  rw [e, integral_congr_ae (Eventually.of_forall e2),
    integral_add ((integrable_mul_trig hh hhc Real.continuous_sin q).const_mul _)
      ((integrable_mul_trig hh hhc Real.continuous_cos q).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

/-! ### The embedding of the tests -/

/-- The frequency space: the real square-integrable functions on `ℝ³`. -/
abbrev Hfreq : Type := Lp ℝ 2 (volume : Measure Space)

/-- The real form of `√w · f̂`. -/
def embFun (w f : Space → ℝ) (q : Space) : ℝ := Real.sqrt (w q) * (cosT f q + sinT f q)

open Classical in
/-- The class of `embFun w f` in `L²(ℝ³)`. -/
def emb (w f : Space → ℝ) : Hfreq :=
  if h : MemLp (embFun w f) 2 volume then h.toLp _ else 0

/-- `Φ / √w`, the function of the representative of a functional. -/
def repFun (w Φ : Space → ℝ) (q : Space) : ℝ := Φ q / Real.sqrt (w q)

open Classical in
/-- The class of `repFun w Φ` in `L²(ℝ³)`. -/
def repVec (w Φ : Space → ℝ) : Hfreq :=
  if h : MemLp (repFun w Φ) 2 volume then h.toLp _ else 0

namespace SpectralDensity

variable {α : ℝ} {k w : Space → ℝ}

theorem measurable_embFun (hw : SpectralDensity α k w) {f : Space → ℝ} (hf : IsTest f) :
    Measurable (embFun w f) :=
  hw.measurable.sqrt.mul ((continuous_cosT hf.continuous hf.2).measurable.add
    (continuous_sinT hf.continuous hf.2).measurable)

theorem embFun_sq_le (hw : SpectralDensity α k w) (f : Space → ℝ) (q : Space) :
    embFun w f q ^ 2 ≤ 2 * (w q * specT f q) := by
  rw [embFun, mul_pow, Real.sq_sqrt (hw.nonneg q), specT]
  nlinarith [mul_nonneg (hw.nonneg q) (sq_nonneg (cosT f q - sinT f q))]

theorem memLp_embFun (hw : SpectralDensity α k w) {f : Space → ℝ} (hf : IsTest f) :
    MemLp (embFun w f) 2 volume := by
  have hm := hw.measurable_embFun hf
  obtain ⟨⟨K, hK⟩, hc⟩ := hf
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine Integrable.mono' ((hw.integrable f K hK hc).const_mul 2)
    (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hw.embFun_sq_le f q

theorem emb_ae (hw : SpectralDensity α k w) {f : Space → ℝ} (hf : IsTest f) :
    (emb w f : Space → ℝ) =ᵐ[volume] embFun w f := by
  rw [emb, dite_eq_left (hw.memLp_embFun hf)]
  exact MemLp.coeFn_toLp _

theorem emb_add (hw : SpectralDensity α k w) {f g : Space → ℝ} (hf : IsTest f)
    (hg : IsTest g) : emb w (fun x => f x + g x) = emb w f + emb w g := by
  refine Lp.ext ?_
  filter_upwards [hw.emb_ae (hf.add hg), hw.emb_ae hf, hw.emb_ae hg,
    Lp.coeFn_add (emb w f) (emb w g)] with q h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, embFun, embFun, embFun, cosT_add hf hg, sinT_add hf hg]
  ring

theorem emb_const_mul (hw : SpectralDensity α k w) (c : ℝ) {f : Space → ℝ} (hf : IsTest f) :
    emb w (fun x => c * f x) = c • emb w f := by
  refine Lp.ext ?_
  filter_upwards [hw.emb_ae (hf.const_mul c), hw.emb_ae hf,
    Lp.coeFn_smul c (emb w f)] with q h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, embFun, embFun, cosT_const_mul, sinT_const_mul]
  ring

theorem emb_sub (hw : SpectralDensity α k w) {f g : Space → ℝ} (hf : IsTest f)
    (hg : IsTest g) : emb w (fun x => f x - g x) = emb w f - emb w g := by
  have h := hw.emb_add hf (hg.const_mul (-1))
  have e : (fun x => f x + -1 * g x) = fun x => f x - g x := by
    funext x
    ring
  rw [e, hw.emb_const_mul (-1) hg] at h
  rw [h]
  module

theorem emb_zero (hw : SpectralDensity α k w) : emb w (fun _ => 0) = 0 := by
  have h0 : IsTest fun _ : Space => (0 : ℝ) :=
    ⟨⟨0, LipschitzWith.const 0⟩, HasCompactSupport.zero⟩
  have h := hw.emb_const_mul 0 h0
  simpa using h

/-- **The embedding is an isometry for the covariance form**, up to the
factor `(2π)³`: `‖emb w f‖² = ∫ w |f̂|² = (2π)³ (f, f)_μ`. -/
theorem norm_emb_sq (hw : SpectralDensity α k w) (hsym : ∀ q, w (-q) = w q) {f : Space → ℝ}
    (hf : IsTest f) : ‖emb w f‖ ^ 2 = (2 * Real.pi) ^ 3 * covForm α k f f := by
  have hae := hw.emb_ae hf
  have hcf := continuous_cosT hf.continuous hf.2
  have hsf := continuous_sinT hf.continuous hf.2
  obtain ⟨⟨K, hK⟩, hc⟩ := hf
  have hπ : ((2 * Real.pi) ^ 3 : ℝ) ≠ 0 := by positivity
  rw [hw.form f K hK hc, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : ∫ q, ⟪(emb w f : Space → ℝ) q, (emb w f : Space → ℝ) q⟫ =
      ∫ q, embFun w f q ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with q hq
    rw [hq, Real.inner_apply, sq]
  have hcross : ∫ q, w q * (cosT f q * sinT f q) = 0 :=
    integral_eq_zero_of_odd_space fun q => by
      rw [hsym, cosT_neg, sinT_neg]
      ring
  have hI1 : Integrable fun q => w q * specT f q := hw.integrable f K hK hc
  have hI2 : Integrable fun q => w q * (cosT f q * sinT f q) := by
    refine Integrable.mono' hI1
      (hw.measurable.mul (hcf.measurable.mul hsf.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw.nonneg q)]
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg q)
    rw [specT, abs_mul]
    nlinarith [sq_nonneg (|cosT f q| - |sinT f q|), sq_abs (cosT f q), sq_abs (sinT f q)]
  have e : ∀ q, embFun w f q ^ 2 =
      w q * specT f q + 2 * (w q * (cosT f q * sinT f q)) := fun q => by
    rw [embFun, mul_pow, Real.sq_sqrt (hw.nonneg q), specT]
    ring
  rw [h1, integral_congr_ae (Eventually.of_forall e), integral_add hI1 (hI2.const_mul 2),
    integral_const_mul, hcross, mul_zero, add_zero]

/-- The covariance form of a difference of tests is the square distance of
their images. -/
theorem covForm_sub (hw : SpectralDensity α k w) (hsym : ∀ q, w (-q) = w q) {f p : Space → ℝ}
    (hf : IsTest f) (hp : IsTest p) :
    (2 * Real.pi) ^ 3 * covForm α k (fun x => f x - p x) (fun x => f x - p x) =
      ‖emb w f - emb w p‖ ^ 2 := by
  rw [← hw.emb_sub hf hp, hw.norm_emb_sq hsym (hf.sub hp)]

/-! ### Representatives -/

theorem memLp_repFun (hw : SpectralDensity α k w) {Ψ Φ : Space → ℝ} (h : Rep Ψ Φ) :
    MemLp (repFun w Φ) 2 volume := by
  obtain ⟨c, hc0, hlow⟩ := hw.lower
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hc : c ≠ 0 := hc0.ne'
  have hm : Measurable (repFun w Φ) := h.continuous.measurable.div hw.measurable.sqrt
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine Integrable.mono' (integrable_lorentz.const_mul (M ^ 2 / c))
    (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hlow] with q hq
  have hp := lorentz_pos q
  have hwpos : 0 < w q := lt_of_lt_of_le (mul_pos hc0 hp) hq
  have h1 : Φ q ^ 2 ≤ (M * lorentz q ^ 2) ^ 2 := by
    rw [← sq_abs (Φ q)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM q) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), repFun, div_pow, Real.sq_sqrt hwpos.le,
    div_le_iff₀ hwpos]
  calc Φ q ^ 2 ≤ (M * lorentz q ^ 2) ^ 2 := h1
    _ = M ^ 2 * lorentz q ^ 2 * lorentz q ^ 2 := by ring
    _ ≤ M ^ 2 * lorentz q ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hp.le (lorentz_le_one q)) (by positivity)
    _ = M ^ 2 / c * lorentz q * (c * lorentz q) := by
        field_simp
    _ ≤ M ^ 2 / c * lorentz q * w q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem repVec_ae (hw : SpectralDensity α k w) {Ψ Φ : Space → ℝ} (h : Rep Ψ Φ) :
    (repVec w Φ : Space → ℝ) =ᵐ[volume] repFun w Φ := by
  rw [repVec, dite_eq_left (hw.memLp_repFun h)]
  exact MemLp.coeFn_toLp _

/-- **The representative of a functional**: for a pair `Rep Ψ Φ` the vector
`Φ / √w` represents `f ↦ (2π)³ ∫ Ψ f`. -/
theorem inner_repVec_emb (hw : SpectralDensity α k w) {Ψ Φ : Space → ℝ} (h : Rep Ψ Φ)
    {f : Space → ℝ} (hf : IsTest f) :
    ⟪repVec w Φ, emb w f⟫ = (2 * Real.pi) ^ 3 * ∫ x, Ψ x * f x := by
  obtain ⟨c, hc0, hlow⟩ := hw.lower
  have hfc := hf.continuous
  have hfI : Integrable f := hfc.integrable_of_hasCompactSupport hf.2
  have h1 : ∫ q, ⟪(repVec w Φ : Space → ℝ) q, (emb w f : Space → ℝ) q⟫ =
      ∫ q, Φ q * (cosT f q + sinT f q) := by
    refine integral_congr_ae ?_
    filter_upwards [hw.repVec_ae h, hw.emb_ae hf, hlow] with q e1 e2 e3
    have hpos : 0 < Real.sqrt (w q) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hc0 (lorentz_pos q)) e3)
    rw [e1, e2, Real.inner_apply, repFun, embFun, ← mul_assoc, div_mul_cancel₀ _ hpos.ne']
  have hcont : Continuous fun z : Space × Space =>
      Φ z.1 * (f z.2 * (Real.cos (dotR z.1 z.2) + Real.sin (dotR z.1 z.2))) :=
    (h.continuous.comp continuous_fst).mul ((hfc.comp continuous_snd).mul
      ((Real.continuous_cos.comp continuous_dotR).add
        (Real.continuous_sin.comp continuous_dotR)))
  have hint : Integrable (Function.uncurry fun (q : Space) (x : Space) =>
      Φ q * (f x * (Real.cos (dotR q x) + Real.sin (dotR q x))))
      ((volume : Measure Space).prod (volume : Measure Space)) := by
    refine Integrable.mono' ((h.integrable.mul_prod hfI).norm.const_mul 2)
      hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    show ‖Φ z.1 * (f z.2 * (Real.cos (dotR z.1 z.2) + Real.sin (dotR z.1 z.2)))‖ ≤
      2 * ‖Φ z.1 * f z.2‖
    rw [← mul_assoc, norm_mul, mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by
      linarith [Real.abs_cos_le_one (dotR z.1 z.2), Real.abs_sin_le_one (dotR z.1 z.2)])
  have hswap := integral_integral_swap hint
  have hL : ∀ q, ∫ x, Φ q * (f x * (Real.cos (dotR q x) + Real.sin (dotR q x))) =
      Φ q * (cosT f q + sinT f q) := fun q => by
    rw [integral_const_mul]
    congr 1
    show _ = (∫ x, f x * Real.cos (dotR q x)) + ∫ x, f x * Real.sin (dotR q x)
    rw [← integral_add (integrable_mul_trig hfc hf.2 Real.continuous_cos q)
      (integrable_mul_trig hfc hf.2 Real.continuous_sin q)]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
  have hsinI : ∀ x, Integrable fun q => Φ q * Real.sin (dotR q x) := fun x =>
    integrable_mul_of_abs_le_one h.integrable
      (Real.continuous_sin.comp (continuous_dotR_left x)).aestronglyMeasurable
      fun _ => Real.abs_sin_le_one _
  have hR : ∀ x, ∫ q, Φ q * (f x * (Real.cos (dotR q x) + Real.sin (dotR q x))) =
      (2 * Real.pi) ^ 3 * (Ψ x * f x) := fun x => by
    have e : ∀ q, Φ q * (f x * (Real.cos (dotR q x) + Real.sin (dotR q x))) =
        f x * (Φ q * Real.cos (dotR q x) + Φ q * Real.sin (dotR q x)) := fun q => by ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
      integral_add (h.integrable_mul_cos x) (hsinI x), h.cos, h.sin]
    ring
  simp only [hL, hR] at hswap
  rw [L2.inner_def, h1, hswap, integral_const_mul]

/-- `⟪v_b, v_d⟫ = ∫ b̂ d̂ / w`. -/
theorem inner_repVec_repVec (hw : SpectralDensity α k w) {Ψ₁ Φ₁ Ψ₂ Φ₂ : Space → ℝ}
    (h₁ : Rep Ψ₁ Φ₁) (h₂ : Rep Ψ₂ Φ₂) :
    ⟪repVec w Φ₁, repVec w Φ₂⟫ = ∫ q, Φ₁ q * Φ₂ q * (w q)⁻¹ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw.repVec_ae h₁, hw.repVec_ae h₂] with q e1 e2
  rw [e1, e2, Real.inner_apply, repFun, repFun, div_mul_div_comm,
    Real.mul_self_sqrt (hw.nonneg q), div_eq_mul_inv]

/-! ### Density of the smooth tests -/

/-- The embedded smooth tests of compact support. -/
def smoothSub (hw : SpectralDensity α k w) : Submodule ℝ Hfreq where
  carrier := {v | ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ emb w f = v}
  add_mem' := by
    rintro _ _ ⟨f, hf, hfc, rfl⟩ ⟨g, hg, hgc, rfl⟩
    exact ⟨fun x => f x + g x, hf.add hg, hfc.add hgc,
      hw.emb_add (isTest_of_contDiff hf hfc) (isTest_of_contDiff hg hgc)⟩
  zero_mem' := ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, hw.emb_zero⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, hfc, rfl⟩
    exact ⟨fun x => c * f x, contDiff_const.mul hf,
      hfc.mono fun x hx => right_ne_zero_of_mul hx,
      hw.emb_const_mul c (isTest_of_contDiff hf hfc)⟩

/-- A vector orthogonal to the embedded smooth tests is killed by
`√w · ĥ` for every bump `h` at the origin. -/
theorem ae_eq_zero_of_orthogonal (hw : SpectralDensity α k w) {u : Hfreq}
    (hu : ∀ f : Space → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ⟪emb w f, u⟫ = 0)
    (h : ContDiffBump (0 : Space)) :
    (fun q => Real.sqrt (w q) * cosT h q * u q) =ᵐ[volume] 0 := by
  have hh : Continuous h := h.continuous
  have hhc : HasCompactSupport h := h.hasCompactSupport
  have hsm : ContDiff ℝ ∞ h := h.contDiff
  have hs0 : ∀ q, sinT h q = 0 := sinT_eq_zero_of_even h.neg
  have hth : IsTest h := isTest_of_contDiff hsm hhc
  have hGI : Integrable fun q => Real.sqrt (w q) * cosT h q * u q := by
    refine (L2.integrable_inner (emb w h) u).congr ?_
    filter_upwards [hw.emb_ae hth] with q hq
    rw [hq, Real.inner_apply, embFun, hs0, add_zero]
  have hcI : ∀ a : Space, Integrable fun q =>
      Real.sqrt (w q) * cosT h q * u q * Real.cos (dotR q a) := fun a =>
    integrable_mul_of_abs_le_one hGI
      (Real.continuous_cos.comp (continuous_dotR_left a)).aestronglyMeasurable
      fun _ => Real.abs_cos_le_one _
  have hsI : ∀ a : Space, Integrable fun q =>
      Real.sqrt (w q) * cosT h q * u q * Real.sin (dotR q a) := fun a =>
    integrable_mul_of_abs_le_one hGI
      (Real.continuous_sin.comp (continuous_dotR_left a)).aestronglyMeasurable
      fun _ => Real.abs_sin_le_one _
  have hsum : ∀ a : Space,
      (∫ q, Real.sqrt (w q) * cosT h q * u q * Real.cos (dotR q a)) +
        ∫ q, Real.sqrt (w q) * cosT h q * u q * Real.sin (dotR q a) = 0 := by
    intro a
    have hsa : ContDiff ℝ ∞ fun x => h (x - a) := hsm.comp (contDiff_id.sub contDiff_const)
    have hca : HasCompactSupport fun x => h (x - a) :=
      hhc.comp_homeomorph (Homeomorph.subRight a)
    have h0 := hu _ hsa hca
    rw [L2.inner_def] at h0
    rw [← integral_add (hcI a) (hsI a), ← h0]
    refine integral_congr_ae ?_
    filter_upwards [hw.emb_ae (isTest_of_contDiff hsa hca)] with q hq
    rw [hq, Real.inner_apply, embFun, cosT_translate hh hhc, sinT_translate hh hhc, hs0]
    ring
  have hdiff : ∀ a : Space,
      (∫ q, Real.sqrt (w q) * cosT h q * u q * Real.cos (dotR q a)) -
        ∫ q, Real.sqrt (w q) * cosT h q * u q * Real.sin (dotR q a) = 0 := by
    intro a
    have h1 := hsum (-a)
    simp only [dotR_neg_right, Real.cos_neg, Real.sin_neg, mul_neg, integral_neg] at h1
    linarith
  exact ae_eq_zero_of_trig_transform_eq_zero hGI (fun a => by linarith [hsum a, hdiff a])
    fun a => by linarith [hsum a, hdiff a]

end SpectralDensity

/-- The bump of radius `1 / (n + 1)` at the origin. -/
def bumpN (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_lt_one_div_of_lt h (by linarith)

/-- The cosine transform of a bump at the origin is positive at the
frequencies below the inverse of its radius. -/
theorem cosT_bump_pos (h : ContDiffBump (0 : Space)) {q : Space}
    (hq : 3 * ‖q‖ * h.rOut ≤ 1) : 0 < cosT h q := by
  have hI : 0 < ∫ x, h x := h.integral_pos
  have hle : ∫ x, h x * Real.cos 1 ≤ cosT h q := by
    refine integral_mono (h.integrable.mul_const _)
      (integrable_mul_trig h.continuous h.hasCompactSupport Real.continuous_cos q) fun x => ?_
    show h x * Real.cos 1 ≤ h x * Real.cos (dotR q x)
    by_cases hx : h x = 0
    · rw [hx, zero_mul, zero_mul]
    · have hxb : ‖x‖ < h.rOut := by
        have hmem : x ∈ Function.support h := hx
        rwa [h.support_eq, mem_ball_zero_iff] at hmem
      have hdot : |dotR q x| ≤ 1 :=
        (abs_dotR_le q x).trans ((mul_le_mul_of_nonneg_left hxb.le (by positivity)).trans hq)
      have hcos : Real.cos 1 ≤ Real.cos (dotR q x) := by
        rw [← Real.cos_abs (dotR q x)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.one_le_pi_div_two, Real.pi_pos]) hdot
      exact mul_le_mul_of_nonneg_left hcos h.nonneg
  rw [integral_mul_const] at hle
  exact lt_of_lt_of_le (mul_pos hI Real.cos_one_pos) hle

theorem exists_cosT_bumpN_pos (q : Space) : ∃ n : ℕ, 0 < cosT (bumpN n) q := by
  obtain ⟨n, hn⟩ := exists_nat_ge (3 * ‖q‖)
  refine ⟨n, cosT_bump_pos (bumpN n) ?_⟩
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  show 3 * ‖q‖ * (1 / ((n : ℝ) + 1)) ≤ 1
  rw [mul_one_div, div_le_one h]
  linarith

namespace SpectralDensity

variable {α : ℝ} {k w : Space → ℝ}

theorem smoothSub_orthogonal (hw : SpectralDensity α k w) : hw.smoothSubᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hu' : ∀ f : Space → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ⟪emb w f, u⟫ = 0 :=
    fun f hf hfc => (Submodule.mem_orthogonal _ u).mp hu _ ⟨f, hf, hfc, rfl⟩
  obtain ⟨c, hc0, hlow⟩ := hw.lower
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hall : ∀ᵐ q, ∀ n : ℕ, Real.sqrt (w q) * cosT (bumpN n) q * u q = 0 :=
    ae_all_iff.mpr fun n => hw.ae_eq_zero_of_orthogonal hu' (bumpN n)
  filter_upwards [hall, hlow] with q hq hq2
  obtain ⟨n, hn⟩ := exists_cosT_bumpN_pos q
  have hwpos : 0 < w q := lt_of_lt_of_le (mul_pos hc0 (lorentz_pos q)) hq2
  have h2 : 0 < Real.sqrt (w q) * cosT (bumpN n) q := mul_pos (Real.sqrt_pos.mpr hwpos) hn
  exact (mul_eq_zero.mp (hq n)).resolve_left h2.ne'

/-- **The smooth tests of compact support are dense** in the frequency
space. -/
theorem exists_emb_near (hw : SpectralDensity α k w) (v : Hfreq) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ‖emb w f - v‖ < ε := by
  have htop : hw.smoothSub.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr hw.smoothSub_orthogonal
  have hv : v ∈ closure (hw.smoothSub : Set Hfreq) := by
    rw [← Submodule.topologicalClosure_coe, htop]
    exact Submodule.mem_top
  obtain ⟨_, ⟨f, hf, hfc, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hv ε hε
  exact ⟨f, hf, hfc, by rwa [dist_comm, dist_eq_norm] at hd⟩

end SpectralDensity

end HigherVoa.Ising
