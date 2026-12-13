module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The cubic B-spline and its transform

This file serves Section 11 of the manuscript.

Section 11 tests the inverse `1 / w` of the spectral density against the
transforms of smooth functions of compact support and concludes, from the
structure of distributions supported at a point, that `1 / w` is a polynomial.
Here the tests are built from one explicit function, the cubic B-spline

`η(x) = 2/3 − x² + |x|³/2` on `|x| ≤ 1`, `(2 − |x|)³/6` on `1 ≤ |x| ≤ 2`,

and zero elsewhere, whose transform is `∫ η(x) cos(t x) dx = (sin(t/2)/(t/2))⁴`
(`integral_spline_mul_cos`). The transform is integrable, so the inversion
theorem of Mathlib applies (`integral_sinc4_mul_cos`).

The reason for the choice is `exists_spline_shift_local`: for `a` off the
knots, the symmetrized translate `η(x − a) + η(x + a)` equals
`2 η(a) + j₂(a) x²` identically near `x = 0`. A combination of two such
translates is therefore identically `1` near zero, another is identically
`x²`, and every other translate differs from a combination of these two by a
function that vanishes near zero. This replaces the Taylor argument of the
text by exact algebra.

`InvPair ψ φ` records a pair with `∫ φ(t) cos(t x) dt = 2π ψ(x)`, for an even
continuous `φ` with `|φ(t)| (1 + t²)² ≤ M`. The pairs are closed under sums,
multiples, symmetrized translation and scaling, and
`InvPair.integral_sq_mul` reads the second moment of `φ` off the quadratic
term of `ψ` at zero.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory

namespace HigherVoa.Ising

/-! ### The transform -/

/-- `(sin(t/2) / (t/2))⁴`, the transform of the cubic B-spline. -/
def sinc4 (t : ℝ) : ℝ := Real.sinc (t / 2) ^ 4

theorem continuous_sinc4 : Continuous sinc4 :=
  (Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 4

theorem sinc4_nonneg (t : ℝ) : 0 ≤ sinc4 t := by
  have e : sinc4 t = (Real.sinc (t / 2) ^ 2) ^ 2 := by
    unfold sinc4
    ring
  rw [e]
  exact sq_nonneg _

theorem sinc4_le_one (t : ℝ) : sinc4 t ≤ 1 := by
  unfold sinc4
  rw [← Even.pow_abs (⟨2, rfl⟩ : Even 4)]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

theorem abs_sinc4 (t : ℝ) : |sinc4 t| = sinc4 t := abs_of_nonneg (sinc4_nonneg t)

theorem sinc4_neg (t : ℝ) : sinc4 (-t) = sinc4 t := by
  unfold sinc4
  rw [neg_div, Real.sinc_neg]

theorem sinc4_zero : sinc4 0 = 1 := by simp [sinc4]

theorem pow_four_mul_sinc4 (t : ℝ) : t ^ 4 * sinc4 t = 16 * Real.sin (t / 2) ^ 4 := by
  unfold sinc4
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [Real.sinc_of_ne_zero (div_ne_zero ht two_ne_zero)]
    field_simp
    ring

theorem sin_pow_four_le_one (u : ℝ) : Real.sin u ^ 4 ≤ 1 := by
  rw [← Even.pow_abs (⟨2, rfl⟩ : Even 4)]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)

/-- `sinc4 t ≤ 25 / (1 + t²)²`. -/
theorem sinc4_mul_le (t : ℝ) : sinc4 t * (1 + t ^ 2) ^ 2 ≤ 25 := by
  rcases le_or_gt (t ^ 2) 4 with h | h
  · have h2 : (1 + t ^ 2) ^ 2 ≤ 25 := by nlinarith [sq_nonneg t]
    calc sinc4 t * (1 + t ^ 2) ^ 2 ≤ 1 * 25 :=
          mul_le_mul (sinc4_le_one t) h2 (by positivity) zero_le_one
      _ = 25 := one_mul _
  · have h3 : t ^ 4 * sinc4 t ≤ 16 := by
      rw [pow_four_mul_sinc4]
      linarith [sin_pow_four_le_one (t / 2)]
    have h4 : (1 + t ^ 2) ^ 2 ≤ 25 / 16 * t ^ 4 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ t ^ 2 / 4 - 1)
        (by positivity : (0 : ℝ) ≤ 9 * t ^ 2 / 4 + 1)]
    calc sinc4 t * (1 + t ^ 2) ^ 2 ≤ sinc4 t * (25 / 16 * t ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (sinc4_nonneg t)
      _ = 25 / 16 * (t ^ 4 * sinc4 t) := by ring
      _ ≤ 25 / 16 * 16 := by gcongr
      _ = 25 := by norm_num

/-! ### The spline -/

/-- The cubic B-spline with the knots `-2, -1, 0, 1, 2`. -/
def spline (x : ℝ) : ℝ :=
  if |x| ≤ 1 then 2 / 3 - x ^ 2 + |x| ^ 3 / 2 else if |x| ≤ 2 then (2 - |x|) ^ 3 / 6 else 0

theorem spline_neg (x : ℝ) : spline (-x) = spline x := by
  simp [spline]

theorem spline_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : spline x = 2 / 3 - x ^ 2 + |x| ^ 3 / 2 := by
  simp [spline, h]

theorem spline_of_one_le {x : ℝ} (h1 : 1 ≤ |x|) (h2 : |x| ≤ 2) :
    spline x = (2 - |x|) ^ 3 / 6 := by
  unfold spline
  rcases h1.eq_or_lt with h | h
  · rw [ite_eq_left h.symm.le, ← sq_abs x, ← h]
    norm_num
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h2]

theorem spline_of_two_le {x : ℝ} (h : 2 ≤ |x|) : spline x = 0 := by
  rcases h.eq_or_lt with h' | h'
  · rw [spline_of_one_le (by linarith) h'.symm.le, ← h']
    norm_num
  · unfold spline
    rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr h')]

theorem continuous_spline : Continuous spline := by
  unfold spline
  refine Continuous.if_le (by fun_prop) ?_ continuous_abs continuous_const ?_
  · refine Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const ?_
    intro x hx
    rw [hx]
    norm_num
  · intro x hx
    rw [ite_eq_left (by linarith), ← sq_abs x, hx]
    norm_num

theorem spline_nonneg (x : ℝ) : 0 ≤ spline x := by
  rcases le_or_gt |x| 1 with h | h
  · rw [spline_of_abs_le_one h, ← sq_abs x]
    nlinarith [abs_nonneg x, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - |x|)
      (by nlinarith [abs_nonneg x] : (0 : ℝ) ≤ 1 + |x| - |x| ^ 2)]
  · rcases le_or_gt |x| 2 with h2 | h2
    · rw [spline_of_one_le h.le h2]
      have : 0 ≤ 2 - |x| := by linarith
      positivity
    · rw [spline_of_two_le h2.le]

/-- `η ≥ 1/6` on `[-1, 1]`. -/
theorem spline_ge {x : ℝ} (h : |x| ≤ 1) : 1 / 6 ≤ spline x := by
  rw [spline_of_abs_le_one h, ← sq_abs x]
  nlinarith [abs_nonneg x, mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - |x|)
    (by nlinarith [abs_nonneg x] : (0 : ℝ) ≤ 1 + |x| - |x| ^ 2)]

theorem support_spline_subset : Function.support spline ⊆ Set.Ioc (-2) 2 := by
  intro x hx
  have hlt : |x| < 2 := by
    by_contra hge
    exact hx (spline_of_two_le (not_lt.mp hge))
  exact ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩

theorem hasCompactSupport_spline : HasCompactSupport spline :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_spline_subset.trans Set.Ioc_subset_Icc_self)

/-! ### The transform of the spline -/

/-- A primitive of `t⁴ p(x) cos(t x)` for the cubic `p = c₀ + c₁ x + c₂ x² + c₃ x³`. -/
def cubicPrim (c₀ c₁ c₂ c₃ t x : ℝ) : ℝ :=
  t ^ 3 * (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) * Real.sin (t * x)
    + t ^ 2 * (c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2) * Real.cos (t * x)
    - t * (2 * c₂ + 6 * c₃ * x) * Real.sin (t * x) - 6 * c₃ * Real.cos (t * x)

theorem hasDerivAt_cubicPrim (c₀ c₁ c₂ c₃ t x : ℝ) :
    HasDerivAt (cubicPrim c₀ c₁ c₂ c₃ t)
      (t ^ 4 * (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) * Real.cos (t * x)) x := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
  have hs : HasDerivAt (fun x : ℝ => Real.sin (t * x)) (Real.cos (t * x) * (t * 1)) x :=
    (Real.hasDerivAt_sin (t * x)).comp x (hx.const_mul t)
  have hc : HasDerivAt (fun x : ℝ => Real.cos (t * x)) (-Real.sin (t * x) * (t * 1)) x :=
    (Real.hasDerivAt_cos (t * x)).comp x (hx.const_mul t)
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hp0 := (((hasDerivAt_const x c₀).fun_add (hx.const_mul c₁)).fun_add
    (h2.const_mul c₂)).fun_add (h3.const_mul c₃)
  have hp1 := ((hasDerivAt_const x c₁).fun_add (hx.const_mul (2 * c₂))).fun_add
    (h2.const_mul (3 * c₃))
  have hp2 := (hasDerivAt_const x (2 * c₂)).fun_add (hx.const_mul (6 * c₃))
  have h := ((((hp0.const_mul (t ^ 3)).fun_mul hs).fun_add
    ((hp1.const_mul (t ^ 2)).fun_mul hc)).fun_sub ((hp2.const_mul t).fun_mul hs)).fun_sub
      (hc.const_mul (6 * c₃))
  have e : cubicPrim c₀ c₁ c₂ c₃ t = fun y : ℝ =>
      t ^ 3 * (c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3) * Real.sin (t * y)
        + t ^ 2 * (c₁ + 2 * c₂ * y + 3 * c₃ * y ^ 2) * Real.cos (t * y)
        - t * (2 * c₂ + 6 * c₃ * y) * Real.sin (t * y) - 6 * c₃ * Real.cos (t * y) := rfl
  rw [e]
  convert h using 1
  ring

theorem integral_cubic_mul_cos (c₀ c₁ c₂ c₃ t a b : ℝ) :
    ∫ x in a..b, t ^ 4 * (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) * Real.cos (t * x) =
      cubicPrim c₀ c₁ c₂ c₃ t b - cubicPrim c₀ c₁ c₂ c₃ t a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_cubicPrim c₀ c₁ c₂ c₃ t x)
    ((by fun_prop : Continuous fun x : ℝ =>
      t ^ 4 * (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) * Real.cos (t * x)).intervalIntegrable _ _)

theorem pow_four_mul_integral_spline_mul_cos (t : ℝ) :
    t ^ 4 * ∫ x, spline x * Real.cos (t * x) = 16 * Real.sin (t / 2) ^ 4 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun x => spline x * Real.cos (t * x) := ⟨_, rfl⟩
  have hfx : ∀ x, f x = spline x * Real.cos (t * x) := fun x => by rw [hf]
  have hfc : Continuous f := by
    rw [hf]
    exact continuous_spline.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hfe : ∀ x, f (-x) = f x := fun x => by
    rw [hfx, hfx, spline_neg, mul_neg, Real.cos_neg]
  have hsupp : Function.support f ⊆ Set.Ioc (-2) 2 := by
    intro x hx
    refine support_spline_subset fun h0 => hx ?_
    rw [hfx, h0, zero_mul]
  have h1 : ∫ x, f x = ∫ x in (-2 : ℝ)..2, f x :=
    (intervalIntegral.integral_eq_integral_of_support_subset hsupp).symm
  have hii : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    hfc.intervalIntegrable a b
  have h2 : ∫ x in (-2 : ℝ)..2, f x = (∫ x in (-2 : ℝ)..0, f x) + ∫ x in (0 : ℝ)..2, f x :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have h3 : ∫ x in (-2 : ℝ)..0, f x = ∫ x in (0 : ℝ)..2, f x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2) f
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun x _ => hfe x
  have h4 : ∫ x in (0 : ℝ)..2, f x = (∫ x in (0 : ℝ)..1, f x) + ∫ x in (1 : ℝ)..2, f x :=
    (intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)).symm
  have h5 : t ^ 4 * ∫ x in (0 : ℝ)..1, f x =
      cubicPrim (2 / 3) 0 (-1) (1 / 2) t 1 - cubicPrim (2 / 3) 0 (-1) (1 / 2) t 0 := by
    rw [← integral_cubic_mul_cos, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hax : |x| = x := abs_of_nonneg hx.1
    show t ^ 4 * f x = _
    rw [hfx, spline_of_abs_le_one (by rw [hax]; exact hx.2), hax]
    ring
  have h6 : t ^ 4 * ∫ x in (1 : ℝ)..2, f x =
      cubicPrim (4 / 3) (-2) 1 (-(1 / 6)) t 2 - cubicPrim (4 / 3) (-2) 1 (-(1 / 6)) t 1 := by
    rw [← integral_cubic_mul_cos, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le one_le_two] at hx
    have hax : |x| = x := abs_of_nonneg (by linarith [hx.1])
    show t ^ 4 * f x = _
    rw [hfx, spline_of_one_le (by rw [hax]; exact hx.1) (by rw [hax]; exact hx.2), hax]
    ring
  have hc2 : Real.cos (t * 2) = 2 * Real.cos t ^ 2 - 1 := by
    rw [mul_comm]
    exact Real.cos_two_mul t
  have hc1 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have e : 2 * (t / 2) = t := by ring
    rw [e, Real.cos_sq'] at h
    linarith
  have h7 : t ^ 4 * ∫ x, spline x * Real.cos (t * x) =
      2 * (t ^ 4 * ∫ x in (0 : ℝ)..1, f x) + 2 * (t ^ 4 * ∫ x in (1 : ℝ)..2, f x) := by
    have e : ∫ x, spline x * Real.cos (t * x) = ∫ x, f x := by rw [hf]
    rw [e, h1, h2, h3, h4]
    ring
  rw [h7, h5, h6]
  simp only [cubicPrim, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]
  rw [hc2, hc1]
  ring

/-- A real function times a function bounded by one is integrable. -/
theorem integrable_mul_of_abs_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (h1 : ∀ x, |g x| ≤ 1) : Integrable (fun x => f x * g x) μ :=
  Integrable.mono' hf.abs (hf.aestronglyMeasurable.mul hg) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h1 x))

theorem continuous_integral_mul_cos {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous fun t : ℝ => ∫ x, f x * Real.cos (t * x) := by
  refine continuous_of_dominated (F := fun t x => f x * Real.cos (t * x))
    (bound := fun x => |f x|)
    (fun t => hf.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun x : ℝ => Real.cos (t * x)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun x => ?_) hf.abs
    (Eventually.of_forall fun x => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem integrable_spline : Integrable spline :=
  continuous_spline.integrable_of_hasCompactSupport hasCompactSupport_spline

/-- **The transform of the spline**: `∫ η(x) cos(t x) dx = (sin(t/2)/(t/2))⁴`. -/
theorem integral_spline_mul_cos (t : ℝ) : ∫ x, spline x * Real.cos (t * x) = sinc4 t := by
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    (continuous_integral_mul_cos integrable_spline) continuous_sinc4 fun s hs => ?_) t
  have hs0 : s ≠ 0 := hs
  apply mul_left_cancel₀ (pow_ne_zero 4 hs0)
  rw [pow_four_mul_integral_spline_mul_cos, pow_four_mul_sinc4]

/-- The integral of an odd function vanishes. -/
theorem integral_eq_zero_of_odd {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x) : ∫ x, g x = 0 := by
  have h := integral_neg_eq_self g volume
  simp only [hg] at h
  rw [integral_neg] at h
  linarith

theorem integral_spline_mul_sin (t : ℝ) : ∫ x, spline x * Real.sin (t * x) = 0 :=
  integral_eq_zero_of_odd fun x => by
    rw [spline_neg, mul_neg, Real.sin_neg, mul_neg]

theorem integral_spline : ∫ x, spline x = 1 := by
  have h := integral_spline_mul_cos 0
  simpa [sinc4_zero] using h

/-! ### Inversion -/

/-- A continuous function with `|φ(t)| (1 + t²)² ≤ M` is integrable against `1 + t²`. -/
theorem integrable_one_add_sq_mul {φ : ℝ → ℝ} (hc : Continuous φ) {M : ℝ}
    (hM : ∀ t, |φ t| * (1 + t ^ 2) ^ 2 ≤ M) : Integrable fun t => (1 + t ^ 2) * φ t := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul M)
    (by fun_prop : Continuous fun t => (1 + t ^ 2) * φ t).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have hp : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, ← div_eq_mul_inv, le_div_iff₀ hp]
  calc (1 + t ^ 2) * |φ t| * (1 + t ^ 2) = |φ t| * (1 + t ^ 2) ^ 2 := by ring
    _ ≤ M := hM t

theorem integrable_of_abs_le_one_add_sq_mul {φ g : ℝ → ℝ} (hc : Continuous φ) {M : ℝ}
    (hM : ∀ t, |φ t| * (1 + t ^ 2) ^ 2 ≤ M) (hg : AEStronglyMeasurable g volume)
    (hle : ∀ t, |g t| ≤ (1 + t ^ 2) * |φ t|) : Integrable g := by
  refine Integrable.mono' (integrable_one_add_sq_mul hc hM).abs hg
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  exact hle t

theorem integrable_sinc4 : Integrable sinc4 :=
  integrable_of_abs_le_one_add_sq_mul continuous_sinc4
    (fun t => by rw [abs_sinc4]; exact sinc4_mul_le t) continuous_sinc4.aestronglyMeasurable
    fun t => le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg t])

open scoped FourierTransform in
/-- **Inversion for the spline**: `∫ sinc4(t) cos(t x) dt = 2π η(x)`. -/
theorem integral_sinc4_mul_cos (x : ℝ) :
    ∫ t, sinc4 t * Real.cos (t * x) = 2 * Real.pi * spline x := by
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun y => ((spline y : ℝ) : ℂ) := ⟨_, rfl⟩
  have hfv : ∀ v, f v = ((spline v : ℝ) : ℂ) := fun v => by rw [hf]
  have hfc : Continuous f := by
    rw [hf]
    exact Complex.continuous_ofReal.comp continuous_spline
  have hfI : Integrable f := by
    rw [hf]
    exact integrable_spline.ofReal
  have hsc : ∀ c : ℝ, Integrable fun v => spline v * Real.cos (c * v) := fun c =>
    integrable_mul_of_abs_le_one integrable_spline
      (by fun_prop : Continuous fun v : ℝ => Real.cos (c * v)).aestronglyMeasurable
      fun v => Real.abs_cos_le_one _
  have hss : ∀ c : ℝ, Integrable fun v => spline v * Real.sin (c * v) := fun c =>
    integrable_mul_of_abs_le_one integrable_spline
      (by fun_prop : Continuous fun v : ℝ => Real.sin (c * v)).aestronglyMeasurable
      fun v => Real.abs_sin_le_one _
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = ((sinc4 (2 * Real.pi * ξ) : ℝ) : ℂ) := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have e : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f v =
        ((spline v * Real.cos (2 * Real.pi * ξ * v) : ℝ) : ℂ) -
          ((spline v * Real.sin (2 * Real.pi * ξ * v) : ℝ) : ℂ) * Complex.I := by
      intro v
      have e1 : (-2 * Real.pi * v * ξ) = -(2 * Real.pi * ξ * v) := by ring
      rw [e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg, hfv, smul_eq_mul]
      push_cast
      ring
    simp_rw [e]
    rw [integral_sub (hsc _).ofReal ((hss _).ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, integral_spline_mul_cos,
      integral_spline_mul_sin]
    simp
  have hFfun : 𝓕 f = fun ξ : ℝ => ((sinc4 (2 * Real.pi * ξ) : ℝ) : ℂ) := funext hF
  have hsI : Integrable fun ξ : ℝ => sinc4 (2 * Real.pi * ξ) :=
    integrable_sinc4.comp_mul_left' h2π
  have hFI : Integrable (𝓕 f) := by
    rw [hFfun]
    exact hsI.ofReal
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfI hFI) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have e' : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * -x) * Complex.I) • 𝓕 f v =
      ((sinc4 (2 * Real.pi * v) * Real.cos (2 * Real.pi * v * x) : ℝ) : ℂ) +
        ((sinc4 (2 * Real.pi * v) * Real.sin (2 * Real.pi * v * x) : ℝ) : ℂ) * Complex.I := by
    intro v
    have e1 : (-2 * Real.pi * v * -x) = 2 * Real.pi * v * x := by ring
    rw [e1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hF, smul_eq_mul]
    push_cast
    ring
  simp_rw [e'] at hinv
  have hA : Integrable fun v : ℝ => sinc4 (2 * Real.pi * v) * Real.cos (2 * Real.pi * v * x) :=
    integrable_mul_of_abs_le_one hsI
      (by fun_prop : Continuous fun v : ℝ => Real.cos (2 * Real.pi * v * x)).aestronglyMeasurable
      fun v => Real.abs_cos_le_one _
  have hB : Integrable fun v : ℝ => sinc4 (2 * Real.pi * v) * Real.sin (2 * Real.pi * v * x) :=
    integrable_mul_of_abs_le_one hsI
      (by fun_prop : Continuous fun v : ℝ => Real.sin (2 * Real.pi * v * x)).aestronglyMeasurable
      fun v => Real.abs_sin_le_one _
  rw [integral_add hA.ofReal (hB.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, hfv] at hinv
  have hre := congrArg Complex.re hinv
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, mul_one] at hre
  have hsub : ∫ v, sinc4 (2 * Real.pi * v) * Real.cos (2 * Real.pi * v * x) =
      |(2 * Real.pi)⁻¹| • ∫ t, sinc4 t * Real.cos (t * x) :=
    Measure.integral_comp_mul_left (fun t => sinc4 t * Real.cos (t * x)) (2 * Real.pi)
  rw [hsub, abs_of_pos (by positivity), smul_eq_mul] at hre
  calc ∫ t, sinc4 t * Real.cos (t * x)
      = 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ t, sinc4 t * Real.cos (t * x)) :=
        (mul_inv_cancel_left₀ h2π _).symm
    _ = 2 * Real.pi * spline x := by rw [hre]

/-! ### Pairs for the inversion formula -/

/-- `φ` is continuous, even and `O((1 + t²)⁻²)`, and its cosine transform is
`2π ψ`: `∫ φ(t) cos(t x) dt = 2π ψ(x)`. -/
structure InvPair (ψ φ : ℝ → ℝ) : Prop where
  continuous : Continuous φ
  even : ∀ t, φ (-t) = φ t
  decay : ∃ M : ℝ, ∀ t, |φ t| * (1 + t ^ 2) ^ 2 ≤ M
  inv : ∀ x, ∫ t, φ t * Real.cos (t * x) = 2 * Real.pi * ψ x

theorem invPair_spline : InvPair spline sinc4 :=
  ⟨continuous_sinc4, sinc4_neg, ⟨25, fun t => by rw [abs_sinc4]; exact sinc4_mul_le t⟩,
    integral_sinc4_mul_cos⟩

theorem cos_eq_one_sub_two_mul_sin_half_sq (u : ℝ) :
    Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
  have h := Real.cos_two_mul (u / 2)
  have e : 2 * (u / 2) = u := by ring
  rw [e, Real.cos_sq'] at h
  linarith

theorem sq_mul_sinc_sq (u : ℝ) : u ^ 2 * Real.sinc (u / 2) ^ 2 = 2 - 2 * Real.cos u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [Real.sinc_of_ne_zero (div_ne_zero hu two_ne_zero), cos_eq_one_sub_two_mul_sin_half_sq u]
    field_simp
    ring

namespace InvPair

variable {ψ φ ψ₁ φ₁ ψ₂ φ₂ : ℝ → ℝ}

theorem congr (h : InvPair ψ φ) {ψ' φ' : ℝ → ℝ} (hψ : ∀ x, ψ' x = ψ x)
    (hφ : ∀ t, φ' t = φ t) : InvPair ψ' φ' := by
  have e1 : ψ' = ψ := funext hψ
  have e2 : φ' = φ := funext hφ
  rw [e1, e2]
  exact h

theorem integrable_of_le (h : InvPair ψ φ) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume)
    (hle : ∀ t, |g t| ≤ (1 + t ^ 2) * |φ t|) : Integrable g := by
  obtain ⟨M, hM⟩ := h.decay
  exact integrable_of_abs_le_one_add_sq_mul h.continuous hM hg hle

theorem integrable (h : InvPair ψ φ) : Integrable φ :=
  h.integrable_of_le h.continuous.aestronglyMeasurable fun t =>
    le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [sq_nonneg t])

theorem integrable_mul_cos (h : InvPair ψ φ) (x : ℝ) :
    Integrable fun t => φ t * Real.cos (t * x) :=
  integrable_mul_of_abs_le_one h.integrable
    (by fun_prop : Continuous fun t : ℝ => Real.cos (t * x)).aestronglyMeasurable
    fun t => Real.abs_cos_le_one _

theorem integrable_sq_mul (h : InvPair ψ φ) : Integrable fun t => t ^ 2 * φ t :=
  h.integrable_of_le ((continuous_pow 2).mul h.continuous).aestronglyMeasurable fun t => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem integral_mul_sin (h : InvPair ψ φ) (x : ℝ) : ∫ t, φ t * Real.sin (t * x) = 0 :=
  integral_eq_zero_of_odd fun t => by rw [h.even, neg_mul, Real.sin_neg, mul_neg]

theorem integral_eq (h : InvPair ψ φ) : ∫ t, φ t = 2 * Real.pi * ψ 0 := by
  have h0 := h.inv 0
  simpa using h0

theorem add (h₁ : InvPair ψ₁ φ₁) (h₂ : InvPair ψ₂ φ₂) :
    InvPair (fun x => ψ₁ x + ψ₂ x) fun t => φ₁ t + φ₂ t := by
  obtain ⟨M₁, hM₁⟩ := h₁.decay
  obtain ⟨M₂, hM₂⟩ := h₂.decay
  refine ⟨h₁.continuous.add h₂.continuous, fun t => by rw [h₁.even, h₂.even],
    ⟨M₁ + M₂, fun t => ?_⟩, fun x => ?_⟩
  · calc |φ₁ t + φ₂ t| * (1 + t ^ 2) ^ 2 ≤ (|φ₁ t| + |φ₂ t|) * (1 + t ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ = |φ₁ t| * (1 + t ^ 2) ^ 2 + |φ₂ t| * (1 + t ^ 2) ^ 2 := by ring
      _ ≤ M₁ + M₂ := add_le_add (hM₁ t) (hM₂ t)
  · have e : (fun t => (φ₁ t + φ₂ t) * Real.cos (t * x)) =
        fun t => φ₁ t * Real.cos (t * x) + φ₂ t * Real.cos (t * x) := by
      funext t
      ring
    rw [e, integral_add (h₁.integrable_mul_cos x) (h₂.integrable_mul_cos x), h₁.inv, h₂.inv]
    ring

theorem const_mul (c : ℝ) (h : InvPair ψ φ) : InvPair (fun x => c * ψ x) fun t => c * φ t := by
  obtain ⟨M, hM⟩ := h.decay
  refine ⟨continuous_const.mul h.continuous, fun t => by rw [h.even],
    ⟨|c| * M, fun t => ?_⟩, fun x => ?_⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM t) (abs_nonneg c)
  · have e : (fun t => c * φ t * Real.cos (t * x)) = fun t => c * (φ t * Real.cos (t * x)) := by
      funext t
      ring
    rw [e, integral_const_mul, h.inv]
    ring

/-- Symmetrized translation: `ψ(x − a) + ψ(x + a)` pairs with `2 cos(a t) φ(t)`. -/
theorem shift (a : ℝ) (h : InvPair ψ φ) :
    InvPair (fun x => ψ (x - a) + ψ (x + a)) fun t => 2 * Real.cos (a * t) * φ t := by
  obtain ⟨M, hM⟩ := h.decay
  refine ⟨(continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
    continuous_id))).mul h.continuous, fun t => by rw [h.even, mul_neg, Real.cos_neg],
    ⟨2 * M, fun t => ?_⟩, fun x => ?_⟩
  · have h1 : |2 * Real.cos (a * t) * φ t| ≤ 2 * |φ t| := by
      rw [abs_mul, abs_mul, abs_two]
      have h2 := Real.abs_cos_le_one (a * t)
      nlinarith [abs_nonneg (φ t), abs_nonneg (Real.cos (a * t))]
    calc |2 * Real.cos (a * t) * φ t| * (1 + t ^ 2) ^ 2 ≤ 2 * |φ t| * (1 + t ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * (|φ t| * (1 + t ^ 2) ^ 2) := by ring
      _ ≤ 2 * M := by linarith [hM t]
  · have e : (fun t => 2 * Real.cos (a * t) * φ t * Real.cos (t * x)) =
        fun t => φ t * Real.cos (t * (x - a)) + φ t * Real.cos (t * (x + a)) := by
      funext t
      rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add, mul_comm a t]
      ring
    rw [e, integral_add (h.integrable_mul_cos _) (h.integrable_mul_cos _), h.inv, h.inv]
    ring

/-- Scaling: `ψ(x / ε) / ε` pairs with `φ(ε t)`. -/
theorem scale {ε : ℝ} (hε : 0 < ε) (h : InvPair ψ φ) :
    InvPair (fun x => ψ (x / ε) / ε) fun t => φ (ε * t) := by
  obtain ⟨M, hM⟩ := h.decay
  have hε' : ε ≠ 0 := hε.ne'
  refine ⟨h.continuous.comp (continuous_const.mul continuous_id),
    fun t => by rw [mul_neg, h.even], ⟨(1 + (ε ^ 2)⁻¹) ^ 2 * M, fun t => ?_⟩, fun x => ?_⟩
  · have h1 : 1 + t ^ 2 ≤ (1 + (ε ^ 2)⁻¹) * (1 + (ε * t) ^ 2) := by
      have e : (1 + (ε ^ 2)⁻¹) * (1 + (ε * t) ^ 2) = 1 + t ^ 2 + (ε ^ 2)⁻¹ + (ε * t) ^ 2 := by
        field_simp
        ring
      rw [e]
      have h3 := sq_nonneg (ε * t)
      have h4 : 0 ≤ (ε ^ 2)⁻¹ := by positivity
      linarith
    have h2 : (1 + t ^ 2) ^ 2 ≤ ((1 + (ε ^ 2)⁻¹) * (1 + (ε * t) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    calc |φ (ε * t)| * (1 + t ^ 2) ^ 2
        ≤ |φ (ε * t)| * ((1 + (ε ^ 2)⁻¹) * (1 + (ε * t) ^ 2)) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = (1 + (ε ^ 2)⁻¹) ^ 2 * (|φ (ε * t)| * (1 + (ε * t) ^ 2) ^ 2) := by ring
      _ ≤ (1 + (ε ^ 2)⁻¹) ^ 2 * M := mul_le_mul_of_nonneg_left (hM _) (by positivity)
  · have e1 : ∀ t : ℝ, ε * t * (x / ε) = t * x := fun t => by
      field_simp
    have hsub : ∫ t, φ (ε * t) * Real.cos (ε * t * (x / ε)) =
        |ε⁻¹| • ∫ u, φ u * Real.cos (u * (x / ε)) :=
      Measure.integral_comp_mul_left (fun u => φ u * Real.cos (u * (x / ε))) ε
    simp_rw [e1] at hsub
    rw [hsub, h.inv, abs_of_pos (inv_pos.mpr hε), smul_eq_mul]
    ring

/-- **The second moment** of `φ` is read off the quadratic term of `ψ` at
zero: if `ψ(x) = α + β x²` near zero, then `∫ t² φ(t) dt = −4π β`. -/
theorem integral_sq_mul (h : InvPair ψ φ) {α β δ : ℝ} (hδ : 0 < δ)
    (hloc : ∀ x, |x| ≤ δ → ψ x = α + β * x ^ 2) : ∫ t, t ^ 2 * φ t = -(4 * Real.pi * β) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ => δ * (1 / ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hs0 : ∀ n, 0 < s n := fun n => by
    rw [hs]
    positivity
  have hsδ : ∀ n, s n ≤ δ := fun n => by
    rw [hs]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc δ * (1 / ((n : ℝ) + 1)) ≤ δ * 1 := mul_le_mul_of_nonneg_left h1 hδ.le
      _ = δ := mul_one δ
  have hst : Tendsto s atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
    rw [mul_zero] at h1
    rw [hs]
    exact h1
  have h1 : ∀ n, ∫ t, t ^ 2 * φ t * Real.sinc (t * s n / 2) ^ 2 = -(4 * Real.pi * β) := by
    intro n
    have hsn : s n ≠ 0 := (hs0 n).ne'
    have e : (fun t => t ^ 2 * φ t * Real.sinc (t * s n / 2) ^ 2) =
        fun t => (s n ^ 2)⁻¹ * (2 * φ t - 2 * (φ t * Real.cos (t * s n))) := by
      funext t
      have e2 : 2 * φ t - 2 * (φ t * Real.cos (t * s n)) =
          φ t * ((t * s n) ^ 2 * Real.sinc (t * s n / 2) ^ 2) := by
        rw [sq_mul_sinc_sq]
        ring
      rw [e2]
      field_simp
    rw [e, integral_const_mul, integral_sub (h.integrable.const_mul 2)
      ((h.integrable_mul_cos _).const_mul 2), integral_const_mul, integral_const_mul,
      h.integral_eq, h.inv, hloc 0 (by simpa using hδ.le),
      hloc (s n) (by rw [abs_of_pos (hs0 n)]; exact hsδ n)]
    field_simp
    ring
  have h2 : Tendsto (fun n => ∫ t, t ^ 2 * φ t * Real.sinc (t * s n / 2) ^ 2) atTop
      (𝓝 (∫ t, t ^ 2 * φ t)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => |t ^ 2 * φ t|) (fun n => ?_)
      h.integrable_sq_mul.abs (fun n => Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => ?_)
    · exact (((continuous_pow 2).mul h.continuous).mul ((Real.continuous_sinc.comp
        ((continuous_id.mul continuous_const).div_const 2)).pow 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
    · have hc : Tendsto (fun n => Real.sinc (t * s n / 2)) atTop (𝓝 (Real.sinc (t * 0 / 2))) :=
        (Real.continuous_sinc.tendsto _).comp ((hst.const_mul t).div_const 2)
      have h3 := (hc.pow 2).const_mul (t ^ 2 * φ t)
      simpa using h3
  refine tendsto_nhds_unique h2 ?_
  have e : (fun n => ∫ t, t ^ 2 * φ t * Real.sinc (t * s n / 2) ^ 2) =
      fun _ => -(4 * Real.pi * β) := funext h1
  rw [e]
  exact tendsto_const_nhds

end InvPair

/-! ### Symmetrized translates near zero -/

/-- The coefficient of `x²` in `η(x − a) + η(x + a)` near `x = 0`. -/
def jet2 (a : ℝ) : ℝ := if |a| < 1 then 3 * |a| - 2 else if |a| < 2 then 2 - |a| else 0

theorem jet2_neg (a : ℝ) : jet2 (-a) = jet2 a := by
  simp [jet2]

theorem exists_spline_shift_local_of_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1) (ha2 : a ≠ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| ≤ δ →
      spline (x - a) + spline (x + a) = 2 * spline a + jet2 a * x ^ 2 := by
  have haa : |a| = a := abs_of_pos ha0
  rcases lt_or_gt_of_ne ha1 with h1 | h1
  · refine ⟨min a (1 - a), lt_min ha0 (by linarith), fun x hx => ?_⟩
    have hx' := abs_le.mp (hx.trans (min_le_left _ _))
    have hx1' := abs_le.mp (hx.trans (min_le_right _ _))
    have e1 : |x - a| = a - x := by
      rw [abs_of_nonpos (by linarith [hx'.2])]
      ring
    have e2 : |x + a| = x + a := abs_of_nonneg (by linarith [hx'.1])
    have ej : jet2 a = 3 * a - 2 := by
      rw [jet2, haa, ite_eq_left h1]
    rw [spline_of_abs_le_one (x := x - a) (by rw [e1]; linarith [hx1'.1]),
      spline_of_abs_le_one (x := x + a) (by rw [e2]; linarith [hx1'.2]),
      spline_of_abs_le_one (x := a) (by rw [haa]; exact h1.le), e1, e2, haa, ej]
    ring
  · rcases lt_or_gt_of_ne ha2 with h2 | h2
    · refine ⟨min (a - 1) (2 - a), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
      have hxa := abs_le.mp (hx.trans (min_le_left _ _))
      have hxb := abs_le.mp (hx.trans (min_le_right _ _))
      have e1 : |x - a| = a - x := by
        rw [abs_of_nonpos (by linarith [hxa.2])]
        ring
      have e2 : |x + a| = x + a := abs_of_nonneg (by linarith [hxa.1])
      have ej : jet2 a = 2 - a := by
        rw [jet2, haa, ite_eq_right (not_lt.mpr h1.le), ite_eq_left h2]
      rw [spline_of_one_le (x := x - a) (by rw [e1]; linarith [hxa.2])
          (by rw [e1]; linarith [hxb.1]),
        spline_of_one_le (x := x + a) (by rw [e2]; linarith [hxa.1])
          (by rw [e2]; linarith [hxb.2]),
        spline_of_one_le (x := a) (by rw [haa]; exact h1.le) (by rw [haa]; exact h2.le),
        e1, e2, haa, ej]
      ring
    · refine ⟨a - 2, by linarith, fun x hx => ?_⟩
      have hxa := abs_le.mp hx
      have e1 : |x - a| = a - x := by
        rw [abs_of_nonpos (by linarith [hxa.2])]
        ring
      have e2 : |x + a| = x + a := abs_of_nonneg (by linarith [hxa.1])
      have ej : jet2 a = 0 := by
        rw [jet2, haa, ite_eq_right (not_lt.mpr (by linarith)),
          ite_eq_right (not_lt.mpr h2.le)]
      rw [spline_of_two_le (x := x - a) (by rw [e1]; linarith [hxa.2]),
        spline_of_two_le (x := x + a) (by rw [e2]; linarith [hxa.1]),
        spline_of_two_le (x := a) (by rw [haa]; exact h2.le), ej]
      ring

/-- **The translates are quadratic near zero.** For `a` off the knots
(`a ≠ 0`, `|a| ≠ 1`, `|a| ≠ 2`), `η(x − a) + η(x + a) = 2 η(a) + j₂(a) x²`
for all `x` near zero. -/
theorem exists_spline_shift_local {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≠ 1) (ha2 : |a| ≠ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| ≤ δ →
      spline (x - a) + spline (x + a) = 2 * spline a + jet2 a * x ^ 2 := by
  rcases lt_or_gt_of_ne ha0 with h | h
  · have hpos : 0 < -a := by linarith
    have hab : |a| = -a := abs_of_neg h
    obtain ⟨δ, hδ, hloc⟩ := exists_spline_shift_local_of_pos hpos (by rwa [← hab])
      (by rwa [← hab])
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have h1 := hloc x hx
    rw [sub_neg_eq_add, ← sub_eq_add_neg, spline_neg, jet2_neg] at h1
    linarith
  · have hab : |a| = a := abs_of_pos h
    exact exists_spline_shift_local_of_pos h (by rwa [← hab]) (by rwa [← hab])

/-- The symmetrized translate `η(x − a) + η(x + a)`. -/
def splineShift (a x : ℝ) : ℝ := spline (x - a) + spline (x + a)

/-- The transform `2 cos(a t) sinc4(t)` of `splineShift a`. -/
def sincShift (a t : ℝ) : ℝ := 2 * Real.cos (a * t) * sinc4 t

theorem invPair_splineShift (a : ℝ) : InvPair (splineShift a) (sincShift a) :=
  invPair_spline.shift a

/-- The monomial `1` (`false`) or `x²` (`true`). -/
def mono (b : Bool) (x : ℝ) : ℝ := if b then x ^ 2 else 1

/-- The jet of `splineShift a` at zero: `2 η(a)` (`false`) and `j₂(a)` (`true`). -/
def jetc (b : Bool) (a : ℝ) : ℝ := if b then jet2 a else 2 * spline a

/-- Two units: a combination of translates that is `1` near zero (`false`),
and one that is `x²` near zero (`true`). -/
def unitPsi (b : Bool) (x : ℝ) : ℝ :=
  if b then (23 * splineShift (3 / 2) x - splineShift (1 / 2) x) / 12
  else splineShift (1 / 2) x + splineShift (3 / 2) x

/-- The transforms of the units. -/
def unitPhi (b : Bool) (t : ℝ) : ℝ :=
  if b then (23 * sincShift (3 / 2) t - sincShift (1 / 2) t) / 12
  else sincShift (1 / 2) t + sincShift (3 / 2) t

theorem invPair_unit (b : Bool) : InvPair (unitPsi b) (unitPhi b) := by
  cases b
  · exact ((invPair_splineShift (1 / 2)).add (invPair_splineShift (3 / 2))).congr
      (fun x => by simp only [unitPsi, Bool.false_eq_true, ↓reduceIte])
      (fun t => by simp only [unitPhi, Bool.false_eq_true, ↓reduceIte])
  · exact (((invPair_splineShift (3 / 2)).const_mul (23 / 12)).add
      ((invPair_splineShift (1 / 2)).const_mul (-(1 / 12)))).congr
      (fun x => by
        simp only [unitPsi, ↓reduceIte]
        ring)
      (fun t => by
        simp only [unitPhi, ↓reduceIte]
        ring)

theorem spline_half : spline (1 / 2) = 23 / 48 := by
  have h : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [spline_of_abs_le_one (x := 1 / 2) (by rw [h]; norm_num), h]
  norm_num

theorem spline_three_half : spline (3 / 2) = 1 / 48 := by
  have h : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  rw [spline_of_one_le (x := 3 / 2) (by rw [h]; norm_num) (by rw [h]; norm_num), h]
  norm_num

theorem jet2_half : jet2 (1 / 2) = -(1 / 2) := by
  have h : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  rw [jet2, h, ite_eq_left (by norm_num : (1 / 2 : ℝ) < 1)]
  norm_num

theorem jet2_three_half : jet2 (3 / 2) = 1 / 2 := by
  have h : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  rw [jet2, h, ite_eq_right (by norm_num : ¬ (3 / 2 : ℝ) < 1),
    ite_eq_left (by norm_num : (3 / 2 : ℝ) < 2)]
  norm_num

/-- The units are `1` and `x²` near zero. -/
theorem exists_unitPsi_local (b : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| ≤ δ → unitPsi b x = mono b x := by
  have a1 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have a2 : |(3 / 2 : ℝ)| = 3 / 2 := abs_of_pos (by norm_num)
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_spline_shift_local (a := 1 / 2) (by norm_num)
    (by rw [a1]; norm_num) (by rw [a1]; norm_num)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_spline_shift_local (a := 3 / 2) (by norm_num)
    (by rw [a2]; norm_num) (by rw [a2]; norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  have e₁ : splineShift (1 / 2) x = 23 / 24 - x ^ 2 / 2 := by
    rw [splineShift, h₁ x (hx.trans (min_le_left _ _)), spline_half, jet2_half]
    ring
  have e₂ : splineShift (3 / 2) x = 1 / 24 + x ^ 2 / 2 := by
    rw [splineShift, h₂ x (hx.trans (min_le_right _ _)), spline_three_half, jet2_three_half]
    ring
  cases b
  · simp only [unitPsi, mono, Bool.false_eq_true, ↓reduceIte]
    rw [e₁, e₂]
    ring
  · simp only [unitPsi, mono, ↓reduceIte]
    rw [e₁, e₂]
    ring

/-- The translate minus its jet at zero, written with the units. -/
def defectPsi (a x : ℝ) : ℝ :=
  splineShift a x - jetc false a * unitPsi false x - jetc true a * unitPsi true x

/-- The transform of `defectPsi a`. -/
def defectPhi (a t : ℝ) : ℝ :=
  sincShift a t - jetc false a * unitPhi false t - jetc true a * unitPhi true t

theorem invPair_defect (a : ℝ) : InvPair (defectPsi a) (defectPhi a) :=
  (((invPair_splineShift a).add ((invPair_unit false).const_mul (-(jetc false a)))).add
    ((invPair_unit true).const_mul (-(jetc true a)))).congr
    (fun x => by
      simp only [defectPsi]
      ring)
    (fun t => by
      simp only [defectPhi]
      ring)

/-- **The defect vanishes near zero** for `a` off the knots. -/
theorem exists_defectPsi_local {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| ≠ 1) (ha2 : |a| ≠ 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x| ≤ δ → defectPsi a x = 0 := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := exists_spline_shift_local ha0 ha1 ha2
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_unitPsi_local false
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_unitPsi_local true
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun x hx => ?_⟩
  have hx₀ := hx.trans (min_le_left _ _)
  have hx₁ := (hx.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hx₂ := (hx.trans (min_le_right _ _)).trans (min_le_right _ _)
  have e : splineShift a x = 2 * spline a + jet2 a * x ^ 2 := h₀ x hx₀
  simp only [defectPsi, h₁ x hx₁, h₂ x hx₂, e, jetc, mono, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The constants `2π` (`false`) and `−4π` (`true`) of the two moments. -/
def kappa (b : Bool) : ℝ := if b then -(4 * Real.pi) else 2 * Real.pi

theorem kappa_ne_zero (b : Bool) : kappa b ≠ 0 := by
  cases b
  · simp only [kappa, Bool.false_eq_true, ↓reduceIte]
    positivity
  · simp only [kappa, ↓reduceIte]
    exact neg_ne_zero.mpr (by positivity)

/-- The moments of `φ` from the jet of `ψ` at zero: if `ψ = c₀ + c₂ x²` near
zero, then `∫ φ = 2π c₀` and `∫ t² φ = −4π c₂`. -/
theorem InvPair.integral_mono_mul {ψ φ : ℝ → ℝ} (h : InvPair ψ φ) {c : Bool → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hloc : ∀ x, |x| ≤ δ → ψ x = c false + c true * x ^ 2) (b : Bool) :
    ∫ t, mono b t * φ t = kappa b * c b := by
  cases b
  · simp only [mono, kappa, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [h.integral_eq, hloc 0 (by simpa using hδ.le)]
    ring
  · simp only [mono, kappa, ↓reduceIte]
    rw [h.integral_sq_mul hδ hloc]
    ring

/-! ### The scaled spline -/

/-- The spline at the scale `s`, with integral one: `η(x / s) / s`. -/
def splineAt (s x : ℝ) : ℝ := spline (x / s) / s

theorem invPair_splineAt {s : ℝ} (hs : 0 < s) : InvPair (splineAt s) fun t => sinc4 (s * t) :=
  invPair_spline.scale hs

theorem continuous_splineAt (s : ℝ) : Continuous (splineAt s) :=
  (continuous_spline.comp (continuous_id.div_const s)).div_const s

theorem splineAt_nonneg {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 ≤ splineAt s x :=
  div_nonneg (spline_nonneg _) hs.le

theorem splineAt_eq_zero {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : 2 * s ≤ |x|) : splineAt s x = 0 := by
  have h : 2 ≤ |x / s| := by
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs]
    exact hx
  rw [splineAt, spline_of_two_le h, zero_div]

theorem splineAt_ge {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : |x| ≤ s) : 1 / 6 / s ≤ splineAt s x := by
  have h : |x / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact hx
  exact div_le_div_of_nonneg_right (spline_ge h) hs.le

/-- The transform of the scaled spline: `∫ η_s(x) cos(t x) dx = sinc4(s t)`. -/
theorem integral_splineAt_mul_cos {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x, splineAt s x * Real.cos (t * x) = sinc4 (s * t) := by
  have e1 : ∀ x : ℝ, t * s * (x / s) = t * x := fun x => by
    field_simp
  have hsub : ∫ x, spline (x / s) * Real.cos (t * s * (x / s)) =
      |s| • ∫ y, spline y * Real.cos (t * s * y) :=
    Measure.integral_comp_div (fun y => spline y * Real.cos (t * s * y)) s
  simp_rw [e1] at hsub
  have e2 : (fun x => splineAt s x * Real.cos (t * x)) =
      fun x => s⁻¹ * (spline (x / s) * Real.cos (t * x)) := by
    funext x
    rw [splineAt]
    ring
  rw [e2, integral_const_mul, hsub, integral_spline_mul_cos, abs_of_pos hs, smul_eq_mul,
    mul_comm t s]
  field_simp

theorem integral_splineAt_mul_sin (s t : ℝ) : ∫ x, splineAt s x * Real.sin (t * x) = 0 :=
  integral_eq_zero_of_odd fun x => by
    rw [splineAt, splineAt, neg_div, spline_neg, mul_neg, Real.sin_neg, mul_neg]

end HigherVoa.Ising
