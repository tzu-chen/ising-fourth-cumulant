module

public import HigherVoa.Ising.DirichletSum
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The form of a summable kernel as an integral over the frequency cube

This file serves (spec) of Lemma 6.1 of the manuscript. It is stated on the
lattice `ι → ℤ` of any finite rank and does not mention the Ising model.

The proof of Lemma 6.1 writes the form of the pair function at the mesh
`1 / R` as an integral over `𝕋_R = [-π R, π R]³`:
`G(b, b) = (2π R)⁻³ ∫_{𝕋_R} |b̂_R(q)|² Ĝ(q / R) dq`. Here this is
`integral_fcube_specW_mul_cosTr`, for a summable kernel `h` in place of the
pair function: `∫_{𝕋_R} specW S b (q / R) cosTr h (q / R) dq` equals
`(2π R)^ι kerForm h S b`. The proof integrates the characters of the lattice
over the cube, one coordinate at a time.

## Main definitions

* `Ising.fcube R`: the cube `[-π R, π R]^ι`; `Ising.frq R q = q / R`.

## Main statements

* `integral_fcube_cos`: the integral of a character over the cube.
* `integral_fcube_specW_mul_cosTr`: the form as an integral.
* `specW_shift_sub`: the weight of a first difference of `b` in the direction
  `e` is `4 sin² (θ · e / 2)` times the weight of `b`.
* `hsin_le_sq`, `sq_le_hsin`: `t² / π² ≤ sin² (t / 2) ≤ t² / 4`, the lower
  bound for `|t| ≤ π`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

variable {ι : Type*} [Fintype ι]

/-! ### The frequency cube -/

/-- The frequency cube `[-π R, π R]^ι`, the set `𝕋_R` of the manuscript. -/
def fcube (R : ℝ) : Set (ι → ℝ) := Set.Icc (fun _ => -(Real.pi * R)) fun _ => Real.pi * R

/-- The lattice frequency `q / R` of a point of the frequency cube. -/
def frq (R : ℝ) (q : ι → ℝ) : ι → ℝ := fun i => q i / R

omit [Fintype ι] in
theorem mem_fcube {R : ℝ} {q : ι → ℝ} : q ∈ fcube R ↔ ∀ i, |q i| ≤ Real.pi * R := by
  simp only [fcube, Set.mem_Icc, Pi.le_def, abs_le, forall_and]

theorem measurableSet_fcube (R : ℝ) : MeasurableSet (fcube (ι := ι) R) := measurableSet_Icc

omit [Fintype ι] in
theorem continuous_frq (R : ℝ) : Continuous (frq (ι := ι) R) := by
  unfold frq
  fun_prop

theorem continuous_dotZ (x : ι → ℤ) : Continuous fun θ : ι → ℝ => dotZ θ x := by
  unfold dotZ
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

/-- The transform of a summable kernel is continuous. -/
theorem continuous_cosTr {h : (ι → ℤ) → ℝ} (hh : Summable h) : Continuous (cosTr h) := by
  have h1 : ∀ x : ι → ℤ, Continuous fun θ : ι → ℝ => h x * Real.cos (dotZ θ x) := fun x =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ x))
  show Continuous fun θ : ι → ℝ => ∑' x, h x * Real.cos (dotZ θ x)
  refine continuous_tsum h1 hh.abs fun x θ => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

theorem continuous_specW (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) : Continuous (specW S b) := by
  unfold specW
  exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ (y - x)))

/-- A continuous function is integrable on the frequency cube. -/
theorem integrableOn_fcube {E : Type*} [NormedAddCommGroup E] {f : (ι → ℝ) → E}
    (hf : Continuous f) (R : ℝ) : IntegrableOn f (fcube R) :=
  hf.integrableOn_Icc

/-! ### The characters over the cube -/

/-- The integral of a character of `ℤ` over one side of the cube. -/
theorem integral_Icc_exp {R : ℝ} (hR : 0 < R) (v : ℤ) :
    ∫ t in Set.Icc (-(Real.pi * R)) (Real.pi * R),
        Complex.exp (((t / R * (v : ℝ) : ℝ) : ℂ) * Complex.I) =
      if v = 0 then ((2 * Real.pi * R : ℝ) : ℂ) else 0 := by
  have hπR : 0 < Real.pi * R := mul_pos Real.pi_pos hR
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ t : ℝ, Complex.exp (((t / R * ((0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
      intro t
      rw [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    simp only [h0, ite_true]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
      Complex.real_smul, mul_one]
    congr 1
    ring
  · rw [ite_eq_right hv, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -(Real.pi * R) ≤ Real.pi * R)]
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (v : ℂ) * (R : ℂ)⁻¹ * Complex.I := ⟨_, rfl⟩
    have hc0 : c ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hv) (inv_ne_zero hRc)) Complex.I_ne_zero
    have hexp : ∀ t : ℝ, Complex.exp (((t / R * (v : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (c * t) := by
      intro t
      rw [hc]
      congr 1
      push_cast
      ring
    simp only [hexp]
    rw [integral_exp_mul_complex hc0]
    have hRR : (R : ℂ)⁻¹ * (R : ℂ) = 1 := inv_mul_cancel₀ hRc
    have h1 : c * ((Real.pi * R : ℝ) : ℂ) =
        c * ((-(Real.pi * R) : ℝ) : ℂ) + (v : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hc]
      push_cast
      linear_combination (2 * (v : ℂ) * Real.pi * Complex.I) * hRR
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- The integral of a character of the lattice over the frequency cube. -/
theorem integral_fcube_cos {R : ℝ} (hR : 0 < R) (v : ι → ℤ) :
    ∫ q in fcube R, Real.cos (dotZ (frq R q) v) =
      if v = 0 then (2 * Real.pi * R) ^ Fintype.card ι else 0 := by
  classical
  have hre : (fun q : ι → ℝ => Real.cos (dotZ (frq R q) v)) = fun q =>
      (∏ i, Complex.exp (((q i / R * (v i : ℝ) : ℝ) : ℂ) * Complex.I)).re := by
    funext q
    simp only [dotZ, frq]
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re]
  have hcont : Continuous fun q : ι → ℝ =>
      ∏ i, Complex.exp (((q i / R * (v i : ℝ) : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have hRe := Complex.reCLM.integral_comp_comm (integrableOn_fcube hcont R)
  simp only [Complex.reCLM_apply] at hRe
  have hvol : (volume : Measure (ι → ℝ)).restrict (fcube R) = Measure.pi fun _ : ι =>
      (volume : Measure ℝ).restrict (Set.Icc (-(Real.pi * R)) (Real.pi * R)) := by
    rw [fcube, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  have hprod := integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun (i : ι) (t : ℝ) => Complex.exp (((t / R * (v i : ℝ) : ℝ) : ℂ) * Complex.I))
    (μ := fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc (-(Real.pi * R)) (Real.pi * R)))
  rw [hre, hRe, hvol, hprod, Finset.prod_congr rfl fun i _ => integral_Icc_exp hR (v i),
    Fintype.prod_ite_zero]
  by_cases h : ∀ i, v i = 0
  · rw [ite_eq_left (funext h : v = 0), ite_eq_left h, Finset.prod_const, Finset.card_univ,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [ite_eq_right (fun h' : v = 0 => h fun i => congrFun h' i), ite_eq_right h,
      Complex.zero_re]

/-- The integral over the cube of the transform against one character. -/
theorem integral_fcube_cos_mul_cosTr {h : (ι → ℤ) → ℝ} (hh : Summable h) {R : ℝ} (hR : 0 < R)
    (w : ι → ℤ) :
    ∫ q in fcube R, Real.cos (dotZ (frq R q) w) * cosTr h (frq R q) =
      (2 * Real.pi * R) ^ Fintype.card ι * ((h w + h (-w)) / 2) := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (2 * Real.pi * R) ^ Fintype.card ι := ⟨_, rfl⟩
  rw [← hV]
  have hcc : ∀ u : ι → ℤ, Continuous fun q : ι → ℝ => Real.cos (dotZ (frq R q) u) := fun u =>
    Real.continuous_cos.comp ((continuous_dotZ u).comp (continuous_frq R))
  have hterm : ∀ q : ι → ℝ, Real.cos (dotZ (frq R q) w) * cosTr h (frq R q) =
      ∑' z, h z * ((Real.cos (dotZ (frq R q) (z - w)) +
        Real.cos (dotZ (frq R q) (z + w))) / 2) := by
    intro q
    rw [cosTr, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [dotZ_sub, dotZ_add, Real.cos_sub, Real.cos_add]
    ring
  have hFc : ∀ z : ι → ℤ, Continuous fun q : ι → ℝ =>
      h z * ((Real.cos (dotZ (frq R q) (z - w)) + Real.cos (dotZ (frq R q) (z + w))) / 2) :=
    fun z => continuous_const.mul (((hcc (z - w)).add (hcc (z + w))).div_const 2)
  have hFi : ∀ z : ι → ℤ, Integrable (fun q : ι → ℝ =>
      h z * ((Real.cos (dotZ (frq R q) (z - w)) + Real.cos (dotZ (frq R q) (z + w))) / 2))
      (volume.restrict (fcube R)) := fun z => integrableOn_fcube (hFc z) R
  have hsum : Summable fun z : ι → ℤ => ∫ q in fcube R,
      ‖h z * ((Real.cos (dotZ (frq R q) (z - w)) +
        Real.cos (dotZ (frq R q) (z + w))) / 2)‖ := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun q => norm_nonneg _)
      (fun z => ?_) (hh.abs.mul_right (volume.real (fcube (ι := ι) R)))
    have hle : ∀ q ∈ fcube (ι := ι) R,
        ‖h z * ((Real.cos (dotZ (frq R q) (z - w)) +
          Real.cos (dotZ (frq R q) (z + w))) / 2)‖ ≤ |h z| := fun q _ => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;>
        linarith [Real.neg_one_le_cos (dotZ (frq R q) (z - w)),
          Real.cos_le_one (dotZ (frq R q) (z - w)),
          Real.neg_one_le_cos (dotZ (frq R q) (z + w)),
          Real.cos_le_one (dotZ (frq R q) (z + w))]
    calc ∫ q in fcube R, ‖h z * ((Real.cos (dotZ (frq R q) (z - w)) +
            Real.cos (dotZ (frq R q) (z + w))) / 2)‖
        ≤ ∫ _ in fcube (ι := ι) R, |h z| :=
          setIntegral_mono_on (hFi z).norm (integrableOn_fcube continuous_const R)
            (measurableSet_fcube R) hle
      _ = |h z| * volume.real (fcube (ι := ι) R) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [setIntegral_congr_fun (measurableSet_fcube R) fun q _ => hterm q,
    ← integral_tsum_of_summable_integral_norm hFi hsum]
  have hz : ∀ z : ι → ℤ, ∫ q in fcube R, h z * ((Real.cos (dotZ (frq R q) (z - w)) +
      Real.cos (dotZ (frq R q) (z + w))) / 2) =
      (h z * (if z - w = 0 then V else 0) + h z * (if z + w = 0 then V else 0)) / 2 := by
    intro z
    rw [integral_const_mul, integral_div,
      integral_add (integrableOn_fcube (hcc (z - w)) R) (integrableOn_fcube (hcc (z + w)) R),
      integral_fcube_cos hR, integral_fcube_cos hR, ← hV]
    ring
  have hs1 : HasSum (fun z : ι → ℤ => h z * (if z - w = 0 then V else 0)) (h w * V) := by
    have h1 := hasSum_single (f := fun z : ι → ℤ => h z * (if z - w = 0 then V else 0)) w
      fun z hz => by simp only [ite_eq_right (sub_ne_zero.mpr hz), mul_zero]
    simpa only [sub_self, ite_true] using h1
  have hs2 : HasSum (fun z : ι → ℤ => h z * (if z + w = 0 then V else 0)) (h (-w) * V) := by
    have h1 := hasSum_single (f := fun z : ι → ℤ => h z * (if z + w = 0 then V else 0)) (-w)
      fun z hz => by
        simp only [ite_eq_right fun h0 : z + w = 0 => hz (eq_neg_of_add_eq_zero_left h0),
          mul_zero]
    simpa only [neg_add_cancel, ite_true] using h1
  rw [tsum_congr hz, ((hs1.add hs2).div_const 2).tsum_eq]
  ring

/-- **The form of a summable kernel as an integral over the frequency
cube**: `∫_{𝕋_R} specW S b (q / R) cosTr h (q / R) dq = (2π R)^ι kerForm h S b`. -/
theorem integral_fcube_specW_mul_cosTr {h : (ι → ℤ) → ℝ} (hh : Summable h) {R : ℝ}
    (hR : 0 < R) (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) :
    ∫ q in fcube R, specW S b (frq R q) * cosTr h (frq R q) =
      (2 * Real.pi * R) ^ Fintype.card ι * kerForm h S b := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (2 * Real.pi * R) ^ Fintype.card ι := ⟨_, rfl⟩
  have hexp : ∀ q : ι → ℝ, specW S b (frq R q) * cosTr h (frq R q) =
      ∑ x ∈ S, ∑ y ∈ S,
        b x * b y * (Real.cos (dotZ (frq R q) (y - x)) * cosTr h (frq R q)) := by
    intro q
    unfold specW
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hint : ∀ u : ι → ℤ, Integrable (fun q : ι → ℝ =>
      Real.cos (dotZ (frq R q) u) * cosTr h (frq R q)) (volume.restrict (fcube R)) := fun u =>
    integrableOn_fcube
      ((Real.continuous_cos.comp ((continuous_dotZ u).comp (continuous_frq R))).mul
        ((continuous_cosTr hh).comp (continuous_frq R))) R
  rw [setIntegral_congr_fun (measurableSet_fcube R) fun q _ => hexp q,
    integral_finsetSum S fun x _ => integrable_finsetSum S fun y _ =>
      (hint (y - x)).const_mul (b x * b y)]
  have hin : ∀ x ∈ S, ∫ q in fcube R, ∑ y ∈ S,
      b x * b y * (Real.cos (dotZ (frq R q) (y - x)) * cosTr h (frq R q)) =
      ∑ y ∈ S, b x * b y * (V * ((h (y - x) + h (-(y - x))) / 2)) := fun x _ => by
    rw [integral_finsetSum S fun y _ => (hint (y - x)).const_mul (b x * b y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul, integral_fcube_cos_mul_cosTr hh hR, hV]
  rw [Finset.sum_congr rfl hin, ← hV]
  have h1 : kerForm h S b = ∑ x ∈ S, ∑ y ∈ S, b x * b y * h (y - x) := rfl
  have h2 := kerForm_eq_swap h S b
  calc ∑ x ∈ S, ∑ y ∈ S, b x * b y * (V * ((h (y - x) + h (-(y - x))) / 2))
      = V / 2 * (∑ x ∈ S, ∑ y ∈ S, b x * b y * h (y - x)) +
          V / 2 * (∑ x ∈ S, ∑ y ∈ S, b x * b y * h (x - y)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by rw [neg_sub]; ring
    _ = V * kerForm h S b := by rw [← h1, ← h2]; ring

/-! ### First differences -/

/-- The weight is the square modulus of `∑ₓ bₓ e^{i θ · x}`. -/
theorem specW_eq_norm (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) (θ : ι → ℝ) :
    specW S b θ =
      ‖∑ x ∈ S, (b x : ℂ) * Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have h1 : ∀ x ∈ S, ((b x : ℂ) * Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I)).re =
      b x * Real.cos (dotZ θ x) := fun x _ => by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h2 : ∀ x ∈ S, ((b x : ℂ) * Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I)).im =
      b x * Real.sin (dotZ θ x) := fun x _ => by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [specW_eq, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  ring

/-- **The weight of a first difference.** If `b` vanishes off `S`, and `S'`
contains `S` and `S - e`, then the weight on `S'` of `x ↦ b (x + e) - b x`
is `4 sin² (θ · e / 2)` times the weight of `b` on `S`. -/
theorem specW_shift_sub (b : (ι → ℤ) → ℝ) (e : ι → ℤ) {S S' : Finset (ι → ℤ)}
    (hb : ∀ x, x ∉ S → b x = 0) (hSS : S ⊆ S') (hSe : ∀ x ∈ S, x - e ∈ S') (θ : ι → ℝ) :
    specW S' (fun x => b (x + e) - b x) θ = 4 * hsin (dotZ θ e) * specW S b θ := by
  obtain ⟨E, hE⟩ : ∃ E : (ι → ℤ) → ℂ,
      E = fun x => Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hEadd : ∀ x y, E (x + y) = E x * E y := fun x y => by
    simp only [hE]
    rw [dotZ_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hkey : ∀ y, E (-e) * ((b y : ℂ) * E y) = (b y : ℂ) * E (y - e) := fun y => by
    rw [sub_eq_add_neg, hEadd]
    ring
  have hB : ∑ x ∈ S', (b x : ℂ) * E x = ∑ x ∈ S, (b x : ℂ) * E x :=
    (Finset.sum_subset hSS fun x _ hx => by rw [hb x hx, Complex.ofReal_zero, zero_mul]).symm
  have hshift : ∑ x ∈ S', (b (x + e) : ℂ) * E x = E (-e) * ∑ x ∈ S, (b x : ℂ) * E x := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij_ne_zero (fun y _ _ => y - e) (fun y hy _ => hSe y hy)
      (fun y₁ _ _ y₂ _ _ h12 => sub_left_injective h12) (fun x _ hx => ?_) fun y _ _ => ?_
    · have hmem : x + e ∈ S := by
        by_contra hn
        exact hx (by rw [hb _ hn, Complex.ofReal_zero, zero_mul])
      refine ⟨x + e, hmem, ?_, add_sub_cancel_right x e⟩
      rw [hkey, add_sub_cancel_right]
      exact hx
    · rw [sub_add_cancel]
      exact hkey y
  have hD : ∑ x ∈ S', ((b (x + e) - b x : ℝ) : ℂ) * E x =
      (E (-e) - 1) * ∑ x ∈ S, (b x : ℂ) * E x := by
    have hsplit : ∀ x ∈ S', ((b (x + e) - b x : ℝ) : ℂ) * E x =
        (b (x + e) : ℂ) * E x - (b x : ℂ) * E x := fun x _ => by
      rw [Complex.ofReal_sub, sub_mul]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hshift, hB]
    ring
  have hnorm : ‖E (-e) - 1‖ ^ 2 = 4 * hsin (dotZ θ e) := by
    simp only [hE]
    rw [norm_exp_sub_one_sq, dotZ_neg, hsin_neg]
  calc specW S' (fun x => b (x + e) - b x) θ
      = ‖∑ x ∈ S', ((b (x + e) - b x : ℝ) : ℂ) * E x‖ ^ 2 := by rw [specW_eq_norm, hE]
    _ = ‖E (-e) - 1‖ ^ 2 * ‖∑ x ∈ S, (b x : ℂ) * E x‖ ^ 2 := by rw [hD, norm_mul, mul_pow]
    _ = 4 * hsin (dotZ θ e) * specW S b θ := by rw [hnorm, specW_eq_norm, hE]

/-! ### Bounds for `sin² (t / 2)` -/

theorem hsin_le_sq (t : ℝ) : hsin t ≤ t ^ 2 / 4 := by
  rw [hsin_eq]
  calc Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
    _ = t ^ 2 / 4 := by ring

theorem sq_le_hsin {t : ℝ} (ht : |t| ≤ Real.pi) : t ^ 2 / Real.pi ^ 2 ≤ hsin t := by
  have h0 : hsin t = hsin |t| := by
    rcases abs_choice t with h | h
    · rw [h]
    · rw [h, hsin_neg]
  have habs : 0 ≤ |t| := abs_nonneg t
  have h1 : 2 / Real.pi * (|t| / 2) ≤ Real.sin (|t| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h2 : 0 ≤ 2 / Real.pi * (|t| / 2) := by positivity
  rw [h0, hsin_eq]
  calc t ^ 2 / Real.pi ^ 2 = (2 / Real.pi * (|t| / 2)) ^ 2 := by
        rw [← sq_abs t]
        ring
    _ ≤ Real.sin (|t| / 2) ^ 2 := pow_le_pow_left₀ h2 h1 2

end HigherVoa.Ising
