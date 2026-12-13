module

public import HigherVoa.Ising.LatticeFourier
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The comparison of Poisson kernels and of moment sequences

This is the one-dimensional comparison behind the bound (compare) in the proof
of Lemma 6.1 of the manuscript.

For `0 ≤ r < 1` the Poisson kernel is
`P_r t = 1 + 2 ∑_{n ≥ 1} r^n cos (n t) = (1 - r²) / ((1 - r)² + 4 r sin² (t/2))`.
With `s = sin² (·/2)` it satisfies, for all `p` and `t`,
`s p · P_r p ≤ (s p + s t) · P_r t`: after clearing denominators the
difference is `(1 - r²) (s t (1 - r)² + 4 r (s p)²)`. The text uses the
bound `P_r t ≥ P_r p · min {1, s p / s t}`; the form here loses a factor at
most two, and has no case distinction.

A sequence `u n = ∫ r^n dμ` of moments of a finite measure on `[0, 1]` that
is summable has the cosine series `∫ P_r t dμ`, so the same comparison holds
for it. The interchange of the series and the integral is made for
`(ρ r)^n` with `ρ < 1`, where the series is dominated by a geometric one,
and `ρ` is then sent to one.

## Main definitions

* `Ising.hsin t`: `sin² (t / 2)`, as `(1 - cos t) / 2`.
* `Ising.poissonCoef s n`: the coefficient of `r^n` in `P_r s`.

## Main statements

* `hasSum_pow_mul_cos`: the cosine series of the powers of `q`.
* `poisson_compare`: the comparison of two values of a Poisson kernel.
* `moment_compare`: **the comparison for a summable moment sequence.**
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

/-- `sin² (t / 2)`. -/
def hsin (t : ℝ) : ℝ := (1 - Real.cos t) / 2

theorem hsin_nonneg (t : ℝ) : 0 ≤ hsin t := by
  unfold hsin
  linarith [Real.cos_le_one t]

theorem hsin_le_one (t : ℝ) : hsin t ≤ 1 := by
  unfold hsin
  linarith [Real.neg_one_le_cos t]

theorem cos_eq_hsin (t : ℝ) : Real.cos t = 1 - 2 * hsin t := by
  unfold hsin
  ring

/-- The cosine series of the powers of `q`. -/
theorem hasSum_pow_mul_cos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (t : ℝ) :
    HasSum (fun n : ℕ => q ^ n * Real.cos (n * t))
      ((1 - q * Real.cos t) / (1 - 2 * q * Real.cos t + q ^ 2)) := by
  set z : ℂ := q * Complex.exp (t * Complex.I) with hz
  have hzre : z.re = q * Real.cos t := by
    rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hzim : z.im = q * Real.sin t := by
    rw [hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hnorm : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  have hre : ∀ n : ℕ, (z ^ n).re = q ^ n * Real.cos (n * t) := by
    intro n
    have e : z ^ n = ((q ^ n : ℝ) : ℂ) * Complex.exp ((n * t : ℝ) * Complex.I) := by
      rw [hz, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      rw [mul_assoc]
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hval : ((1 - z)⁻¹).re = (1 - q * Real.cos t) / (1 - 2 * q * Real.cos t + q ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hzre, hzim]
    congr 1
    linear_combination q ^ 2 * Real.sin_sq_add_cos_sq t
  have h1 := ((Complex.hasSum_iff _ _).mp (hasSum_geometric_of_norm_lt_one hnorm)).1
  simp only [hre, hval] at h1
  exact h1

/-- **The comparison of two values of a Poisson kernel.** -/
theorem poisson_compare {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (p t : ℝ) :
    hsin p * (2 * ((1 - q * Real.cos p) / (1 - 2 * q * Real.cos p + q ^ 2)) - 1) ≤
      (hsin p + hsin t) *
        (2 * ((1 - q * Real.cos t) / (1 - 2 * q * Real.cos t + q ^ 2)) - 1) := by
  have ha := hsin_nonneg p
  have hb := hsin_nonneg t
  rw [cos_eq_hsin p, cos_eq_hsin t]
  generalize hsin p = a at ha ⊢
  generalize hsin t = b at hb ⊢
  have h1q : 0 < (1 - q) ^ 2 := pow_pos (sub_pos.mpr hq1) 2
  have hDa : 0 < 1 - 2 * q * (1 - 2 * a) + q ^ 2 := by nlinarith [mul_nonneg hq0 ha]
  have hDb : 0 < 1 - 2 * q * (1 - 2 * b) + q ^ 2 := by nlinarith [mul_nonneg hq0 hb]
  have ea : 2 * ((1 - q * (1 - 2 * a)) / (1 - 2 * q * (1 - 2 * a) + q ^ 2)) - 1 =
      (1 - q ^ 2) / (1 - 2 * q * (1 - 2 * a) + q ^ 2) := by
    field_simp
    ring
  have eb : 2 * ((1 - q * (1 - 2 * b)) / (1 - 2 * q * (1 - 2 * b) + q ^ 2)) - 1 =
      (1 - q ^ 2) / (1 - 2 * q * (1 - 2 * b) + q ^ 2) := by
    field_simp
    ring
  rw [ea, eb, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hDa hDb]
  have h2 : 0 ≤ 1 - q ^ 2 := by nlinarith
  have key : a * (1 - 2 * q * (1 - 2 * b) + q ^ 2) ≤
      (a + b) * (1 - 2 * q * (1 - 2 * a) + q ^ 2) := by
    nlinarith [mul_nonneg hb h1q.le, mul_nonneg hq0 (sq_nonneg a)]
  nlinarith [mul_le_mul_of_nonneg_left key h2]

/-- The coefficient of `r ^ n` in the cosine series of the Poisson kernel. -/
def poissonCoef (s : ℝ) (n : ℕ) : ℝ := 2 * Real.cos (n * s) - if n = 0 then 1 else 0

theorem abs_poissonCoef_le (s : ℝ) (n : ℕ) : |poissonCoef s n| ≤ 3 := by
  unfold poissonCoef
  rw [abs_le]
  constructor <;> split_ifs <;>
    linarith [Real.neg_one_le_cos (n * s), Real.cos_le_one (n * s)]

/-- The cosine series of the Poisson kernel. -/
theorem hasSum_pow_mul_poissonCoef {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (s : ℝ) :
    HasSum (fun n : ℕ => q ^ n * poissonCoef s n)
      (2 * ((1 - q * Real.cos s) / (1 - 2 * q * Real.cos s + q ^ 2)) - 1) := by
  have h1 := (hasSum_pow_mul_cos hq0 hq1 s).mul_left 2
  have h2 : HasSum (fun n : ℕ => q ^ n * (if n = 0 then (1 : ℝ) else 0)) 1 := by
    have e : (fun n : ℕ => q ^ n * (if n = 0 then (1 : ℝ) else 0)) =
        fun n => if n = 0 then 1 else 0 := by
      funext n
      by_cases hn : n = 0 <;> simp [hn]
    rw [e]
    exact hasSum_ite_eq 0 1
  have e : (fun n : ℕ => q ^ n * poissonCoef s n) =
      fun n : ℕ => 2 * (q ^ n * Real.cos (n * s)) - q ^ n * (if n = 0 then (1 : ℝ) else 0) := by
    funext n
    unfold poissonCoef
    ring
  rw [e]
  exact h1.sub h2

/-- **The comparison for a summable sequence of moments of a measure on `[0, 1]`.**
With `Φ t = u 0 + 2 ∑_{n ≥ 1} u n cos (n t)`, one has
`s p · Φ p ≤ (s p + s t) · Φ t`. -/
theorem moment_compare {μ : Measure ℝ} [IsFiniteMeasure μ] (h01 : μ (Set.Icc 0 1)ᶜ = 0)
    {u : ℕ → ℝ} (hu : ∀ n, u n = ∫ r, r ^ n ∂μ) (hsum : Summable u) (p t : ℝ) :
    hsin p * (2 * ∑' n : ℕ, u n * Real.cos (n * p) - u 0) ≤
      (hsin p + hsin t) * (2 * ∑' n : ℕ, u n * Real.cos (n * t) - u 0) := by
  have ha := hsin_nonneg p
  have ha1 := hsin_le_one p
  have hb := hsin_nonneg t
  have hb1 := hsin_le_one t
  set a := hsin p with hadef
  set b := hsin t with hbdef
  set c : ℕ → ℝ := fun n => (a + b) * poissonCoef t n - a * poissonCoef p n with hc
  have hcabs : ∀ n, |c n| ≤ 9 := by
    intro n
    have h1 := abs_le.mp (abs_poissonCoef_le t n)
    have h2 := abs_le.mp (abs_poissonCoef_le p n)
    have h3 : 0 ≤ (a + b) * (3 - poissonCoef t n) :=
      mul_nonneg (add_nonneg ha hb) (by linarith [h1.2])
    have h4 : 0 ≤ (a + b) * (3 + poissonCoef t n) :=
      mul_nonneg (add_nonneg ha hb) (by linarith [h1.1])
    have h5 : 0 ≤ a * (3 - poissonCoef p n) := mul_nonneg ha (by linarith [h2.2])
    have h6 : 0 ≤ a * (3 + poissonCoef p n) := mul_nonneg ha (by linarith [h2.1])
    change |(a + b) * poissonCoef t n - a * poissonCoef p n| ≤ 9
    rw [abs_le]
    constructor <;> nlinarith
  have hE : ∀ s : ℝ, HasSum (fun n : ℕ => u n * poissonCoef s n)
      (2 * ∑' n : ℕ, u n * Real.cos (n * s) - u 0) := by
    intro s
    have h1 := ((summable_mul_of_abs_le_one hsum fun n : ℕ =>
      Real.abs_cos_le_one (n * s)).hasSum).mul_left 2
    have h2 : HasSum (fun n : ℕ => u n * (if n = 0 then (1 : ℝ) else 0)) (u 0) := by
      have e : (fun n : ℕ => u n * (if n = 0 then (1 : ℝ) else 0)) =
          fun n => if n = 0 then u 0 else 0 := by
        funext n
        by_cases hn : n = 0
        · subst hn
          simp
        · simp [hn]
      rw [e]
      exact hasSum_ite_eq 0 (u 0)
    have e : (fun n : ℕ => u n * poissonCoef s n) =
        fun n => 2 * (u n * Real.cos (n * s)) - u n * (if n = 0 then (1 : ℝ) else 0) := by
      funext n
      unfold poissonCoef
      ring
    rw [e]
    exact h1.sub h2
  have hC : HasSum (fun n => u n * c n)
      ((a + b) * (2 * ∑' n : ℕ, u n * Real.cos (n * t) - u 0) -
        a * (2 * ∑' n : ℕ, u n * Real.cos (n * p) - u 0)) := by
    have e : (fun n => u n * c n) = fun n =>
        (a + b) * (u n * poissonCoef t n) - a * (u n * poissonCoef p n) := by
      funext n
      simp only [hc]
      ring
    rw [e]
    exact ((hE t).mul_left (a + b)).sub ((hE p).mul_left a)
  suffices h : 0 ≤ ∑' n, u n * c n by
    rw [hC.tsum_eq] at h
    linarith
  have hae : ∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.mpr h01
  -- the regularized series is the integral of a nonnegative function
  have hpos : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → 0 ≤ ∑' n, ρ ^ n * (u n * c n) := by
    intro ρ hρ0 hρ1
    have hlim : ∀ᵐ r ∂μ, HasSum (fun n => (ρ * r) ^ n * c n)
        ((a + b) * (2 * ((1 - ρ * r * Real.cos t) /
            (1 - 2 * (ρ * r) * Real.cos t + (ρ * r) ^ 2)) - 1) -
          a * (2 * ((1 - ρ * r * Real.cos p) /
            (1 - 2 * (ρ * r) * Real.cos p + (ρ * r) ^ 2)) - 1)) := by
      filter_upwards [hae] with r hr
      have hq0 : 0 ≤ ρ * r := mul_nonneg hρ0 hr.1
      have hq1 : ρ * r < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hρ0 hr.2) hρ1
      have e : (fun n => (ρ * r) ^ n * c n) = fun n =>
          (a + b) * ((ρ * r) ^ n * poissonCoef t n) -
            a * ((ρ * r) ^ n * poissonCoef p n) := by
        funext n
        simp only [hc]
        ring
      rw [e]
      exact ((hasSum_pow_mul_poissonCoef hq0 hq1 t).mul_left (a + b)).sub
        ((hasSum_pow_mul_poissonCoef hq0 hq1 p).mul_left a)
    have hsumI := hasSum_integral_of_dominated_convergence (fun (n : ℕ) (_ : ℝ) => 9 * ρ ^ n)
      (fun n => (by fun_prop : Continuous fun r : ℝ => (ρ * r) ^ n * c n).aestronglyMeasurable)
      (fun n => hae.mono fun r hr => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (mul_nonneg hρ0 hr.1) n),
          mul_comm (9 : ℝ)]
        exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg hρ0 hr.1)
          (mul_le_of_le_one_right hρ0 hr.2) n) (hcabs n) (abs_nonneg _) (pow_nonneg hρ0 n))
      (Eventually.of_forall fun _ => (summable_geometric_of_lt_one hρ0 hρ1).mul_left 9)
      (integrable_const _) hlim
    have hint : ∀ n, ∫ r, (ρ * r) ^ n * c n ∂μ = ρ ^ n * (u n * c n) := by
      intro n
      have e : (fun r : ℝ => (ρ * r) ^ n * c n) = fun r => ρ ^ n * c n * r ^ n := by
        funext r
        rw [mul_pow]
        ring
      rw [e, integral_const_mul, ← hu n]
      ring
    simp only [hint] at hsumI
    rw [hsumI.tsum_eq]
    exact integral_nonneg_of_ae (hae.mono fun r hr => sub_nonneg.mpr
      (poisson_compare (mul_nonneg hρ0 hr.1)
        (lt_of_le_of_lt (mul_le_of_le_one_right hρ0 hr.2) hρ1) p t))
  -- the regularization is removed
  have htend : Tendsto (fun ρ : ℝ => ∑' n, ρ ^ n * (u n * c n)) (𝓝[<] 1)
      (𝓝 (∑' n, u n * c n)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => 9 * |u n|)
      (hsum.abs.mul_left 9) (fun n => ?_) ?_
    · have h1 := (((continuous_pow n).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio 1))).mul_const (u n * c n)
      rwa [one_pow, one_mul] at h1
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ρ hρ n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ.1.le n)]
      calc ρ ^ n * (|u n| * |c n|) ≤ 1 * (|u n| * 9) :=
            mul_le_mul (pow_le_one₀ hρ.1.le hρ.2.le)
              (mul_le_mul_of_nonneg_left (hcabs n) (abs_nonneg _)) (by positivity) zero_le_one
        _ = 9 * |u n| := by ring
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ρ hρ
  exact hpos ρ hρ.1.le hρ.2

end HigherVoa.Ising
