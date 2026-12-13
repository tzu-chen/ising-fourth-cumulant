module

public import HigherVoa.Ising.SpecTest
public import HigherVoa.Ising.SplineProbe
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Product tests on `ℝ³` and their transforms

This file serves Section 11 of the manuscript.

Section 11 uses, for a smooth `b` of compact support, the representative
`v_b` with `v̂_b = b̂ / w` of the functional `f ↦ ∫ b f`. Here the functions
`b` are products of one-variable functions, and the pair `(b, b̂)` is recorded
from the side of the inversion formula:

`Rep Ψ Φ` says that `Φ` is continuous, `|Φ(q)| ≤ M ∏ᵢ (1 + qᵢ²)⁻²`,
`∫ Φ(q) cos(q · x) dq = (2π)³ Ψ(x)` and `∫ Φ(q) sin(q · x) dq = 0`.

`Rep.of_invPair` builds such a pair from three pairs of `SplineProbe`, by the
product formula for integrals over `ℝ³`. A function `Ψ` with a partner is
Lipschitz (`Rep.lipschitz`). The product `probe s` of three scaled splines is
the test used at the end of the proof; its transform is
`∏ᵢ sinc4(s qᵢ)` (`cosT_probe`, `sinT_probe`).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

/-! ### Integrals of products over the three coordinates -/

theorem integral_prod3 (u v w : ℝ → ℝ) :
    ∫ q : Space, u (q 0) * v (q 1) * w (q 2) = (∫ t, u t) * (∫ t, v t) * ∫ t, w t := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin 3) (E := fun _ => ℝ) (𝕜 := ℝ)
    ![u, v, w]
  simpa [Fin.prod_univ_three] using h

theorem integrable_prod_fin3 {φ : Fin 3 → ℝ → ℝ} (h : ∀ i, Integrable (φ i)) :
    Integrable fun q : Space => ∏ i, φ i (q i) :=
  Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) h

theorem integral_prod_fin3 (φ : Fin 3 → ℝ → ℝ) :
    ∫ q : Space, ∏ i, φ i (q i) = ∏ i, ∫ t, φ i t :=
  integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 => ℝ) φ

theorem integrable_prod3 {u v w : ℝ → ℝ} (hu : Integrable u) (hv : Integrable v)
    (hw : Integrable w) : Integrable fun q : Space => u (q 0) * v (q 1) * w (q 2) := by
  have h := integrable_prod_fin3 (φ := ![u, v, w]) fun i => by
    fin_cases i <;> simpa
  simpa [Fin.prod_univ_three] using h

theorem integral_sub3 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f1 f2 f3 f4 : X → ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (h4 : Integrable f4 μ) :
    ∫ a, f1 a - f2 a - f3 a - f4 a ∂μ =
      ∫ a, f1 a ∂μ - ∫ a, f2 a ∂μ - ∫ a, f3 a ∂μ - ∫ a, f4 a ∂μ := by
  have h12 : Integrable (fun a => f1 a - f2 a) μ := h1.sub h2
  have h123 : Integrable (fun a => f1 a - f2 a - f3 a) μ := h12.sub h3
  rw [integral_sub h123 h4, integral_sub h12 h3, integral_sub h1 h2]

theorem integral_add3_sub {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f1 f2 f3 f4 : X → ℝ} (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    ∫ a, f1 a + f2 a + f3 a - f4 a ∂μ =
      ∫ a, f1 a ∂μ + ∫ a, f2 a ∂μ + ∫ a, f3 a ∂μ - ∫ a, f4 a ∂μ := by
  have h12 : Integrable (fun a => f1 a + f2 a) μ := h1.add h2
  have h123 : Integrable (fun a => f1 a + f2 a + f3 a) μ := h12.add h3
  rw [integral_sub h123 h4, integral_add h12 h3, integral_add h1 h2]

theorem dotR_comm (q x : Space) : dotR q x = dotR x q :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The cosine transform of a product function on `ℝ³`. -/
theorem integral_prod_mul_cos {φ : Fin 3 → ℝ → ℝ} (hφ : ∀ i, Integrable (φ i)) (x : Space) :
    ∫ q : Space, (∏ i, φ i (q i)) * Real.cos (dotR q x) =
      (∫ t, φ 0 t * Real.cos (t * x 0)) * (∫ t, φ 1 t * Real.cos (t * x 1)) *
          (∫ t, φ 2 t * Real.cos (t * x 2))
        - (∫ t, φ 0 t * Real.cos (t * x 0)) * (∫ t, φ 1 t * Real.sin (t * x 1)) *
          (∫ t, φ 2 t * Real.sin (t * x 2))
        - (∫ t, φ 0 t * Real.sin (t * x 0)) * (∫ t, φ 1 t * Real.cos (t * x 1)) *
          (∫ t, φ 2 t * Real.sin (t * x 2))
        - (∫ t, φ 0 t * Real.sin (t * x 0)) * (∫ t, φ 1 t * Real.sin (t * x 1)) *
          (∫ t, φ 2 t * Real.cos (t * x 2)) := by
  have hc : ∀ i, Integrable fun t => φ i t * Real.cos (t * x i) := fun i =>
    integrable_mul_of_abs_le_one (hφ i)
      (by fun_prop : Continuous fun t : ℝ => Real.cos (t * x i)).aestronglyMeasurable
      fun t => Real.abs_cos_le_one _
  have hs : ∀ i, Integrable fun t => φ i t * Real.sin (t * x i) := fun i =>
    integrable_mul_of_abs_le_one (hφ i)
      (by fun_prop : Continuous fun t : ℝ => Real.sin (t * x i)).aestronglyMeasurable
      fun t => Real.abs_sin_le_one _
  have e : ∀ q : Space, (∏ i, φ i (q i)) * Real.cos (dotR q x) =
      (φ 0 (q 0) * Real.cos (q 0 * x 0)) * (φ 1 (q 1) * Real.cos (q 1 * x 1)) *
          (φ 2 (q 2) * Real.cos (q 2 * x 2))
        - (φ 0 (q 0) * Real.cos (q 0 * x 0)) * (φ 1 (q 1) * Real.sin (q 1 * x 1)) *
          (φ 2 (q 2) * Real.sin (q 2 * x 2))
        - (φ 0 (q 0) * Real.sin (q 0 * x 0)) * (φ 1 (q 1) * Real.cos (q 1 * x 1)) *
          (φ 2 (q 2) * Real.sin (q 2 * x 2))
        - (φ 0 (q 0) * Real.sin (q 0 * x 0)) * (φ 1 (q 1) * Real.sin (q 1 * x 1)) *
          (φ 2 (q 2) * Real.cos (q 2 * x 2)) := fun q => by
    simp only [Fin.prod_univ_three, dotR, Fin.sum_univ_three]
    rw [Real.cos_add, Real.cos_add, Real.sin_add]
    ring
  simp_rw [e]
  rw [integral_sub3 (integrable_prod3 (hc 0) (hc 1) (hc 2))
    (integrable_prod3 (hc 0) (hs 1) (hs 2)) (integrable_prod3 (hs 0) (hc 1) (hs 2))
    (integrable_prod3 (hs 0) (hs 1) (hc 2)),
    integral_prod3 (fun t => φ 0 t * Real.cos (t * x 0)) (fun t => φ 1 t * Real.cos (t * x 1))
      (fun t => φ 2 t * Real.cos (t * x 2)),
    integral_prod3 (fun t => φ 0 t * Real.cos (t * x 0)) (fun t => φ 1 t * Real.sin (t * x 1))
      (fun t => φ 2 t * Real.sin (t * x 2)),
    integral_prod3 (fun t => φ 0 t * Real.sin (t * x 0)) (fun t => φ 1 t * Real.cos (t * x 1))
      (fun t => φ 2 t * Real.sin (t * x 2)),
    integral_prod3 (fun t => φ 0 t * Real.sin (t * x 0)) (fun t => φ 1 t * Real.sin (t * x 1))
      (fun t => φ 2 t * Real.cos (t * x 2))]

/-- The sine transform of a product function on `ℝ³`. -/
theorem integral_prod_mul_sin {φ : Fin 3 → ℝ → ℝ} (hφ : ∀ i, Integrable (φ i)) (x : Space) :
    ∫ q : Space, (∏ i, φ i (q i)) * Real.sin (dotR q x) =
      (∫ t, φ 0 t * Real.sin (t * x 0)) * (∫ t, φ 1 t * Real.cos (t * x 1)) *
          (∫ t, φ 2 t * Real.cos (t * x 2))
        + (∫ t, φ 0 t * Real.cos (t * x 0)) * (∫ t, φ 1 t * Real.sin (t * x 1)) *
          (∫ t, φ 2 t * Real.cos (t * x 2))
        + (∫ t, φ 0 t * Real.cos (t * x 0)) * (∫ t, φ 1 t * Real.cos (t * x 1)) *
          (∫ t, φ 2 t * Real.sin (t * x 2))
        - (∫ t, φ 0 t * Real.sin (t * x 0)) * (∫ t, φ 1 t * Real.sin (t * x 1)) *
          (∫ t, φ 2 t * Real.sin (t * x 2)) := by
  have hc : ∀ i, Integrable fun t => φ i t * Real.cos (t * x i) := fun i =>
    integrable_mul_of_abs_le_one (hφ i)
      (by fun_prop : Continuous fun t : ℝ => Real.cos (t * x i)).aestronglyMeasurable
      fun t => Real.abs_cos_le_one _
  have hs : ∀ i, Integrable fun t => φ i t * Real.sin (t * x i) := fun i =>
    integrable_mul_of_abs_le_one (hφ i)
      (by fun_prop : Continuous fun t : ℝ => Real.sin (t * x i)).aestronglyMeasurable
      fun t => Real.abs_sin_le_one _
  have e : ∀ q : Space, (∏ i, φ i (q i)) * Real.sin (dotR q x) =
      (φ 0 (q 0) * Real.sin (q 0 * x 0)) * (φ 1 (q 1) * Real.cos (q 1 * x 1)) *
          (φ 2 (q 2) * Real.cos (q 2 * x 2))
        + (φ 0 (q 0) * Real.cos (q 0 * x 0)) * (φ 1 (q 1) * Real.sin (q 1 * x 1)) *
          (φ 2 (q 2) * Real.cos (q 2 * x 2))
        + (φ 0 (q 0) * Real.cos (q 0 * x 0)) * (φ 1 (q 1) * Real.cos (q 1 * x 1)) *
          (φ 2 (q 2) * Real.sin (q 2 * x 2))
        - (φ 0 (q 0) * Real.sin (q 0 * x 0)) * (φ 1 (q 1) * Real.sin (q 1 * x 1)) *
          (φ 2 (q 2) * Real.sin (q 2 * x 2)) := fun q => by
    simp only [Fin.prod_univ_three, dotR, Fin.sum_univ_three]
    rw [Real.sin_add, Real.sin_add, Real.cos_add]
    ring
  simp_rw [e]
  rw [integral_add3_sub (integrable_prod3 (hs 0) (hc 1) (hc 2))
    (integrable_prod3 (hc 0) (hs 1) (hc 2)) (integrable_prod3 (hc 0) (hc 1) (hs 2))
    (integrable_prod3 (hs 0) (hs 1) (hs 2)),
    integral_prod3 (fun t => φ 0 t * Real.sin (t * x 0)) (fun t => φ 1 t * Real.cos (t * x 1))
      (fun t => φ 2 t * Real.cos (t * x 2)),
    integral_prod3 (fun t => φ 0 t * Real.cos (t * x 0)) (fun t => φ 1 t * Real.sin (t * x 1))
      (fun t => φ 2 t * Real.cos (t * x 2)),
    integral_prod3 (fun t => φ 0 t * Real.cos (t * x 0)) (fun t => φ 1 t * Real.cos (t * x 1))
      (fun t => φ 2 t * Real.sin (t * x 2)),
    integral_prod3 (fun t => φ 0 t * Real.sin (t * x 0)) (fun t => φ 1 t * Real.sin (t * x 1))
      (fun t => φ 2 t * Real.sin (t * x 2))]

/-! ### The weight `∏ᵢ (1 + qᵢ²)⁻¹` -/

theorem integrable_lorentz : Integrable lorentz := by
  unfold lorentz
  exact integrable_prod_fin3 fun _ => integrable_inv_one_add_sq

theorem lorentz_le_one (q : Space) : lorentz q ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ =>
    inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (q i)])

theorem abs_mul_lorentz_le (q : Space) (i : Fin 3) : |q i| * lorentz q ≤ 1 := by
  have h1 : lorentz q = (1 + q i ^ 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (1 + q j ^ 2)⁻¹ :=
    (Finset.mul_prod_erase Finset.univ (fun j => (1 + q j ^ 2)⁻¹) (Finset.mem_univ i)).symm
  have h2 : ∏ j ∈ Finset.univ.erase i, (1 + q j ^ 2)⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => by positivity) fun j _ =>
      inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (q j)])
  have h3 : 0 ≤ ∏ j ∈ Finset.univ.erase i, (1 + q j ^ 2)⁻¹ :=
    Finset.prod_nonneg fun j _ => by positivity
  have h4 : |q i| * (1 + q i ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith [sq_nonneg (|q i| - 1), sq_abs (q i), abs_nonneg (q i)]
  have h5 : 0 ≤ |q i| * (1 + q i ^ 2)⁻¹ := by positivity
  calc |q i| * lorentz q
      = |q i| * (1 + q i ^ 2)⁻¹ * ∏ j ∈ Finset.univ.erase i, (1 + q j ^ 2)⁻¹ := by
        rw [h1]
        ring
    _ ≤ 1 * 1 := mul_le_mul h4 h2 h3 zero_le_one
    _ = 1 := one_mul 1

theorem norm_mul_lorentz_le (q : Space) : ‖q‖ * lorentz q ≤ 1 := by
  have hp := lorentz_pos q
  rw [← le_div_iff₀ hp, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, le_div_iff₀ hp]
  exact abs_mul_lorentz_le q i

/-! ### Pairs on `ℝ³` -/

/-- `Φ` is continuous with `|Φ(q)| ≤ M ∏ᵢ (1 + qᵢ²)⁻²`, and its transform is
`(2π)³ Ψ`: `∫ Φ(q) cos(q · x) dq = (2π)³ Ψ(x)` and `∫ Φ(q) sin(q · x) dq = 0`. -/
structure Rep (Ψ Φ : Space → ℝ) : Prop where
  continuous : Continuous Φ
  decay : ∃ M : ℝ, ∀ q, |Φ q| ≤ M * lorentz q ^ 2
  cos : ∀ x, ∫ q, Φ q * Real.cos (dotR q x) = (2 * Real.pi) ^ 3 * Ψ x
  sin : ∀ x, ∫ q, Φ q * Real.sin (dotR q x) = 0

namespace Rep

variable {Ψ Φ : Space → ℝ}

/-- A bound `|Φ| ≤ M ∏ᵢ (1 + qᵢ²)⁻²` with `M ≥ 0`. -/
theorem exists_bound (h : Rep Ψ Φ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ q, |Φ q| ≤ M * lorentz q ^ 2 := by
  obtain ⟨M, hM⟩ := h.decay
  refine ⟨M, ?_, hM⟩
  have h0 := (abs_nonneg _).trans (hM 0)
  exact nonneg_of_mul_nonneg_left h0 (by have := lorentz_pos 0; positivity)

theorem integrable (h : Rep Ψ Φ) : Integrable Φ := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  refine Integrable.mono' (integrable_lorentz.const_mul M) h.continuous.aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  have hp := lorentz_pos q
  calc ‖Φ q‖ ≤ M * lorentz q ^ 2 := hM q
    _ = M * lorentz q * lorentz q := by ring
    _ ≤ M * lorentz q * 1 :=
        mul_le_mul_of_nonneg_left (lorentz_le_one q) (mul_nonneg hM0 hp.le)
    _ = M * lorentz q := mul_one _

theorem integrable_mul_cos (h : Rep Ψ Φ) (x : Space) :
    Integrable fun q => Φ q * Real.cos (dotR q x) :=
  integrable_mul_of_abs_le_one h.integrable
    (Real.continuous_cos.comp (continuous_dotR_left x)).aestronglyMeasurable
    fun _ => Real.abs_cos_le_one _

theorem integrable_abs_mul_norm (h : Rep Ψ Φ) : Integrable fun q => |Φ q| * ‖q‖ := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  refine Integrable.mono' (integrable_lorentz.const_mul M)
    (h.continuous.abs.mul continuous_norm).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  have hp := lorentz_pos q
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_norm]
  calc |Φ q| * ‖q‖ ≤ M * lorentz q ^ 2 * ‖q‖ :=
        mul_le_mul_of_nonneg_right (hM q) (norm_nonneg _)
    _ = M * lorentz q * (‖q‖ * lorentz q) := by ring
    _ ≤ M * lorentz q * 1 :=
        mul_le_mul_of_nonneg_left (norm_mul_lorentz_le q) (mul_nonneg hM0 hp.le)
    _ = M * lorentz q := mul_one _

/-- A function with a partner is Lipschitz. -/
theorem lipschitz (h : Rep Ψ Φ) : ∃ K : NNReal, LipschitzWith K Ψ := by
  have hint := h.integrable_abs_mul_norm
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∫ q, |Φ q| * ‖q‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact integral_nonneg fun q => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hπ : (0 : ℝ) < (2 * Real.pi) ^ 3 := by positivity
  have key : ∀ x y : Space, |Ψ x - Ψ y| ≤ ((2 * Real.pi) ^ 3)⁻¹ * (3 * B) * ‖x - y‖ := by
    intro x y
    have e : (2 * Real.pi) ^ 3 * (Ψ x - Ψ y) =
        ∫ q, Φ q * (Real.cos (dotR q x) - Real.cos (dotR q y)) := by
      rw [mul_sub, ← h.cos, ← h.cos,
        ← integral_sub (h.integrable_mul_cos x) (h.integrable_mul_cos y)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      show Φ q * Real.cos (dotR q x) - Φ q * Real.cos (dotR q y) = _
      ring
    have hb : |∫ q, Φ q * (Real.cos (dotR q x) - Real.cos (dotR q y))| ≤
        ∫ q, |Φ q| * ‖q‖ * (3 * ‖x - y‖) := by
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Eventually.of_forall fun q => abs_nonneg _) (hint.mul_const _)
        (Eventually.of_forall fun q => ?_))
      have h1 : |Real.cos (dotR q x) - Real.cos (dotR q y)| ≤ 3 * ‖q‖ * ‖x - y‖ :=
        (Real.abs_cos_sub_cos_le _ _).trans (abs_dotR_sub_le q fun k => by
          have h2 := norm_le_pi_norm (x - y) k
          rwa [Real.norm_eq_abs, Pi.sub_apply] at h2)
      show |Φ q * (Real.cos (dotR q x) - Real.cos (dotR q y))| ≤ |Φ q| * ‖q‖ * (3 * ‖x - y‖)
      rw [abs_mul]
      calc |Φ q| * |Real.cos (dotR q x) - Real.cos (dotR q y)|
          ≤ |Φ q| * (3 * ‖q‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |Φ q| * ‖q‖ * (3 * ‖x - y‖) := by ring
    rw [integral_mul_const, ← hB, ← e, abs_mul, abs_of_pos hπ] at hb
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hπ]
    linarith
  refine ⟨⟨((2 * Real.pi) ^ 3)⁻¹ * (3 * B), by positivity⟩,
    LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact key x y

/-- **A product of three one-variable pairs is a pair on `ℝ³`.** -/
theorem of_invPair {ψ φ : Fin 3 → ℝ → ℝ} (h : ∀ i, InvPair (ψ i) (φ i)) :
    Rep (fun x => ∏ i, ψ i (x i)) fun q => ∏ i, φ i (q i) := by
  have hI : ∀ i, Integrable (φ i) := fun i => (h i).integrable
  refine ⟨continuous_finsetProd _ fun i _ => (h i).continuous.comp (continuous_apply i),
    ?_, fun x => ?_, fun x => ?_⟩
  · choose M hM using fun i => (h i).decay
    refine ⟨∏ i, M i, fun q => ?_⟩
    have h1 : ∀ i, |φ i (q i)| ≤ M i * ((1 + q i ^ 2)⁻¹) ^ 2 := fun i => by
      have hp : (0 : ℝ) < (1 + q i ^ 2) ^ 2 := by positivity
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp]
      exact hM i (q i)
    calc |∏ i, φ i (q i)| = ∏ i, |φ i (q i)| := Finset.abs_prod _ _
      _ ≤ ∏ i, M i * ((1 + q i ^ 2)⁻¹) ^ 2 :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => h1 i
      _ = (∏ i, M i) * lorentz q ^ 2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
          rfl
  · rw [integral_prod_mul_cos hI, (h 0).inv, (h 1).inv, (h 2).inv, (h 1).integral_mul_sin,
      (h 2).integral_mul_sin, (h 0).integral_mul_sin, Fin.prod_univ_three]
    ring
  · rw [integral_prod_mul_sin hI, (h 0).integral_mul_sin, (h 1).integral_mul_sin,
      (h 2).integral_mul_sin]
    ring

end Rep

/-! ### The product probe -/

/-- The product of three scaled splines: a test of integral one supported in
the cube of radius `2 s`. -/
def probe (s : ℝ) (x : Space) : ℝ := ∏ i, splineAt s (x i)

theorem rep_probe {s : ℝ} (hs : 0 < s) : Rep (probe s) fun q => ∏ i, sinc4 (s * q i) :=
  Rep.of_invPair (ψ := fun _ => splineAt s) (φ := fun _ t => sinc4 (s * t)) fun _ =>
    invPair_splineAt hs

theorem continuous_probe (s : ℝ) : Continuous (probe s) :=
  continuous_finsetProd _ fun i _ => (continuous_splineAt s).comp (continuous_apply i)

theorem probe_nonneg {s : ℝ} (hs : 0 < s) (x : Space) : 0 ≤ probe s x :=
  Finset.prod_nonneg fun _ _ => splineAt_nonneg hs _

theorem suppIn_probe {s : ℝ} (hs : 0 < s) : SuppIn (2 * s) (probe s) := fun x hx k => by
  by_contra hk
  refine hx (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
  exact splineAt_eq_zero hs (not_le.mp hk).le

theorem probe_ge {s : ℝ} (hs : 0 < s) {x : Space} (hx : ∀ i, |x i| ≤ s) :
    (1 / 6 / s) ^ 3 ≤ probe s x := by
  have h : ∏ _i : Fin 3, (1 / 6 / s) ≤ ∏ i, splineAt s (x i) :=
    Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => splineAt_ge hs (hx i)
  have e : (1 / 6 / s) ^ 3 = ∏ _i : Fin 3, (1 / 6 / s) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e]
  exact h

theorem cosT_probe {s : ℝ} (hs : 0 < s) (q : Space) :
    cosT (probe s) q = ∏ i, sinc4 (s * q i) := by
  have hI : ∀ _i : Fin 3, Integrable (splineAt s) := fun _ =>
    (continuous_splineAt s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * s))
        (b := 2 * s)) fun x hx => by
          by_contra hmem
          refine hx (splineAt_eq_zero hs ?_)
          by_contra hlt
          exact hmem (abs_le.mp (not_le.mp hlt).le))
  have e : cosT (probe s) q = ∫ x : Space, (∏ i, splineAt s (x i)) * Real.cos (dotR x q) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show probe s x * Real.cos (dotR q x) = _
    rw [dotR_comm, probe]
  have hc : ∀ t : ℝ, ∫ x, splineAt s x * Real.cos (x * t) = sinc4 (s * t) := fun t =>
    (integral_congr_ae (Eventually.of_forall fun x => by rw [mul_comm x t])).trans
      (integral_splineAt_mul_cos hs t)
  have hsn : ∀ t : ℝ, ∫ x, splineAt s x * Real.sin (x * t) = 0 := fun t =>
    (integral_congr_ae (Eventually.of_forall fun x => by rw [mul_comm x t])).trans
      (integral_splineAt_mul_sin s t)
  rw [e, integral_prod_mul_cos hI, hc, hc, hc, hsn, hsn, hsn, Fin.prod_univ_three]
  ring

theorem sinT_probe {s : ℝ} (hs : 0 < s) (q : Space) : sinT (probe s) q = 0 := by
  have hI : ∀ _i : Fin 3, Integrable (splineAt s) := fun _ =>
    (continuous_splineAt s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * s))
        (b := 2 * s)) fun x hx => by
          by_contra hmem
          refine hx (splineAt_eq_zero hs ?_)
          by_contra hlt
          exact hmem (abs_le.mp (not_le.mp hlt).le))
  have e : sinT (probe s) q = ∫ x : Space, (∏ i, splineAt s (x i)) * Real.sin (dotR x q) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show probe s x * Real.sin (dotR q x) = _
    rw [dotR_comm, probe]
  have hsn : ∀ t : ℝ, ∫ x, splineAt s x * Real.sin (x * t) = 0 := fun t =>
    (integral_congr_ae (Eventually.of_forall fun x => by rw [mul_comm x t])).trans
      (integral_splineAt_mul_sin s t)
  rw [e, integral_prod_mul_sin hI, hsn, hsn, hsn]
  ring

theorem specT_probe {s : ℝ} (hs : 0 < s) (q : Space) :
    specT (probe s) q = (∏ i, sinc4 (s * q i)) ^ 2 := by
  rw [specT, cosT_probe hs, sinT_probe hs]
  ring

end HigherVoa.Ising
