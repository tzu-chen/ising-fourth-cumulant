module

public import HigherVoa.Ising.FieldBound
public import HigherVoa.Ising.Prediction
public import HigherVoa.Ising.Separator
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Order.Monotone

/-!
# No atom at the origin: Corollary 7.2 from the statements of Lemmas 5.1 and 6.2

Corollary 7.2 of the manuscript says that the limiting pair measure
`μ = α δ₀ + k(x) dx` of Lemma 5.1 has no atom, `α = 0`, and that therefore the
masses of small cubes are small,

`lim_{ρ ↓ 0} limsup_R X_{⌊ρ R⌋} / X_R = 0`       (tight).

This file derives both from the two properties `PairLimit` (the part of
Lemma 5.1 stated in `PairMeasure.lean`) and `ProjectLimit` (Lemma 6.2,
stated in `Prediction.lean`). Theorem `exists_pairLimit` in `PairExistence.lean`
gives a suitable subsequence. `Smoothing.lean` supplies `ProjectLimit`.

The argument is the one of the manuscript. Take a bump `f` inside the cube
`[-1, 1]³` and a bump `g` outside it, and `u = f + g`.

1. *Cut.* On the lattice the cube cut gives
   `2 G(f_R, g_R) ≤ G(u_R, u_R) − P_∞(u_R, u_R)` (`two_mul_G_le_of_cube`,
   with the covariance bound of Ding, Song and Sun, here the theorem
   `fieldCovarianceBound`). Dividing by `N X` and passing to the limit with
   `PairLimit.tendsto_cross` and `ProjectLimit`, at every continuity point
   `h` of the residual,
   `2 (f, g)_μ ≤ (u, u)_μ − contResid h u` (`PairLimit.two_mul_covForm_le`).
2. *Positivity.* `(f, g)_μ > 0`, because `k > 0` almost everywhere
   (`PairLimit.covForm_pos`).
3. *An atom makes thin shells useless.* If `α > 0`, then for a predictor `p`
   supported in the shell `U_h`,
   `(u − p, u − p)_μ ≥ (u, u)_μ − M² |U_h| / (α − s)`, where `s` bounds the
   integral of `k` over the translates and reflections of `U_h`
   (`PairLimit.covForm_sub_ge`; Schur's test and Fubini's theorem). As
   `h ↓ 0` both `|U_h|` and `s` tend to zero, so the projection energy
   `(u, u)_μ − contResid h u` tends to zero. This contradicts 1 and 2.
4. *Tightness.* With `α = 0`, the mass of `μ_R` in the cube of radius `ρ` is
   at most `∫ tent_ρ dμ_R → ∫ k tent_ρ ≤ ∫_{|z| ≤ 2ρ} k`, which is small for
   small `ρ`.

## Main statements

* `exists_pos_forall_setIntegral_lt`: absolute continuity of the integral.
* `exists_forall_continuousAt_of_antitone`: countably many antitone
  functions have a common continuity point in every interval.
* `integral_mul_integral_le`: Fubini's theorem with a Schur bound.
* `PairLimit.covForm_sub_ge`: step 3.
* `PairLimit.two_mul_covForm_le`: step 1.
* `PairLimit.alpha_eq_zero`: **`α = 0`**.
* `PairLimit.tightAlong`: **(tight) along the radii**, the hypothesis
  `TightAlong` of the lattice half (`Variance.lean`, `Separator.lean`).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology ContDiff

namespace HigherVoa.Ising

/-! ### Absolute continuity and continuity points -/

/-- **Absolute continuity of the integral.** For a nonnegative function that
is integrable on `B`, the integrals over the measurable subsets of `B` of
small volume are small. -/
theorem exists_pos_forall_setIntegral_lt {k : Space → ℝ} (hk0 : ∀ x, 0 ≤ k x) {B : Set Space}
    (hkB : IntegrableOn k B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Space, MeasurableSet A → A ⊆ B →
      volume A < ENNReal.ofReal δ → ∫ z in A, k z < ε := by
  have hfin : ∫⁻ x, ENNReal.ofReal (k x) ∂(volume.restrict B) ≠ ⊤ :=
    (Integrable.lintegral_lt_top hkB).ne
  obtain ⟨δ', hδ', h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ'
  refine ⟨(r : ℝ), NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr0), fun A hA hAB hvol => ?_⟩
  have hvol' : volume.restrict B A < δ' := by
    rw [Measure.restrict_apply hA, Set.inter_eq_left.mpr hAB]
    rw [ENNReal.ofReal_coe_nnreal] at hvol
    exact hvol.trans hr
  have h2 := h A hvol'
  rw [Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAB] at h2
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hk0)
    (Integrable.aestronglyMeasurable (hkB.mono_set hAB))]
  exact ENNReal.toReal_lt_of_lt_ofReal h2

/-- **Common continuity points.** Countably many antitone functions on the
line have a common continuity point in every open interval: the
discontinuities of each are countable. -/
theorem exists_forall_continuousAt_of_antitone {ι : Type*} [Countable ι] {F : ι → ℝ → ℝ}
    (hF : ∀ i, Antitone (F i)) {c d : ℝ} (hcd : c < d) :
    ∃ h, c < h ∧ h < d ∧ ∀ i, ContinuousAt (F i) h := by
  have hcount : (⋃ i, {x | ¬ContinuousAt (F i) x}).Countable :=
    Set.countable_iUnion fun i => (hF i).countable_not_continuousAt
  obtain ⟨h, hh, hmem⟩ := (Set.Countable.dense_compl ℝ hcount).exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr hcd)
  refine ⟨h, hmem.1, hmem.2, fun i => ?_⟩
  by_contra hne
  exact hh (Set.mem_iUnion.mpr ⟨i, hne⟩)

/-- An antitone function on the line has a continuity point in every open
interval. -/
theorem exists_continuousAt_of_antitone {F : ℝ → ℝ} (hF : Antitone F) {c d : ℝ} (hcd : c < d) :
    ∃ h, c < h ∧ h < d ∧ ContinuousAt F h := by
  obtain ⟨h, h1, h2, h3⟩ := exists_forall_continuousAt_of_antitone (ι := Unit)
    (F := fun _ => F) (fun _ => hF) hcd
  exact ⟨h, h1, h2, h3 ()⟩

/-- The square of a function with compact support has compact support. -/
theorem hasCompactSupport_sq {p : Space → ℝ} (hpc : HasCompactSupport p) :
    HasCompactSupport fun x => p x ^ 2 :=
  hpc.mono (f' := fun x => p x ^ 2) fun x hx h0 => hx (by
    show p x ^ 2 = 0
    rw [h0]
    norm_num)

theorem indicator_one_nonneg (A : Set Space) (x : Space) :
    0 ≤ A.indicator (fun _ => (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem indicator_one_le_one (A : Set Space) (x : Space) :
    A.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  by_cases h : x ∈ A
  · simp only [Set.indicator_of_mem h, le_refl]
  · simp only [Set.indicator_of_notMem h, zero_le_one]

/-! ### Fubini's theorem with a Schur bound -/

/-- The integral of a nonnegative function against a bounded nonnegative
weight that vanishes outside `B` is at most the bound times the integral
over `B`. -/
theorem integral_mul_le_setIntegral {k v : Space → ℝ} (hk0 : ∀ z, 0 ≤ k z) {B : Set Space}
    (hB : MeasurableSet B) (hkB : IntegrableOn k B) (hv0 : ∀ z, 0 ≤ v z) {c : ℝ}
    (hvc : ∀ z, v z ≤ c) (hvB : ∀ z, v z ≠ 0 → z ∈ B) :
    ∫ z, k z * v z ≤ c * ∫ z in B, k z := by
  have hc : 0 ≤ c := (hv0 0).trans (hvc 0)
  have hdom : Integrable fun z => B.indicator k z * c :=
    ((integrable_indicator_iff hB).mpr hkB).mul_const c
  have hpt : ∀ z, k z * v z ≤ B.indicator k z * c := fun z => by
    by_cases h : v z = 0
    · rw [h, mul_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun a _ => hk0 a) z) hc
    · rw [Set.indicator_of_mem (hvB z h)]
      exact mul_le_mul_of_nonneg_left (hvc z) (hk0 z)
  calc ∫ z, k z * v z ≤ ∫ z, B.indicator k z * c :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (hk0 z) (hv0 z)) hdom
          (Eventually.of_forall hpt)
    _ = c * ∫ z in B, k z := by rw [integral_mul_const, integral_indicator hB, mul_comm]

/-- **Fubini's theorem with a Schur bound.** Let `k ≥ 0` be integrable on
`B`, `q ≥ 0` integrable, and `w` a bounded nonnegative weight on pairs
`(z, x)` that vanishes unless `z ∈ B`, for the `x` with `q x ≠ 0`. If
`∫ k(z) w(z, x) dz ≤ s` for these `x`, then

`∫ k(z) (∫ q(x) w(z, x) dx) dz ≤ s ∫ q`,

and the integrand on the left is integrable. -/
theorem integral_mul_integral_le {k : Space → ℝ} (hkm : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    {B : Set Space} (hB : MeasurableSet B) (hkB : IntegrableOn k B) {q : Space → ℝ}
    (hqm : Measurable q) (hq : Integrable q) (hq0 : ∀ x, 0 ≤ q x) {w : Space × Space → ℝ}
    (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y) {c : ℝ} (hwc : ∀ y, w y ≤ c)
    (hwB : ∀ z x, q x ≠ 0 → w (z, x) ≠ 0 → z ∈ B) {s : ℝ}
    (hs : ∀ x, q x ≠ 0 → ∫ z, k z * w (z, x) ≤ s) :
    Integrable (fun z => k z * ∫ x, q x * w (z, x)) ∧
      ∫ z, k z * ∫ x, q x * w (z, x) ≤ s * ∫ x, q x := by
  have hc : 0 ≤ c := (hw0 (0, 0)).trans (hwc (0, 0))
  have hdom : Integrable (fun y : Space × Space => B.indicator k y.1 * (c * q y.2))
      (volume.prod volume) :=
    Integrable.mul_prod ((integrable_indicator_iff hB).mpr hkB) (hq.const_mul c)
  have hFi : Integrable (fun y : Space × Space => k y.1 * (q y.2 * w y))
      (volume.prod volume) := by
    refine hdom.mono' ((hkm.comp measurable_fst).mul
      ((hqm.comp measurable_snd).mul hwm)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    show ‖k y.1 * (q y.2 * w y)‖ ≤ B.indicator k y.1 * (c * q y.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 _) (mul_nonneg (hq0 _) (hw0 _)))]
    by_cases h1 : q y.2 = 0
    · simp only [h1, zero_mul, mul_zero, le_refl]
    by_cases h2 : w y = 0
    · rw [h2, mul_zero, mul_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun a _ => hk0 a) _) (mul_nonneg hc (hq0 _))
    · rw [Set.indicator_of_mem (hwB y.1 y.2 h1 h2)]
      calc k y.1 * (q y.2 * w y) ≤ k y.1 * (q y.2 * c) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hwc y) (hq0 _)) (hk0 _)
        _ = k y.1 * (c * q y.2) := by ring
  have e1 : ∀ z, ∫ x, k z * (q x * w (z, x)) = k z * ∫ x, q x * w (z, x) := fun z =>
    integral_const_mul (k z) fun x => q x * w (z, x)
  have e2 : ∀ x, ∫ z, k z * (q x * w (z, x)) = q x * ∫ z, k z * w (z, x) := fun x => by
    have e : (fun z => k z * (q x * w (z, x))) = fun z => q x * (k z * w (z, x)) :=
      funext fun z => by ring
    rw [e, integral_const_mul]
  have hle : ∀ x, ∫ z, k z * (q x * w (z, x)) ≤ q x * s := fun x => by
    rw [e2 x]
    by_cases h : q x = 0
    · rw [h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hs x h) (hq0 x)
  have hleft : Integrable fun z => ∫ x, k z * (q x * w (z, x)) := hFi.integral_prod_left
  have hright : Integrable fun x => ∫ z, k z * (q x * w (z, x)) := hFi.integral_prod_right
  refine ⟨?_, ?_⟩
  · simpa only [e1] using hleft
  · calc ∫ z, k z * ∫ x, q x * w (z, x) = ∫ z, ∫ x, k z * (q x * w (z, x)) := by
          simp only [e1]
      _ = ∫ x, ∫ z, k z * (q x * w (z, x)) :=
          integral_integral_swap (f := fun z x => k z * (q x * w (z, x))) hFi
      _ ≤ ∫ x, q x * s := integral_mono hright (hq.mul_const s) hle
      _ = s * ∫ x, q x := by rw [integral_mul_const, mul_comm]

/-- The integral of `k` against a function bounded by an integral of the
form of `integral_mul_integral_le`. -/
theorem abs_integral_mul_le {k : Space → ℝ} (hkm : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    {B : Set Space} (hB : MeasurableSet B) (hkB : IntegrableOn k B) {q : Space → ℝ}
    (hqm : Measurable q) (hq : Integrable q) (hq0 : ∀ x, 0 ≤ q x) {w : Space × Space → ℝ}
    (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y) {c : ℝ} (hwc : ∀ y, w y ≤ c)
    (hwB : ∀ z x, q x ≠ 0 → w (z, x) ≠ 0 → z ∈ B) {s : ℝ}
    (hs : ∀ x, q x ≠ 0 → ∫ z, k z * w (z, x) ≤ s) {Φ : Space → ℝ}
    (hΦ : ∀ z, |Φ z| ≤ ∫ x, q x * w (z, x)) :
    |∫ z, k z * Φ z| ≤ s * ∫ x, q x := by
  obtain ⟨hi, hle⟩ := integral_mul_integral_le hkm hk0 hB hkB hqm hq hq0 hwm hw0 hwc hwB hs
  have hpt : ∀ z, |k z * Φ z| ≤ k z * ∫ x, q x * w (z, x) := fun z => by
    rw [abs_mul, abs_of_nonneg (hk0 z)]
    exact mul_le_mul_of_nonneg_left (hΦ z) (hk0 z)
  calc |∫ z, k z * Φ z| ≤ ∫ z, |k z * Φ z| := abs_integral_le_integral_abs
    _ ≤ ∫ z, k z * ∫ x, q x * w (z, x) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hi
          (Eventually.of_forall hpt)
    _ ≤ s * ∫ x, q x := hle

/-! ### The limiting form on functions with small support -/

theorem crossCorr_zero (f g : Space → ℝ) : crossCorr f g 0 = ∫ x, f x * g x := by
  simp only [crossCorr, add_zero]

/-- The limiting form splits into the atom and the density. -/
theorem covForm_eq (α : ℝ) (k f g : Space → ℝ) :
    covForm α k f g = α * (∫ x, f x * g x) + ∫ z, k z * crossCorr f g z := by
  rw [← crossCorr_zero f g]
  rfl

/-- **Schur's test for the density part.** If `p` is supported in `A`, the
differences of points of `A` lie in `B`, and the integral of `k` over every
measurable subset of `B` of the volume of `A` is at most `s`, then

`|∫ k(z) (∫ p(x) p(x + z) dx) dz| ≤ s ∫ p²`. -/
theorem abs_integral_mul_crossCorr_self_le {k : Space → ℝ} (hkm : Measurable k)
    (hk0 : ∀ z, 0 ≤ k z) {A B : Set Space} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hkB : IntegrableOn k B) (hAB : ∀ x ∈ A, ∀ y ∈ A, y - x ∈ B) {s : ℝ}
    (hsm : ∀ A' : Set Space, MeasurableSet A' → A' ⊆ B → volume A' ≤ volume A →
      ∫ z in A', k z ≤ s)
    {p : Space → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p)
    (hpA : ∀ x, p x ≠ 0 → x ∈ A) :
    |∫ z, k z * crossCorr p p z| ≤ s * ∫ x, p x ^ 2 := by
  have hq : Integrable fun x => p x ^ 2 :=
    (hp.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hpc)
  have hq0 : ∀ x, 0 ≤ p x ^ 2 := fun x => sq_nonneg _
  have hqA : ∀ x, p x ^ 2 ≠ 0 → x ∈ A := fun x hx => hpA x fun h0 => hx (by rw [h0]; norm_num)
  have hb : ∀ y : Space, ‖A.indicator (fun _ => (1 : ℝ)) y‖ ≤ 1 := fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (indicator_one_nonneg A y)]
    exact indicator_one_le_one A y
  -- the weight `1_A(x + z)`
  have h₁ : Integrable (fun z => k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) ∧
      ∫ z, k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z) ≤
        s * ∫ x, p x ^ 2 := by
    refine integral_mul_integral_le hkm hk0 hB hkB (hp.pow 2).measurable hq hq0
      (w := fun y : Space × Space => A.indicator (fun _ => (1 : ℝ)) (y.2 + y.1))
      ((measurable_const.indicator hA).comp (continuous_snd.add continuous_fst).measurable)
      (fun y => indicator_one_nonneg A _) (fun y => indicator_one_le_one A _)
      (fun z x hx hw => ?_) fun x hx => ?_
    · have h := hAB x (hqA x hx) (x + z) (Set.mem_of_indicator_ne_zero hw)
      rwa [add_sub_cancel_left] at h
    · have hA' : MeasurableSet ((fun z => x + z) ⁻¹' A) := measurable_const_add x hA
      have e : (fun z => k z * A.indicator (fun _ => (1 : ℝ)) (x + z)) =
          ((fun z => x + z) ⁻¹' A).indicator k := funext fun z => by
        by_cases hz : x + z ∈ A
        · have hz' : z ∈ (fun z => x + z) ⁻¹' A := hz
          simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hz', mul_one]
        · have hz' : z ∉ (fun z => x + z) ⁻¹' A := hz
          simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', mul_zero]
      show ∫ z, k z * A.indicator (fun _ => (1 : ℝ)) (x + z) ≤ s
      rw [e, integral_indicator hA']
      refine hsm _ hA' (fun z hz => ?_) (measure_preimage_add volume x A).le
      have h := hAB x (hqA x hx) (x + z) hz
      rwa [add_sub_cancel_left] at h
  -- the weight `1_A(x - z)`
  have h₂ : Integrable (fun z => k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z)) ∧
      ∫ z, k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z) ≤
        s * ∫ x, p x ^ 2 := by
    refine integral_mul_integral_le hkm hk0 hB hkB (hp.pow 2).measurable hq hq0
      (w := fun y : Space × Space => A.indicator (fun _ => (1 : ℝ)) (y.2 - y.1))
      ((measurable_const.indicator hA).comp (continuous_snd.sub continuous_fst).measurable)
      (fun y => indicator_one_nonneg A _) (fun y => indicator_one_le_one A _)
      (fun z x hx hw => ?_) fun x hx => ?_
    · have h := hAB (x - z) (Set.mem_of_indicator_ne_zero hw) x (hqA x hx)
      rwa [sub_sub_cancel] at h
    · have hA' : MeasurableSet ((fun z => x - z) ⁻¹' A) := measurable_const_sub x hA
      have e : (fun z => k z * A.indicator (fun _ => (1 : ℝ)) (x - z)) =
          ((fun z => x - z) ⁻¹' A).indicator k := funext fun z => by
        by_cases hz : x - z ∈ A
        · have hz' : z ∈ (fun z => x - z) ⁻¹' A := hz
          simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hz', mul_one]
        · have hz' : z ∉ (fun z => x - z) ⁻¹' A := hz
          simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz', mul_zero]
      show ∫ z, k z * A.indicator (fun _ => (1 : ℝ)) (x - z) ≤ s
      rw [e, integral_indicator hA']
      refine hsm _ hA' (fun z hz => ?_)
        ((Measure.measurePreserving_sub_left volume x).measure_preimage hA.nullMeasurableSet).le
      have h := hAB (x - z) hz x (hqA x hx)
      rwa [sub_sub_cancel] at h
  -- the correlation of `p` with itself
  have hcc : ∀ z, |crossCorr p p z| ≤
      1 / 2 * (∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
        1 / 2 * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z) := by
    intro z
    have hi1 : Integrable fun x => p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z) :=
      hq.mul_bdd (c := 1)
        ((measurable_const.indicator hA).comp (measurable_add_const z)).aestronglyMeasurable
        (Eventually.of_forall fun x => hb _)
    have hi2 : Integrable fun x => p (x + z) ^ 2 * A.indicator (fun _ => (1 : ℝ)) x :=
      (hq.comp_add_right z).mul_bdd (c := 1)
        (measurable_const.indicator hA).aestronglyMeasurable (Eventually.of_forall fun x => hb _)
    have htr : ∫ x, p (x + z) ^ 2 * A.indicator (fun _ => (1 : ℝ)) x =
        ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z) := by
      have h := integral_add_right_eq_self (μ := (volume : Measure Space))
        (fun y : Space => p y ^ 2 * A.indicator (fun _ => (1 : ℝ)) (y - z)) z
      simp only [add_sub_cancel_right] at h
      exact h
    have hpt : ∀ x, |p x * p (x + z)| ≤
        1 / 2 * (p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
          1 / 2 * (p (x + z) ^ 2 * A.indicator (fun _ => (1 : ℝ)) x) := by
      intro x
      have hnn : 0 ≤ 1 / 2 * (p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
          1 / 2 * (p (x + z) ^ 2 * A.indicator (fun _ => (1 : ℝ)) x) :=
        add_nonneg
          (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (indicator_one_nonneg A _)))
          (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (indicator_one_nonneg A _)))
      by_cases h1 : p x = 0
      · have e0 : p x * p (x + z) = 0 := by rw [h1, zero_mul]
        rw [e0, abs_zero]
        exact hnn
      by_cases h2 : p (x + z) = 0
      · have e0 : p x * p (x + z) = 0 := by rw [h2, mul_zero]
        rw [e0, abs_zero]
        exact hnn
      · rw [Set.indicator_of_mem (hpA _ h2), Set.indicator_of_mem (hpA _ h1), mul_one, mul_one,
          abs_le]
        constructor <;> nlinarith [sq_nonneg (p x + p (x + z)), sq_nonneg (p x - p (x + z))]
    calc |crossCorr p p z| = |∫ x, p x * p (x + z)| := rfl
      _ ≤ ∫ x, |p x * p (x + z)| := abs_integral_le_integral_abs
      _ ≤ ∫ x, (1 / 2 * (p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
            1 / 2 * (p (x + z) ^ 2 * A.indicator (fun _ => (1 : ℝ)) x)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            ((hi1.const_mul _).add (hi2.const_mul _)) (Eventually.of_forall hpt)
      _ = 1 / 2 * (∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
            1 / 2 * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z) := by
          rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
            integral_const_mul, htr]
  have hbd : ∀ z, |k z * crossCorr p p z| ≤
      1 / 2 * (k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
        1 / 2 * (k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z)) := by
    intro z
    rw [abs_mul, abs_of_nonneg (hk0 z)]
    have h := mul_le_mul_of_nonneg_left (hcc z) (hk0 z)
    linarith
  calc |∫ z, k z * crossCorr p p z| ≤ ∫ z, |k z * crossCorr p p z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, (1 / 2 * (k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
          1 / 2 * (k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z))) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
          ((h₁.1.const_mul _).add (h₂.1.const_mul _)) (Eventually.of_forall hbd)
    _ = 1 / 2 * (∫ z, k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x + z)) +
          1 / 2 * ∫ z, k z * ∫ x, p x ^ 2 * A.indicator (fun _ => (1 : ℝ)) (x - z) := by
        rw [integral_add (h₁.1.const_mul _) (h₂.1.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ s * ∫ x, p x ^ 2 := by linarith [h₁.2, h₂.2]

/-- **The mixed terms of the density part.** If `|u| ≤ M` and the
differences of the points of the supports of `u` and `p` lie in `B`, then

`|∫ k(z) (∫ u(x) p(x + z) dx) dz| ≤ M (∫_B k) ∫ |p|`,

and the same with `u` and `p` exchanged. -/
theorem abs_integral_mul_crossCorr_le {k : Space → ℝ} (hkm : Measurable k)
    (hk0 : ∀ z, 0 ≤ k z) {B : Set Space} (hB : MeasurableSet B) (hkB : IntegrableOn k B)
    {u p : Space → ℝ} (hu : Continuous u) (hp : Continuous p) (hpc : HasCompactSupport p)
    {Mu : ℝ} (hMu : ∀ x, |u x| ≤ Mu)
    (hupB : ∀ x y, u x ≠ 0 → p y ≠ 0 → x - y ∈ B ∧ y - x ∈ B) :
    |∫ z, k z * crossCorr u p z| ≤ Mu * (∫ z in B, k z) * ∫ x, |p x| ∧
      |∫ z, k z * crossCorr p u z| ≤ Mu * (∫ z in B, k z) * ∫ x, |p x| := by
  have hq : Integrable fun x => |p x| := (hp.integrable_of_hasCompactSupport hpc).abs
  have hq0 : ∀ x, 0 ≤ |p x| := fun x => abs_nonneg _
  have hqm : Measurable fun x => |p x| := hp.abs.measurable
  constructor
  · refine abs_integral_mul_le hkm hk0 hB hkB hqm hq hq0
      (w := fun y : Space × Space => |u (y.2 - y.1)|) (s := Mu * ∫ z in B, k z)
      (hu.comp (continuous_snd.sub continuous_fst)).abs.measurable (fun y => abs_nonneg _)
      (fun y => hMu _) (fun z x hx hw => ?_) (fun x hx => ?_) fun z => ?_
    · have h := (hupB (x - z) x (abs_ne_zero.mp hw) (abs_ne_zero.mp hx)).2
      rwa [sub_sub_cancel] at h
    · refine integral_mul_le_setIntegral hk0 hB hkB (fun z => abs_nonneg _) (fun z => hMu _)
        fun z hz => ?_
      have h := (hupB (x - z) x (abs_ne_zero.mp hz) (abs_ne_zero.mp hx)).2
      rwa [sub_sub_cancel] at h
    · have h := integral_add_right_eq_self (μ := (volume : Measure Space))
        (fun y : Space => |p y| * |u (y - z)|) z
      simp only [add_sub_cancel_right] at h
      calc |crossCorr u p z| = |∫ x, u x * p (x + z)| := rfl
        _ ≤ ∫ x, |u x * p (x + z)| := abs_integral_le_integral_abs
        _ = ∫ x, |p (x + z)| * |u x| := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            show |u x * p (x + z)| = |p (x + z)| * |u x|
            rw [abs_mul, mul_comm]
        _ = ∫ x, |p x| * |u (x - z)| := h
  · refine abs_integral_mul_le hkm hk0 hB hkB hqm hq hq0
      (w := fun y : Space × Space => |u (y.2 + y.1)|) (s := Mu * ∫ z in B, k z)
      (hu.comp (continuous_snd.add continuous_fst)).abs.measurable (fun y => abs_nonneg _)
      (fun y => hMu _) (fun z x hx hw => ?_) (fun x hx => ?_) fun z => ?_
    · have h := (hupB (x + z) x (abs_ne_zero.mp hw) (abs_ne_zero.mp hx)).1
      rwa [add_sub_cancel_left] at h
    · refine integral_mul_le_setIntegral hk0 hB hkB (fun z => abs_nonneg _) (fun z => hMu _)
        fun z hz => ?_
      have h := (hupB (x + z) x (abs_ne_zero.mp hz) (abs_ne_zero.mp hx)).1
      rwa [add_sub_cancel_left] at h
    · calc |crossCorr p u z| = |∫ x, p x * u (x + z)| := rfl
        _ ≤ ∫ x, |p x * u (x + z)| := abs_integral_le_integral_abs
        _ = ∫ x, |p x| * |u (x + z)| := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            show |p x * u (x + z)| = |p x| * |u (x + z)|
            rw [abs_mul]

/-! ### Scaled tests inside and outside a rectangle -/

/-- A test that vanishes outside the closed rectangle vanishes, after
scaling, outside the sites of the scaled rectangle. -/
theorem scaled_eq_zero_of_notMem_cubeSites {f : Space → ℝ} {a b : Space}
    (hfQ : ∀ x, f x ≠ 0 → ∀ i, a i ≤ x i ∧ x i ≤ b i) {R : ℕ} (hR : 0 < R) {x : Site}
    (hx : x ∉ cubeSites (fun i => (R : ℝ) * a i) fun i => (R : ℝ) * b i) :
    scaled f R x = 0 := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  by_contra hne
  refine hx (mem_cubeSites.mpr fun i => ?_)
  have h3 : a i ≤ (x i : ℝ) / (R : ℝ) ∧ (x i : ℝ) / (R : ℝ) ≤ b i :=
    hfQ (sitePoint R x) hne i
  show (R : ℝ) * a i ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (R : ℝ) * b i
  rw [le_div_iff₀ hRr, div_le_iff₀ hRr] at h3
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- A test that vanishes on the closed rectangle vanishes, after scaling, on
the sites of the scaled rectangle. -/
theorem scaled_eq_zero_of_mem_cubeSites {g : Space → ℝ} {a b : Space}
    (hgQ : ∀ x, (∀ i, a i ≤ x i ∧ x i ≤ b i) → g x = 0) {R : ℕ} (hR : 0 < R) {x : Site}
    (hx : x ∈ cubeSites (fun i => (R : ℝ) * a i) fun i => (R : ℝ) * b i) :
    scaled g R x = 0 := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine hgQ (sitePoint R x) fun i => ?_
  have h3 : (R : ℝ) * a i ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (R : ℝ) * b i := mem_cubeSites.mp hx i
  show a i ≤ (x i : ℝ) / (R : ℝ) ∧ (x i : ℝ) / (R : ℝ) ≤ b i
  rw [le_div_iff₀ hRr, div_le_iff₀ hRr]
  exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

section Limit

variable {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}

/-- **With an atom, predictors on a small set gain little** (the estimate in
the proof of Corollary 7.2). Let `u` and `p` vanish outside the cube
`[-L, L]³`, `p` be supported in a measurable set `A` of that cube, and
`|u| ≤ M_u`. If the integral of `k` over every measurable subset of the ball
of radius `2 L` of the volume of `A` is at most `s < α`, then

`(u − p, u − p)_μ ≥ (u, u)_μ − (α M_u + M_u ∫_{|z| ≤ 2L} k)² |A| / (α − s)`. -/
theorem PairLimit.covForm_sub_ge (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {u p : Space → ℝ} (hu : Continuous u) (hp : Continuous p)
    {L : ℕ} (huL : SuppIn L u) (hpL : SuppIn L p) {A : Set Space} (hA : MeasurableSet A)
    (hAL : ∀ x ∈ A, ∀ i, |x i| ≤ L) (hpA : ∀ x, p x ≠ 0 → x ∈ A) {Mu : ℝ}
    (hMu : ∀ x, |u x| ≤ Mu) {s : ℝ} (hs : s < α)
    (hsm : ∀ A' : Set Space, MeasurableSet A' → A' ⊆ Metric.closedBall (0 : Space) (2 * L) →
      volume A' ≤ volume A → ∫ z in A', k z ≤ s) :
    covForm α k u u -
        (α * Mu + Mu * ∫ z in Metric.closedBall (0 : Space) (2 * L), k z) ^ 2 * volume.real A /
          (α - s) ≤ covForm α k (fun x => u x - p x) fun x => u x - p x := by
  have hB : MeasurableSet (Metric.closedBall (0 : Space) (2 * L)) := measurableSet_closedBall
  have hkB : IntegrableOn k (Metric.closedBall (0 : Space) (2 * L)) :=
    hμ.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
  have hpc : HasCompactSupport p := hpL.hasCompactSupport
  have hdiff : ∀ x y : Space, (∀ i, |x i| ≤ L) → (∀ i, |y i| ≤ L) →
      x - y ∈ Metric.closedBall (0 : Space) (2 * L) := by
    intro x y hx hy
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h1 := abs_sub (x i) (y i)
    linarith [hx i, hy i]
  have hAsub : A ⊆ Metric.closedBall (0 : Space) L := fun x hx => by
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg L)).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact hAL x hx i
  have hAfin : volume A ≠ ⊤ := ((measure_mono hAsub).trans_lt measure_closedBall_lt_top).ne
  have hVi : Integrable fun x => A.indicator (fun _ => (1 : ℝ)) x :=
    (integrable_indicator_iff hA).mpr (integrableOn_const hAfin)
  have hq2 : Integrable fun x => p x ^ 2 :=
    (hp.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq hpc)
  have hq1 : Integrable fun x => |p x| := (hp.integrable_of_hasCompactSupport hpc).abs
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ z in Metric.closedBall (0 : Space) (2 * L), k z := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P : ℝ, P = ∫ x, |p x| := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : ℝ, P = ∫ x, p x ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = volume.real A := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = α * Mu + Mu * I := ⟨_, rfl⟩
  have hself : |∫ z, k z * crossCorr p p z| ≤ s * P2 := by
    rw [hP2]
    exact abs_integral_mul_crossCorr_self_le hμ.measurable hμ.nonneg hA hB hkB
      (fun x hx y hy => hdiff y x (hAL y hy) (hAL x hx)) hsm hp hpc hpA
  have hcross : |∫ z, k z * crossCorr u p z| ≤ Mu * I * P1 ∧
      |∫ z, k z * crossCorr p u z| ≤ Mu * I * P1 := by
    rw [hI, hP1]
    exact abs_integral_mul_crossCorr_le hμ.measurable hμ.nonneg hB hkB hu hp hpc hMu
      fun x y hx hy => ⟨hdiff x y (huL x hx) (hpL y hy), hdiff y x (hpL y hy) (huL x hx)⟩
  have hup : |∫ x, u x * p x| ≤ Mu * P1 := by
    have hpt : ∀ x, |u x * p x| ≤ Mu * |p x| := fun x => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hMu x) (abs_nonneg _)
    rw [hP1]
    calc |∫ x, u x * p x| ≤ ∫ x, |u x * p x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, Mu * |p x| :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            (hq1.const_mul Mu) (Eventually.of_forall hpt)
      _ = Mu * ∫ x, |p x| := integral_const_mul _ _
  have hpu : |∫ x, p x * u x| ≤ Mu * P1 := by
    have e : (fun x => p x * u x) = fun x => u x * p x := funext fun x => mul_comm _ _
    rw [e]
    exact hup
  have e2 : ∫ x, p x * p x = P2 := by
    rw [hP2]
    exact integral_congr_ae (Eventually.of_forall fun x => (pow_two (p x)).symm)
  have hd : 0 < α - s := sub_pos.mpr hs
  have hd' : α - s ≠ 0 := hd.ne'
  have hpt : ∀ x, -(M ^ 2 / (α - s)) * A.indicator (fun _ => (1 : ℝ)) x ≤
      (α - s) * p x ^ 2 - 2 * M * |p x| := by
    intro x
    by_cases h : p x = 0
    · rw [h, abs_zero]
      have h1 : 0 ≤ M ^ 2 / (α - s) := by positivity
      nlinarith [mul_nonneg h1 (indicator_one_nonneg A x)]
    · rw [Set.indicator_of_mem (hpA x h), mul_one, ← sq_abs (p x)]
      have h1 : 0 ≤ ((α - s) * |p x| - M) ^ 2 / (α - s) := by positivity
      have e : ((α - s) * |p x| - M) ^ 2 / (α - s) =
          (α - s) * |p x| ^ 2 - 2 * M * |p x| + M ^ 2 / (α - s) := by
        have e' : ((α - s) * |p x| - M) ^ 2 =
            ((α - s) * |p x| ^ 2 - 2 * M * |p x|) * (α - s) + M ^ 2 := by ring
        rw [e', add_div, mul_div_assoc, div_self hd', mul_one]
      linarith
  have hlow : -(M ^ 2 / (α - s)) * V ≤ (α - s) * P2 - 2 * M * P1 := by
    have h1 : ∫ x, -(M ^ 2 / (α - s)) * A.indicator (fun _ => (1 : ℝ)) x =
        -(M ^ 2 / (α - s)) * V := by
      rw [integral_const_mul, integral_indicator_const _ hA, smul_eq_mul, mul_one, hV]
    have h2 : ∫ x, ((α - s) * p x ^ 2 - 2 * M * |p x|) = (α - s) * P2 - 2 * M * P1 := by
      rw [integral_sub (hq2.const_mul _) (hq1.const_mul _), integral_const_mul,
        integral_const_mul, hP2, hP1]
    rw [← h1, ← h2]
    exact integral_mono (hVi.const_mul _) ((hq2.const_mul _).sub (hq1.const_mul _)) hpt
  have a1 := abs_le.mp hup
  have a2 := abs_le.mp hpu
  have a3 := abs_le.mp hcross.1
  have a4 := abs_le.mp hcross.2
  have a5 := abs_le.mp hself
  have b1 := mul_le_mul_of_nonneg_left a1.2 hμ.alpha_nonneg
  have b2 := mul_le_mul_of_nonneg_left a2.2 hμ.alpha_nonneg
  have e3 : M ^ 2 * V / (α - s) = M ^ 2 / (α - s) * V := by ring
  have e4 : M * P1 = α * (Mu * P1) + Mu * I * P1 := by
    rw [hM]
    ring
  rw [← hI, ← hV, ← hM, hμ.covForm_sub_sub hβ hR hu hp huL hpL, covForm_eq α k u p,
    covForm_eq α k p u, covForm_eq α k p p, e2, e3]
  linarith

/-- The limiting form is positive on two nonnegative tests that are not
both zero somewhere, because the density is positive almost everywhere. -/
theorem PairLimit.covForm_pos (hμ : PairLimit β R α k) {f g : Space → ℝ} (hf : Continuous f)
    (hg : Continuous g) {L : ℕ} (hfL : SuppIn L f) (hgL : SuppIn L g) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) {x₀ z₀ : Space} (hx : 0 < f x₀) (hz : 0 < g (x₀ + z₀)) :
    0 < covForm α k f g := by
  have hcc0 : ∀ z, 0 ≤ crossCorr f g z := fun z =>
    integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 (x + z))
  have hcont := continuous_crossCorr hf hg hfL hgL
  have hpos : 0 < crossCorr f g z₀ := by
    have hc : Continuous fun x => f x * g (x + z₀) :=
      hf.mul (hg.comp (continuous_id.add continuous_const))
    have hcs : HasCompactSupport fun x => f x * g (x + z₀) :=
      HasCompactSupport.mul_right (f' := fun x => g (x + z₀)) hfL.hasCompactSupport
    exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs
      (fun x => mul_nonneg (hf0 x) (hg0 (x + z₀))) (x := x₀) (mul_pos hx hz).ne'
  have hint : Integrable fun z => k z * crossCorr f g z := by
    have h := hμ.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hcont
      (suppIn_crossCorr hfL hgL).hasCompactSupport
    simpa only [smul_eq_mul] using h
  have hmain : 0 < ∫ z, k z * crossCorr f g z := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z => mul_nonneg (hμ.nonneg z) (hcc0 z)) hint).mpr ?_
    have hV : IsOpen {z | 0 < crossCorr f g z} := isOpen_lt continuous_const hcont
    have hVpos : 0 < volume {z | 0 < crossCorr f g z} := hV.measure_pos volume ⟨z₀, hpos⟩
    have hN : volume {z | ¬ 0 < k z} = 0 := ae_iff.mp hμ.pos
    have hsub : {z | 0 < crossCorr f g z} ⊆
        Function.support (fun z => k z * crossCorr f g z) ∪ {z | ¬ 0 < k z} := by
      intro z hz
      by_cases hk : 0 < k z
      · exact Or.inl (mul_pos hk hz).ne'
      · exact Or.inr hk
    calc 0 < volume {z | 0 < crossCorr f g z} := hVpos
      _ ≤ volume (Function.support (fun z => k z * crossCorr f g z) ∪ {z | ¬ 0 < k z}) :=
          measure_mono hsub
      _ ≤ volume (Function.support fun z => k z * crossCorr f g z) + volume {z | ¬ 0 < k z} :=
          measure_union_le _ _
      _ = volume (Function.support fun z => k z * crossCorr f g z) := by rw [hN, add_zero]
  have h0 : 0 ≤ ∫ x, f x * g x := integral_nonneg fun x => mul_nonneg (hf0 x) (hg0 x)
  have h1 := mul_nonneg hμ.alpha_nonneg h0
  rw [covForm_eq]
  linarith

/-- **The projection energy of a thin shell is small when there is an
atom.** In the setting of `PairLimit.covForm_sub_ge` with the shell `U_h` of
a rectangle for `A`. -/
theorem PairLimit.covForm_sub_contResid_le (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {u : Space → ℝ} (hu : Continuous u) {L : ℕ}
    (huL : SuppIn L u) {a b : Space} {h : ℝ} (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L)
    {Mu : ℝ} (hMu : ∀ x, |u x| ≤ Mu) {s : ℝ} (hs : s < α)
    (hsm : ∀ A' : Set Space, MeasurableSet A' → A' ⊆ Metric.closedBall (0 : Space) (2 * L) →
      volume A' ≤ volume (shellSet a b h) → ∫ z in A', k z ≤ s) :
    covForm α k u u - contResid α k a b h u ≤
      (α * Mu + Mu * ∫ z in Metric.closedBall (0 : Space) (2 * L), k z) ^ 2 *
        volume.real (shellSet a b h) / (α - s) := by
  have hAL : ∀ x ∈ shellSet a b h, ∀ i, |x i| ≤ L := fun x hx i =>
    abs_le.mpr ⟨by linarith [(hx.1 i).1, (hL i).1], by linarith [(hx.1 i).2, (hL i).2]⟩
  have hle : covForm α k u u -
      (α * Mu + Mu * ∫ z in Metric.closedBall (0 : Space) (2 * L), k z) ^ 2 *
        volume.real (shellSet a b h) / (α - s) ≤ contResid α k a b h u := by
    have : Nonempty {p : Space → ℝ // IsPredictor a b h p} := ⟨⟨_, isPredictor_zero a b h⟩⟩
    refine le_ciInf fun p => ?_
    exact hμ.covForm_sub_ge hβ hR hu p.2.continuous huL
      (fun x hx => hAL x (p.2.mem_shellSet hx)) (measurableSet_shellSet a b h) hAL
      (fun x hx => p.2.mem_shellSet hx) hMu hs hsm
  linarith

/-- **The cube cut in the limit.** Let `f ≥ 0` be a smooth test supported in
the closed rectangle with corners `a < b` and `g ≥ 0` a smooth test that
vanishes on it. At every continuity point `h > 0` of the residual of
`f + g`, with the rectangle enlarged by `h` inside the cube `[-L, L]³`,

`2 (f, g)_μ ≤ (f + g, f + g)_μ − contResid h (f + g)`:

the projection energy of `f + g` on the shell `U_h` is at least twice the
covariance of the two tests. This is the cut inequality
`two_mul_G_le_of_cube` divided by `N X` in the limit of `PairLimit` and
`ProjectLimit`. -/
theorem PairLimit.two_mul_covForm_le (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) (hP : ProjectLimit β R α k) {a b : Space}
    (hab : ∀ i, a i < b i) {h : ℝ} (hh : 0 < h) {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {L : ℕ} (hfL : SuppIn L f) (hgL : SuppIn L g)
    (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfQ : ∀ x, f x ≠ 0 → ∀ i, a i ≤ x i ∧ x i ≤ b i)
    (hgQ : ∀ x, (∀ i, a i ≤ x i ∧ x i ≤ b i) → g x = 0)
    (hc : ContinuousAt (fun h' => contResid α k a b h' fun x => f x + g x) h) :
    2 * covForm α k f g ≤
      covForm α k (fun x => f x + g x) (fun x => f x + g x) -
        contResid α k a b h fun x => f x + g x := by
  have hu : ContDiff ℝ ∞ fun x => f x + g x := hf.add hg
  have huL : SuppIn L fun x => f x + g x := hfL.add hgL
  obtain ⟨hlim, -⟩ := hP a b h (fun x => f x + g x) L hab hh hu huL hL hc
  have h1 := hμ.tendsto_cross hβ hR hf.continuous hg.continuous hfL hgL
  have h2 := hμ.tendsto_cross hβ hR hu.continuous hu.continuous huL huL
  refine le_of_tendsto_of_tendsto (h1.const_mul 2) (h2.sub hlim) ?_
  filter_upwards [hR.eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.comp hR).eventually_gt_atTop (1 / h)] with n hn hn1
  have hRr : (0 : ℝ) < R n := Nat.cast_pos.mpr hn
  have hw : 1 < h * (R n : ℝ) := by
    have h3 : 1 / h < (R n : ℝ) := hn1
    rwa [div_lt_iff₀ hh, mul_comm] at h3
  have hD : 0 < (R n : ℝ) ^ 3 * X β (R n) := mul_pos (pow_pos hRr 3) (X_pos hβ _)
  have hU : cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n) ⊆
      box (L * R n) := by
    refine cubeShell_subset_box (fun i => ?_) fun i => ?_
    · have h3 := mul_le_mul_of_nonneg_left (hL i).1 hRr.le
      rw [Nat.cast_mul]
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (hL i).2 hRr.le
      rw [Nat.cast_mul]
      linarith
  have hmain : 2 * (∑ x ∈ box (L * R n), ∑ z ∈ box (L * R n),
        scaled f (R n) x * scaled g (R n) z * G β x z) ≤
      (∑ x ∈ box (L * R n), ∑ z ∈ box (L * R n),
        scaled (fun x => f x + g x) (R n) x * scaled (fun x => f x + g x) (R n) z * G β x z) -
      exactFormInf (nnCoupling β) (box (L * R n))
        (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
        (scaled (fun x => f x + g x) (R n)) :=
    two_mul_G_le_of_cube fieldCovarianceBound hβ hw hU (f := scaled f (R n))
      (g := scaled g (R n)) (fun x => hf0 _) (fun x => hg0 _)
      (fun x hx => scaled_eq_zero_of_notMem_cubeSites hfQ hn hx)
      (fun x hx => scaled_eq_zero_of_mem_cubeSites hgQ hn hx)
  rw [← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right hmain hD.le

/-- **Corollary 7.2, first part: the limiting pair measure has no atom at
the origin.** If the measures `μ_R` converge to `α δ₀ + k(x) dx` along the
radii (`PairLimit`) and exact prediction passes to the limit
(`ProjectLimit`), then `α = 0`. -/
theorem PairLimit.alpha_eq_zero (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) (hP : ProjectLimit β R α k) : α = 0 := by
  by_contra hne
  have hα : 0 < α := lt_of_le_of_ne hμ.alpha_nonneg (Ne.symm hne)
  -- a bump inside the cube `[-1, 1]³` and a bump outside it
  obtain ⟨f, hfs, -, hfd, hfr, hf1⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Metric.ball_mem_nhds (0 : Space) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨g, hgs, -, hgd, hgr, hg1⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Metric.ball_mem_nhds (fun _ => 3 : Space) (by norm_num : (0 : ℝ) < 1 / 2))
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x => hfr (Set.mem_range_self x)
  have hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x => hgr (Set.mem_range_self x)
  have hfsupp : ∀ x, f x ≠ 0 → ∀ i, |x i| < 1 / 2 := fun x hx i => by
    have h1 : x ∈ Metric.ball (0 : Space) (1 / 2) := hfs (subset_tsupport f hx)
    rw [mem_ball_zero_iff] at h1
    have h2 := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h2
    linarith
  have hgsupp : ∀ x, g x ≠ 0 → ∀ i, |x i - 3| < 1 / 2 := fun x hx i => by
    have h1 : x ∈ Metric.ball (fun _ => 3 : Space) (1 / 2) := hgs (subset_tsupport g hx)
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have h2 : |x i - 3| ≤ ‖x - fun _ => (3 : ℝ)‖ := by
      have h3 := norm_le_pi_norm (x - fun _ => (3 : ℝ)) i
      rw [Real.norm_eq_abs] at h3
      exact h3
    linarith
  have hfL : SuppIn ((4 : ℕ) : ℝ) f := fun x hx i => by
    have h1 := hfsupp x hx i
    push_cast
    linarith
  have hgL : SuppIn ((4 : ℕ) : ℝ) g := fun x hx i => by
    have h1 := abs_lt.mp (hgsupp x hx i)
    push_cast
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hMu : ∀ x, |f x + g x| ≤ 2 := fun x => by
    rw [abs_of_nonneg (add_nonneg (hf01 x).1 (hg01 x).1)]
    linarith [(hf01 x).2, (hg01 x).2]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = covForm α k f g := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    refine hμ.covForm_pos hfd.continuous hgd.continuous hfL hgL (fun x => (hf01 x).1)
      (fun x => (hg01 x).1) (x₀ := 0) (z₀ := fun _ => 3) ?_ ?_
    · rw [hf1]
      exact one_pos
    · rw [zero_add, hg1]
      exact one_pos
  -- the cube and the constants
  obtain ⟨a, ha⟩ : ∃ a : Space, ∀ i, a i = -1 := ⟨fun _ => -1, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Space, ∀ i, b i = 1 := ⟨fun _ => 1, fun _ => rfl⟩
  have hkB : IntegrableOn k (Metric.closedBall (0 : Space) (2 * ((4 : ℕ) : ℝ))) :=
    hμ.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hδA⟩ := exists_pos_forall_setIntegral_lt hμ.nonneg hkB (half_pos hα)
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = α * 2 + 2 * ∫ z in Metric.closedBall (0 : Space) (2 * ((4 : ℕ) : ℝ)), k z := ⟨_, rfl⟩
  have hh₁ : (0 : ℝ) < min 1 (min (δ / 64) (c * α / (64 * M ^ 2 + 1))) :=
    lt_min one_pos (lt_min (by positivity) (by positivity))
  -- a small width at which the residual is continuous
  obtain ⟨h, hh0, hh1, hcont⟩ := exists_continuousAt_of_antitone
    (hμ.contResid_antitone hβ hR (hfd.add hgd).continuous (hfL.add hgL).hasCompactSupport a b) hh₁
  have hh_1 : h < 1 := hh1.trans_le (min_le_left _ _)
  have hh_2 : h < δ / 64 := hh1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_3 : h < c * α / (64 * M ^ 2 + 1) :=
    hh1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hvol : volume (shellSet a b h) = ENNReal.ofReal (48 * h + 16 * h ^ 3) := by
    rw [volume_shellSet a b hh0 fun i => by rw [ha, hb]; linarith]
    congr 1
    simp only [ha, hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hV : volume.real (shellSet a b h) ≤ 64 * h := by
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
    nlinarith [mul_nonneg hh0.le (mul_nonneg hh0.le (sub_nonneg.mpr hh_1.le)),
      mul_nonneg hh0.le (sub_nonneg.mpr hh_1.le)]
  have hvolδ : volume (shellSet a b h) < ENNReal.ofReal δ := by
    rw [hvol]
    refine (ENNReal.ofReal_lt_ofReal_iff hδ).mpr ?_
    nlinarith [mul_nonneg hh0.le (mul_nonneg hh0.le (sub_nonneg.mpr hh_1.le)),
      mul_nonneg hh0.le (sub_nonneg.mpr hh_1.le)]
  have hsm : ∀ A' : Set Space, MeasurableSet A' →
      A' ⊆ Metric.closedBall (0 : Space) (2 * ((4 : ℕ) : ℝ)) →
      volume A' ≤ volume (shellSet a b h) → ∫ z in A', k z ≤ α / 2 := fun A' hA' hsub hle =>
    (hδA A' hA' hsub (hle.trans_lt hvolδ)).le
  have hL : ∀ i, -((4 : ℕ) : ℝ) ≤ a i - h ∧ b i + h ≤ ((4 : ℕ) : ℝ) := fun i => by
    rw [ha, hb]
    push_cast
    constructor <;> linarith
  -- the cut, in the limit
  have hcut := hμ.two_mul_covForm_le hβ hR hP (a := a) (b := b)
    (fun i => by rw [ha, hb]; norm_num) hh0 hfd hgd hfL hgL hL (fun x => (hf01 x).1)
    (fun x => (hg01 x).1)
    (fun x hx i => by
      have h1 := abs_lt.mp (hfsupp x hx i)
      rw [ha, hb]
      constructor <;> linarith [h1.1, h1.2])
    (fun x hx => by
      by_contra hne
      have h1 := abs_lt.mp (hgsupp x hne 0)
      have h2 := (hx 0).2
      rw [hb] at h2
      linarith [h1.1])
    hcont
  -- the shell is too thin to predict
  have hsmall := hμ.covForm_sub_contResid_le hβ hR (hfd.add hgd).continuous (hfL.add hgL) hL
    hMu (half_lt_self hα) hsm
  rw [← hM] at hsmall
  rw [← hc] at hcut
  have hc2 : h * (64 * M ^ 2 + 1) < c * α := by
    have hpos : (0 : ℝ) < 64 * M ^ 2 + 1 := by positivity
    exact (lt_div_iff₀ hpos).mp hh_3
  have hbound : M ^ 2 * volume.real (shellSet a b h) / (α - α / 2) < 2 * c := by
    have hα2 : α - α / 2 = α / 2 := by ring
    rw [hα2, div_lt_iff₀ (half_pos hα)]
    nlinarith [mul_le_mul_of_nonneg_left hV (sq_nonneg M), sq_nonneg M, hh0, hc2]
  linarith

/-- With no atom, the masses of small cubes are small along the radii. -/
theorem PairLimit.tightAlong_of_alpha_eq_zero (hμ : PairLimit β R 0 k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) : TightAlong β R := by
  intro ε hε
  have hkB : IntegrableOn k (Metric.closedBall (0 : Space) 1) :=
    hμ.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
  obtain ⟨δ, hδ, hδA⟩ := exists_pos_forall_setIntegral_lt hμ.nonneg hkB hε
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (1 / 2) (δ / 32) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ]
    exact lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := by
    rw [hρ]
    exact min_le_left _ _
  have hρ2 : ρ ≤ δ / 32 := by
    rw [hρ]
    exact min_le_right _ _
  refine ⟨ρ, hρ0, ?_⟩
  have hsub : Metric.closedBall (0 : Space) (2 * ρ) ⊆ Metric.closedBall (0 : Space) 1 :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hvol : volume (Metric.closedBall (0 : Space) (2 * ρ)) < ENNReal.ofReal δ := by
    rw [Real.volume_pi_closedBall (0 : Space) (by positivity : (0 : ℝ) ≤ 2 * ρ),
      Fintype.card_fin]
    refine (ENNReal.ofReal_lt_ofReal_iff hδ).mpr ?_
    nlinarith [mul_nonneg hρ0.le (mul_nonneg hρ0.le (sub_nonneg.mpr hρ1)),
      mul_nonneg hρ0.le (sub_nonneg.mpr hρ1)]
  have hlim := hμ.vague (tent ρ) (continuous_tent ρ) (suppIn_tent hρ0).hasCompactSupport
  have hlt : limitAvg 0 k (tent ρ) < ε := by
    have h1 : ∫ z, k z * tent ρ z ≤ 1 * ∫ z in Metric.closedBall (0 : Space) (2 * ρ), k z :=
      integral_mul_le_setIntegral hμ.nonneg measurableSet_closedBall (hkB.mono_set hsub)
        (tent_nonneg ρ) (tent_le_one ρ) fun z hz => by
          rw [mem_closedBall_zero_iff]
          by_contra hlt
          exact hz (tent_eq_zero hρ0 (not_le.mp hlt).le)
    have h2 := hδA _ measurableSet_closedBall hsub hvol
    unfold limitAvg
    linarith
  filter_upwards [hlim.eventually (eventually_lt_nhds hlt), hR.eventually_gt_atTop 0] with
    n hn hRn
  calc X β ⌊ρ * (R n : ℝ)⌋₊ ≤ X β (R n) * pairAvg β (R n) (tent ρ) :=
        X_floor_le_pairAvg hβ hρ0 hRn
    _ ≤ X β (R n) * ε := mul_le_mul_of_nonneg_left hn.le (X_pos hβ _).le
    _ = ε * X β (R n) := mul_comm _ _

/-- **Corollary 7.2: (tight) along the radii.** If the measures `μ_R`
converge to `α δ₀ + k(x) dx` along the radii (`PairLimit`) and exact
prediction passes to the limit (`ProjectLimit`), then

`lim_{ρ ↓ 0} limsup_n X_{⌊ρ R_n⌋} / X_{R_n} = 0`,

which is the hypothesis `TightAlong` of the lattice half of the proof. -/
theorem PairLimit.tightAlong (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) (hP : ProjectLimit β R α k) : TightAlong β R := by
  have h0 := hμ.alpha_eq_zero hβ hR hP
  subst h0
  exact hμ.tightAlong_of_alpha_eq_zero hβ hR

end Limit

end HigherVoa.Ising
