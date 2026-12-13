module

public import HigherVoa.Ising.PairMeasure
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma

/-!
# A measure with a density off the origin

Lemma 5.1 of the manuscript says that the limit of the measures `μ_R` is
`α δ₀ + k(x) dx`. Its proof gets this from two bounds: on annuli away from zero
the lattice masses times `N` are bounded above, and they are bounded below by
the floor (17). This file proves the step from the bounds to the density, for a
regular measure on `ℝ³`. Nothing here mentions the Ising model.

Let `ν` be a regular measure on `ℝ³` such that

* for every `ρ > 0` there is `C` with `∫ f dν ≤ C ∫ f dx` for the nonnegative
  continuous `f` of compact support that vanish on the cube of radius `ρ`;
* for every `r` there is `c > 0` with `c ∫ f dx ≤ ∫ f dν` for the nonnegative
  continuous `f` of compact support that vanish outside the cube of radius
  `r`.

Then `ν = α δ₀ + k(x) dx` on the continuous functions of compact support,
with `α ≥ 0` and `k` measurable, nonnegative, locally integrable and positive
almost everywhere (`exists_density_of_bounds`).

The first bound passes from functions to compact sets by Urysohn's lemma and
the outer regularity of Lebesgue measure, and to measurable sets by the
inner regularity of `ν`. So `ν` restricted to the complement of the origin
is absolutely continuous, and `k` is its Radon–Nikodym derivative. The
second bound passes to open sets and then, by the outer regularity of `ν`,
to all sets; it bounds `k` below on each cube.

## Main statements

* `measureReal_le_of_measurableSet`: the upper bound on measurable sets.
* `le_measureReal_of_subset_ball`: the lower bound on sets.
* `restrict_compl_zero_absolutelyContinuous`: absolute continuity off the
  origin.
* `exists_density_of_bounds`: **the density**.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace HigherVoa.Ising

/-- The measure of a compact set is at most the integral of a nonnegative
function that is one on it. -/
theorem measureReal_le_integral {μ : Measure Space} [IsFiniteMeasureOnCompacts μ] {K : Set Space}
    (hK : IsCompact K) {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x ∈ K, f x = 1) : μ.real K ≤ ∫ x, f x ∂μ := by
  have hint : Integrable f μ := hf.integrable_of_hasCompactSupport hfc
  calc μ.real K = ∫ _ in K, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ x in K, f x ∂μ := setIntegral_congr_fun hK.measurableSet fun x hx => (hf1 x hx).symm
    _ ≤ ∫ x, f x ∂μ := setIntegral_le_integral hint (Eventually.of_forall hf0)

/-- The integral of a function that is at most one and vanishes outside a
set is at most the measure of the set. -/
theorem integral_le_measureReal {μ : Measure Space} {W : Set Space} (hW : MeasurableSet W)
    (hWfin : μ W ≠ ∞) {f : Space → ℝ} (hfi : Integrable f μ) (hf1 : ∀ x, f x ≤ 1)
    (hfW : ∀ x, x ∉ W → f x = 0) : ∫ x, f x ∂μ ≤ μ.real W := by
  calc ∫ x, f x ∂μ = ∫ x in W, f x ∂μ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hfW).symm
    _ ≤ ∫ _ in W, (1 : ℝ) ∂μ :=
        setIntegral_mono_on hfi.integrableOn (integrableOn_const hWfin) hW fun x _ => hf1 x
    _ = μ.real W := by rw [setIntegral_const, smul_eq_mul, mul_one]

/-- From `a < b + ofReal ε` for finite `b`, the inequality of the real
parts. -/
theorem toReal_le_add_of_lt {a b : ℝ≥0∞} (hb : b ≠ ∞) {ε : ℝ} (hε : 0 ≤ ε)
    (h : a < b + ENNReal.ofReal ε) : a.toReal ≤ b.toReal + ε := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩) h.le
  rwa [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at h1

section Bounds

variable {ν : Measure Space}

/-- The upper bound on a compact subset of an open set, from the bound on
the functions that vanish outside the open set. -/
theorem measureReal_le_of_isCompact [IsFiniteMeasureOnCompacts ν] {V : Set Space}
    (hV : IsOpen V) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : Space → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∀ x, x ∉ V → f x = 0) → ∫ x, f x ∂ν ≤ C * ∫ x, f x)
    {K : Set Space} (hK : IsCompact K) (hKV : K ⊆ V) : ν.real K ≤ C * volume.real K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (C + 1) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hCδ : C * δ ≤ ε := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨U, hKU, hUo, hUlt⟩ := hK.exists_isOpen_lt_add (μ := (volume : Measure Space))
    (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδpos).ne'
  have hUfin : volume U ≠ ∞ := ne_top_of_lt hUlt
  have hUreal : volume.real U ≤ volume.real K + δ :=
    toReal_le_add_of_lt hK.measure_lt_top.ne hδpos.le hUlt
  obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hK
    (hUo.inter hV).isClosed_compl
    (Set.disjoint_compl_right_iff_subset.mpr (Set.subset_inter hKU hKV))
  have hfV : ∀ x, x ∉ V → f x = 0 := fun x hx => hf0 fun hxW => hx hxW.2
  have hfU : ∀ x, x ∉ U → f x = 0 := fun x hx => hf0 fun hxW => hx hxW.1
  have h1 : ν.real K ≤ ∫ x, f x ∂ν :=
    measureReal_le_integral hK f.continuous hfc (fun x => (hf01 x).1) fun x hx => hf1 hx
  have h2 := h f f.continuous hfc (fun x => (hf01 x).1) hfV
  have h3 : ∫ x, f x ≤ volume.real U :=
    integral_le_measureReal hUo.measurableSet hUfin
      (f.continuous.integrable_of_hasCompactSupport hfc) (fun x => (hf01 x).2) hfU
  calc ν.real K ≤ C * ∫ x, f x := h1.trans h2
    _ ≤ C * (volume.real K + δ) := mul_le_mul_of_nonneg_left (h3.trans hUreal) hC
    _ ≤ C * volume.real K + ε := by linarith

/-- The upper bound on a bounded measurable subset of the open set. -/
theorem measureReal_le_of_measurableSet [ν.Regular] {V : Set Space} (hV : IsOpen V) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ f : Space → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∀ x, x ∉ V → f x = 0) → ∫ x, f x ∂ν ≤ C * ∫ x, f x)
    {A : Set Space} (hA : MeasurableSet A) (hAV : A ⊆ V) {r : ℝ}
    (hAr : A ⊆ Metric.closedBall 0 r) : ν.real A ≤ C * volume.real A := by
  have hνA : ν A ≠ ∞ := measure_ne_top_of_subset hAr (isCompact_closedBall _ _).measure_lt_top.ne
  have hvA : volume A ≠ ∞ :=
    measure_ne_top_of_subset hAr (isCompact_closedBall _ _).measure_lt_top.ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, hKA, hK, hKlt⟩ := hA.exists_isCompact_lt_add hνA (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε).ne'
  have h1 : ν.real A ≤ ν.real K + ε := toReal_le_add_of_lt hK.measure_lt_top.ne hε.le hKlt
  have h2 := measureReal_le_of_isCompact hV hC h hK (hKA.trans hAV)
  have h3 : volume.real K ≤ volume.real A := measureReal_mono hKA hvA
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  linarith

/-- **Absolute continuity off the origin.** If on the functions that vanish
on a cube around the origin `ν` is bounded by a multiple of Lebesgue measure,
then `ν` restricted to the complement of the origin is absolutely
continuous. -/
theorem restrict_compl_zero_absolutelyContinuous [ν.Regular]
    (hU : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) → (∀ x, ‖x‖ ≤ ρ → f x = 0) →
        ∫ x, f x ∂ν ≤ C * ∫ x, f x) :
    ν.restrict {0}ᶜ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  rw [Measure.restrict_apply hA]
  have hcover : A ∩ {0}ᶜ ⊆ ⋃ m : ℕ,
      A ∩ ({x : Space | ((m : ℝ) + 1)⁻¹ < ‖x‖} ∩ Metric.closedBall 0 ((m : ℝ) + 1)) := by
    intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    obtain ⟨m, hm⟩ := exists_nat_gt (max ‖x‖ (‖x‖)⁻¹)
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : (‖x‖)⁻¹ < (m : ℝ) + 1 := ((le_max_right _ _).trans_lt hm).trans (lt_add_one _)
    have h2 : ‖x‖ ≤ (m : ℝ) + 1 := ((le_max_left _ _).trans hm.le).trans (by linarith)
    exact Set.mem_iUnion.mpr ⟨m, hx.1, (inv_lt_comm₀ hmpos hx0).mpr h1,
      mem_closedBall_zero_iff.mpr h2⟩
  refine measure_mono_null hcover (measure_iUnion_null_iff.mpr fun m => ?_)
  obtain ⟨C, hC, h⟩ := hU ((m : ℝ) + 1)⁻¹ (by positivity)
  have hV : IsOpen {x : Space | ((m : ℝ) + 1)⁻¹ < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hB : MeasurableSet
      (A ∩ ({x : Space | ((m : ℝ) + 1)⁻¹ < ‖x‖} ∩ Metric.closedBall 0 ((m : ℝ) + 1))) :=
    hA.inter (hV.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
  have hr : A ∩ ({x : Space | ((m : ℝ) + 1)⁻¹ < ‖x‖} ∩ Metric.closedBall 0 ((m : ℝ) + 1)) ⊆
      Metric.closedBall 0 ((m : ℝ) + 1) := fun x hx => hx.2.2
  have h1 := measureReal_le_of_measurableSet hV hC
    (fun f hf hfc hf0 hfV => h f hf hfc hf0 fun x hx => hfV x (not_lt.mpr hx)) hB
    (fun x hx => hx.2.1) hr
  have h0 : volume.real
      (A ∩ ({x : Space | ((m : ℝ) + 1)⁻¹ < ‖x‖} ∩ Metric.closedBall 0 ((m : ℝ) + 1))) = 0 := by
    rw [measureReal_def, measure_mono_null Set.inter_subset_left hA0, ENNReal.toReal_zero]
  rw [h0, mul_zero] at h1
  have hfin : ν (A ∩ ({x : Space | ((m : ℝ) + 1)⁻¹ < ‖x‖} ∩
      Metric.closedBall 0 ((m : ℝ) + 1))) ≠ ∞ :=
    measure_ne_top_of_subset hr (isCompact_closedBall _ _).measure_lt_top.ne
  exact (measureReal_eq_zero_iff hfin).mp (le_antisymm h1 measureReal_nonneg)

/-- The lower bound on an open subset of a ball, from the bound on the
functions that vanish outside the ball. -/
theorem le_measureReal_of_isOpen [IsFiniteMeasureOnCompacts ν] {c : ℝ} (hc : 0 ≤ c) {r : ℝ}
    (h : ∀ f : Space → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∀ x, r ≤ ‖x‖ → f x = 0) → c * ∫ x, f x ≤ ∫ x, f x ∂ν)
    {U : Set Space} (hU : IsOpen U) (hUr : U ⊆ Metric.ball 0 r) :
    c * volume.real U ≤ ν.real U := by
  have hsub : U ⊆ Metric.closedBall (0 : Space) r := hUr.trans Metric.ball_subset_closedBall
  have hvU : volume U ≠ ∞ :=
    measure_ne_top_of_subset hsub (isCompact_closedBall _ _).measure_lt_top.ne
  have hνU : ν U ≠ ∞ := measure_ne_top_of_subset hsub (isCompact_closedBall _ _).measure_lt_top.ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (c + 1) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hcδ : c * δ ≤ ε := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨K, hKU, hK, hKlt⟩ := hU.measurableSet.exists_isCompact_lt_add hvU
    (ε := ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδpos).ne'
  have h1 : volume.real U ≤ volume.real K + δ :=
    toReal_le_add_of_lt hK.measure_lt_top.ne hδpos.le hKlt
  obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hK
    hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hKU)
  have hfU : ∀ x, x ∉ U → f x = 0 := fun x hx => hf0 hx
  have h2 : volume.real K ≤ ∫ x, f x :=
    measureReal_le_integral hK f.continuous hfc (fun x => (hf01 x).1) fun x hx => hf1 hx
  have h3 := h f f.continuous hfc (fun x => (hf01 x).1) fun x hx =>
    hfU x fun hxU => not_lt.mpr hx (mem_ball_zero_iff.mp (hUr hxU))
  have h4 : ∫ x, f x ∂ν ≤ ν.real U :=
    integral_le_measureReal hU.measurableSet hνU
      (f.continuous.integrable_of_hasCompactSupport hfc) (fun x => (hf01 x).2) hfU
  have h5 := mul_le_mul_of_nonneg_left h1 hc
  have h6 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- The lower bound on any subset of the ball. -/
theorem le_measureReal_of_subset_ball [ν.Regular] {c : ℝ} (hc : 0 ≤ c) {r : ℝ}
    (h : ∀ f : Space → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      (∀ x, r ≤ ‖x‖ → f x = 0) → c * ∫ x, f x ≤ ∫ x, f x ∂ν)
    {A : Set Space} (hAr : A ⊆ Metric.ball 0 r) : c * volume.real A ≤ ν.real A := by
  have hsub : A ⊆ Metric.closedBall (0 : Space) r := hAr.trans Metric.ball_subset_closedBall
  have hνA : ν A ≠ ∞ := measure_ne_top_of_subset hsub (isCompact_closedBall _ _).measure_lt_top.ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨U, hAU, hUo, hUlt⟩ := A.exists_isOpen_lt_add hνA (ε := ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε).ne'
  have h1 := le_measureReal_of_isOpen hc h (hUo.inter Metric.isOpen_ball)
    Set.inter_subset_right
  have hvU' : volume (U ∩ Metric.ball (0 : Space) r) ≠ ∞ :=
    measure_ne_top_of_subset (Set.inter_subset_right.trans Metric.ball_subset_closedBall)
      (isCompact_closedBall _ _).measure_lt_top.ne
  have h2 : volume.real A ≤ volume.real (U ∩ Metric.ball (0 : Space) r) :=
    measureReal_mono (Set.subset_inter hAU hAr) hvU'
  have h3 : ν.real (U ∩ Metric.ball (0 : Space) r) ≤ ν.real U :=
    measureReal_mono Set.inter_subset_left (ne_top_of_lt hUlt)
  have h4 : ν.real U ≤ ν.real A + ε := toReal_le_add_of_lt hνA hε.le hUlt
  have h5 := mul_le_mul_of_nonneg_left h2 hc
  linarith

end Bounds

/-- **The density.** A regular measure on `ℝ³` that is bounded above by
multiples of Lebesgue measure away from the origin, and below by positive
multiples of it on every cube, is `α δ₀ + k(x) dx` on the continuous
functions of compact support, with `α ≥ 0` and `k` measurable, nonnegative,
positive almost everywhere and locally integrable. -/
theorem exists_density_of_bounds (ν : Measure Space) [ν.Regular]
    (hU : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) → (∀ x, ‖x‖ ≤ ρ → f x = 0) →
        ∫ x, f x ∂ν ≤ C * ∫ x, f x)
    (hL : ∀ r : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ f : Space → ℝ, Continuous f → HasCompactSupport f →
      (∀ x, 0 ≤ f x) → (∀ x, r ≤ ‖x‖ → f x = 0) → c * ∫ x, f x ≤ ∫ x, f x ∂ν) :
    ∃ (α : ℝ) (k : Space → ℝ), 0 ≤ α ∧ Measurable k ∧ (∀ x, 0 ≤ k x) ∧ (∀ᵐ x, 0 < k x) ∧
      LocallyIntegrable k ∧ ∀ f : Space → ℝ, Continuous f → HasCompactSupport f →
        ∫ x, f x ∂ν = α * f 0 + ∫ x, k x * f x := by
  have hac := restrict_compl_zero_absolutelyContinuous hU
  obtain ⟨d, hd⟩ : ∃ d : Space → ℝ≥0∞, d = (ν.restrict {0}ᶜ).rnDeriv volume := ⟨_, rfl⟩
  have hdm : Measurable d := by
    rw [hd]
    exact Measure.measurable_rnDeriv _ _
  have hdint : ∀ s : Set Space, ∫⁻ x in s, d x = ν.restrict {0}ᶜ s := fun s => by
    rw [hd]
    exact Measure.setLIntegral_rnDeriv hac s
  have hdfin : ∀ᵐ x, d x < ∞ := by
    rw [hd]
    exact Measure.rnDeriv_lt_top _ _
  refine ⟨ν.real {0}, fun x => (d x).toReal, measureReal_nonneg, hdm.ennreal_toReal,
    fun x => ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
  · -- positive almost everywhere: the lower bound on each ball
    have hlow : ∀ n : ℕ, ∀ᵐ x, x ∈ Metric.ball (0 : Space) ((n : ℝ) + 1) → 0 < d x := fun n => by
      obtain ⟨c, hc, h⟩ := hL ((n : ℝ) + 1)
      have hae : (fun _ => ENNReal.ofReal c)
          ≤ᵐ[volume.restrict (Metric.ball (0 : Space) ((n : ℝ) + 1))] d := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s hs _ => ?_
        rw [Measure.restrict_restrict hs, setLIntegral_const, hdint,
          Measure.restrict_apply' (measurableSet_singleton (0 : Space)).compl]
        have hAB : s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ ⊆
            Metric.ball (0 : Space) ((n : ℝ) + 1) := fun x hx => hx.1.2
        have h1 := le_measureReal_of_subset_ball hc.le h hAB
        have hsubc : s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ ⊆
            Metric.closedBall (0 : Space) ((n : ℝ) + 1) :=
          hAB.trans Metric.ball_subset_closedBall
        have hvfin : volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ) ≠ ∞ :=
          measure_ne_top_of_subset hsubc (isCompact_closedBall _ _).measure_lt_top.ne
        have hνfin : ν (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ) ≠ ∞ :=
          measure_ne_top_of_subset hsubc (isCompact_closedBall _ _).measure_lt_top.ne
        have hvol : volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1)) ≤
            volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ) := by
          have hsub : s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ⊆
              s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ ∪ {0} := fun x hx => by
            by_cases h0 : x = 0
            · exact Or.inr h0
            · exact Or.inl ⟨hx, h0⟩
          calc volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1))
              ≤ volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ ∪ {0}) :=
                measure_mono hsub
            _ ≤ volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ) + volume {(0 : Space)} :=
                measure_union_le _ _
            _ = volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ) := by
                rw [measure_singleton, add_zero]
        calc ENNReal.ofReal c * volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1))
            ≤ ENNReal.ofReal c * volume (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ) := by
              gcongr
          _ = ENNReal.ofReal
                (c * volume.real (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ)) := by
              rw [ENNReal.ofReal_mul hc.le, ofReal_measureReal hvfin]
          _ ≤ ENNReal.ofReal (ν.real (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ)) :=
              ENNReal.ofReal_le_ofReal h1
          _ = ν (s ∩ Metric.ball (0 : Space) ((n : ℝ) + 1) ∩ {0}ᶜ) := ofReal_measureReal hνfin
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hae] with x hx hxB
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc) (hx hxB)
    filter_upwards [ae_all_iff.mpr hlow, hdfin] with x hx hfin
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ENNReal.toReal_pos (hx n (mem_ball_zero_iff.mpr (hn.trans (lt_add_one _)))).ne' hfin.ne
  · -- locally integrable
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    refine integrable_toReal_of_lintegral_ne_top hdm.aemeasurable ?_
    rw [hdint]
    exact ((Measure.le_iff'.mp Measure.restrict_le_self _).trans_lt
      (isCompact_closedBall x 1).measure_lt_top).ne
  · -- the integral formula
    intro f hf hfc
    have hint : Integrable f ν := hf.integrable_of_hasCompactSupport hfc
    have h1 := integral_add_compl (measurableSet_singleton (0 : Space)) hint
    have h2 : ∫ x in {0}, f x ∂ν = ν.real {0} * f 0 := by
      rw [integral_singleton, smul_eq_mul]
    have h3 : ∫ x in {0}ᶜ, f x ∂ν = ∫ x, (d x).toReal * f x := by
      rw [hd]
      exact (integral_toReal_rnDeriv_mul hac).symm
    rw [← h1, h2, h3]

end HigherVoa.Ising
