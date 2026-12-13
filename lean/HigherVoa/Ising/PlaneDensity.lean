module

public import HigherVoa.Ising.Density
public import HigherVoa.Ising.VagueCompact
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A measure with a density off the coordinate planes

This file serves (spec) of Lemma 6.1 of the manuscript. Nothing here mentions
the Ising model.

The proof of (spec) ends: "This gives an ordinary density off the planes,
and the excluded plane masses prove (spec) on the whole space." This file
proves that step for a regular measure `ν` on `ℝ³`, and the two passages
from integrals of test functions to statements about the density.

* `measure_plane_eq_zero`: if the masses of thin slabs around a coordinate
  plane, times any `K`, stay bounded as the slab shrinks with `K`, then the
  plane is null.
* `absolutelyContinuous_of_planes`: if the three coordinate planes are null
  and off them `ν` is bounded by multiples of Lebesgue measure, then
  `ν ≪ dx`.
* `ae_le_rnDeriv_of_integral_le`: if `∫ f g dx ≤ ∫ f dν` for the nonnegative
  continuous `f` of compact support, with `g ≥ 0` continuous, then
  `g ≤ dν/dx` almost everywhere. It rests on `measure_le_of_integral_le`:
  two regular measures are ordered when their integrals of such `f` are.
* `integrable_and_integral_eq_of_tent`: a continuous `D ≥ 0` whose cut-off
  integrals `∫ tent_m D dν` are within `K / m²` of a number `V` is
  integrable, with integral `V`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace HigherVoa.Ising

variable {ν : Measure Space}

/-! ### Ordering of regular measures -/

/-- Two regular measures on `ℝ³` are ordered when their integrals of the
nonnegative continuous functions of compact support are. -/
theorem measure_le_of_integral_le {lam : Measure Space} [lam.Regular] [ν.Regular]
    (h : ∀ f : Space → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ x, f x ∂lam ≤ ∫ x, f x ∂ν) : lam ≤ ν := by
  have hopen : ∀ U : Set Space, IsOpen U → lam U ≤ ν U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact lam]
    refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
    by_cases hνU : ν U = ∞
    · rw [hνU]
      exact le_top
    obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hK
      hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hKU)
    have h1 : lam.real K ≤ ∫ x, f x ∂lam :=
      measureReal_le_integral hK f.continuous hfc (fun x => (hf01 x).1) fun x hx => hf1 hx
    have h2 := h f f.continuous hfc fun x => (hf01 x).1
    have h3 : ∫ x, f x ∂ν ≤ ν.real U :=
      integral_le_measureReal hU.measurableSet hνU
        (f.continuous.integrable_of_hasCompactSupport hfc) (fun x => (hf01 x).2)
        fun x hx => hf0 hx
    exact (ENNReal.toReal_le_toReal hK.measure_lt_top.ne hνU).mp (h1.trans (h2.trans h3))
  refine Measure.le_iff'.mpr fun A => ?_
  rw [A.measure_eq_iInf_isOpen ν]
  exact le_iInf₂ fun U hAU => le_iInf fun hU => (measure_mono hAU).trans (hopen U hU)

/-- **A lower bound for the density.** If `ν ≪ dx` is regular and
`∫ f g dx ≤ ∫ f dν` for the nonnegative continuous `f` of compact support,
where `g ≥ 0` is continuous, then `g ≤ dν/dx` almost everywhere. -/
theorem ae_le_rnDeriv_of_integral_le [ν.Regular] (hac : ν ≪ volume) {g : Space → ℝ}
    (hg : Continuous g) (hg0 : ∀ q, 0 ≤ g q)
    (h : ∀ f : Space → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∫ x, f x * g x ≤ ∫ x, f x ∂ν) :
    ∀ᵐ q, g q ≤ (ν.rnDeriv volume q).toReal := by
  have : IsLocallyFiniteMeasure
      ((volume : Measure Space).withDensity fun q => ENNReal.ofReal (g q)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hg
  have hle : (volume : Measure Space).withDensity (fun q => ENNReal.ofReal (g q)) ≤ ν := by
    refine measure_le_of_integral_le fun f hf hfc hf0 => ?_
    rw [integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun q => ENNReal.ofReal_lt_top)]
    refine le_trans (le_of_eq ?_) (h f hf hfc hf0)
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    show (ENNReal.ofReal (g q)).toReal • f q = f q * g q
    rw [ENNReal.toReal_ofReal (hg0 q), smul_eq_mul, mul_comm]
  have hae : (fun q => ENNReal.ofReal (g q)) ≤ᵐ[volume] ν.rnDeriv volume := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hg.measurable.ennreal_ofReal
      fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac s, ← withDensity_apply _ hs]
    exact Measure.le_iff'.mp hle s
  filter_upwards [hae, Measure.rnDeriv_lt_top ν volume] with q hq hfin
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hq

/-! ### The coordinate planes -/

/-- A nonnegative number whose multiples by the natural numbers are bounded
is zero. -/
theorem eq_zero_of_mul_nat_le {x D : ℝ} (hx : 0 ≤ x) (h : ∀ K : ℕ, 1 ≤ K → x * K ≤ D) :
    x = 0 := by
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  obtain ⟨K, hK⟩ := exists_nat_gt (D / x)
  have h1 := h (K + 1) (Nat.le_add_left 1 K)
  have h2 : D < x * (K : ℝ) := (div_lt_iff₀' hpos).mp hK
  rw [Nat.cast_add, Nat.cast_one] at h1
  nlinarith

/-- **A coordinate plane is null.** If for every cube the integrals of the
tests `g ≤ 1` supported in the cube and in a slab `|q_j| ≤ ε_K`, times `K`,
are bounded uniformly in `K`, then the regular measure `ν` gives no mass to
the plane `q_j = 0`. -/
theorem measure_plane_eq_zero [ν.Regular] (j : Fin 3)
    (h : ∀ m : ℕ, ∃ D : ℝ, ∀ K : ℕ, 1 ≤ K → ∃ ε : ℝ, 0 < ε ∧
      ∀ g : Space → ℝ, Continuous g → (∀ q, g q ≤ 1) → SuppIn (2 * (m + 1) : ℕ) g →
        (∀ q, g q ≠ 0 → |q j| ≤ ε) → (∫ q, g q ∂ν) * K ≤ D) :
    ν {q : Space | q j = 0} = 0 := by
  have hcover : {q : Space | q j = 0} ⊆
      ⋃ m : ℕ, ({q : Space | q j = 0} ∩ Metric.closedBall 0 ((m : ℝ) + 1)) := by
    intro q hq
    obtain ⟨m, hm⟩ := exists_nat_gt ‖q‖
    exact Set.mem_iUnion.mpr ⟨m, hq, mem_closedBall_zero_iff.mpr (hm.le.trans (by linarith))⟩
  refine measure_mono_null hcover (measure_iUnion_null_iff.mpr fun m => ?_)
  obtain ⟨D, hD⟩ := h m
  have hρ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hKc : IsCompact ({q : Space | q j = 0} ∩ Metric.closedBall 0 ((m : ℝ) + 1)) :=
    (isCompact_closedBall _ _).inter_left (isClosed_eq (continuous_apply j) continuous_const)
  have hbound : ∀ K : ℕ, 1 ≤ K →
      ν.real ({q : Space | q j = 0} ∩ Metric.closedBall 0 ((m : ℝ) + 1)) * K ≤ D := by
    intro K hK
    obtain ⟨ε, hε, hg⟩ := hD K hK
    have hj : Continuous fun q : Space => q j := continuous_apply j
    have hψc : Continuous fun q : Space => max 0 (1 - |q j| / ε) :=
      continuous_const.max (continuous_const.sub (hj.abs.div_const ε))
    have hgc : Continuous fun q : Space => tent ((m : ℝ) + 1) q * max 0 (1 - |q j| / ε) :=
      (continuous_tent _).mul hψc
    have hψ1 : ∀ q : Space, max 0 (1 - |q j| / ε) ≤ 1 := fun q =>
      max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (q j)) hε.le])
    have hsupp := suppIn_tent_mul m fun q : Space => max 0 (1 - |q j| / ε)
    have h1 := hg (fun q => tent ((m : ℝ) + 1) q * max 0 (1 - |q j| / ε)) hgc
      (fun q => (mul_le_of_le_one_left (le_max_left _ _) (tent_le_one _ _)).trans (hψ1 q)) hsupp
      (fun q hq => by
        by_contra hcon
        have h2 : ε < |q j| := not_le.mp hcon
        have h3 : 1 ≤ |q j| / ε := (one_le_div hε).mpr h2.le
        exact hq (by
          show tent ((m : ℝ) + 1) q * max 0 (1 - |q j| / ε) = 0
          rw [max_eq_left (by linarith), mul_zero]))
    have h2 : ν.real ({q : Space | q j = 0} ∩ Metric.closedBall 0 ((m : ℝ) + 1)) ≤
        ∫ q, tent ((m : ℝ) + 1) q * max 0 (1 - |q j| / ε) ∂ν :=
      measureReal_le_integral hKc hgc hsupp.hasCompactSupport
        (fun q => mul_nonneg (tent_nonneg _ _) (le_max_left _ _)) fun q hq => by
          have hq0 : q j = 0 := hq.1
          rw [tent_eq_one hρ (mem_closedBall_zero_iff.mp hq.2), hq0, abs_zero, zero_div,
            sub_zero, max_eq_right zero_le_one, one_mul]
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg K)).trans h1
  have hzero := eq_zero_of_mul_nat_le measureReal_nonneg hbound
  exact (measureReal_eq_zero_iff hKc.measure_lt_top.ne).mp hzero

/-- **Absolute continuity from the planes and the bounds off them.** A
regular measure that gives no mass to the three coordinate planes, and that
away from them is bounded by multiples of Lebesgue measure, is absolutely
continuous. -/
theorem absolutelyContinuous_of_planes [ν.Regular]
    (hP : ∀ j : Fin 3, ν {q : Space | q j = 0} = 0)
    (hU : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) → (∀ x, f x ≠ 0 → ∀ i, δ ≤ |x i|) →
        ∫ x, f x ∂ν ≤ C * ∫ x, f x) :
    ν ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  have hcover : A ⊆ (⋃ j : Fin 3, {q : Space | q j = 0}) ∪ ⋃ m : ℕ,
      A ∩ ({x : Space | ∀ i, ((m : ℝ) + 1)⁻¹ < |x i|} ∩
        Metric.closedBall 0 ((m : ℝ) + 1)) := by
    intro x hx
    by_cases hx0 : ∃ j, x j = 0
    · obtain ⟨j, hj⟩ := hx0
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj⟩)
    · have hx0' : ∀ i, x i ≠ 0 := fun i hi => hx0 ⟨i, hi⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ + ∑ i, |x i|⁻¹)
      have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hsum0 : 0 ≤ ∑ i, |x i|⁻¹ :=
        Finset.sum_nonneg fun i _ => inv_nonneg.mpr (abs_nonneg _)
      refine Or.inr (Set.mem_iUnion.mpr ⟨m, hx, fun i => ?_,
        mem_closedBall_zero_iff.mpr (by linarith)⟩)
      have h1 : |x i|⁻¹ ≤ ∑ i, |x i|⁻¹ :=
        Finset.single_le_sum (f := fun i => |x i|⁻¹)
          (fun i _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ i)
      have h2 : |x i|⁻¹ < (m : ℝ) + 1 := by linarith [norm_nonneg x]
      exact (inv_lt_comm₀ hmpos (abs_pos.mpr (hx0' i))).mpr h2
  refine measure_mono_null hcover (measure_union_null (measure_iUnion_null_iff.mpr hP)
    (measure_iUnion_null_iff.mpr fun m => ?_))
  obtain ⟨C, hC, h⟩ := hU ((m : ℝ) + 1)⁻¹ (by positivity)
  have hV : IsOpen {x : Space | ∀ i, ((m : ℝ) + 1)⁻¹ < |x i|} := by
    have hset : {x : Space | ∀ i, ((m : ℝ) + 1)⁻¹ < |x i|} =
        ⋂ i : Fin 3, {x : Space | ((m : ℝ) + 1)⁻¹ < |x i|} :=
      Set.ext fun x => ⟨fun hx => Set.mem_iInter.mpr hx, fun hx => Set.mem_iInter.mp hx⟩
    rw [hset]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i))
  have hB : MeasurableSet (A ∩ ({x : Space | ∀ i, ((m : ℝ) + 1)⁻¹ < |x i|} ∩
      Metric.closedBall 0 ((m : ℝ) + 1))) :=
    hA.inter (hV.measurableSet.inter Metric.isClosed_closedBall.measurableSet)
  have hr : A ∩ ({x : Space | ∀ i, ((m : ℝ) + 1)⁻¹ < |x i|} ∩
      Metric.closedBall 0 ((m : ℝ) + 1)) ⊆ Metric.closedBall 0 ((m : ℝ) + 1) :=
    fun x hx => hx.2.2
  have h1 := measureReal_le_of_measurableSet hV hC
    (fun f hf hfc hf0 hfV => h f hf hfc hf0 fun x hx i => by
      by_contra hcon
      exact hx (hfV x fun hxV => hcon (hxV i).le)) hB (fun x hx => hx.2.1) hr
  have h0 : volume.real (A ∩ ({x : Space | ∀ i, ((m : ℝ) + 1)⁻¹ < |x i|} ∩
      Metric.closedBall 0 ((m : ℝ) + 1))) = 0 := by
    rw [measureReal_def, measure_mono_null Set.inter_subset_left hA0, ENNReal.toReal_zero]
  rw [h0, mul_zero] at h1
  have hfin : ν (A ∩ ({x : Space | ∀ i, ((m : ℝ) + 1)⁻¹ < |x i|} ∩
      Metric.closedBall 0 ((m : ℝ) + 1))) ≠ ∞ :=
    measure_ne_top_of_subset hr (isCompact_closedBall _ _).measure_lt_top.ne
  exact (measureReal_eq_zero_iff hfin).mp (le_antisymm h1 measureReal_nonneg)

/-! ### Integrability from the cut-off integrals -/

/-- **Integrability from the cut-off integrals.** If the integrals of
`tent_m · D` against `ν` are within `K / m²` of a number `V`, for a
continuous `D ≥ 0`, then `D` is integrable and its integral is `V`. -/
theorem integrable_and_integral_eq_of_tent [IsFiniteMeasureOnCompacts ν] {D : Space → ℝ}
    (hD : Continuous D) (hD0 : ∀ q, 0 ≤ D q) {V K : ℝ}
    (h : ∀ m : ℕ, 1 ≤ m → |V - ∫ q, tent m q * D q ∂ν| ≤ K / (m : ℝ) ^ 2) :
    Integrable D ν ∧ ∫ q, D q ∂ν = V := by
  have hcont : ∀ m : ℕ, Continuous fun q => tent (m : ℝ) q * D q := fun m =>
    (continuous_tent _).mul hD
  have hint : ∀ m : ℕ, 1 ≤ m → Integrable (fun q => tent (m : ℝ) q * D q) ν := fun m hm =>
    (hcont m).integrable_of_hasCompactSupport
      (suppIn_tent (by exact_mod_cast hm : (0 : ℝ) < m)).hasCompactSupport.mul_right
  have hcov : AECover ν atTop fun m : ℕ => Metric.closedBall (0 : Space) (m : ℝ) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have hDi : Integrable D ν := by
    refine hcov.integrable_of_integral_bounded_of_nonneg_ae (V + |K|)
      (fun m => hD.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Filter.Eventually.of_forall hD0) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : ∫ q in Metric.closedBall (0 : Space) (m : ℝ), D q ∂ν =
        ∫ q in Metric.closedBall (0 : Space) (m : ℝ), tent (m : ℝ) q * D q ∂ν :=
      setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun q hq => by
        show D q = tent (m : ℝ) q * D q
        rw [tent_eq_one hmr (mem_closedBall_zero_iff.mp hq), one_mul]
    have h2 : ∫ q in Metric.closedBall (0 : Space) (m : ℝ), tent (m : ℝ) q * D q ∂ν ≤
        ∫ q, tent (m : ℝ) q * D q ∂ν :=
      setIntegral_le_integral (hint m hm)
        (Filter.Eventually.of_forall fun q => mul_nonneg (tent_nonneg _ _) (hD0 q))
    have h3 := abs_le.mp (h m hm)
    have h4 : K / (m : ℝ) ^ 2 ≤ |K| := by
      have h5 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
      calc K / (m : ℝ) ^ 2 ≤ |K| / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (le_abs_self K) (by positivity)
        _ ≤ |K| := div_le_self (abs_nonneg K) h5
    rw [h1]
    linarith [h3.1]
  refine ⟨hDi, ?_⟩
  have hT1 : Tendsto (fun m : ℕ => ∫ q, tent (m : ℝ) q * D q ∂ν) atTop (𝓝 (∫ q, D q ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence D
      (fun m => (hcont m).aestronglyMeasurable) hDi
      (fun m => Filter.Eventually.of_forall fun q => ?_)
      (Filter.Eventually.of_forall fun q => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nonneg _ _), abs_of_nonneg (hD0 q)]
      exact mul_le_of_le_one_left (hD0 q) (tent_le_one _ _)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge ‖q‖
      filter_upwards [eventually_ge_atTop (N + 1)] with m hm
      have hm1 : 1 ≤ m := (Nat.le_add_left 1 N).trans hm
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
      have hqm : ‖q‖ ≤ m := hN.trans (by exact_mod_cast (Nat.le_succ N).trans hm)
      rw [tent_eq_one hmr hqm, one_mul]
  have hT2 : Tendsto (fun m : ℕ => ∫ q, tent (m : ℝ) q * D q ∂ν) atTop (𝓝 V) := by
    have hz : Tendsto (fun m : ℕ => K / (m : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have hlo : Tendsto (fun m : ℕ => V - K / (m : ℝ) ^ 2) atTop (𝓝 (V - 0)) :=
      tendsto_const_nhds.sub hz
    have hhi : Tendsto (fun m : ℕ => V + K / (m : ℝ) ^ 2) atTop (𝓝 (V + 0)) :=
      tendsto_const_nhds.add hz
    rw [sub_zero] at hlo
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      linarith [(abs_le.mp (h m hm)).2]
    · filter_upwards [eventually_ge_atTop 1] with m hm
      linarith [(abs_le.mp (h m hm)).1]
  exact tendsto_nhds_unique hT1 hT2

end HigherVoa.Ising
