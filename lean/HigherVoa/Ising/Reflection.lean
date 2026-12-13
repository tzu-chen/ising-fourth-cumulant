module

public import HigherVoa.Ising.SpecLimit
public import HigherVoa.Ising.Symmetry

/-!
# The spectral density is even in each coordinate

This file serves Section 11 of the manuscript, which uses that "sign changes
and permutations of the axes preserve `μ`".

Only the sign changes are needed here. The reflection of one coordinate of
`ℤ³` preserves the `ℓ¹` distance, so it preserves the pair function of the
free state (`G_map`) and maps each cube onto itself. The limiting covariance
of a test and of its reflection therefore agree
(`PairLimit.covForm_comp_reflS`). The transform of the reflected test is the
reflected transform, so the reflection of a spectral density of the limit is
again one, and so is the average of the two (`SpectralDensity.symm_step`).
Averaging over the three reflections in turn gives a spectral density with
`w(q) = w(r_i q)` for each `i` (`exists_symm_spectralDensity`). In particular
`w(−q) = w(q)`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

/-! ### Reflections of a coordinate -/

/-- The reflection of the `i`-th coordinate of `ℝ³`. -/
def reflS (i : Fin 3) (q : Space) : Space := fun j => if j = i then -q j else q j

/-- The reflection of the `i`-th coordinate of `ℤ³`. -/
def reflZ (i : Fin 3) (x : Site) : Site := fun j => if j = i then -x j else x j

theorem reflS_reflS (i : Fin 3) (q : Space) : reflS i (reflS i q) = q := by
  funext j
  simp only [reflS]
  split_ifs
  · exact neg_neg _
  · rfl

theorem reflZ_reflZ (i : Fin 3) (x : Site) : reflZ i (reflZ i x) = x := by
  funext j
  simp only [reflZ]
  split_ifs
  · exact neg_neg _
  · rfl

theorem reflS_comm (i j : Fin 3) (q : Space) : reflS i (reflS j q) = reflS j (reflS i q) := by
  funext l
  simp only [reflS]
  split_ifs <;> rfl

theorem neg_eq_reflS (q : Space) : -q = reflS 0 (reflS 1 (reflS 2 q)) := by
  funext j
  fin_cases j <;> simp [reflS]

theorem abs_reflS (i : Fin 3) (q : Space) (j : Fin 3) : |reflS i q j| = |q j| := by
  simp only [reflS]
  split_ifs
  · exact abs_neg _
  · rfl

theorem continuous_reflS (i : Fin 3) : Continuous (reflS i) :=
  continuous_pi fun j => by
    show Continuous fun q : Space => if j = i then -q j else q j
    split_ifs <;> fun_prop

theorem measurePreserving_reflS (i : Fin 3) :
    MeasurePreserving (reflS i) (volume : Measure Space) volume := by
  have h := volume_preserving_pi (α' := fun _ : Fin 3 => ℝ) (β' := fun _ : Fin 3 => ℝ)
    (f := fun j : Fin 3 => if j = i then (Neg.neg : ℝ → ℝ) else id) fun j => by
      split_ifs
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id volume
  have e : reflS i = fun (a : Space) (j : Fin 3) =>
      (if j = i then (Neg.neg : ℝ → ℝ) else id) (a j) := by
    funext a j
    simp only [reflS]
    split_ifs <;> rfl
  rw [e]
  exact h

/-- The reflection as a measurable equivalence. -/
def reflEquiv (i : Fin 3) : Space ≃ᵐ Space where
  toFun := reflS i
  invFun := reflS i
  left_inv := reflS_reflS i
  right_inv := reflS_reflS i
  measurable_toFun := (continuous_reflS i).measurable
  measurable_invFun := (continuous_reflS i).measurable

theorem measurableEmbedding_reflS (i : Fin 3) : MeasurableEmbedding (reflS i) :=
  (reflEquiv i).measurableEmbedding

theorem integral_comp_reflS (i : Fin 3) (g : Space → ℝ) : ∫ q, g (reflS i q) = ∫ q, g q :=
  (measurePreserving_reflS i).integral_comp (measurableEmbedding_reflS i) g

/-- A function that is odd under a reflection has integral zero. -/
theorem integral_eq_zero_of_reflS_odd (i : Fin 3) {g : Space → ℝ}
    (hg : ∀ q, g (reflS i q) = -g q) : ∫ q, g q = 0 := by
  have h := integral_comp_reflS i g
  simp only [hg] at h
  rw [integral_neg] at h
  linarith

theorem lipschitzWith_reflS (i : Fin 3) : LipschitzWith 1 (reflS i) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro j
    have e : dist (reflS i x j) (reflS i y j) = dist (x j) (y j) := by
      simp only [reflS]
      split_ifs
      · rw [dist_neg_neg]
      · rfl
    rw [e]
    exact dist_le_pi_dist x y j

theorem suppIn_comp_reflS {L : ℝ} {f : Space → ℝ} (h : SuppIn L f) (i : Fin 3) :
    SuppIn L fun x => f (reflS i x) := fun x hx j => by
  have h1 := h (reflS i x) hx j
  rwa [abs_reflS] at h1

theorem dotR_reflS (i : Fin 3) (q x : Space) : dotR (reflS i q) x = dotR q (reflS i x) :=
  Finset.sum_congr rfl fun j _ => by
    simp only [reflS]
    split_ifs <;> ring

theorem lorentz_reflS (i : Fin 3) (q : Space) : lorentz (reflS i q) = lorentz q :=
  Finset.prod_congr rfl fun j _ => by
    simp only [reflS]
    split_ifs
    · rw [neg_sq]
    · rfl

/-! ### Transforms of a reflected test -/

theorem cosT_comp_reflS (f : Space → ℝ) (i : Fin 3) (q : Space) :
    cosT (fun x => f (reflS i x)) q = cosT f (reflS i q) := by
  have h := integral_comp_reflS i fun y => f y * Real.cos (dotR q (reflS i y))
  simp only [reflS_reflS] at h
  show ∫ x, f (reflS i x) * Real.cos (dotR q x) = ∫ x, f x * Real.cos (dotR (reflS i q) x)
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show f y * Real.cos (dotR q (reflS i y)) = f y * Real.cos (dotR (reflS i q) y)
  rw [dotR_reflS]

theorem sinT_comp_reflS (f : Space → ℝ) (i : Fin 3) (q : Space) :
    sinT (fun x => f (reflS i x)) q = sinT f (reflS i q) := by
  have h := integral_comp_reflS i fun y => f y * Real.sin (dotR q (reflS i y))
  simp only [reflS_reflS] at h
  show ∫ x, f (reflS i x) * Real.sin (dotR q x) = ∫ x, f x * Real.sin (dotR (reflS i q) x)
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show f y * Real.sin (dotR q (reflS i y)) = f y * Real.sin (dotR (reflS i q) y)
  rw [dotR_reflS]

theorem specT_comp_reflS (f : Space → ℝ) (i : Fin 3) (q : Space) :
    specT (fun x => f (reflS i x)) q = specT f (reflS i q) := by
  rw [specT, specT, cosT_comp_reflS, sinT_comp_reflS]

/-! ### The lattice -/

/-- The reflection of a coordinate of `ℤ³` as a permutation. -/
def reflPerm (i : Fin 3) : Site ≃ Site := ⟨reflZ i, reflZ i, reflZ_reflZ i, reflZ_reflZ i⟩

theorem dist1_reflZ (i : Fin 3) (x y : Site) : dist1 (reflZ i x) (reflZ i y) = dist1 x y :=
  Finset.sum_congr rfl fun j _ => by
    simp only [reflZ]
    split_ifs
    · rw [neg_sub_neg, abs_sub_comm]
    · rfl

theorem reflZ_mem_box (i : Fin 3) {s : ℕ} {x : Site} : reflZ i x ∈ box s ↔ x ∈ box s := by
  have e : ∀ j, |reflZ i x j| = |x j| := fun j => by
    simp only [reflZ]
    split_ifs
    · exact abs_neg _
    · rfl
  simp only [mem_box, e]

theorem sum_reflZ_box (i : Fin 3) (s : ℕ) (F : Site → ℝ) :
    ∑ a ∈ box s, F (reflZ i a) = ∑ a ∈ box s, F a :=
  Finset.sum_equiv (reflPerm i) (fun _ => (reflZ_mem_box i).symm) fun _ _ => rfl

theorem sitePoint_reflZ (R : ℝ) (i : Fin 3) (a : Site) :
    sitePoint R (reflZ i a) = reflS i (sitePoint R a) := by
  funext j
  simp only [sitePoint, reflZ, reflS]
  split_ifs
  · push_cast
    ring
  · rfl

/-! ### The limiting covariance -/

section Limit

variable {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}

/-- **The limiting covariance is invariant under a reflection.** -/
theorem PairLimit.covForm_comp_reflS (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) (i : Fin 3) {f : Space → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    covForm α k (fun x => f (reflS i x)) (fun x => f (reflS i x)) = covForm α k f f := by
  obtain ⟨L, hL⟩ := exists_suppIn hfc
  have hL' := suppIn_comp_reflS hL i
  have hfr : Continuous fun x => f (reflS i x) := hf.comp (continuous_reflS i)
  have h1 := hμ.tendsto_cross hβ hR hfr hfr hL' hL'
  have h2 := hμ.tendsto_cross hβ hR hf hf hL hL
  refine tendsto_nhds_unique h1 ?_
  have hsum : ∀ n, (∑ a ∈ box (L * R n), ∑ z ∈ box (L * R n),
      scaled (fun x => f (reflS i x)) (R n) a * scaled (fun x => f (reflS i x)) (R n) z *
        G β a z) = ∑ a ∈ box (L * R n), ∑ z ∈ box (L * R n),
          scaled f (R n) a * scaled f (R n) z * G β a z := by
    intro n
    have hs : ∀ a : Site, scaled (fun x => f (reflS i x)) (R n) a =
        scaled f (R n) (reflZ i a) := fun a => by
      rw [scaled_eq, scaled_eq, sitePoint_reflZ]
    have hG : ∀ a z : Site, G β a z = G β (reflZ i a) (reflZ i z) := fun a z =>
      (G_map β (reflPerm i) (dist1_reflZ i) a z).symm
    calc (∑ a ∈ box (L * R n), ∑ z ∈ box (L * R n),
          scaled (fun x => f (reflS i x)) (R n) a * scaled (fun x => f (reflS i x)) (R n) z *
            G β a z)
        = ∑ a ∈ box (L * R n), ∑ z ∈ box (L * R n),
            scaled f (R n) (reflZ i a) * scaled f (R n) (reflZ i z) *
              G β (reflZ i a) (reflZ i z) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by
            rw [hs, hs, ← hG]
      _ = ∑ a ∈ box (L * R n), ∑ z ∈ box (L * R n),
            scaled f (R n) (reflZ i a) * scaled f (R n) z * G β (reflZ i a) z :=
          Finset.sum_congr rfl fun a _ => sum_reflZ_box i _ fun z =>
            scaled f (R n) (reflZ i a) * scaled f (R n) z * G β (reflZ i a) z
      _ = ∑ a ∈ box (L * R n), ∑ z ∈ box (L * R n),
            scaled f (R n) a * scaled f (R n) z * G β a z :=
          sum_reflZ_box i _ fun a =>
            ∑ z ∈ box (L * R n), scaled f (R n) a * scaled f (R n) z * G β a z
  simp_rw [hsum]
  exact h2

/-! ### Symmetrization of the spectral density -/

/-- The average of `w` and its reflection in the `i`-th coordinate. -/
def symStep (i : Fin 3) (w : Space → ℝ) : Space → ℝ := fun q => (w q + w (reflS i q)) / 2

theorem symStep_reflS (i : Fin 3) (w : Space → ℝ) (q : Space) :
    symStep i w (reflS i q) = symStep i w q := by
  simp only [symStep, reflS_reflS]
  ring

theorem symStep_keep (i j : Fin 3) {w : Space → ℝ} (h : ∀ q, w (reflS j q) = w q) (q : Space) :
    symStep i w (reflS j q) = symStep i w q := by
  simp only [symStep]
  rw [reflS_comm i j q, h, h]

/-- The average of a spectral density of the limit and its reflection is a
spectral density of the limit. -/
theorem SpectralDensity.symm_step {w : Space → ℝ} (hw : SpectralDensity α k w)
    (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop) (i : Fin 3) :
    SpectralDensity α k (symStep i w) := by
  have hmp := measurePreserving_reflS i
  have hme := measurableEmbedding_reflS i
  have hwr : Measurable fun q => w (reflS i q) :=
    hw.measurable.comp (continuous_reflS i).measurable
  -- the reflected weight against the transform of a test
  have key : ∀ (f : Space → ℝ) (Kf : NNReal), LipschitzWith Kf f → HasCompactSupport f →
      Integrable (fun q => w (reflS i q) * specT f q) ∧
        ∫ q, w (reflS i q) * specT f q = ∫ q, w q * specT f q := by
    intro f Kf hfl hfc
    obtain ⟨L, hL⟩ := exists_suppIn hfc
    have hfl' : LipschitzWith (Kf * 1) fun x => f (reflS i x) :=
      hfl.comp (lipschitzWith_reflS i)
    have hfc' : HasCompactSupport fun x => f (reflS i x) :=
      (suppIn_comp_reflS hL i).hasCompactSupport
    have e : ∀ q, w (reflS i q) * specT f q =
        (fun p => w p * specT (fun x => f (reflS i x)) p) (reflS i q) := fun q => by
      show w (reflS i q) * specT f q =
        w (reflS i q) * specT (fun x => f (reflS i x)) (reflS i q)
      rw [specT_comp_reflS, reflS_reflS]
    have hI := hw.integrable _ _ hfl' hfc'
    have hI' : Integrable fun q => w (reflS i q) * specT f q :=
      ((hmp.integrable_comp_emb hme).mpr hI).congr (Eventually.of_forall fun q => (e q).symm)
    refine ⟨hI', ?_⟩
    have h1 : ∫ q, w (reflS i q) * specT f q =
        ∫ p, w p * specT (fun x => f (reflS i x)) p := by
      rw [← hmp.integral_comp hme fun p => w p * specT (fun x => f (reflS i x)) p]
      exact integral_congr_ae (Eventually.of_forall e)
    have h2 := hw.form _ _ hfl' hfc'
    have h3 := hw.form _ _ hfl hfc
    rw [hμ.covForm_comp_reflS hβ hR i hfl.continuous hfc, h3] at h2
    have hpos : (0 : ℝ) < ((2 * Real.pi) ^ 3)⁻¹ := by positivity
    rw [h1]
    exact (mul_left_cancel₀ hpos.ne' h2).symm
  refine ⟨(hw.measurable.add hwr).div_const 2, fun q => ?_, fun x => ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (add_nonneg (hw.nonneg _) (hw.nonneg _)) zero_le_two
  · obtain ⟨U, hU, hUi⟩ := hw.locallyIntegrable x
    obtain ⟨V, hV, hVi⟩ := hw.locallyIntegrable (reflS i x)
    have hV' : reflS i ⁻¹' V ∈ 𝓝 x := (continuous_reflS i).continuousAt hV
    have h2 : IntegrableOn (fun q => w (reflS i q)) (reflS i ⁻¹' V) :=
      (hmp.integrableOn_comp_preimage hme).mpr hVi
    exact ⟨U ∩ reflS i ⁻¹' V, inter_mem hU hV',
      ((hUi.mono_set Set.inter_subset_left).add (h2.mono_set Set.inter_subset_right)).div_const 2⟩
  · obtain ⟨c, hc, hae⟩ := hw.lower
    refine ⟨c, hc, ?_⟩
    filter_upwards [hae, hmp.quasiMeasurePreserving.ae hae] with q h1 h2
    rw [lorentz_reflS] at h2
    show c * lorentz q ≤ (w q + w (reflS i q)) / 2
    linarith
  · intro f Kf hfl hfc
    have e : (fun q => symStep i w q * specT f q) =
        fun q => (w q * specT f q + w (reflS i q) * specT f q) / 2 := by
      funext q
      simp only [symStep]
      ring
    rw [e]
    exact ((hw.integrable f Kf hfl hfc).add (key f Kf hfl hfc).1).div_const 2
  · intro f Kf hfl hfc
    have e : (fun q => symStep i w q * specT f q) =
        fun q => (w q * specT f q + w (reflS i q) * specT f q) / 2 := by
      funext q
      simp only [symStep]
      ring
    rw [e, integral_div, integral_add (hw.integrable f Kf hfl hfc) (key f Kf hfl hfc).1,
      (key f Kf hfl hfc).2, hw.form f Kf hfl hfc]
    ring

/-- **A spectral density that is even in each coordinate.** Under the three
inputs, the limit `α δ₀ + k(x) dx` of the measures `μ_R` along any radii has
a spectral density invariant under the three coordinate reflections. -/
theorem exists_symm_spectralDensity (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β)
    (hμ : PairLimit β R α k) (hR : Tendsto R atTop atTop) :
    ∃ w : Space → ℝ, SpectralDensity α k w ∧ ∀ (i : Fin 3) (q : Space), w (reflS i q) = w q := by
  obtain ⟨w, hw⟩ := exists_spectralDensity hcrit hS hT hSl hμ hR
  have hβ := hcrit.nonneg
  have h0 := hw.symm_step hμ hβ hR 0
  have h1 := h0.symm_step hμ hβ hR 1
  have h2 := h1.symm_step hμ hβ hR 2
  refine ⟨_, h2, fun i q => ?_⟩
  have s0 : ∀ q, symStep 0 w (reflS 0 q) = symStep 0 w q := symStep_reflS 0 w
  have s1 : ∀ q, symStep 1 (symStep 0 w) (reflS 1 q) = symStep 1 (symStep 0 w) q :=
    symStep_reflS 1 _
  have s10 : ∀ q, symStep 1 (symStep 0 w) (reflS 0 q) = symStep 1 (symStep 0 w) q :=
    symStep_keep 1 0 s0
  fin_cases i
  · exact symStep_keep 2 0 s10 q
  · exact symStep_keep 2 1 s1 q
  · exact symStep_reflS 2 _ q

end Limit

end HigherVoa.Ising
