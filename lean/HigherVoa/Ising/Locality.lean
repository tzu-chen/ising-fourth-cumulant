module

public import HigherVoa.Ising.SpectralSpace
public import HigherVoa.Ising.SeparatorLimit

/-!
# The inverse of the limiting covariance is local

This file formalizes the first half of Section 11 of the manuscript: the
decomposition `H = H₋ ⊕ H₀ ⊕ H₊` of the covariance Hilbert space across a
shell, and its consequence (inverse),

`∫ b̂(q) d̂(q) / w(q) dq = 0`

for `b` supported strictly inside a cube and `d` strictly outside it.

The cube is `[-ρ, ρ]³`. The range `H₀` of `Π_h` is the closure of the images
of the predictors of width `h` (`SpectralDensity.shellSpace`), and the
residual of exact prediction is the square distance to it
(`SpectralDensity.contResid_eq`), so that additivity of the residuals
(`PairLimit.contResid_add`, Corollary 10.2) is orthogonality of the
residual vectors.

A smooth test `f` near the representative `v_b` is split by two cutoffs into
an inner part, a part in the shell and an outer part. The inner and outer
parts are differences of smooth functions with values in `[0, 1]`
(`piece`), to which Corollary 10.2 applies at a width `h` outside countably
many exceptions (`PairLimit.exists_width`). The Hilbert space step is
`abs_inner_le_of_split`.

## Main statements

* `SpectralDensity.contResid_eq`: the residual of exact prediction is
  `(2π)⁻³ ‖(I − Π_h) f̂‖²`.
* `abs_inner_le_of_split`: the splitting lemma in a Hilbert space.
* `SpectralDensity.integral_mul_inv_eq_zero`: **(inverse)** for a pair
  supported in the cube of radius `ρ / 2` and a pair that vanishes on the
  cube of radius `2ρ`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal ContDiff RealInnerProductSpace

namespace HigherVoa.Ising

/-! ### Residuals of a projection -/

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (K : Submodule ℝ E) [K.HasOrthogonalProjection]

/-- The residual `(I − Π) v` of the orthogonal projection onto `K`. -/
def projResid (v : E) : E := v - K.starProjection v

theorem projResid_add (u v : E) : projResid K (u + v) = projResid K u + projResid K v := by
  simp only [projResid, map_add]
  abel

theorem projResid_sub (u v : E) : projResid K (u - v) = projResid K u - projResid K v := by
  simp only [projResid, map_sub]
  abel

theorem projResid_smul (c : ℝ) (v : E) : projResid K (c • v) = c • projResid K v := by
  simp only [projResid, map_smul, smul_sub]

variable {K}

theorem projResid_eq_zero {v : E} (hv : v ∈ K) : projResid K v = 0 := by
  rw [projResid, Submodule.starProjection_eq_self_iff.mpr hv, sub_self]

theorem projResid_eq_self {v : E} (hv : v ∈ Kᗮ) : projResid K v = v := by
  rw [projResid, (K.starProjection_apply_eq_zero_iff).mpr hv, sub_zero]

theorem inner_projResid_right {u : E} (hu : u ∈ Kᗮ) (v : E) : ⟪u, projResid K v⟫ = ⟪u, v⟫ := by
  rw [projResid, inner_sub_right,
    Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem v) hu, sub_zero]

theorem norm_projResid_le_norm_sub (v : E) {p : E} (hp : p ∈ K) : ‖projResid K v‖ ≤ ‖v - p‖ := by
  have hmem : K.starProjection v - p ∈ K := K.sub_mem (K.starProjection_apply_mem v) hp
  have horth : ⟪projResid K v, K.starProjection v - p⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hmem (K.sub_starProjection_mem_orthogonal v)
  have e : v - p = projResid K v + (K.starProjection v - p) := by
    rw [projResid]
    abel
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [e, norm_add_sq_real, horth]
  nlinarith [sq_nonneg ‖K.starProjection v - p‖]

theorem norm_projResid_le (v : E) : ‖projResid K v‖ ≤ ‖v‖ := by
  have h := norm_projResid_le_norm_sub v K.zero_mem
  rwa [sub_zero] at h

/-- Additivity of the square norms of the residuals is orthogonality. -/
theorem inner_projResid_eq_zero_of_norm_sq_add {x y : E}
    (h : ‖projResid K (x + y)‖ ^ 2 = ‖projResid K x‖ ^ 2 + ‖projResid K y‖ ^ 2) :
    ⟪projResid K x, projResid K y⟫ = 0 := by
  rw [projResid_add, norm_add_sq_real] at h
  linarith

/-- **The splitting lemma.** Let `v_b` and `v_d` be orthogonal to `K`. Let
`x₋ + x₀ + x₊` be a vector with `x₀ ∈ K`, with orthogonal residuals of `x₋`
and `x₊`, with `v_b ⊥ x₊` and `v_d ⊥ x₋`. Then
`|⟪v_b, v_d⟫| ≤ ‖x₋ + x₀ + x₊ − v_b‖ ‖v_d‖`. -/
theorem abs_inner_le_of_split {vb vd xm x0 xp : E} (hb : vb ∈ Kᗮ) (hd : vd ∈ Kᗮ)
    (h0 : x0 ∈ K) (horth : ⟪projResid K xm, projResid K xp⟫ = 0) (hbp : ⟪vb, xp⟫ = 0)
    (hdm : ⟪vd, xm⟫ = 0) : |⟪vb, vd⟫| ≤ ‖xm + x0 + xp - vb‖ * ‖vd‖ := by
  have hA : projResid K (xm + x0 + xp - vb) = projResid K xm + projResid K xp - vb := by
    rw [projResid_sub, projResid_add, projResid_add, projResid_eq_zero h0, projResid_eq_self hb,
      add_zero]
  have h1 : ‖projResid K xm + projResid K xp - vb‖ ≤ ‖xm + x0 + xp - vb‖ := by
    rw [← hA]
    exact norm_projResid_le _
  have hBv : ⟪vb, projResid K xp⟫ = 0 := by rw [inner_projResid_right hb, hbp]
  have h2 : ‖projResid K xm - vb‖ ≤ ‖projResid K xm + projResid K xp - vb‖ := by
    have e : projResid K xm + projResid K xp - vb = (projResid K xm - vb) + projResid K xp := by
      abel
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [e, norm_add_sq_real, inner_sub_left, horth, hBv]
    nlinarith [sq_nonneg ‖projResid K xp‖]
  have hAd : ⟪projResid K xm, vd⟫ = 0 := by
    rw [real_inner_comm, inner_projResid_right hd, hdm]
  have e : ⟪vb, vd⟫ = ⟪vb - projResid K xm, vd⟫ := by rw [inner_sub_left, hAd, sub_zero]
  rw [e]
  calc |⟪vb - projResid K xm, vd⟫| ≤ ‖vb - projResid K xm‖ * ‖vd‖ := abs_real_inner_le_norm _ _
    _ = ‖projResid K xm - vb‖ * ‖vd‖ := by rw [norm_sub_rev]
    _ ≤ ‖xm + x0 + xp - vb‖ * ‖vd‖ :=
        mul_le_mul_of_nonneg_right (h2.trans h1) (norm_nonneg _)

end Hilbert

/-! ### The predictors in the frequency space -/

theorem IsPredictor.isTest {a b : Space} {h : ℝ} {p : Space → ℝ} (hp : IsPredictor a b h p) :
    IsTest p := isTest_of_contDiff hp.1 hp.2.1

theorem IsPredictor.add {a b : Space} {h : ℝ} {p q : Space → ℝ} (hp : IsPredictor a b h p)
    (hq : IsPredictor a b h q) : IsPredictor a b h fun x => p x + q x :=
  ⟨hp.1.add hq.1, hp.2.1.add hq.2.1,
    (closure_mono (Function.support_add p q)).trans (by
      rw [closure_union]
      exact Set.union_subset hp.2.2 hq.2.2)⟩

theorem IsPredictor.const_mul {a b : Space} {h : ℝ} {p : Space → ℝ} (c : ℝ)
    (hp : IsPredictor a b h p) : IsPredictor a b h fun x => c * p x :=
  ⟨contDiff_const.mul hp.1, hp.2.1.mono fun _ hx => right_ne_zero_of_mul hx,
    tsupport_mul_subset_right.trans hp.2.2⟩

namespace SpectralDensity

variable {α : ℝ} {k w : Space → ℝ} {β : ℝ} {R : ℕ → ℕ}

/-- The images of the predictors of width `h`. -/
def predSub (hw : SpectralDensity α k w) (a b : Space) (h : ℝ) : Submodule ℝ Hfreq where
  carrier := {v | ∃ p : Space → ℝ, IsPredictor a b h p ∧ emb w p = v}
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨fun x => p x + q x, hp.add hq, hw.emb_add hp.isTest hq.isTest⟩
  zero_mem' := ⟨fun _ => 0, isPredictor_zero a b h, hw.emb_zero⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    exact ⟨fun x => c * p x, hp.const_mul c, hw.emb_const_mul c hp.isTest⟩

/-- The closure of the images of the predictors: the range of `Π_h`. -/
abbrev shellSpace (hw : SpectralDensity α k w) (a b : Space) (h : ℝ) : Submodule ℝ Hfreq :=
  (hw.predSub a b h).topologicalClosure

theorem emb_mem_shellSpace (hw : SpectralDensity α k w) {a b : Space} {h : ℝ} {p : Space → ℝ}
    (hp : IsPredictor a b h p) : emb w p ∈ hw.shellSpace a b h :=
  Submodule.le_topologicalClosure _ ⟨p, hp, rfl⟩

/-- A vector orthogonal to the images of the predictors is orthogonal to
the range of `Π_h`. -/
theorem mem_shellSpace_orthogonal (hw : SpectralDensity α k w) {a b : Space} {h : ℝ}
    {v : Hfreq} (hv : ∀ p : Space → ℝ, IsPredictor a b h p → ⟪v, emb w p⟫ = 0) :
    v ∈ (hw.shellSpace a b h)ᗮ := by
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  rintro _ ⟨p, hp, rfl⟩
  exact hv p hp

/-- **The residual of exact prediction is the square distance to the range
of `Π_h`**: `contResid h f = (2π)⁻³ ‖(I − Π_h) f̂‖²`. -/
theorem contResid_eq (hw : SpectralDensity α k w) (hsym : ∀ q, w (-q) = w q)
    (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop) (a b : Space) (h : ℝ)
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    (2 * Real.pi) ^ 3 * contResid α k a b h f =
      ‖projResid (hw.shellSpace a b h) (emb w f)‖ ^ 2 := by
  have hπ : (0 : ℝ) < (2 * Real.pi) ^ 3 := by positivity
  have hft : IsTest f := isTest_of_contDiff hf hfc
  have hdist : ∀ p : Space → ℝ, IsPredictor a b h p →
      (2 * Real.pi) ^ 3 * covForm α k (fun x => f x - p x) (fun x => f x - p x) =
        ‖emb w f - emb w p‖ ^ 2 := fun p hp => hw.covForm_sub hsym hft hp.isTest
  refine le_antisymm ?_ ?_
  · have key : ∀ ε : ℝ, 0 < ε → (2 * Real.pi) ^ 3 * contResid α k a b h f ≤
        (‖projResid (hw.shellSpace a b h) (emb w f)‖ + ε) ^ 2 := by
      intro ε hε
      have hcl : (hw.shellSpace a b h).starProjection (emb w f) ∈
          closure (hw.predSub a b h : Set Hfreq) :=
        (hw.shellSpace a b h).starProjection_apply_mem (emb w f)
      obtain ⟨_, ⟨p, hp, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hcl ε hε
      have h1 := hμ.contResid_le hβ hR hf.continuous hfc hp
      have h2 : ‖emb w f - emb w p‖ ≤ ‖projResid (hw.shellSpace a b h) (emb w f)‖ + ε := by
        have e : emb w f - emb w p = projResid (hw.shellSpace a b h) (emb w f) +
            ((hw.shellSpace a b h).starProjection (emb w f) - emb w p) := by
          rw [projResid]
          abel
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [← dist_eq_norm]
        exact hd.le
      calc (2 * Real.pi) ^ 3 * contResid α k a b h f
          ≤ (2 * Real.pi) ^ 3 * covForm α k (fun x => f x - p x) (fun x => f x - p x) :=
            mul_le_mul_of_nonneg_left h1 hπ.le
        _ = ‖emb w f - emb w p‖ ^ 2 := hdist p hp
        _ ≤ (‖projResid (hw.shellSpace a b h) (emb w f)‖ + ε) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hlim : Tendsto (fun ε : ℝ => (‖projResid (hw.shellSpace a b h) (emb w f)‖ + ε) ^ 2)
        (𝓝[>] 0) (𝓝 ((‖projResid (hw.shellSpace a b h) (emb w f)‖ + 0) ^ 2)) :=
      (((continuous_const.add continuous_id).pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [add_zero] at hlim
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  · have : Nonempty {p : Space → ℝ // IsPredictor a b h p} := ⟨⟨_, isPredictor_zero a b h⟩⟩
    rw [← div_le_iff₀' hπ]
    refine le_ciInf fun p => ?_
    rw [div_le_iff₀' hπ, hdist p.1 p.2]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_projResid_le_norm_sub _ (hw.emb_mem_shellSpace p.2)) 2

/-- **Corollary 10.2 as orthogonality**: additivity of the residuals of two
smooth tests is orthogonality of their residual vectors. -/
theorem inner_projResid_eq_zero_of_add (hw : SpectralDensity α k w) (hsym : ∀ q, w (-q) = w q)
    (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop) {a b : Space} {h : ℝ}
    {f g : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hadd : contResid α k a b h (fun x => f x + g x) =
      contResid α k a b h f + contResid α k a b h g) :
    ⟪projResid (hw.shellSpace a b h) (emb w f), projResid (hw.shellSpace a b h) (emb w g)⟫ = 0 := by
  refine inner_projResid_eq_zero_of_norm_sq_add ?_
  rw [← hw.emb_add (isTest_of_contDiff hf hfc) (isTest_of_contDiff hg hgc),
    ← hw.contResid_eq hsym hμ hβ hR a b h (hf.add hg) (hfc.add hgc),
    ← hw.contResid_eq hsym hμ hβ hR a b h hf hfc,
    ← hw.contResid_eq hsym hμ hβ hR a b h hg hgc, hadd]
  ring

end SpectralDensity

/-! ### The cube of radius `ρ` and its shell -/

theorem mem_shellSet_cube {ρ h : ℝ} {x : Space} (h1 : ρ - h < ‖x‖) (h2 : ‖x‖ < ρ + h) :
    x ∈ shellSet (fun _ => -ρ) (fun _ => ρ) h := by
  refine ⟨fun k => ?_, fun hin => ?_⟩
  · have hk := norm_le_pi_norm x k
    rw [Real.norm_eq_abs] at hk
    have h3 := abs_le.mp hk
    show -ρ - h < x k ∧ x k < ρ + h
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · have hin' : ∀ k, -ρ + h ≤ x k ∧ x k ≤ ρ - h := hin
    have hnn : 0 ≤ ρ - h := by linarith [(hin' 0).1, (hin' 0).2]
    have h0 : ‖x‖ ≤ ρ - h := (pi_norm_le_iff_of_nonneg hnn).mpr fun k => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hin' k).1], (hin' k).2⟩
    linarith

theorem norm_of_mem_shellSet_cube {ρ h : ℝ} {x : Space}
    (hx : x ∈ shellSet (fun _ => -ρ) (fun _ => ρ) h) : ρ - h < ‖x‖ ∧ ‖x‖ < ρ + h := by
  obtain ⟨h1, h2⟩ := hx
  have h1' : ∀ k, -ρ - h < x k ∧ x k < ρ + h := h1
  have hpos : 0 < ρ + h := by linarith [(h1' 0).1, (h1' 0).2]
  refine ⟨?_, (pi_norm_lt_iff hpos).mpr fun k => ?_⟩
  · by_contra hle
    have hle' : ‖x‖ ≤ ρ - h := not_lt.mp hle
    refine h2 fun k => ?_
    have hk := (norm_le_pi_norm x k).trans hle'
    rw [Real.norm_eq_abs] at hk
    have h3 := abs_le.mp hk
    show -ρ + h ≤ x k ∧ x k ≤ ρ - h
    exact ⟨by linarith [h3.1], h3.2⟩
  · rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [(h1' k).1], (h1' k).2⟩

/-- A smooth cutoff: `1` on the cube of radius `r`, `0` off the open cube of
radius `r'`. -/
theorem exists_cutoff {r r' : ℝ} (hr : 0 < r) (hrr : r < r') :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x, ‖x‖ ≤ r → χ x = 1) ∧ ∀ x, r' ≤ ‖x‖ → χ x = 0 := by
  obtain ⟨θ, hθ1, hθ2⟩ : ∃ θ : ContDiffBump (0 : Space), θ.rIn = r ∧ θ.rOut = r' :=
    ⟨⟨r, r', hr, hrr⟩, rfl, rfl⟩
  refine ⟨θ, θ.contDiff, fun x => θ.nonneg, fun x => θ.le_one, fun x hx => ?_, fun x hx => ?_⟩
  · exact θ.one_of_mem_closedBall (by rwa [mem_closedBall_zero_iff, hθ1])
  · exact θ.zero_of_le_dist (by rwa [dist_zero_right, hθ2])

/-! ### Tests with values in `[0, 1]` -/

/-- A smooth function with values in `[0, 1]` that vanishes outside the
cube of radius `L`. -/
structure UnitTest (L : ℝ) (u : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  nonneg : ∀ x, 0 ≤ u x
  le_one : ∀ x, u x ≤ 1
  supp : SuppIn L u

/-- A smooth test of compact support is, up to a positive factor, the
difference of two smooth functions with values in a bounded interval: there
are `M > 0` and a cutoff `Θ` with `0 ≤ f + M Θ ≤ 2M`. -/
theorem exists_unit_split {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ (M : ℝ) (L : ℕ) (Θ : Space → ℝ), 0 < M ∧ SuppIn L f ∧ UnitTest L Θ ∧
      ∀ x, 0 ≤ f x + M * Θ x ∧ f x + M * Θ x ≤ 2 * M := by
  obtain ⟨L₀, hL₀⟩ := exists_suppIn hfc
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘone, hΘzero⟩ :=
    exists_cutoff (r := (L₀ : ℝ) + 1) (r' := (L₀ : ℝ) + 2) (by positivity) (by linarith)
  have hM : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcast : ((L₀ + 2 : ℕ) : ℝ) = (L₀ : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_ofNat]
  refine ⟨max C 1, L₀ + 2, Θ, hM, hL₀.mono (by rw [hcast]; linarith),
    ⟨hΘ, hΘ0, hΘ1, fun x hx k => ?_⟩, fun x => ?_⟩
  · rw [hcast]
    by_contra hk
    refine hx (hΘzero x ?_)
    have h2 := norm_le_pi_norm x k
    rw [Real.norm_eq_abs] at h2
    linarith [not_le.mp hk]
  · by_cases hx : f x = 0
    · rw [hx, zero_add]
      exact ⟨mul_nonneg hM.le (hΘ0 x),
        by nlinarith [mul_nonneg hM.le (sub_nonneg.mpr (hΘ1 x))]⟩
    · have hθ : Θ x = 1 := hΘone x ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by
        rw [Real.norm_eq_abs]
        exact (hL₀ x hx k).trans (by linarith))
      have hfx : |f x| ≤ max C 1 := by
        have h3 := hC x
        rw [Real.norm_eq_abs] at h3
        exact h3.trans (le_max_left _ _)
      rw [hθ, mul_one]
      have h3 := abs_le.mp hfx
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The two pieces of a product `f χ`: `f χ = 2M (piece true − piece false)`,
and both pieces have values in `[0, 1]` when `0 ≤ f + M Θ ≤ 2M` and
`0 ≤ χ ≤ 1`. -/
def piece (c : Bool) (f Θ χ : Space → ℝ) (M : ℝ) (x : Space) : ℝ :=
  (cond c (f x) 0 + M * Θ x) * χ x / (2 * M)

theorem piece_eq_zero {c : Bool} {f Θ χ : Space → ℝ} {M : ℝ} {x : Space} (h : χ x = 0) :
    piece c f Θ χ M x = 0 := by
  rw [piece, h, mul_zero, zero_div]

theorem mul_eq_piece_sub {M : ℝ} (hM : M ≠ 0) (f Θ χ : Space → ℝ) (x : Space) :
    f x * χ x = 2 * M * (piece true f Θ χ M x - piece false f Θ χ M x) := by
  simp only [piece, Bool.cond_true, Bool.cond_false]
  field_simp
  ring

theorem unitTest_piece {L M : ℝ} {f Θ χ : Space → ℝ} (hM : 0 < M) (hf : ContDiff ℝ ∞ f)
    (hfL : SuppIn L f) (hΘ : UnitTest L Θ)
    (hfΘ : ∀ x, 0 ≤ f x + M * Θ x ∧ f x + M * Θ x ≤ 2 * M) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (c : Bool) : UnitTest L (piece c f Θ χ M) := by
  have hg : ContDiff ℝ ∞ fun x => cond c (f x) 0 := by
    cases c
    · exact contDiff_const
    · exact hf
  have hgb : ∀ x, 0 ≤ cond c (f x) 0 + M * Θ x ∧ cond c (f x) 0 + M * Θ x ≤ 2 * M := by
    intro x
    cases c
    · rw [Bool.cond_false, zero_add]
      exact ⟨mul_nonneg hM.le (hΘ.nonneg x),
        by nlinarith [mul_nonneg hM.le (sub_nonneg.mpr (hΘ.le_one x))]⟩
    · exact hfΘ x
  have hgs : ∀ x, cond c (f x) 0 ≠ 0 → f x ≠ 0 := by
    intro x hx
    cases c
    · exact absurd rfl hx
    · exact hx
  refine ⟨((hg.add (contDiff_const.mul hΘ.smooth)).mul hχ).div_const _, fun x => ?_,
    fun x => ?_, fun x hx => ?_⟩
  · exact div_nonneg (mul_nonneg (hgb x).1 (hχ0 x)) (by positivity)
  · show (cond c (f x) 0 + M * Θ x) * χ x / (2 * M) ≤ 1
    rw [div_le_one (by positivity)]
    calc (cond c (f x) 0 + M * Θ x) * χ x ≤ 2 * M * 1 :=
          mul_le_mul (hgb x).2 (hχ1 x) (hχ0 x) (by positivity)
      _ = 2 * M := mul_one _
  · by_cases h1 : Θ x = 0
    · by_cases h0 : cond c (f x) 0 = 0
      · exfalso
        apply hx
        show (cond c (f x) 0 + M * Θ x) * χ x / (2 * M) = 0
        rw [h0, h1, mul_zero, add_zero, zero_mul, zero_div]
      · exact hfL x (hgs x h0)
    · exact hΘ.supp x h1

/-! ### A width at which Corollary 10.2 holds for countably many pairs -/

section Width

variable {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k w : Space → ℝ}

/-- **A common width.** For countably many pairs of smooth tests with
values in `[0, 1]`, the first of each pair supported in the cube of radius
`ρ` and the second vanishing on it, there is a width `h ∈ (ρ/16, ρ/2)` at
which the residuals of every pair add up. -/
theorem PairLimit.exists_width (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) (hSl : SlidingBound β)
    (hR : Tendsto R atTop atTop) (hP : ProjectLimit β R α k) (hB : BlockSmallAlong β R)
    {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} [Countable ι] {F G : ι → Space → ℝ} {L : ι → ℕ}
    (hF : ∀ i, UnitTest (L i) (F i)) (hG : ∀ i, UnitTest (L i) (G i))
    (hFQ : ∀ i x, F i x ≠ 0 → ‖x‖ ≤ ρ) (hGQ : ∀ i x, ‖x‖ ≤ ρ → G i x = 0) :
    ∃ h : ℝ, ρ / 16 < h ∧ h < ρ / 2 ∧ ∀ i,
      contResid α k (fun _ => -ρ) (fun _ => ρ) h (fun x => F i x + G i x) =
        contResid α k (fun _ => -ρ) (fun _ => ρ) h (F i) +
          contResid α k (fun _ => -ρ) (fun _ => ρ) h (G i) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * ρ / 2)
  have hcount : (⋃ i, {h : ℝ | 0 < h ∧ h < ρ / 2 ∧
      contResid α k (fun _ => -ρ) (fun _ => ρ) h (fun x => F i x + G i x) ≠
        contResid α k (fun _ => -ρ) (fun _ => ρ) h (F i) +
          contResid α k (fun _ => -ρ) (fun _ => ρ) h (G i)}).Countable := by
    refine Set.countable_iUnion fun i => ?_
    have hcast : ((L i + N + 5 : ℕ) : ℝ) = (L i : ℝ) + (N : ℝ) + 5 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
    have hLL : (L i : ℝ) ≤ ((L i + N + 5 : ℕ) : ℝ) := by
      rw [hcast]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact hμ.countable_not_contResid_add hβ hS hA hSl hR hP hB (L := L i + N + 5) (by omega)
      (a := fun _ => -ρ) (b := fun _ => ρ) (fun _ => by linarith) (h₁ := ρ / 2)
      (fun _ => by
        rw [hcast]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (L i)])
      (hF i).smooth (hG i).smooth ((hF i).supp.mono hLL) ((hG i).supp.mono hLL)
      (hF i).nonneg (hF i).le_one (hG i).nonneg (hG i).le_one
      (fun x hx j => by
        have h1 := norm_le_pi_norm x j
        rw [Real.norm_eq_abs] at h1
        exact abs_le.mp (h1.trans (hFQ i x hx)))
      (fun x hx => hGQ i x ((pi_norm_le_iff_of_nonneg hρ.le).mpr fun j => by
        rw [Real.norm_eq_abs, abs_le]
        exact hx j))
  obtain ⟨h, hh, hmem⟩ := (Set.Countable.dense_compl ℝ hcount).exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr (by linarith : ρ / 16 < ρ / 2))
  refine ⟨h, hmem.1, hmem.2, fun i => ?_⟩
  by_contra hne
  exact hh (Set.mem_iUnion.mpr ⟨i, by linarith [hmem.1], hmem.2, hne⟩)

/-- The residual vectors of the inner and outer parts `f χ₁`, `f χ₂` of a
test are orthogonal when the residuals of their four pairs of pieces add
up. -/
theorem SpectralDensity.inner_projResid_mul_eq_zero (hw : SpectralDensity α k w)
    (hsym : ∀ q, w (-q) = w q) (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {a b : Space} {h L M : ℝ} (hM : 0 < M)
    {f Θ χ₁ χ₂ : Space → ℝ} (h₁ : ∀ c, UnitTest L (piece c f Θ χ₁ M))
    (h₂ : ∀ c, UnitTest L (piece c f Θ χ₂ M))
    (hadd : ∀ c₁ c₂, contResid α k a b h
        (fun x => piece c₁ f Θ χ₁ M x + piece c₂ f Θ χ₂ M x) =
      contResid α k a b h (piece c₁ f Θ χ₁ M) + contResid α k a b h (piece c₂ f Θ χ₂ M)) :
    ⟪projResid (hw.shellSpace a b h) (emb w fun x => f x * χ₁ x),
      projResid (hw.shellSpace a b h) (emb w fun x => f x * χ₂ x)⟫ = 0 := by
  have ht₁ : ∀ c, IsTest (piece c f Θ χ₁ M) := fun c =>
    isTest_of_contDiff (h₁ c).smooth (h₁ c).supp.hasCompactSupport
  have ht₂ : ∀ c, IsTest (piece c f Θ χ₂ M) := fun c =>
    isTest_of_contDiff (h₂ c).smooth (h₂ c).supp.hasCompactSupport
  have e₁ : emb w (fun x => f x * χ₁ x) =
      (2 * M) • (emb w (piece true f Θ χ₁ M) - emb w (piece false f Θ χ₁ M)) := by
    rw [← hw.emb_sub (ht₁ true) (ht₁ false),
      ← hw.emb_const_mul (2 * M) ((ht₁ true).sub (ht₁ false))]
    congr 1
    funext x
    exact mul_eq_piece_sub hM.ne' f Θ χ₁ x
  have e₂ : emb w (fun x => f x * χ₂ x) =
      (2 * M) • (emb w (piece true f Θ χ₂ M) - emb w (piece false f Θ χ₂ M)) := by
    rw [← hw.emb_sub (ht₂ true) (ht₂ false),
      ← hw.emb_const_mul (2 * M) ((ht₂ true).sub (ht₂ false))]
    congr 1
    funext x
    exact mul_eq_piece_sub hM.ne' f Θ χ₂ x
  have horth : ∀ c₁ c₂, ⟪projResid (hw.shellSpace a b h) (emb w (piece c₁ f Θ χ₁ M)),
      projResid (hw.shellSpace a b h) (emb w (piece c₂ f Θ χ₂ M))⟫ = 0 := fun c₁ c₂ =>
    hw.inner_projResid_eq_zero_of_add hsym hμ hβ hR (h₁ c₁).smooth (h₁ c₁).supp.hasCompactSupport
      (h₂ c₂).smooth (h₂ c₂).supp.hasCompactSupport (hadd c₁ c₂)
  rw [e₁, e₂, projResid_smul, projResid_smul, projResid_sub, projResid_sub, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, horth, horth,
    horth, horth]
  ring

/-- **(inverse) of Section 11.** Let `(Ψ_b, Φ_b)` and `(Ψ_d, Φ_d)` be pairs
of a function and its transform, with `Ψ_b` supported in the cube of radius
`ρ / 2` and `Ψ_d` vanishing on the cube of radius `2ρ`. Then

`∫ Φ_b(q) Φ_d(q) / w(q) dq = 0`. -/
theorem SpectralDensity.integral_mul_inv_eq_zero (hw : SpectralDensity α k w)
    (hsym : ∀ q, w (-q) = w q) (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) (hSl : SlidingBound β)
    (hR : Tendsto R atTop atTop) (hP : ProjectLimit β R α k) (hB : BlockSmallAlong β R)
    {ρ : ℝ} (hρ : 0 < ρ) {Ψb Φb Ψd Φd : Space → ℝ} (hb : Rep Ψb Φb) (hd : Rep Ψd Φd)
    (hbs : ∀ x, ρ / 2 < ‖x‖ → Ψb x = 0) (hds : ∀ x, ‖x‖ ≤ 2 * ρ → Ψd x = 0) :
    ∫ q, Φb q * Φd q * (w q)⁻¹ = 0 := by
  rw [← hw.inner_repVec_repVec hb hd]
  obtain ⟨χm, hχm, hχm0, hχm1, hχm_one, hχm_zero⟩ :=
    exists_cutoff (r := 15 * ρ / 16) (r' := ρ) (by positivity) (by linarith)
  obtain ⟨χb, hχb, hχb0, hχb1, hχb_one, hχb_zero⟩ :=
    exists_cutoff (r := ρ) (r' := 17 * ρ / 16) hρ (by linarith)
  have hχp : ContDiff ℝ ∞ fun x => 1 - χb x := contDiff_const.sub hχb
  have hχp0 : ∀ x, 0 ≤ 1 - χb x := fun x => by linarith [hχb1 x]
  have hχp1 : ∀ x, 1 - χb x ≤ 1 := fun x => by linarith [hχb0 x]
  choose f hf hfc hfn using fun n : ℕ =>
    hw.exists_emb_near (repVec w Φb) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose M L Θ hM hfL hΘ hfΘ using fun n : ℕ => exists_unit_split (hf n) (hfc n)
  obtain ⟨h, hh1, hh2, hadd⟩ := hμ.exists_width hβ hS hA hSl hR hP hB hρ
    (ι := ℕ × Bool × Bool) (F := fun i => piece i.2.1 (f i.1) (Θ i.1) χm (M i.1))
    (G := fun i => piece i.2.2 (f i.1) (Θ i.1) (fun x => 1 - χb x) (M i.1))
    (L := fun i => L i.1)
    (fun i => unitTest_piece (hM i.1) (hf i.1) (hfL i.1) (hΘ i.1) (hfΘ i.1) hχm hχm0 hχm1 i.2.1)
    (fun i => unitTest_piece (hM i.1) (hf i.1) (hfL i.1) (hΘ i.1) (hfΘ i.1) hχp hχp0 hχp1 i.2.2)
    (fun i x hx => by
      by_contra hlt
      exact hx (piece_eq_zero (hχm_zero x (not_le.mp hlt).le)))
    (fun i x hx => piece_eq_zero (by
      show 1 - χb x = 0
      rw [hχb_one x hx, sub_self]))
  have hvb : repVec w Φb ∈ (hw.shellSpace (fun _ => -ρ) (fun _ => ρ) h)ᗮ := by
    refine hw.mem_shellSpace_orthogonal fun p hp => ?_
    rw [hw.inner_repVec_emb hb hp.isTest]
    have hz : ∀ x, Ψb x * p x = 0 := fun x => by
      by_cases hp0 : p x = 0
      · rw [hp0, mul_zero]
      · have h3 := (norm_of_mem_shellSet_cube (hp.mem_shellSet hp0)).1
        rw [hbs x (by linarith), zero_mul]
    simp only [hz, integral_zero, mul_zero]
  have hvd : repVec w Φd ∈ (hw.shellSpace (fun _ => -ρ) (fun _ => ρ) h)ᗮ := by
    refine hw.mem_shellSpace_orthogonal fun p hp => ?_
    rw [hw.inner_repVec_emb hd hp.isTest]
    have hz : ∀ x, Ψd x * p x = 0 := fun x => by
      by_cases hp0 : p x = 0
      · rw [hp0, mul_zero]
      · have h3 := (norm_of_mem_shellSet_cube (hp.mem_shellSet hp0)).2
        rw [hds x (by linarith), zero_mul]
    simp only [hz, integral_zero, mul_zero]
  have key : ∀ n : ℕ, |⟪repVec w Φb, repVec w Φd⟫| ≤
      1 / ((n : ℝ) + 1) * ‖repVec w Φd‖ := by
    intro n
    have htm : IsTest fun x => f n x * χm x :=
      isTest_of_contDiff ((hf n).mul hχm) (hfc n).mul_right
    have ht0 : IsPredictor (fun _ => -ρ) (fun _ => ρ) h fun x => f n x * (χb x - χm x) := by
      refine ⟨(hf n).mul (hχb.sub hχm), (hfc n).mul_right, tsupport_mul_subset_right.trans ?_⟩
      have hcl : IsClosed {x : Space | 15 * ρ / 16 ≤ ‖x‖ ∧ ‖x‖ ≤ 17 * ρ / 16} :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      refine (closure_minimal (fun x hx => ?_) hcl).trans fun x hx =>
        mem_shellSet_cube (by linarith [hx.1]) (by linarith [hx.2])
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have h1 := hχm_one x (not_le.mp hlt).le
        have h2 := hχb_one x (by linarith [not_le.mp hlt])
        exact hx (by
          show χb x - χm x = 0
          rw [h1, h2, sub_self])
      · by_contra hlt
        have h1 := hχm_zero x (by linarith [not_le.mp hlt])
        have h2 := hχb_zero x (not_le.mp hlt).le
        exact hx (by
          show χb x - χm x = 0
          rw [h1, h2, sub_self])
    have htp : IsTest fun x => f n x * (1 - χb x) :=
      isTest_of_contDiff ((hf n).mul hχp) (hfc n).mul_right
    have hsum : emb w (fun x => f n x * χm x) + emb w (fun x => f n x * (χb x - χm x)) +
        emb w (fun x => f n x * (1 - χb x)) = emb w (f n) := by
      rw [← hw.emb_add htm ht0.isTest, ← hw.emb_add (htm.add ht0.isTest) htp]
      congr 1
      funext x
      ring
    have horth := hw.inner_projResid_mul_eq_zero hsym hμ hβ hR (hM n)
      (fun c => unitTest_piece (hM n) (hf n) (hfL n) (hΘ n) (hfΘ n) hχm hχm0 hχm1 c)
      (fun c => unitTest_piece (hM n) (hf n) (hfL n) (hΘ n) (hfΘ n) hχp hχp0 hχp1 c)
      (fun c₁ c₂ => hadd (n, c₁, c₂))
    have hbp : ⟪repVec w Φb, emb w fun x => f n x * (1 - χb x)⟫ = 0 := by
      rw [hw.inner_repVec_emb hb htp]
      have hz : ∀ x, Ψb x * (f n x * (1 - χb x)) = 0 := fun x => by
        by_cases hx : ‖x‖ ≤ ρ
        · rw [hχb_one x hx, sub_self, mul_zero, mul_zero]
        · rw [hbs x (by linarith [not_le.mp hx]), zero_mul]
      simp only [hz, integral_zero, mul_zero]
    have hdm : ⟪repVec w Φd, emb w fun x => f n x * χm x⟫ = 0 := by
      rw [hw.inner_repVec_emb hd htm]
      have hz : ∀ x, Ψd x * (f n x * χm x) = 0 := fun x => by
        by_cases hx : ρ ≤ ‖x‖
        · rw [hχm_zero x hx, mul_zero, mul_zero]
        · rw [hds x (by linarith [not_le.mp hx]), zero_mul]
      simp only [hz, integral_zero, mul_zero]
    have hmain := abs_inner_le_of_split hvb hvd (hw.emb_mem_shellSpace ht0) horth hbp hdm
    rw [hsum] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_right (hfn n).le (norm_nonneg _))
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * ‖repVec w Φd‖) atTop
      (𝓝 (0 * ‖repVec w Φd‖)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
  rw [zero_mul] at hlim
  exact abs_nonpos_iff.mp (ge_of_tendsto' hlim key)

end Width

end HigherVoa.Ising
