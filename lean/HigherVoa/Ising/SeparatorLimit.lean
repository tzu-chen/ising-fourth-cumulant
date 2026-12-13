module

public import HigherVoa.Ising.Atom

/-!
# Orthogonality across the shell: Corollary 10.2 for one pair of tests

Corollary 10.2 of the manuscript says that for every cube and almost every
small `h > 0`,

`((I − Π_h) f, (I − Π_h) g)_μ = 0`            (separator)

for the tests `f` inside the cube and `g` outside it, where `Π_h` projects on
the closure of the predictors supported in the shell `U_h`.

This file derives (separator) for one pair of nonnegative tests from the
two properties `PairLimit` (Lemma 5.1, as far as stated in
`PairMeasure.lean`) and `ProjectLimit` (Lemma 6.2, stated in
`Prediction.lean`). Theorem `exists_pairLimit` in `PairExistence.lean` gives a
suitable subsequence. `ProjectLimit` remains a hypothesis. The lattice
estimate is `eventually_cross_sq_le` of `Separator.lean`.

The Hilbert space of the covariance norm is not constructed. With
`contResid h f = ‖(I − Π_h) f‖²_μ`, the left side of (separator) is, by
polarization, half of

`contResid h (f + g) − contResid h f − contResid h g`,

so (separator) is stated as the additivity of the residual.

The argument is the one of the manuscript. At a common continuity point `h`
of the three residuals, `ProjectLimit` gives `P_∞(v_R, v_R) / (N X) →
contResid h v` for `v = f, g, f + g`, and for every `ε > 0` a `t` with
`P_t(v_R, v_R) − P_∞(v_R, v_R) ≤ ε N X` at large radii, for `v = f, g`. The
lattice inequality

`B(f, g)² ≤ 4 (P_t(f, f) − P_∞(f, f) + ε N X) (P_t(g, g) − P_∞(g, g) + ε N X)`

then bounds the mixed term `B = P_∞(f + g) − P_∞(f) − P_∞(g)` by `4 ε N X`.
The hypothesis (tight) of the lattice inequality is Corollary 7.2
(`PairLimit.tightAlong`).

What remains of Corollary 10.2 is the passage from one pair to all tests at
once: signed tests and a countable dense family. It is not in this file.

## Main statements

* `PairLimit.contResid_add`: **(separator) for one pair** at a common
  continuity point of the three residuals.
* `PairLimit.countable_not_contResid_add`: for a fixed pair the widths
  `h` at which (separator) fails are countable.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology ContDiff

namespace HigherVoa.Ising

/-- The arithmetic of the proof of Corollary 10.2: from
`B² ≤ 4 (P_f − E_f + ε D) (P_g − E_g + ε D)` and the two penalized excesses
at most `ε D`, the mixed term divided by `D` is at most `4 ε`. -/
theorem abs_cross_div_le {Eu Ef Eg Pf Pg D ε : ℝ} (hD : 0 < D) (hε : 0 < ε) (hEf : Ef ≤ Pf)
    (hEg : Eg ≤ Pg) (hPf : Pf - Ef ≤ ε * D) (hPg : Pg - Eg ≤ ε * D)
    (hsq : (Eu - Ef - Eg) ^ 2 ≤ 4 * ((Pf - Ef + ε * D) * (Pg - Eg + ε * D))) :
    |Eu / D - Ef / D - Eg / D| ≤ 4 * ε := by
  have hεD : 0 ≤ ε * D := (mul_pos hε hD).le
  have h1 : (Pf - Ef + ε * D) * (Pg - Eg + ε * D) ≤ 2 * (ε * D) * (2 * (ε * D)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : (Eu - Ef - Eg) ^ 2 ≤ (4 * (ε * D)) ^ 2 :=
    calc (Eu - Ef - Eg) ^ 2 ≤ 4 * ((Pf - Ef + ε * D) * (Pg - Eg + ε * D)) := hsq
      _ ≤ 4 * (2 * (ε * D) * (2 * (ε * D))) := by linarith
      _ = (4 * (ε * D)) ^ 2 := by ring
  have h3 : |Eu - Ef - Eg| ≤ 4 * (ε * D) := abs_le_of_sq_le_sq h2 (by positivity)
  have e : Eu / D - Ef / D - Eg / D = (Eu - Ef - Eg) / D := by ring
  rw [e, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  linarith

section Limit

variable {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}

/-- **Corollary 10.2 for one pair of tests: orthogonality across the
shell.** Let the measures `μ_R` converge to `α δ₀ + k(x) dx` along the radii
(`PairLimit`), let exact prediction pass to the limit (`ProjectLimit`), and
let the block sums be small along the radii; the model satisfies the inputs
`SpatialComparison`, `AxialRegular` and the sliding bound. Fix a rectangle
with corners `a < b` and `h > 0` with the rectangle enlarged by `h` inside
the cube `[-(L - 2), L - 2]³`, `L ≥ 3`. Let `0 ≤ f, g ≤ 1` be smooth tests
that vanish outside `[-L, L]³`, `f` outside the closed rectangle and `g` on
it. If `h` is a continuity point of the residuals of `f`, `g` and `f + g`,
then

`contResid h (f + g) = contResid h f + contResid h g`,

which is `((I − Π_h) f, (I − Π_h) g)_μ = 0` by polarization. -/
theorem PairLimit.contResid_add (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) (hSl : SlidingBound β)
    (hR : Tendsto R atTop atTop) (hP : ProjectLimit β R α k) (hB : BlockSmallAlong β R) {L : ℕ}
    (hL : 3 ≤ L) {a b : Space} (hab : ∀ i, a i < b i) {h : ℝ} (hh : 0 < h)
    (habL : ∀ i, -((L : ℝ) - 2) ≤ a i - h ∧ b i + h ≤ (L : ℝ) - 2) {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfL : SuppIn L f) (hgL : SuppIn L g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hfQ : ∀ x, f x ≠ 0 → ∀ i, a i ≤ x i ∧ x i ≤ b i)
    (hgQ : ∀ x, (∀ i, a i ≤ x i ∧ x i ≤ b i) → g x = 0)
    (hcf : ContinuousAt (fun h' => contResid α k a b h' f) h)
    (hcg : ContinuousAt (fun h' => contResid α k a b h' g) h)
    (hcu : ContinuousAt (fun h' => contResid α k a b h' fun x => f x + g x) h) :
    contResid α k a b h (fun x => f x + g x) =
      contResid α k a b h f + contResid α k a b h g := by
  have hLL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L := fun i =>
    ⟨by linarith [(habL i).1], by linarith [(habL i).2]⟩
  have hab' : ∀ i, -((L : ℝ) - 1) ≤ a i ∧ b i ≤ (L : ℝ) - 1 := fun i =>
    ⟨by linarith [(habL i).1], by linarith [(habL i).2]⟩
  have hu : ContDiff ℝ ∞ fun x => f x + g x := hf.add hg
  have huL : SuppIn L fun x => f x + g x := hfL.add hgL
  obtain ⟨hlu, -⟩ := hP a b h (fun x => f x + g x) L hab hh hu huL hLL hcu
  obtain ⟨hlf, hpf⟩ := hP a b h f L hab hh hf hfL hLL hcf
  obtain ⟨hlg, hpg⟩ := hP a b h g L hab hh hg hgL hLL hcg
  have hT := hμ.tightAlong hβ hR hP
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = contResid α k a b h (fun x => f x + g x) -
      contResid α k a b h f - contResid α k a b h g := ⟨_, rfl⟩
  have key : ∀ ε : ℝ, 0 < ε → |d| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨tf, htf⟩ := hpf ε hε
    obtain ⟨tg, htg⟩ := hpg ε hε
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max (max tf tg) 0 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by
      rw [ht]
      exact le_max_right _ _
    have htf' : tf ≤ t := by
      rw [ht]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have htg' : tg ≤ t := by
      rw [ht]
      exact (le_max_right _ _).trans (le_max_left _ _)
    rw [hd]
    refine le_of_tendsto ((hlu.sub hlf).sub hlg).abs ?_
    filter_upwards [htf t htf', htg t htg',
      eventually_shell_subset_box hR (by omega : 2 ≤ L) hh habL,
      eventually_cross_sq_le hβ hS hA fieldCovarianceBound hSl hR hT hB hL hab' ht0 hε,
      hR.eventually_gt_atTop 0] with n hnf hng hsh hcr hn
    have hD : 0 < (R n : ℝ) ^ 3 * X β (R n) :=
      mul_pos (pow_pos (Nat.cast_pos.mpr hn) 3) (X_pos hβ _)
    have hc : 0 ≤ t * (X β (R n))⁻¹ := mul_nonneg ht0 (inv_nonneg.mpr (X_pos hβ _).le)
    refine abs_cross_div_le hD hε
      (exactFormInf_le_penFormInf (nnCoupling_nonneg hβ) _ _ hc _)
      (exactFormInf_le_penFormInf (nnCoupling_nonneg hβ) _ _ hc _) hnf hng ?_
    exact hcr _ (h * R n) (scaled f (R n)) (scaled g (R n)) hsh.1 (Finset.Subset.refl _) hsh.2
      (fun x => hf0 _) (fun x _ => hf1 _) (fun x => hg0 _) (fun x _ => hg1 _)
      (fun x hx => scaled_eq_zero_of_notMem_cubeSites hfQ hn hx)
      (fun x hx => scaled_eq_zero_of_mem_cubeSites hgQ hn hx)
  have hzero : d = 0 := by
    by_contra hne
    have hpos : 0 < |d| := abs_pos.mpr hne
    have h8 := key (|d| / 8) (div_pos hpos (by norm_num))
    linarith
  rw [hd] at hzero
  linarith

/-- **Corollary 10.2 for one pair, for all but countably many widths.** In
the setting of `PairLimit.contResid_add`, with the rectangle enlarged by
`h₁` inside the cube `[-(L - 2), L - 2]³`: the widths `h ∈ (0, h₁)` at which
(separator) fails for the pair `f`, `g` form a countable set. -/
theorem PairLimit.countable_not_contResid_add (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hS : SpatialComparison β) (hA : AxialRegular β) (hSl : SlidingBound β)
    (hR : Tendsto R atTop atTop) (hP : ProjectLimit β R α k) (hB : BlockSmallAlong β R) {L : ℕ}
    (hL : 3 ≤ L) {a b : Space} (hab : ∀ i, a i < b i) {h₁ : ℝ}
    (habL : ∀ i, -((L : ℝ) - 2) ≤ a i - h₁ ∧ b i + h₁ ≤ (L : ℝ) - 2) {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfL : SuppIn L f) (hgL : SuppIn L g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hfQ : ∀ x, f x ≠ 0 → ∀ i, a i ≤ x i ∧ x i ≤ b i)
    (hgQ : ∀ x, (∀ i, a i ≤ x i ∧ x i ≤ b i) → g x = 0) :
    {h : ℝ | 0 < h ∧ h < h₁ ∧ contResid α k a b h (fun x => f x + g x) ≠
      contResid α k a b h f + contResid α k a b h g}.Countable := by
  have haf := hμ.contResid_antitone hβ hR hf.continuous hfL.hasCompactSupport a b
  have hag := hμ.contResid_antitone hβ hR hg.continuous hgL.hasCompactSupport a b
  have hau := hμ.contResid_antitone hβ hR (hf.add hg).continuous
    (hfL.add hgL).hasCompactSupport a b
  refine Set.Countable.mono (fun h hh => ?_)
    ((haf.countable_not_continuousAt.union hag.countable_not_continuousAt).union
      hau.countable_not_continuousAt)
  obtain ⟨hh0, hh1, hne⟩ := hh
  by_contra hmem
  have hcf : ContinuousAt (fun h' => contResid α k a b h' f) h := by
    by_contra hc
    exact hmem (Or.inl (Or.inl hc))
  have hcg : ContinuousAt (fun h' => contResid α k a b h' g) h := by
    by_contra hc
    exact hmem (Or.inl (Or.inr hc))
  have hcu : ContinuousAt (fun h' => contResid α k a b h' fun x => f x + g x) h := by
    by_contra hc
    exact hmem (Or.inr hc)
  exact hne (hμ.contResid_add hβ hS hA hSl hR hP hB hL hab hh0
    (fun i => ⟨by linarith [(habL i).1], by linarith [(habL i).2]⟩) hf hg hfL hgL hf0 hf1 hg0
    hg1 hfQ hgQ hcf hcg hcu)

end Limit

end HigherVoa.Ising
