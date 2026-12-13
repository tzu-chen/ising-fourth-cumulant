module

public import HigherVoa.Ising.SpecDensity

/-!
# Transforms of test functions at a mesh

This file serves (spec) of Lemma 6.1 of the manuscript.

For a test `f` on `ℝ³` write `f̂(q) = ∫ f(x) e^{i q·x} dx`; `specT f q` is
`|f̂(q)|²`. At the mesh `1 / R` the sampled test has the transform
`f̂_R(q) = R⁻³ ∑_a f(a / R) e^{i q·a / R}`, and `specL f L R q` is `|f̂_R(q)|²`.
The last display of the proof of Lemma 6.1 reads, in this notation,
`(2π)³ G_{β'}(f_R, f_R) / (R³ X_R) = ∫_{𝕋_R} |f̂_R|² w_{β',R}` (`freqInt_specL`).

For a Lipschitz test of compact support this file compares the right side
with the integral of `|f̂|²` over a cube of frequencies:

* `abs_specL_sub_specT_le`: `|f̂_R|² → |f̂|²` at the rate `1 / R`, uniformly on
  bounded sets of frequencies (Riemann sums);
* `freqInt_tail_le`: the frequencies outside the cube of radius `m` carry at
  most a constant times `m⁻²` of the form, uniformly in the mesh. On `𝕋_R` the
  weight of `f_R` at a frequency with `|q_j| ≥ m` is at most
  `π² R² / (4 m²)` times the weight of the first difference of `f_R` in the
  direction `j`, and the form of a first difference is bounded through the
  sliding bound;
* `exists_abs_form_sub_freqInt_le`: the two together. The form at the mesh
  differs from `∫ tent_m |f̂|² w_{β',R}` by at most `K₁ / R + K₂ / m²`.

The manuscript takes the limit of the transforms as tempered distributions
on Schwartz tests. Here the tests are Lipschitz with compact support and the
tail is controlled by first differences, which uses no decay of `f̂`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

/-! ### The pairing -/

/-- The pairing `q · x` on `ℝ³`. -/
def dotR (q x : Space) : ℝ := ∑ i, q i * x i

theorem continuous_dotR_left (x : Space) : Continuous fun q : Space => dotR q x := by
  unfold dotR
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

theorem continuous_dotR_right (q : Space) : Continuous fun x : Space => dotR q x := by
  unfold dotR
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem dotZ_frq (R : ℝ) (q : Space) (a : Site) :
    dotZ (frq R q) a = dotR q (sitePoint R a) := by
  unfold dotZ dotR frq sitePoint
  exact Finset.sum_congr rfl fun i _ => by ring

theorem abs_dotR_sub_le (q : Space) {x y : Space} {δ : ℝ} (h : ∀ k, |x k - y k| ≤ δ) :
    |dotR q x - dotR q y| ≤ 3 * ‖q‖ * δ := by
  have h1 : dotR q x - dotR q y = ∑ i, q i * (x i - y i) := by
    unfold dotR
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  calc |∑ i, q i * (x i - y i)| ≤ ∑ i, |q i * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖q‖ * δ := Finset.sum_le_sum fun i _ => by
        have h2 := norm_le_pi_norm q i
        rw [Real.norm_eq_abs] at h2
        rw [abs_mul]
        exact mul_le_mul h2 (h i) (abs_nonneg _) (norm_nonneg _)
    _ = 3 * ‖q‖ * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring

/-! ### Riemann sums of the transform -/

/-- The modulus of continuity of `f(x) t(q · x)` for a Lipschitz `f`, where
`t` is the cosine or the sine. -/
theorem abs_mul_trig_sub_le {t : ℝ → ℝ} (ht1 : ∀ a, |t a| ≤ 1)
    (htL : ∀ a b, |t a - t b| ≤ |a - b|) {f : Space → ℝ} {Λ M : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖) (hM : ∀ x, |f x| ≤ M) (q : Space) {δ : ℝ}
    (hδ : 0 ≤ δ) {x y : Space} (h : ∀ k, |x k - y k| ≤ δ) :
    |f x * t (dotR q x) - f y * t (dotR q y)| ≤ (Λ + 3 * M * ‖q‖) * δ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hxy : ‖x - y‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).mpr fun k => by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact h k
  have h1 : |f x - f y| ≤ Λ * δ := (hΛ x y).trans (mul_le_mul_of_nonneg_left hxy hΛ0)
  have h2 : |t (dotR q x) - t (dotR q y)| ≤ 3 * ‖q‖ * δ :=
    (htL _ _).trans (abs_dotR_sub_le q h)
  have h3 : f x * t (dotR q x) - f y * t (dotR q y) =
      (f x - f y) * t (dotR q x) + f y * (t (dotR q x) - t (dotR q y)) := by ring
  rw [h3]
  calc |(f x - f y) * t (dotR q x) + f y * (t (dotR q x) - t (dotR q y))|
      ≤ |(f x - f y) * t (dotR q x)| + |f y * (t (dotR q x) - t (dotR q y))| :=
        abs_add_le _ _
    _ ≤ Λ * δ * 1 + M * (3 * ‖q‖ * δ) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul h1 (ht1 _) (abs_nonneg _) (mul_nonneg hΛ0 hδ))
          (mul_le_mul (hM y) h2 (abs_nonneg _) hM0)
    _ = (Λ + 3 * M * ‖q‖) * δ := by ring

/-- **Riemann sums of the transform.** For a Lipschitz test supported in
`[-L, L]³` the sum `R⁻³ ∑_a f(a / R) t(q · a / R)` differs from
`∫ f(x) t(q · x) dx` by at most `(2L + 1)³ (Λ + 3 M ‖q‖) / R`. -/
theorem abs_latT_sub_le {t : ℝ → ℝ} (htc : Continuous t) (ht1 : ∀ a, |t a| ≤ 1)
    (htL : ∀ a b, |t a - t b| ≤ |a - b|) {f : Space → ℝ} (hf : Continuous f) {L R : ℕ}
    (hR : 0 < R) (hfL : SuppIn L f) {Λ M : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖) (hM : ∀ x, |f x| ≤ M) (q : Space) :
    |(R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), scaled f R a * t (dotZ (frq (R : ℝ) q) a) -
        ∫ x, f x * t (dotR q x)| ≤
      (2 * (L : ℝ) + 1) ^ 3 * ((Λ + 3 * M * ‖q‖) * (R : ℝ)⁻¹) := by
  have hF : Continuous fun x => f x * t (dotR q x) :=
    hf.mul (htc.comp (continuous_dotR_right q))
  have hFL : SuppIn L fun x => f x * t (dotR q x) := fun x hx k =>
    hfL x (fun h0 => hx (by
      show f x * t (dotR q x) = 0
      rw [h0, zero_mul])) k
  have h := abs_riemann_sub_integral_le hF hR hFL (ω := (Λ + 3 * M * ‖q‖) * (R : ℝ)⁻¹)
    fun x y hxy => abs_mul_trig_sub_le ht1 htL hΛ0 hΛ hM q (by positivity) hxy
  have hsum : ∑ a ∈ box (L * R), scaled f R a * t (dotZ (frq (R : ℝ) q) a) =
      ∑ a ∈ box (L * R), (fun x => f x * t (dotR q x)) (sitePoint R a) :=
    Finset.sum_congr rfl fun a _ => by rw [dotZ_frq, scaled_eq]
  rw [hsum]
  exact h

/-- `|∫ f(x) t(q · x) dx| ≤ ∫ |f|`. -/
theorem abs_trigT_le {t : ℝ → ℝ} (ht1 : ∀ a, |t a| ≤ 1) {f : Space → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (q : Space) : |∫ x, f x * t (dotR q x)| ≤ ∫ x, |f x| := by
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => abs_nonneg _)
    (hf.integrable_of_hasCompactSupport hfc).abs (Filter.Eventually.of_forall fun x => ?_))
  show |f x * t (dotR q x)| ≤ |f x|
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ht1 _)

theorem continuous_trigT {t : ℝ → ℝ} (htc : Continuous t) (ht1 : ∀ a, |t a| ≤ 1)
    {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous fun q : Space => ∫ x, f x * t (dotR q x) := by
  refine continuous_of_dominated (F := fun q x => f x * t (dotR q x)) (bound := fun x => |f x|)
    (fun q => (hf.mul (htc.comp (continuous_dotR_right q))).aestronglyMeasurable)
    (fun q => Filter.Eventually.of_forall fun x => ?_)
    (hf.integrable_of_hasCompactSupport hfc).abs
    (Filter.Eventually.of_forall fun x => continuous_const.mul (htc.comp (continuous_dotR_left x)))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (ht1 _)

/-! ### The transforms -/

/-- The cosine transform `∫ f(x) cos(q · x) dx`. -/
def cosT (f : Space → ℝ) (q : Space) : ℝ := ∫ x, f x * Real.cos (dotR q x)

/-- The sine transform `∫ f(x) sin(q · x) dx`. -/
def sinT (f : Space → ℝ) (q : Space) : ℝ := ∫ x, f x * Real.sin (dotR q x)

/-- `|f̂(q)|²`, the square modulus of `f̂(q) = ∫ f(x) e^{i q·x} dx`. -/
def specT (f : Space → ℝ) (q : Space) : ℝ := cosT f q ^ 2 + sinT f q ^ 2

/-- `|f̂_R(q)|²`, the square modulus of the transform of the test sampled at
the mesh `1 / R`, in the normalization of the continuum. -/
def specL (f : Space → ℝ) (L R : ℕ) (q : Space) : ℝ :=
  ((R : ℝ)⁻¹ ^ 3) ^ 2 * specW (box (L * R)) (scaled f R) (frq (R : ℝ) q)

theorem specT_nonneg (f : Space → ℝ) (q : Space) : 0 ≤ specT f q :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem specL_nonneg (f : Space → ℝ) (L R : ℕ) (q : Space) : 0 ≤ specL f L R q :=
  mul_nonneg (sq_nonneg _) (specW_nonneg _ _ _)

theorem continuous_specT {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (specT f) := by
  show Continuous fun q => cosT f q ^ 2 + sinT f q ^ 2
  exact ((continuous_trigT Real.continuous_cos Real.abs_cos_le_one hf hfc).pow 2).add
    ((continuous_trigT Real.continuous_sin Real.abs_sin_le_one hf hfc).pow 2)

theorem continuous_specL (f : Space → ℝ) (L R : ℕ) : Continuous (specL f L R) :=
  continuous_const.mul ((continuous_specW _ _).comp (continuous_frq _))

theorem abs_sq_sub_sq_le {a b ε N : ℝ} (h1 : |a - b| ≤ ε) (h2 : |b| ≤ N) :
    |a ^ 2 - b ^ 2| ≤ ε * (2 * N + ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have h3 : |a + b| ≤ 2 * N + ε := by
    have h4 : a + b = (a - b) + 2 * b := by ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  have h5 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [h5, abs_mul]
  exact mul_le_mul h1 h3 (abs_nonneg _) hε

/-- **The transform at a mesh converges to the transform.** If `ε` bounds
the error `(2L + 1)³ (Λ + 3 M ‖q‖) / R` of the Riemann sums, then
`||f̂_R(q)|² - |f̂(q)|²| ≤ 2 ε (2 ‖f‖₁ + ε)`. -/
theorem abs_specL_sub_specT_le {f : Space → ℝ} (hf : Continuous f) {L R : ℕ} (hR : 0 < R)
    (hfL : SuppIn L f) {Λ M : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖)
    (hM : ∀ x, |f x| ≤ M) (q : Space) {ε : ℝ}
    (hε : (2 * (L : ℝ) + 1) ^ 3 * ((Λ + 3 * M * ‖q‖) * (R : ℝ)⁻¹) ≤ ε) :
    |specL f L R q - specT f q| ≤ 2 * (ε * (2 * (∫ x, |f x|) + ε)) := by
  have hfc := hfL.hasCompactSupport
  have hc := (abs_latT_sub_le Real.continuous_cos Real.abs_cos_le_one Real.abs_cos_sub_cos_le
    hf hR hfL hΛ0 hΛ hM q).trans hε
  have hs := (abs_latT_sub_le Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_sub_sin_le
    hf hR hfL hΛ0 hΛ hM q).trans hε
  have h1 := abs_sq_sub_sq_le hc (abs_trigT_le Real.abs_cos_le_one hf hfc q)
  have h2 := abs_sq_sub_sq_le hs (abs_trigT_le Real.abs_sin_le_one hf hfc q)
  have hsplit : specL f L R q - specT f q =
      (((R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), scaled f R a *
          Real.cos (dotZ (frq (R : ℝ) q) a)) ^ 2 - (∫ x, f x * Real.cos (dotR q x)) ^ 2) +
        (((R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), scaled f R a *
          Real.sin (dotZ (frq (R : ℝ) q) a)) ^ 2 - (∫ x, f x * Real.sin (dotR q x)) ^ 2) := by
    unfold specL specT cosT sinT
    rw [specW_eq]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **The form as an integral of the transform at the mesh**, the last
display of the proof of Lemma 6.1:
`∫_{𝕋_R} |f̂_R|² w_{β',R} = (2π)³ G_{β'}(f_R, f_R) / (R³ X_R)`. -/
theorem freqInt_specL {β' : ℝ} (hs : Summable (gK β')) (β : ℝ) (f : Space → ℝ) (L : ℕ) {R : ℕ}
    (hR : 1 ≤ R) :
    freqInt β β' R (specL f L R) =
      (2 * Real.pi) ^ 3 * gCross β' (box (L * R)) (scaled f R) (scaled f R) /
        ((R : ℝ) ^ 3 * X β R) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : freqInt β β' R (specL f L R) = ((R : ℝ)⁻¹ ^ 3) ^ 2 *
      freqInt β β' R (fun q => specW (box (L * R)) (scaled f R) (frq (R : ℝ) q)) :=
    freqInt_smul β β' R _ fun q => specW (box (L * R)) (scaled f R) (frq (R : ℝ) q)
  have h2 : ((R : ℝ)⁻¹ ^ 3) ^ 2 * (2 * Real.pi * R) ^ 3 = (2 * Real.pi) ^ 3 / (R : ℝ) ^ 3 := by
    field_simp
  rw [h1, integral_fcube_specW_mul_specDens hs β hR]
  calc ((R : ℝ)⁻¹ ^ 3) ^ 2 * ((2 * Real.pi * R) ^ 3 *
        gCross β' (box (L * R)) (scaled f R) (scaled f R) / X β R)
      = ((R : ℝ)⁻¹ ^ 3) ^ 2 * (2 * Real.pi * R) ^ 3 *
          gCross β' (box (L * R)) (scaled f R) (scaled f R) / X β R := by ring
    _ = (2 * Real.pi) ^ 3 / (R : ℝ) ^ 3 *
          gCross β' (box (L * R)) (scaled f R) (scaled f R) / X β R := by rw [h2]
    _ = (2 * Real.pi) ^ 3 * gCross β' (box (L * R)) (scaled f R) (scaled f R) /
          ((R : ℝ) ^ 3 * X β R) := by ring

/-! ### The tail in frequency -/

/-- The first difference of the sampled test in the direction `j`. -/
def diffScaled (f : Space → ℝ) (R : ℕ) (j : Fin 3) (x : Site) : ℝ :=
  scaled f R (x + Pi.single j 1) - scaled f R x

/-- The first differences of the sampled test are at most `Λ / R`. -/
theorem abs_diffScaled_le {f : Space → ℝ} {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖) {R : ℕ} (hR : 1 ≤ R) (j : Fin 3)
    (a : Site) : |diffScaled f R j a| ≤ Λ * (R : ℝ)⁻¹ := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  unfold diffScaled
  rw [scaled_eq, scaled_eq, sitePoint_add]
  refine (hΛ _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
  rw [add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hRr.le)).mpr fun i => ?_
  show ‖((Pi.single j (1 : ℤ) : Site) i : ℝ) / R‖ ≤ (R : ℝ)⁻¹
  by_cases hij : i = j
  · rw [hij, Pi.single_eq_same, Int.cast_one, one_div, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hRr)]
  · rw [Pi.single_eq_of_ne hij, Int.cast_zero, zero_div, norm_zero]
    exact (inv_pos.mpr hRr).le

/-- On the frequency cube, outside the cube of radius `m`, the weight of the
sampled test is bounded by the weights of its first differences. -/
theorem tail_weight_le {f : Space → ℝ} {L R : ℕ} (hR : 1 ≤ R) (hfL : SuppIn L f) {m : ℕ}
    (hm : 1 ≤ m) {q : Space} (hq : q ∈ fcube (R : ℝ)) :
    (1 - tent m q) * specW (box (L * R)) (scaled f R) (frq (R : ℝ) q) ≤
      ∑ j : Fin 3, Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) *
        specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm : ∀ j : Fin 3, 0 ≤ Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) *
      specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) := fun j =>
    mul_nonneg (by positivity) (specW_nonneg _ _ _)
  have hW0 := specW_nonneg (box (L * R)) (scaled f R) (frq (R : ℝ) q)
  by_cases hq1 : ‖q‖ ≤ m
  · rw [tent_eq_one hmr hq1, sub_self, zero_mul]
    exact Finset.sum_nonneg fun j _ => hterm j
  · obtain ⟨j, hj⟩ : ∃ j, (m : ℝ) < |q j| := by
      by_contra hcon
      exact hq1 ((pi_norm_le_iff_of_nonneg hmr.le).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact not_lt.mp fun hlt => hcon ⟨i, hlt⟩)
    have hSe : ∀ x ∈ box (L * R), x - Pi.single j 1 ∈ box ((L + 1) * R) := fun x hx => by
      rw [mem_box] at hx ⊢
      intro i
      have h1 := abs_le.mp (hx i)
      have h3 : ((L * R : ℕ) : ℤ) + 1 ≤ (((L + 1) * R : ℕ) : ℤ) := by
        have h4 : L * R + 1 ≤ (L + 1) * R := by
          rw [Nat.add_mul, Nat.one_mul]
          omega
        exact_mod_cast h4
      have h2 : (0 : ℤ) ≤ (Pi.single j (1 : ℤ) : Site) i ∧
          (Pi.single j (1 : ℤ) : Site) i ≤ 1 := by
        by_cases hij : i = j
        · rw [hij, Pi.single_eq_same]
          exact ⟨zero_le_one, le_rfl⟩
        · rw [Pi.single_eq_of_ne hij]
          exact ⟨le_rfl, zero_le_one⟩
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hid : specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) =
        4 * hsin (dotZ (frq (R : ℝ) q) (Pi.single j 1)) *
          specW (box (L * R)) (scaled f R) (frq (R : ℝ) q) :=
      specW_shift_sub (scaled f R) (Pi.single j 1) (S := box (L * R))
        (S' := box ((L + 1) * R)) (fun x hx => hfL.scaled_eq_zero (by omega) hx)
        (box_subset (Nat.mul_le_mul_right R (Nat.le_succ L))) hSe (frq (R : ℝ) q)
    have hfr : frq (R : ℝ) q j = q j / R := rfl
    rw [dotZ_single, Int.cast_one, mul_one, hfr] at hid
    have hsq : (q j / R) ^ 2 / Real.pi ^ 2 ≤ hsin (q j / R) := sq_le_hsin (by
      rw [abs_div, abs_of_pos hRr, div_le_iff₀ hRr]
      exact mem_fcube.mp hq j)
    have h1 : (m : ℝ) ^ 2 ≤ q j ^ 2 := by
      rw [← sq_abs (q j)]
      exact pow_le_pow_left₀ hmr.le hj.le 2
    have h2 : (m : ℝ) ^ 2 / ((R : ℝ) ^ 2 * Real.pi ^ 2) ≤ hsin (q j / R) := by
      refine le_trans ?_ hsq
      rw [div_pow, div_div]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) *
        (4 * ((m : ℝ) ^ 2 / ((R : ℝ) ^ 2 * Real.pi ^ 2))) = 1 := by
      field_simp
    have hone : 1 ≤ Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) * (4 * hsin (q j / R)) := by
      rw [← h3]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (1 - tent m q) * specW (box (L * R)) (scaled f R) (frq (R : ℝ) q)
        ≤ 1 * specW (box (L * R)) (scaled f R) (frq (R : ℝ) q) :=
          mul_le_mul_of_nonneg_right (by linarith [tent_nonneg (m : ℝ) q]) hW0
      _ ≤ Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) * (4 * hsin (q j / R)) *
            specW (box (L * R)) (scaled f R) (frq (R : ℝ) q) :=
          mul_le_mul_of_nonneg_right hone hW0
      _ = Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) *
            specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) := by
          rw [hid]
          ring
      _ ≤ ∑ j : Fin 3, Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) *
            specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) :=
          Finset.single_le_sum (f := fun j : Fin 3 =>
            Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) *
              specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q))
            (fun j _ => hterm j) (Finset.mem_univ j)

/-- The algebra of the tail bound. -/
theorem tail_algebra {r μ Λ C ℓ T Xr G : ℝ} (hr : 1 ≤ r) (hμ : 0 < μ) (hC : 0 ≤ C)
    (hℓ : 0 ≤ ℓ) (hX : 0 < Xr) (hT0 : 0 ≤ T) (hT : T ≤ (2 * ℓ + 3) * r)
    (hG : G ≤ (Λ * r⁻¹) ^ 2 * (T ^ 3 * (C * (2 * (ℓ + 1)) ^ 2 * Xr))) :
    (r⁻¹ ^ 3) ^ 2 * (Real.pi ^ 2 * r ^ 2 / (4 * μ ^ 2)) * ((2 * Real.pi * r) ^ 3 * G / Xr) ≤
      Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * (ℓ + 1) ^ 2 * (2 * ℓ + 3) ^ 3 / μ ^ 2 := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hT3 : T ^ 3 ≤ (2 * ℓ + 3) ^ 3 * r ^ 3 := by
    calc T ^ 3 ≤ ((2 * ℓ + 3) * r) ^ 3 := pow_le_pow_left₀ hT0 hT 3
      _ = (2 * ℓ + 3) ^ 3 * r ^ 3 := by ring
  have hB : 0 ≤ (r⁻¹ ^ 3) ^ 2 * (Real.pi ^ 2 * r ^ 2 / (4 * μ ^ 2)) := by positivity
  have h1 : (2 * Real.pi * r) ^ 3 * G / Xr ≤ (2 * Real.pi * r) ^ 3 *
      ((Λ * r⁻¹) ^ 2 * (T ^ 3 * (C * (2 * (ℓ + 1)) ^ 2 * Xr))) / Xr :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity)) hX.le
  refine (mul_le_mul_of_nonneg_left h1 hB).trans ?_
  have h2 : (r⁻¹ ^ 3) ^ 2 * (Real.pi ^ 2 * r ^ 2 / (4 * μ ^ 2)) * ((2 * Real.pi * r) ^ 3 *
      ((Λ * r⁻¹) ^ 2 * (T ^ 3 * (C * (2 * (ℓ + 1)) ^ 2 * Xr))) / Xr) =
      Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * (ℓ + 1) ^ 2 * (T ^ 3 / r ^ 3) / μ ^ 2 := by
    field_simp
    ring
  rw [h2]
  have h3 : T ^ 3 / r ^ 3 ≤ (2 * ℓ + 3) ^ 3 := by
    rw [div_le_iff₀ (pow_pos hr0 3)]
    exact hT3
  have hk : 0 ≤ Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * (ℓ + 1) ^ 2 := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hk) (by positivity)

/-- **The tail of the form in frequency.** For a Lipschitz test supported
in `[-L, L]³`, the frequencies of `𝕋_R` outside the cube of radius `m` carry
at most `3 π² (2π)³ Λ² C (L + 1)² (2L + 3)³ / m²` of the form, for every
radius and every `β' ≤ β`. -/
theorem freqInt_tail_le {β β' C : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (hs : Summable (gK β'))
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    {f : Space → ℝ} {L R : ℕ} (hR : 1 ≤ R) (hfL : SuppIn L f) {Λ : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖) {m : ℕ} (hm : 1 ≤ m) :
    freqInt β β' R (fun q => (1 - tent m q) * specL f L R q) ≤
      3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
        (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2) := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have hC0 : 0 ≤ C := zero_le_one.trans (one_le_sliding hβ hC)
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hX : 0 < X β R := X_pos hβ R
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((R : ℝ)⁻¹ ^ 3) ^ 2 *
      (Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hcont : ∀ j ∈ (Finset.univ : Finset (Fin 3)), Continuous fun q : Space =>
      B * specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) := fun j _ =>
    continuous_const.mul ((continuous_specW _ _).comp (continuous_frq _))
  -- the pointwise bound on the cube
  have h1 : freqInt β β' R (fun q => (1 - tent m q) * specL f L R q) ≤
      freqInt β β' R (fun q => ∑ j : Fin 3,
        B * specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q)) := by
    have hc1 : Continuous fun q => (1 - tent (m : ℝ) q) * specL f L R q :=
      (continuous_const.sub (continuous_tent _)).mul (continuous_specL f L R)
    refine freqInt_mono hβ hβ' hs R hc1 (continuous_finsetSum _ hcont) fun q hq => ?_
    have h := tail_weight_le hR hfL hm hq
    calc (1 - tent m q) * specL f L R q
        = ((R : ℝ)⁻¹ ^ 3) ^ 2 *
            ((1 - tent m q) * specW (box (L * R)) (scaled f R) (frq (R : ℝ) q)) := by
          unfold specL
          ring
      _ ≤ ((R : ℝ)⁻¹ ^ 3) ^ 2 * ∑ j : Fin 3, Real.pi ^ 2 * (R : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) *
            specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = ∑ j : Fin 3, B * specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q) := by
          rw [Finset.mul_sum, hB]
          exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  -- each direction
  have h2 : ∀ j : Fin 3, freqInt β β' R (fun q =>
      B * specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q)) ≤
      Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
        (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2 := by
    intro j
    rw [freqInt_smul, integral_fcube_specW_mul_specDens hs β hR]
    have hG1 := gCross_le_of_abs_le hβ' (s := (L + 1) * R) (g := diffScaled f R j)
      (M₀ := Λ * (R : ℝ)⁻¹) fun a _ => abs_diffScaled_le hΛ0 hΛ hR j a
    have hX2 : X β' (2 * ((L + 1) * R)) ≤ C * (2 * ((L : ℝ) + 1)) ^ 2 * X β R := by
      have h3 := X_mul_le_of_sliding hC hR (2 * (L + 1)) (by omega)
      rw [Nat.mul_assoc, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h3
      exact (X_le_of_le hβ' hle _).trans h3
    have hG : gCross β' (box ((L + 1) * R)) (diffScaled f R j) (diffScaled f R j) ≤
        (Λ * (R : ℝ)⁻¹) ^ 2 * ((2 * (((L + 1) * R : ℕ) : ℝ) + 1) ^ 3 *
          (C * (2 * ((L : ℝ) + 1)) ^ 2 * X β R)) :=
      hG1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hX2 (by positivity)) (sq_nonneg _))
    rw [hB]
    refine tail_algebra hRr hmr hC0 (Nat.cast_nonneg L) hX (by positivity) ?_ hG
    push_cast
    nlinarith [hRr, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  calc freqInt β β' R (fun q => (1 - tent m q) * specL f L R q)
      ≤ ∑ j : Fin 3, freqInt β β' R (fun q =>
          B * specW (box ((L + 1) * R)) (diffScaled f R j) (frq (R : ℝ) q)) :=
        h1.trans (freqInt_sum hs β R Finset.univ hcont).le
    _ ≤ ∑ _j : Fin 3, Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
          (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => h2 j
    _ = 3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
          (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-! ### The form at a mesh and the cut-off integral -/

theorem suppIn_tent_mul_nat {m : ℕ} (hm : 1 ≤ m) (g : Space → ℝ) :
    SuppIn ((2 * m : ℕ) : ℝ) fun q => tent m q * g q := fun q hq k => by
  have h1 : tent (m : ℝ) q ≠ 0 := fun h0 => hq (by
    show tent (m : ℝ) q * g q = 0
    rw [h0, zero_mul])
  have h2 := suppIn_tent (ρ := (m : ℝ)) (by exact_mod_cast hm) q h1 k
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact h2

/-- **The cut-off integrals at a mesh and in the limit.** On the cube of
radius `2m` of frequencies the transform at the mesh is within a constant
times `1 / R` of the transform, and the masses of the cube are bounded. -/
theorem abs_freqInt_tent_sub_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β)
    (hs : Summable (gK β')) {f : Space → ℝ} (hf : Continuous f) {L R : ℕ} (hR : 1 ≤ R)
    (hfL : SuppIn L f) {Λ M : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖)
    (hM : ∀ x, |f x| ≤ M) {m : ℕ} (hm : 1 ≤ m) {E : ℝ}
    (hE : E = (2 * (L : ℝ) + 1) ^ 3 * (Λ + 3 * M * (2 * (m : ℝ)))) :
    |freqInt β β' R (fun q => tent m q * specL f L R q) -
        freqInt β β' R (fun q => tent m q * specT f q)| ≤
      8 * (2 * Real.pi) ^ 3 * (2 * ((2 * m : ℕ) : ℝ)) ^ 3 *
        (2 * (E * (2 * (∫ x, |f x|) + E)) * (R : ℝ)⁻¹) := by
  have hfc := hfL.hasCompactSupport
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hRr
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ ∫ x, |f x| := integral_nonneg fun x => abs_nonneg _
  have hE0 : 0 ≤ E := by
    rw [hE]
    positivity
  have hinv1 : (R : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hRr
  have hinv0 : 0 ≤ (R : ℝ)⁻¹ := inv_nonneg.mpr hR0.le
  have hcL := continuous_specL f L R
  have hcT := continuous_specT hf hfc
  have hct := continuous_tent (m : ℝ)
  have hc1 : Continuous fun q => tent (m : ℝ) q * (specL f L R q - specT f q) :=
    hct.mul (hcL.sub hcT)
  have hc2 : Continuous fun q => tent (m : ℝ) q * specT f q := hct.mul hcT
  have hsplit : freqInt β β' R (fun q => tent m q * specL f L R q) =
      freqInt β β' R (fun q => tent m q * (specL f L R q - specT f q)) +
        freqInt β β' R (fun q => tent m q * specT f q) := by
    rw [← freqInt_add hs β R hc1 hc2]
    refine congrArg (freqInt β β' R) (funext fun q => ?_)
    ring
  rw [hsplit, add_sub_cancel_right]
  refine abs_freqInt_le hβ' hle hs hR (by omega) hc1 (suppIn_tent_mul_nat hm _) fun q => ?_
  show |tent (m : ℝ) q * (specL f L R q - specT f q)| ≤ _
  by_cases hq : 2 * (m : ℝ) ≤ ‖q‖
  · rw [tent_eq_zero hmr hq, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hE0 (by linarith))) hinv0
  · have hq' : ‖q‖ ≤ 2 * (m : ℝ) := (not_le.mp hq).le
    have hε : (2 * (L : ℝ) + 1) ^ 3 * ((Λ + 3 * M * ‖q‖) * (R : ℝ)⁻¹) ≤ E * (R : ℝ)⁻¹ := by
      rw [hE, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hinv0
      have h0 := mul_le_mul_of_nonneg_left hq' (by positivity : (0 : ℝ) ≤ 3 * M)
      linarith
    have h1 := abs_specL_sub_specT_le hf (by omega) hfL hΛ0 hΛ hM q hε
    have h3 : |tent (m : ℝ) q * (specL f L R q - specT f q)| ≤
        |specL f L R q - specT f q| := by
      rw [abs_mul, abs_of_nonneg (tent_nonneg _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (tent_le_one _ _)
    have h4 : E * (R : ℝ)⁻¹ * (2 * (∫ x, |f x|) + E * (R : ℝ)⁻¹) ≤
        E * (R : ℝ)⁻¹ * (2 * (∫ x, |f x|) + E) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_of_le_one_right hE0 hinv1])
        (mul_nonneg hE0 hinv0)
    refine h3.trans (h1.trans ?_)
    calc 2 * (E * (R : ℝ)⁻¹ * (2 * (∫ x, |f x|) + E * (R : ℝ)⁻¹))
        ≤ 2 * (E * (R : ℝ)⁻¹ * (2 * (∫ x, |f x|) + E)) := by linarith
      _ = 2 * (E * (2 * (∫ x, |f x|) + E)) * (R : ℝ)⁻¹ := by ring

/-- **The form at a mesh and the cut-off integral of the limiting
transform.** For a Lipschitz test `f` supported in `[-L, L]³` there is `K₁`
such that for every `β' ≤ β` and every radius `R ≥ 1`

`|(2π)³ G_{β'}(f_R, f_R) / (R³ X_R) - ∫_{𝕋_R} tent_m |f̂|² w_{β',R}|
  ≤ K₁ / R + 3 π² (2π)³ Λ² C (L + 1)² (2L + 3)³ / m²`. -/
theorem exists_abs_form_sub_freqInt_le {β C : ℝ} (hβ : 0 ≤ β)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    {f : Space → ℝ} (hf : Continuous f) {L : ℕ} (hfL : SuppIn L f) {Λ M : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖) (hM : ∀ x, |f x| ≤ M) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ K₁ : ℝ, ∀ (β' : ℝ) (R : ℕ), 0 ≤ β' → β' ≤ β → Summable (gK β') → 1 ≤ R →
      |(2 * Real.pi) ^ 3 * gCross β' (box (L * R)) (scaled f R) (scaled f R) /
          ((R : ℝ) ^ 3 * X β R) - freqInt β β' R (fun q => tent m q * specT f q)| ≤
        K₁ * (R : ℝ)⁻¹ + 3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C *
          ((L : ℝ) + 1) ^ 2 * (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 * (L : ℝ) + 1) ^ 3 * (Λ + 3 * M * (2 * (m : ℝ))) :=
    ⟨_, rfl⟩
  refine ⟨8 * (2 * Real.pi) ^ 3 * (2 * ((2 * m : ℕ) : ℝ)) ^ 3 *
    (2 * (E * (2 * (∫ x, |f x|) + E))), fun β' R hβ' hle hs hR => ?_⟩
  have hct := continuous_tent (m : ℝ)
  have hcL := continuous_specL f L R
  have hmain := abs_freqInt_tent_sub_le hβ' hle hs hf hR hfL hΛ0 hΛ hM hm hE
  have htail := freqInt_tail_le hβ' hle hs hC hR hfL hΛ0 hΛ hm
  have htail0 : 0 ≤ freqInt β β' R (fun q => (1 - tent m q) * specL f L R q) :=
    freqInt_nonneg hβ hβ' hs R fun q =>
      mul_nonneg (by linarith [tent_le_one (m : ℝ) q]) (specL_nonneg f L R q)
  have hc1 : Continuous fun q => tent (m : ℝ) q * specL f L R q := hct.mul hcL
  have hc2 : Continuous fun q => (1 - tent (m : ℝ) q) * specL f L R q :=
    (continuous_const.sub hct).mul hcL
  have hsplit : freqInt β β' R (specL f L R) =
      freqInt β β' R (fun q => tent m q * specL f L R q) +
        freqInt β β' R (fun q => (1 - tent m q) * specL f L R q) := by
    rw [← freqInt_add hs β R hc1 hc2]
    refine congrArg (freqInt β β' R) (funext fun q => ?_)
    ring
  rw [← freqInt_specL hs β f L hR, hsplit]
  have habs := abs_le.mp hmain
  rw [abs_le]
  constructor <;> linarith [habs.1, habs.2, htail, htail0]

end HigherVoa.Ising
