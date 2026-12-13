module

public import HigherVoa.Ising.CubeFourier
public import HigherVoa.Ising.PairMeasure
public import HigherVoa.Ising.SpectralLower

/-!
# The density of the transform of the pair function at a mesh

This file serves (spec) of Lemma 6.1 of the manuscript.

For `β' < β_c` and a radius `R` the proof of Lemma 6.1 uses the density
`w_{β',R}(q) = Ĝ_{β'}(q / R) / X_R` on `𝕋_R = [-π R, π R]³`, with the
critical `X_R`. Here it is `specDens β β' R`, and `freqInt β β' R φ` is the
integral of a test `φ` against it over `𝕋_R`. This file proves the bounds on
this density that hold at every radius, uniformly in `β'` and `R`:

* masses of cubes (`abs_freqInt_le`): a continuous `φ` supported in
  `[-L, L]³` and bounded by `M` has `|∫ φ w| ≤ 8 (2π)³ (2L)³ M`;
* the lower bound (`le_specDens`, `le_freqInt`): from the lower bound
  `exists_transform_lower` for the transform, `w(q) ≥ c ∏ᵢ (1 + qᵢ²)⁻¹`;
* the upper bound off the coordinate planes (`specDens_le_off_planes`): the
  comparison (compare) of the manuscript, read from a point of `[1, 2]³`
  to `q`, gives `w(q) ≤ (1 + π²/δ²)³ · 8 (2π)³ 4³` when all `|qᵢ| ≥ δ`;
* slabs around the coordinate planes (`freqInt_slab_le`): a test `φ ≤ 1`
  supported in `[-L, L]³` and in the slab `|q_j| ≤ L / ((K+2)(K+3)² K)` has
  `∫ φ w ≤ 320000 (2π)³ L³ C / K`. This is the form in which "the limiting
  measure charges no coordinate plane" is used.

All four come from `setIntegral_le_kerForm`: an inequality between a
function and `specW S b · cosTr h₂` on a part of the cube turns, by the
integral formula of `CubeFourier`, into a bound by the form of `h₂`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

/-! ### From an inequality of weights to a bound by a form -/

/-- If `g ≤ B · specW S b (q / R) · cosTr h₂ (q / R)` on a measurable part `A`
of the frequency cube, and the transform of `h₂` is nonnegative, then
`∫_A g ≤ B (2π R)³ kerForm h₂ S b`. -/
theorem setIntegral_le_kerForm {h₂ : Site → ℝ} (h2 : Summable h₂)
    (hpos : ∀ θ, 0 ≤ cosTr h₂ θ) {R : ℝ} (hR : 0 < R) {g : Space → ℝ} (hg : Continuous g)
    {A : Set Space} (hA : MeasurableSet A) (hAc : A ⊆ fcube R) {B : ℝ} (hB : 0 ≤ B)
    (S : Finset Site) (b : Site → ℝ)
    (hle : ∀ q ∈ A, g q ≤ B * (specW S b (frq R q) * cosTr h₂ (frq R q))) :
    ∫ q in A, g q ≤ B * ((2 * Real.pi * R) ^ 3 * kerForm h₂ S b) := by
  have hψc : Continuous fun q : Space => B * (specW S b (frq R q) * cosTr h₂ (frq R q)) :=
    continuous_const.mul (((continuous_specW S b).comp (continuous_frq R)).mul
      ((continuous_cosTr h2).comp (continuous_frq R)))
  have hψi : IntegrableOn (fun q : Space => B * (specW S b (frq R q) * cosTr h₂ (frq R q)))
      (fcube R) := integrableOn_fcube hψc R
  have h1 : ∫ q in A, g q ≤ ∫ q in A, B * (specW S b (frq R q) * cosTr h₂ (frq R q)) :=
    setIntegral_mono_on ((integrableOn_fcube hg R).mono_set hAc) (hψi.mono_set hAc) hA hle
  have h2' : ∫ q in A, B * (specW S b (frq R q) * cosTr h₂ (frq R q)) ≤
      ∫ q in fcube R, B * (specW S b (frq R q) * cosTr h₂ (frq R q)) :=
    setIntegral_mono_set hψi
      (Filter.Eventually.of_forall fun q =>
        mul_nonneg hB (mul_nonneg (specW_nonneg S b _) (hpos _)))
      (Filter.Eventually.of_forall fun q hq => hAc hq)
  have h3 := integral_fcube_specW_mul_cosTr h2 hR S b
  rw [Fintype.card_fin] at h3
  calc ∫ q in A, g q
      ≤ ∫ q in fcube R, B * (specW S b (frq R q) * cosTr h₂ (frq R q)) := h1.trans h2'
    _ = B * ((2 * Real.pi * R) ^ 3 * kerForm h₂ S b) := by rw [integral_const_mul, h3]

/-- `8 m² sin² (t / 2R) ≤ 1` when `m |t| ≤ R / 2`. -/
theorem eight_mul_hsin_le {m : ℕ} {R t : ℝ} (hR : 0 < R) (h : (m : ℝ) * |t| ≤ R / 2) :
    8 * (m : ℝ) ^ 2 * hsin (t / R) ≤ 1 := by
  have h1 : hsin (t / R) ≤ (t / R) ^ 2 / 4 := hsin_le_sq _
  have h2 : ((m : ℝ) * |t|) ^ 2 ≤ (R / 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg t)) h 2
  rw [mul_pow, sq_abs] at h2
  have h3 : (m : ℝ) ^ 2 * t ^ 2 ≤ R ^ 2 / 4 := by
    calc (m : ℝ) ^ 2 * t ^ 2 ≤ (R / 2) ^ 2 := h2
      _ = R ^ 2 / 4 := by ring
  have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (m : ℝ) ^ 2)
  have h7 : 8 * (m : ℝ) ^ 2 * ((t / R) ^ 2 / 4) = 2 * ((m : ℝ) ^ 2 * t ^ 2) / R ^ 2 := by
    rw [div_pow]
    ring
  rw [h7] at h6
  refine h6.trans ?_
  rw [div_le_one (pow_pos hR 2)]
  nlinarith [h3, sq_nonneg R]

/-- `R ≤ 2L (2 ⌊R / 2L⌋ + 1)`. -/
theorem cast_le_two_mul_div (R : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (R : ℝ) ≤ 2 * (L : ℝ) * (2 * ((R / (2 * L) : ℕ) : ℝ) + 1) := by
  have h1 : R < 2 * L * (R / (2 * L) + 1) := Nat.lt_mul_div_succ R (by omega)
  have h2 : (R : ℝ) < 2 * (L : ℝ) * (((R / (2 * L) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ (L : ℝ) * ((R / (2 * L) : ℕ) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  nlinarith [h2, h3]

/-- The weight of the cube of radius `⌊R / 2L⌋` is at least `((2m+1)²/2)³` at
the frequencies of `[-L, L]³`. -/
theorem box_weight_ge {R L : ℕ} (hR : 1 ≤ R) {q : Space} (hq : ∀ i, |q i| ≤ L) :
    ((2 * ((R / (2 * L) : ℕ) : ℝ) + 1) ^ 2 / 2) ^ 3 ≤
      specW (box (R / (2 * L))) (fun _ => 1) (frq (R : ℝ) q) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = R / (2 * L) := ⟨_, rfl⟩
  rw [← hm]
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hmL : (m : ℝ) * (2 * L) ≤ R := by
    have h1 : m * (2 * L) ≤ R := by
      rw [hm]
      exact Nat.div_mul_le_self R (2 * L)
    exact_mod_cast h1
  have hsp : specW (box m) (fun _ => 1) (frq (R : ℝ) q) = ∏ i, dirSq m (frq (R : ℝ) q i) :=
    specW_cubeZ m _
  have hone : ∀ i : Fin 3, ((2 * m + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ dirSq m (frq (R : ℝ) q i) := by
    intro i
    refine dirSq_ge ?_
    have h1 : (m : ℝ) * |q i| ≤ (m : ℝ) * L := mul_le_mul_of_nonneg_left (hq i) (Nat.cast_nonneg m)
    exact eight_mul_hsin_le hRr (by linarith)
  rw [hsp]
  calc ((2 * (m : ℝ) + 1) ^ 2 / 2) ^ 3 = ∏ _i : Fin 3, ((2 * m + 1 : ℕ) : ℝ) ^ 2 / 2 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, cast_two_mul_add_one]
    _ ≤ ∏ i, dirSq m (frq (R : ℝ) q i) :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hone i

/-- The form of the indicator of the cube of radius `⌊R / 2L⌋`, with the
factors of the mass bound. -/
theorem box_form_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) {R L : ℕ} (hL : 1 ≤ L) :
    8 / (2 * ((R / (2 * L) : ℕ) : ℝ) + 1) ^ 6 *
        ((2 * Real.pi * R) ^ 3 * gCross β' (box (R / (2 * L))) (fun _ => 1) (fun _ => 1)) ≤
      8 * (2 * Real.pi) ^ 3 * (2 * (L : ℝ)) ^ 3 * X β R := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have hRa := cast_le_two_mul_div R hL
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = R / (2 * L) := ⟨_, rfl⟩
  rw [← hm] at hRa ⊢
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * (m : ℝ) + 1 := ⟨_, rfl⟩
  rw [← ha] at hRa ⊢
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  have h2m : 2 * m ≤ R := by
    have h1 : m * (2 * L) ≤ R := by
      rw [hm]
      exact Nat.div_mul_le_self R (2 * L)
    nlinarith
  have hX0 : 0 ≤ X β R := (X_pos hβ R).le
  have hg : gCross β' (box m) (fun _ => 1) (fun _ => 1) ≤ a ^ 3 * X β R := by
    have h1 := gCross_le_of_abs_le hβ' (s := m) (g := fun _ => (1 : ℝ)) (M₀ := 1)
      fun a _ => by rw [abs_one]
    rw [one_pow, one_mul, ← ha] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((X_le_of_le hβ' hle (2 * m)).trans (X_mono hβ h2m)) (pow_pos ha0 3).le)
  have hR3 : (R : ℝ) ^ 3 ≤ (2 * (L : ℝ)) ^ 3 * a ^ 3 := by
    calc (R : ℝ) ^ 3 ≤ (2 * (L : ℝ) * a) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg R) hRa 3
      _ = (2 * (L : ℝ)) ^ 3 * a ^ 3 := by ring
  have hπ : (0 : ℝ) ≤ 8 * (2 * Real.pi) ^ 3 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos ha0 6)]
  calc 8 * ((2 * Real.pi * R) ^ 3 * gCross β' (box m) (fun _ => 1) (fun _ => 1))
      ≤ 8 * ((2 * Real.pi * R) ^ 3 * (a ^ 3 * X β R)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (by norm_num)
    _ = 8 * (2 * Real.pi) ^ 3 * (R : ℝ) ^ 3 * (a ^ 3 * X β R) := by ring
    _ ≤ 8 * (2 * Real.pi) ^ 3 * ((2 * (L : ℝ)) ^ 3 * a ^ 3) * (a ^ 3 * X β R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR3 hπ)
          (mul_nonneg (pow_pos ha0 3).le hX0)
    _ = 8 * (2 * Real.pi) ^ 3 * (2 * (L : ℝ)) ^ 3 * X β R * a ^ 6 := by ring

/-! ### The density at a mesh -/

/-- `w_{β',R}(q) = Ĝ_{β'}(q / R) / X_R`, with the sum `X_R` at the coupling `β`. -/
def specDens (β β' : ℝ) (R : ℕ) (q : Space) : ℝ := cosTr (gK β') (frq (R : ℝ) q) / X β R

/-- The integral of a test against `w_{β',R}` over the frequency cube `𝕋_R`. -/
def freqInt (β β' : ℝ) (R : ℕ) (φ : Space → ℝ) : ℝ :=
  ∫ q in fcube (R : ℝ), φ q * specDens β β' R q

theorem continuous_specDens {β' : ℝ} (hs : Summable (gK β')) (β : ℝ) (R : ℕ) :
    Continuous (specDens β β' R) :=
  ((continuous_cosTr hs).comp (continuous_frq (R : ℝ))).div_const _

theorem specDens_nonneg {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hs : Summable (gK β'))
    (R : ℕ) (q : Space) : 0 ≤ specDens β β' R q :=
  div_nonneg (cosTr_gK_nonneg hβ' hs _) (X_pos hβ R).le

theorem integrableOn_mul_specDens {β' : ℝ} (hs : Summable (gK β')) (β : ℝ) (R : ℕ)
    {φ : Space → ℝ} (hφ : Continuous φ) :
    Integrable (fun q => φ q * specDens β β' R q) (volume.restrict (fcube (R : ℝ))) :=
  integrableOn_fcube (hφ.mul (continuous_specDens hs β R)) _

theorem freqInt_add {β' : ℝ} (hs : Summable (gK β')) (β : ℝ) (R : ℕ) {φ ψ : Space → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    freqInt β β' R (fun q => φ q + ψ q) = freqInt β β' R φ + freqInt β β' R ψ := by
  unfold freqInt
  rw [← integral_add (integrableOn_mul_specDens hs β R hφ) (integrableOn_mul_specDens hs β R hψ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => add_mul _ _ _)

theorem freqInt_smul (β β' : ℝ) (R : ℕ) (c : ℝ) (φ : Space → ℝ) :
    freqInt β β' R (fun q => c * φ q) = c * freqInt β β' R φ := by
  unfold freqInt
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => mul_assoc _ _ _)

theorem freqInt_mono {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hs : Summable (gK β')) (R : ℕ)
    {φ ψ : Space → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ q ∈ fcube (R : ℝ), φ q ≤ ψ q) : freqInt β β' R φ ≤ freqInt β β' R ψ :=
  setIntegral_mono_on (integrableOn_mul_specDens hs β R hφ)
    (integrableOn_mul_specDens hs β R hψ) (measurableSet_fcube _) fun q hq =>
      mul_le_mul_of_nonneg_right (h q hq) (specDens_nonneg hβ hβ' hs R q)

theorem freqInt_nonneg {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hs : Summable (gK β'))
    (R : ℕ) {φ : Space → ℝ} (hφ0 : ∀ q, 0 ≤ φ q) : 0 ≤ freqInt β β' R φ :=
  integral_nonneg fun q => mul_nonneg (hφ0 q) (specDens_nonneg hβ hβ' hs R q)

theorem freqInt_sum {β' : ℝ} (hs : Summable (gK β')) (β : ℝ) (R : ℕ) {κ : Type*}
    (s : Finset κ) {φ : κ → Space → ℝ} (hφ : ∀ j ∈ s, Continuous (φ j)) :
    freqInt β β' R (fun q => ∑ j ∈ s, φ j q) = ∑ j ∈ s, freqInt β β' R (φ j) := by
  unfold freqInt
  rw [← integral_finsetSum s fun j hj => integrableOn_mul_specDens hs β R (hφ j hj)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => Finset.sum_mul _ _ _)

/-- At the radius zero the frequency cube is a point. -/
theorem freqInt_radius_zero (β β' : ℝ) (φ : Space → ℝ) : freqInt β β' 0 φ = 0 := by
  have h : volume (fcube (ι := Fin 3) ((0 : ℕ) : ℝ)) = 0 := by
    unfold fcube
    rw [Nat.cast_zero, mul_zero, neg_zero, Set.Icc_self]
    exact measure_singleton _
  unfold freqInt
  exact setIntegral_measure_zero _ h

/-- The integral against the density is the integral against the transform,
divided by `X_R`. -/
theorem freqInt_eq_div (β β' : ℝ) (R : ℕ) (φ : Space → ℝ) :
    freqInt β β' R φ =
      (∫ q in fcube (R : ℝ), φ q * cosTr (gK β') (frq (R : ℝ) q)) / X β R := by
  unfold freqInt specDens
  rw [← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => (mul_div_assoc _ _ _).symm)

/-- **The form as an integral against the density**:
`∫_{𝕋_R} specW S b (q / R) w_{β',R}(q) dq = (2π R)³ G_{β'}(b, b) / X_R`. -/
theorem integral_fcube_specW_mul_specDens {β' : ℝ} (hs : Summable (gK β')) (β : ℝ) {R : ℕ}
    (hR : 1 ≤ R) (S : Finset Site) (b : Site → ℝ) :
    freqInt β β' R (fun q => specW S b (frq (R : ℝ) q)) =
      (2 * Real.pi * R) ^ 3 * gCross β' S b b / X β R := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have h := integral_fcube_specW_mul_cosTr hs hRr S b
  rw [Fintype.card_fin, kerForm_gK] at h
  rw [freqInt_eq_div, h]

/-- A test below `B · specW S b (q / R)` on the cube integrates to at most
`B (2π R)³ G_{β'}(b, b) / X_R`. -/
theorem freqInt_le_gCross {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hs : Summable (gK β'))
    {R : ℕ} (hR : 1 ≤ R) {φ : Space → ℝ} (hφ : Continuous φ) {B : ℝ} (hB : 0 ≤ B)
    (S : Finset Site) (b : Site → ℝ)
    (hle : ∀ q ∈ fcube (R : ℝ), φ q ≤ B * specW S b (frq (R : ℝ) q)) :
    freqInt β β' R φ ≤ B * ((2 * Real.pi * R) ^ 3 * gCross β' S b b) / X β R := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hĜ : ∀ θ, 0 ≤ cosTr (gK β') θ := cosTr_gK_nonneg hβ' hs
  have h := setIntegral_le_kerForm hs hĜ hRr
    (hφ.mul ((continuous_cosTr hs).comp (continuous_frq (R : ℝ)))) (measurableSet_fcube _)
    subset_rfl hB S b fun q hq => by
      calc φ q * cosTr (gK β') (frq (R : ℝ) q)
          ≤ B * specW S b (frq (R : ℝ) q) * cosTr (gK β') (frq (R : ℝ) q) :=
            mul_le_mul_of_nonneg_right (hle q hq) (hĜ _)
        _ = B * (specW S b (frq (R : ℝ) q) * cosTr (gK β') (frq (R : ℝ) q)) := mul_assoc _ _ _
  rw [kerForm_gK] at h
  rw [freqInt_eq_div]
  exact div_le_div_of_nonneg_right h (X_pos hβ R).le

/-! ### Masses of cubes -/

/-- **The masses of cubes**: a continuous test supported in `[-L, L]³` and
bounded by `M` has `|∫ φ w_{β',R}| ≤ 8 (2π)³ (2L)³ M`, for every radius and
every `β' ≤ β`. -/
theorem abs_freqInt_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (hs : Summable (gK β'))
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) {φ : Space → ℝ} (hφ : Continuous φ)
    (hφL : SuppIn L φ) {M : ℝ} (hM : ∀ q, |φ q| ≤ M) :
    |freqInt β β' R φ| ≤ 8 * (2 * Real.pi) ^ 3 * (2 * (L : ℝ)) ^ 3 * M := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have hX : 0 < X β R := X_pos hβ R
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hbox := box_form_le (R := R) hβ' hle hL
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = R / (2 * L) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * (m : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm, ← ha] at hbox
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  have hB : 0 ≤ M * (8 / a ^ 6) := mul_nonneg hM0 (div_nonneg (by norm_num) (pow_pos ha0 6).le)
  have hmain : freqInt β β' R (fun q => |φ q|) ≤
      M * (8 / a ^ 6) * ((2 * Real.pi * R) ^ 3 *
        gCross β' (box m) (fun _ => 1) (fun _ => 1)) / X β R := by
    refine freqInt_le_gCross hβ hβ' hs hR hφ.abs hB (box m) (fun _ => 1) fun q _ => ?_
    by_cases hq : φ q = 0
    · rw [hq, abs_zero]
      exact mul_nonneg hB (specW_nonneg _ _ _)
    · have hw := box_weight_ge (R := R) (L := L) hR (hφL q hq)
      rw [← hm, ← ha] at hw
      have h1 : 1 ≤ 8 / a ^ 6 * specW (box m) (fun _ => 1) (frq (R : ℝ) q) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha0 6)]
        calc 1 * a ^ 6 = 8 * (a ^ 2 / 2) ^ 3 := by ring
          _ ≤ 8 * specW (box m) (fun _ => 1) (frq (R : ℝ) q) := by linarith
      calc |φ q| ≤ M := hM q
        _ ≤ M * (8 / a ^ 6 * specW (box m) (fun _ => 1) (frq (R : ℝ) q)) :=
            le_mul_of_one_le_right hM0 h1
        _ = M * (8 / a ^ 6) * specW (box m) (fun _ => 1) (frq (R : ℝ) q) := by ring
  have hup : freqInt β β' R (fun q => |φ q|) ≤ 8 * (2 * Real.pi) ^ 3 * (2 * (L : ℝ)) ^ 3 * M := by
    refine hmain.trans ?_
    rw [div_le_iff₀ hX]
    calc M * (8 / a ^ 6) * ((2 * Real.pi * R) ^ 3 * gCross β' (box m) (fun _ => 1) (fun _ => 1))
        = M * (8 / a ^ 6 * ((2 * Real.pi * R) ^ 3 *
            gCross β' (box m) (fun _ => 1) (fun _ => 1))) := by ring
      _ ≤ M * (8 * (2 * Real.pi) ^ 3 * (2 * (L : ℝ)) ^ 3 * X β R) :=
          mul_le_mul_of_nonneg_left hbox hM0
      _ = 8 * (2 * Real.pi) ^ 3 * (2 * (L : ℝ)) ^ 3 * M * X β R := by ring
  have h1 : freqInt β β' R φ ≤ freqInt β β' R (fun q => |φ q|) :=
    freqInt_mono hβ hβ' hs R hφ hφ.abs fun q _ => le_abs_self _
  have h2 : freqInt β β' R (fun q => -1 * |φ q|) ≤ freqInt β β' R φ :=
    freqInt_mono hβ hβ' hs R (continuous_const.mul hφ.abs) hφ fun q _ => by
      rw [neg_one_mul]
      exact neg_abs_le _
  rw [freqInt_smul] at h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The lower bound -/

/-- `∏ᵢ (1 + qᵢ²)⁻¹`, the weight of (spec). -/
def lorentz (q : Space) : ℝ := ∏ i, (1 + q i ^ 2)⁻¹

theorem continuous_lorentz : Continuous lorentz := by
  unfold lorentz
  exact continuous_finsetProd _ fun i _ =>
    (continuous_const.add ((continuous_apply i).pow 2)).inv₀ fun q =>
      (by positivity : (0 : ℝ) < 1 + q i ^ 2).ne'

theorem lorentz_pos (q : Space) : 0 < lorentz q :=
  Finset.prod_pos fun i _ => inv_pos.mpr (by positivity)

/-- **The lower bound for the density at a mesh**: `c ∏ᵢ (1 + qᵢ²)⁻¹ ≤ w(q)`,
from the lower bound for the transform. -/
theorem le_specDens {β β' c : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R)
    (hĜ : ∀ θ, 0 ≤ cosTr (gK β') θ)
    (hlow : ∀ θ : Fin 3 → ℝ,
      c * X β R ≤ cosTr (gK β') θ * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i)))
    (q : Space) : c * lorentz q ≤ specDens β β' R q := by
  have hX : 0 < X β R := X_pos hβ R
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hP : (0 : ℝ) < ∏ i, (1 + q i ^ 2) := Finset.prod_pos fun i _ => by positivity
  have hle : ∏ i, (1 + (R : ℝ) ^ 2 * hsin (frq (R : ℝ) q i)) ≤ ∏ i, (1 + q i ^ 2) := by
    refine Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
      (mul_nonneg (sq_nonneg _) (hsin_nonneg _))) fun i _ => ?_
    have h1 : hsin (q i / R) ≤ (q i / R) ^ 2 / 4 := hsin_le_sq _
    have h2 : (R : ℝ) ^ 2 * ((q i / R) ^ 2 / 4) = q i ^ 2 / 4 := by
      calc (R : ℝ) ^ 2 * ((q i / R) ^ 2 / 4) = (q i ^ 2 / (R : ℝ) ^ 2 * (R : ℝ) ^ 2) / 4 := by
            rw [div_pow]
            ring
        _ = q i ^ 2 / 4 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hRr.ne')]
    have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (R : ℝ))
    rw [h2] at h3
    show 1 + (R : ℝ) ^ 2 * hsin (q i / R) ≤ 1 + q i ^ 2
    linarith [sq_nonneg (q i)]
  unfold specDens lorentz
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, div_le_div_iff₀ hP hX]
  exact (hlow _).trans (mul_le_mul_of_nonneg_left hle (hĜ _))

/-- The lower bound, integrated against a nonnegative test supported in the
frequency cube. -/
theorem le_freqInt {β β' c : ℝ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hs : Summable (gK β')) {R : ℕ}
    (hR : 1 ≤ R)
    (hlow : ∀ θ : Fin 3 → ℝ,
      c * X β R ≤ cosTr (gK β') θ * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i)))
    {φ : Space → ℝ} (hφ : Continuous φ) (hφ0 : ∀ q, 0 ≤ φ q) {L : ℕ} (hφL : SuppIn L φ)
    (hLR : (L : ℝ) ≤ Real.pi * R) :
    c * ∫ q, φ q * lorentz q ≤ freqInt β β' R φ := by
  have hcube : ∫ q in fcube (R : ℝ), φ q * lorentz q = ∫ q, φ q * lorentz q :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      have hφq : φ q = 0 := by
        by_contra hne
        exact hq (mem_fcube.mpr fun i => (hφL q hne i).trans hLR)
      rw [hφq, zero_mul]
  have hi1 : Integrable (fun q => φ q * lorentz q) (volume.restrict (fcube (R : ℝ))) :=
    integrableOn_fcube (hφ.mul continuous_lorentz) _
  rw [← hcube, ← integral_const_mul]
  unfold freqInt
  refine setIntegral_mono_on (hi1.const_mul c) (integrableOn_mul_specDens hs β R hφ)
    (measurableSet_fcube _) fun q _ => ?_
  calc c * (φ q * lorentz q) = φ q * (c * lorentz q) := by ring
    _ ≤ φ q * specDens β β' R q :=
        mul_le_mul_of_nonneg_left (le_specDens hβ hR (cosTr_gK_nonneg hβ' hs) hlow q) (hφ0 q)

/-! ### The upper bound off the coordinate planes -/

/-- **The upper bound for the density off the coordinate planes.** The
comparison (compare) of the manuscript, from the points of `[1, 2]³` to a
point `q` of the cube with all `|qᵢ| ≥ δ`, and the mass of `[1, 2]³`. -/
theorem specDens_le_off_planes {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β)
    (hs : Summable (gK β')) (hT : TransferMoments β') {R : ℕ} (hR : 1 ≤ R) {δ : ℝ}
    (hδ : 0 < δ) {q : Space} (hq : q ∈ fcube (R : ℝ)) (hqδ : ∀ i, δ ≤ |q i|) :
    specDens β β' R q ≤
      (1 + Real.pi ^ 2 / δ ^ 2) ^ 3 * (8 * (2 * Real.pi) ^ 3 * (2 * ((2 : ℕ) : ℝ)) ^ 3) := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRne : (R : ℝ) ≠ 0 := hRr.ne'
  have hδne : δ ≠ 0 := hδ.ne'
  have hπne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hX : 0 < X β R := X_pos hβ R
  have hĜ : ∀ θ, 0 ≤ cosTr (gK β') θ := cosTr_gK_nonneg hβ' hs
  have hcĜ : Continuous fun θ : Space => cosTr (gK β') (frq (R : ℝ) θ) :=
    (continuous_cosTr hs).comp (continuous_frq (R : ℝ))
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + Real.pi ^ 2 / δ ^ 2 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    positivity
  obtain ⟨A, hA⟩ : ∃ A : Set Space, A = Set.Icc (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ)) :=
    ⟨_, rfl⟩
  have hAmem : ∀ θ ∈ A, ∀ i, 1 ≤ θ i ∧ θ i ≤ 2 := fun θ hθ i => by
    rw [hA] at hθ
    exact ⟨hθ.1 i, hθ.2 i⟩
  have hAmeas : MeasurableSet A := by
    rw [hA]
    exact measurableSet_Icc
  have hAc : A ⊆ fcube (R : ℝ) := fun θ hθ => mem_fcube.mpr fun i => by
    have h1 := hAmem θ hθ i
    have h2 : |θ i| ≤ 2 := abs_le.mpr ⟨by linarith, h1.2⟩
    calc |θ i| ≤ 2 := h2
      _ ≤ Real.pi * 1 := by
          rw [mul_one]
          exact Real.two_le_pi
      _ ≤ Real.pi * R := mul_le_mul_of_nonneg_left hR1 Real.pi_pos.le
  -- the comparison from a point of `A`
  have hstep : ∀ θ ∈ A,
      cosTr (gK β') (frq (R : ℝ) q) ≤ D ^ 3 * cosTr (gK β') (frq (R : ℝ) θ) := by
    intro θ hθ
    have hlowq : ∀ i, δ ^ 2 / (Real.pi ^ 2 * (R : ℝ) ^ 2) ≤ hsin (frq (R : ℝ) q i) := by
      intro i
      have h1 : |q i / R| ≤ Real.pi := by
        rw [abs_div, abs_of_pos hRr, div_le_iff₀ hRr]
        exact mem_fcube.mp hq i
      have h2 : (q i / R) ^ 2 / Real.pi ^ 2 ≤ hsin (q i / R) := sq_le_hsin h1
      have h3 : δ ^ 2 ≤ q i ^ 2 := by
        rw [← sq_abs (q i)]
        exact pow_le_pow_left₀ hδ.le (hqδ i) 2
      have h4 : (q i / R) ^ 2 / Real.pi ^ 2 = q i ^ 2 / (Real.pi ^ 2 * (R : ℝ) ^ 2) := by
        rw [div_pow, div_div, mul_comm]
      rw [h4] at h2
      exact (div_le_div_of_nonneg_right h3 (by positivity)).trans h2
    have hupθ : ∀ i, hsin (frq (R : ℝ) θ i) ≤ 1 / (R : ℝ) ^ 2 := by
      intro i
      have h1 : hsin (θ i / R) ≤ (θ i / R) ^ 2 / 4 := hsin_le_sq _
      have h2 : θ i ^ 2 ≤ 4 := by nlinarith [(hAmem θ hθ i).1, (hAmem θ hθ i).2]
      calc hsin (frq (R : ℝ) θ i) ≤ (θ i / R) ^ 2 / 4 := h1
        _ = θ i ^ 2 / 4 / (R : ℝ) ^ 2 := by
            rw [div_pow]
            ring
        _ ≤ 1 / (R : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsum : ∀ i, hsin (frq (R : ℝ) q i) + hsin (frq (R : ℝ) θ i) ≤
        D * hsin (frq (R : ℝ) q i) := by
      intro i
      have h1 : 1 / (R : ℝ) ^ 2 =
          Real.pi ^ 2 / δ ^ 2 * (δ ^ 2 / (Real.pi ^ 2 * (R : ℝ) ^ 2)) := by
        field_simp
      have h2 : Real.pi ^ 2 / δ ^ 2 * (δ ^ 2 / (Real.pi ^ 2 * (R : ℝ) ^ 2)) ≤
          Real.pi ^ 2 / δ ^ 2 * hsin (frq (R : ℝ) q i) :=
        mul_le_mul_of_nonneg_left (hlowq i) (by positivity)
      have h3 : hsin (frq (R : ℝ) θ i) ≤ Real.pi ^ 2 / δ ^ 2 * hsin (frq (R : ℝ) q i) := by
        refine (hupθ i).trans ?_
        rw [h1]
        exact h2
      calc hsin (frq (R : ℝ) q i) + hsin (frq (R : ℝ) θ i)
          ≤ hsin (frq (R : ℝ) q i) + Real.pi ^ 2 / δ ^ 2 * hsin (frq (R : ℝ) q i) := by linarith
        _ = D * hsin (frq (R : ℝ) q i) := by
            rw [hD]
            ring
    have hprod : ∏ i, (hsin (frq (R : ℝ) q i) + hsin (frq (R : ℝ) θ i)) ≤
        D ^ 3 * ∏ i, hsin (frq (R : ℝ) q i) := by
      calc ∏ i, (hsin (frq (R : ℝ) q i) + hsin (frq (R : ℝ) θ i))
          ≤ ∏ i : Fin 3, D * hsin (frq (R : ℝ) q i) :=
            Finset.prod_le_prod₀ (fun i _ => add_nonneg (hsin_nonneg _) (hsin_nonneg _))
              fun i _ => hsum i
        _ = D ^ 3 * ∏ i, hsin (frq (R : ℝ) q i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < ∏ i, hsin (frq (R : ℝ) q i) := Finset.prod_pos fun i _ =>
      lt_of_lt_of_le (div_pos (pow_pos hδ 2) (mul_pos (pow_pos Real.pi_pos 2) (pow_pos hRr 2)))
        (hlowq i)
    have hcmp := cosTr_gK_compare hs hT (frq (R : ℝ) q) (frq (R : ℝ) θ)
    have h4 : (∏ i, hsin (frq (R : ℝ) q i)) * cosTr (gK β') (frq (R : ℝ) q) ≤
        (∏ i, hsin (frq (R : ℝ) q i)) * (D ^ 3 * cosTr (gK β') (frq (R : ℝ) θ)) := by
      calc (∏ i, hsin (frq (R : ℝ) q i)) * cosTr (gK β') (frq (R : ℝ) q)
          ≤ (∏ i, (hsin (frq (R : ℝ) q i) + hsin (frq (R : ℝ) θ i))) *
              cosTr (gK β') (frq (R : ℝ) θ) := hcmp
        _ ≤ (D ^ 3 * ∏ i, hsin (frq (R : ℝ) q i)) * cosTr (gK β') (frq (R : ℝ) θ) :=
            mul_le_mul_of_nonneg_right hprod (hĜ _)
        _ = (∏ i, hsin (frq (R : ℝ) q i)) * (D ^ 3 * cosTr (gK β') (frq (R : ℝ) θ)) := by
            ring
    exact le_of_mul_le_mul_left h4 hpos
  -- the average over `A`
  have hvolA : volume.real A = 1 := by
    have h1 : ∀ i : Fin 3, ((fun _ : Fin 3 => (2 : ℝ)) i - (fun _ : Fin 3 => (1 : ℝ)) i) = 1 :=
      fun i => by norm_num
    rw [hA, measureReal_def, Real.volume_Icc_pi_toReal fun i => by norm_num,
      Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const_one]
  have hiA : IntegrableOn (fun θ : Space => cosTr (gK β') (frq (R : ℝ) θ)) A :=
    (integrableOn_fcube hcĜ (R : ℝ)).mono_set hAc
  have hicA : IntegrableOn (fun _ : Space => cosTr (gK β') (frq (R : ℝ) q)) A :=
    (integrableOn_fcube continuous_const (R : ℝ)).mono_set hAc
  have hconst : ∫ _ in A, cosTr (gK β') (frq (R : ℝ) q) = cosTr (gK β') (frq (R : ℝ) q) := by
    rw [setIntegral_const, hvolA, one_smul]
  have havg : cosTr (gK β') (frq (R : ℝ) q) ≤
      D ^ 3 * ∫ θ in A, cosTr (gK β') (frq (R : ℝ) θ) := by
    have h1 : ∫ _ in A, cosTr (gK β') (frq (R : ℝ) q) ≤
        ∫ θ in A, D ^ 3 * cosTr (gK β') (frq (R : ℝ) θ) :=
      setIntegral_mono_on hicA (Integrable.const_mul hiA (D ^ 3)) hAmeas hstep
    rw [hconst, integral_const_mul] at h1
    exact h1
  -- the mass of `A`
  have hbox := box_form_le (R := R) (L := 2) hβ' hle (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = R / (2 * 2) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * (m : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hm, ← ha] at hbox
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  have hmass : ∫ θ in A, cosTr (gK β') (frq (R : ℝ) θ) ≤
      8 * (2 * Real.pi) ^ 3 * (2 * ((2 : ℕ) : ℝ)) ^ 3 * X β R := by
    have h := setIntegral_le_kerForm hs hĜ hRr hcĜ hAmeas hAc (B := 8 / a ^ 6)
      (div_nonneg (by norm_num) (pow_pos ha0 6).le) (box m) (fun _ => 1) fun θ hθ => by
        have hw := box_weight_ge (R := R) (L := 2) hR (q := θ) fun i => by
          have h1 := hAmem θ hθ i
          rw [Nat.cast_ofNat]
          exact abs_le.mpr ⟨by linarith, h1.2⟩
        rw [← hm, ← ha] at hw
        have h1 : 1 ≤ 8 / a ^ 6 * specW (box m) (fun _ => 1) (frq (R : ℝ) θ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha0 6)]
          calc 1 * a ^ 6 = 8 * (a ^ 2 / 2) ^ 3 := by ring
            _ ≤ 8 * specW (box m) (fun _ => 1) (frq (R : ℝ) θ) := by linarith
        calc cosTr (gK β') (frq (R : ℝ) θ)
            ≤ 8 / a ^ 6 * specW (box m) (fun _ => 1) (frq (R : ℝ) θ) *
                cosTr (gK β') (frq (R : ℝ) θ) := le_mul_of_one_le_left (hĜ _) h1
          _ = 8 / a ^ 6 * (specW (box m) (fun _ => 1) (frq (R : ℝ) θ) *
                cosTr (gK β') (frq (R : ℝ) θ)) := mul_assoc _ _ _
    rw [kerForm_gK] at h
    exact h.trans hbox
  rw [← hD]
  unfold specDens
  rw [div_le_iff₀ hX]
  calc cosTr (gK β') (frq (R : ℝ) q)
      ≤ D ^ 3 * ∫ θ in A, cosTr (gK β') (frq (R : ℝ) θ) := havg
    _ ≤ D ^ 3 * (8 * (2 * Real.pi) ^ 3 * (2 * ((2 : ℕ) : ℝ)) ^ 3 * X β R) :=
        mul_le_mul_of_nonneg_left hmass (pow_nonneg hD0 3)
    _ = D ^ 3 * (8 * (2 * Real.pi) ^ 3 * (2 * ((2 : ℕ) : ℝ)) ^ 3) * X β R := by ring

/-! ### Slabs around the coordinate planes -/

/-- **The mass of a slab around a coordinate plane.** A continuous test
`φ ≤ 1` supported in `[-L, L]³` and in the slab
`|q_j| ≤ L / ((K + 2)(K + 3)² K)` has `K ∫ φ w_{β',R} ≤ 320000 (2π)³ L³ C`,
for every `R ≥ 2L` and every `β' ≤ β`, where `C` is the constant of the
sliding bound. -/
theorem freqInt_slab_le {β β' C : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) (hs : Summable (gK β'))
    (hS : SpatialComparison β) (hA : AxialRegular β)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    (j : Fin 3) {K L R : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hR : 2 * L ≤ R) {φ : Space → ℝ}
    (hφ : Continuous φ) (hφ1 : ∀ q, φ q ≤ 1) (hφL : SuppIn L φ)
    (hφj : ∀ q, φ q ≠ 0 → |q j| * (((K + 2) * (K + 3) ^ 2 * K : ℕ) : ℝ) ≤ L) :
    freqInt β β' R φ * K ≤ 320000 * (2 * Real.pi) ^ 3 * (L : ℝ) ^ 3 * C := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have hC1 : 1 ≤ C := one_le_sliding hβ hC
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hR1 : 1 ≤ R := by omega
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR1
  have hX : 0 < X β R := X_pos hβ R
  have hĜ : ∀ θ, 0 ≤ cosTr (gK β') θ := cosTr_gK_nonneg hβ' hs
  have hRa := cast_le_two_mul_div R hL
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = R / (2 * L) := ⟨_, rfl⟩
  rw [← hr] at hRa
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact (Nat.one_le_div_iff (by omega)).mpr hR
  have hrL : r * (2 * L) ≤ R := by
    rw [hr]
    exact Nat.div_mul_le_self R (2 * L)
  have hrR : r ≤ R := by nlinarith
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℕ, Kt = (K + 2) * (K + 3) ^ 2 * K := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Kt * r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * (r : ℝ) + 1 := ⟨_, rfl⟩
  rw [← ha] at hRa
  have ha0 : 0 < a := by
    rw [ha]
    positivity
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : Site → ℝ, h₂ = avgKer (segZ j M) (gK β') := ⟨_, rfl⟩
  have hs₂ : Summable h₂ := by
    rw [hh₂]
    exact summable_avgKer _ hs
  have hb0 : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * (M : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hcb : c * (2 * (M : ℝ) + 1) = 1 := by
    rw [hc]
    exact inv_mul_cancel₀ hb0.ne'
  have hcos₂ : ∀ θ : Fin 3 → ℝ, cosTr h₂ θ = c ^ 2 * dirSq M (θ j) * cosTr (gK β') θ :=
    fun θ => by
      rw [hh₂, cosTr_avgKer _ hs (gK_neg β'), card_segZ, specW_segZ, cast_two_mul_add_one, hc]
  have hpos₂ : ∀ θ, 0 ≤ cosTr h₂ θ := fun θ => by
    rw [hcos₂]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (dirSq_nonneg _ _)) (hĜ θ)
  have hscale := kerForm_segment_scale_le hβ' hle hS hA hC j hK hr1
  rw [← hKt, ← hM, ← hh₂] at hscale
  -- the weights on the support of `φ`
  have hpt : ∀ q ∈ fcube (R : ℝ), φ q * cosTr (gK β') (frq (R : ℝ) q) ≤
      16 / a ^ 6 * (specW (box r) (fun _ => 1) (frq (R : ℝ) q) * cosTr h₂ (frq (R : ℝ) q)) := by
    intro q _
    by_cases hq : φ q = 0
    · rw [hq, zero_mul]
      exact mul_nonneg (div_nonneg (by norm_num) (pow_pos ha0 6).le)
        (mul_nonneg (specW_nonneg _ _ _) (hpos₂ _))
    · have hw := box_weight_ge (R := R) (L := L) hR1 (hφL q hq)
      rw [← hr, ← ha] at hw
      have hd : ((2 * M + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ dirSq M (frq (R : ℝ) q j) := by
        refine dirSq_ge ?_
        have h3 := hφj q hq
        rw [← hKt] at h3
        have h4 : (r : ℝ) * (2 * L) ≤ R := by exact_mod_cast hrL
        have h5 : (M : ℝ) = (Kt : ℝ) * r := by
          rw [hM]
          exact Nat.cast_mul Kt r
        have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
        refine eight_mul_hsin_le hRr ?_
        rw [h5]
        nlinarith [h6, h4]
      rw [cast_two_mul_add_one] at hd
      have hĜq : 0 ≤ cosTr (gK β') (frq (R : ℝ) q) := hĜ _
      have hc2 : cosTr (gK β') (frq (R : ℝ) q) / 2 ≤ cosTr h₂ (frq (R : ℝ) q) := by
        rw [hcos₂]
        have h1 : c ^ 2 * ((2 * (M : ℝ) + 1) ^ 2 / 2) = 1 / 2 := by
          have h2 : (c * (2 * (M : ℝ) + 1)) ^ 2 = 1 := by rw [hcb, one_pow]
          linear_combination (1 / 2 : ℝ) * h2
        calc cosTr (gK β') (frq (R : ℝ) q) / 2
            = c ^ 2 * ((2 * (M : ℝ) + 1) ^ 2 / 2) * cosTr (gK β') (frq (R : ℝ) q) := by
              rw [h1]
              ring
          _ ≤ c ^ 2 * dirSq M (frq (R : ℝ) q j) * cosTr (gK β') (frq (R : ℝ) q) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (sq_nonneg c)) hĜq
      have hT : (a ^ 2 / 2) ^ 3 * (cosTr (gK β') (frq (R : ℝ) q) / 2) ≤
          specW (box r) (fun _ => 1) (frq (R : ℝ) q) * cosTr h₂ (frq (R : ℝ) q) :=
        mul_le_mul hw hc2 (div_nonneg hĜq zero_le_two) (specW_nonneg _ _ _)
      calc φ q * cosTr (gK β') (frq (R : ℝ) q)
          ≤ 1 * cosTr (gK β') (frq (R : ℝ) q) := mul_le_mul_of_nonneg_right (hφ1 q) hĜq
        _ ≤ 16 / a ^ 6 * (specW (box r) (fun _ => 1) (frq (R : ℝ) q) *
              cosTr h₂ (frq (R : ℝ) q)) := by
            rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha0 6)]
            calc cosTr (gK β') (frq (R : ℝ) q) * a ^ 6
                = 16 * ((a ^ 2 / 2) ^ 3 * (cosTr (gK β') (frq (R : ℝ) q) / 2)) := by ring
              _ ≤ 16 * (specW (box r) (fun _ => 1) (frq (R : ℝ) q) *
                    cosTr h₂ (frq (R : ℝ) q)) := by linarith
  have hmain := setIntegral_le_kerForm hs₂ hpos₂ hRr
    (hφ.mul ((continuous_cosTr hs).comp (continuous_frq (R : ℝ)))) (measurableSet_fcube _)
    subset_rfl (B := 16 / a ^ 6) (div_nonneg (by norm_num) (pow_pos ha0 6).le) (box r)
    (fun _ => 1) hpt
  -- the sizes
  have hXr : X β r ≤ X β R := X_mono hβ hrR
  have hXr0 : 0 ≤ X β r := (X_pos hβ r).le
  have hra : (r : ℝ) ≤ a / 2 := by
    rw [ha]
    linarith
  have hRr3 : (R : ℝ) ^ 3 * (r : ℝ) ^ 3 ≤ (L : ℝ) ^ 3 * a ^ 6 := by
    have h1 : (R : ℝ) * r ≤ L * a ^ 2 := by
      calc (R : ℝ) * r ≤ 2 * (L : ℝ) * a * (a / 2) :=
            mul_le_mul hRa hra (Nat.cast_nonneg r) (by positivity)
        _ = L * a ^ 2 := by ring
    calc (R : ℝ) ^ 3 * (r : ℝ) ^ 3 = ((R : ℝ) * r) ^ 3 := by ring
      _ ≤ ((L : ℝ) * a ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = (L : ℝ) ^ 3 * a ^ 6 := by ring
  have hπ : (0 : ℝ) ≤ 320000 * (2 * Real.pi) ^ 3 * C :=
    mul_nonneg (by positivity) hC0
  have h16 : (0 : ℝ) ≤ 16 / a ^ 6 * (2 * Real.pi * R) ^ 3 :=
    mul_nonneg (div_nonneg (by norm_num) (pow_pos ha0 6).le) (by positivity)
  rw [freqInt_eq_div, div_mul_eq_mul_div, div_le_iff₀ hX]
  calc (∫ q in fcube (R : ℝ), φ q * cosTr (gK β') (frq (R : ℝ) q)) * K
      ≤ 16 / a ^ 6 * ((2 * Real.pi * R) ^ 3 * kerForm h₂ (box r) (fun _ => 1)) * K :=
        mul_le_mul_of_nonneg_right hmain (Nat.cast_nonneg K)
    _ = 16 / a ^ 6 * (2 * Real.pi * R) ^ 3 * (kerForm h₂ (box r) (fun _ => 1) * K) := by ring
    _ ≤ 16 / a ^ 6 * (2 * Real.pi * R) ^ 3 * (20000 * C * ((r : ℝ) ^ 3 * X β r)) :=
        mul_le_mul_of_nonneg_left hscale h16
    _ = 320000 * (2 * Real.pi) ^ 3 * C * X β r * ((R : ℝ) ^ 3 * (r : ℝ) ^ 3 / a ^ 6) := by
        ring
    _ ≤ 320000 * (2 * Real.pi) ^ 3 * C * X β r * (L : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left
          (by rw [div_le_iff₀ (pow_pos ha0 6)]; exact hRr3) (mul_nonneg hπ hXr0)
    _ ≤ 320000 * (2 * Real.pi) ^ 3 * C * X β R * (L : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXr hπ) (by positivity)
    _ = 320000 * (2 * Real.pi) ^ 3 * (L : ℝ) ^ 3 * C * X β R := by ring

end HigherVoa.Ising
