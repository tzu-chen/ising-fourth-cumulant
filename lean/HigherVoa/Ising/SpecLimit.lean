module

public import HigherVoa.Ising.PlaneDensity
public import HigherVoa.Ising.SpecTest

/-!
# (spec) of Lemma 6.1: the density of the transform of the limiting measure

Lemma 6.1 of the manuscript begins: "The Fourier transform of `μ` has a
density `w` satisfying `w(q) ≥ c ∏ᵢ (1 + qᵢ²)⁻¹` almost everywhere." This file
proves it from the three published inputs, for the limit `μ = α δ₀ + k(x) dx`
of the measures `μ_R` along any radii `R_n → ∞` (`PairLimit`).

## The statement

`SpectralDensity α k w` says: `w ≥ 0` is measurable and locally integrable,
`w ≥ c ∏ᵢ (1 + qᵢ²)⁻¹` almost everywhere for some `c > 0`, and for every
Lipschitz `f` of compact support `|f̂|² w` is integrable with

`∫∫ f(x) f(y) μ(dy - x) dx = (2π)⁻³ ∫ |f̂(q)|² w(q) dq`.

The left side is `covForm α k f f`. This is the form in which Section 11
uses (spec): the covariance Hilbert space of `μ` is `L²(w dq / (2π)³)`.
`exists_spectralDensity` is the theorem.

## The proof

As in the manuscript, frequencies are compared before the critical limit
at each mesh. For each `n` a coupling `β'_n < β_c` is chosen so close to
`β_c` that the lower bound for the transform holds at the radius `R_n` and
the forms on the cube of radius `n R_n` are within one of the critical
ones (`MeshCouplings`). The measures `w_{β'_n, R_n}(q) dq` on `𝕋_{R_n}` have
bounded masses on cubes, so a subsequence converges vaguely to a regular
measure `ν` (`IsVagueBounded.exists_measure_tendsto`). The bounds of
`SpecDensity` pass to `ν`: the lower bound, the upper bound off the
coordinate planes, and the masses of slabs around the planes. So `ν` has a
density `w` (`PlaneDensity`), bounded below as stated.

The identification with the transform of `μ` is the last display of the
proof of Lemma 6.1 together with `SpecTest`: at each mesh the form of the
sampled test is `(2π)⁻³ ∫ |f̂_R|² w_{β',R}`; cut off at the frequency `m`,
this is within `K₁ / R + K₂ / m²` of `(2π)⁻³ ∫ tent_m |f̂|² w_{β',R}`, which
converges to `(2π)⁻³ ∫ tent_m |f̂|² dν`. The forms at `β'_n` and at `β_c`
differ by at most `M² / (R³ X_R)`. Letting `m → ∞` gives the integrability
of `|f̂|² w` and the identity.

Two points differ from the text. The manuscript proves that the limiting
measure charges no coordinate plane from the distant decay of `μ` and a
Cesàro average; here the plane masses are bounded at each mesh by the slab
bound of `SpectralLower`, which is that argument before the limit. The
manuscript's tests are Schwartz functions; here they are Lipschitz with
compact support.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace HigherVoa.Ising

/-! ### From a coupling below the critical one to the critical one -/

/-- The forms at two couplings differ, on bounded coefficients, by at most
the difference of the masses of a larger set. -/
theorem abs_gCross_sub_le {β β' : ℝ} (hβ' : 0 ≤ β') (hle : β' ≤ β) {S U : Finset Site}
    (hSU : S ⊆ U) {b : Site → ℝ} {M : ℝ} (hM : ∀ a, |b a| ≤ M) :
    |gCross β S b b - gCross β' S b b| ≤
      M ^ 2 * (gCross β U (fun _ => 1) (fun _ => 1) -
        gCross β' U (fun _ => 1) (fun _ => 1)) := by
  have hd : ∀ a z, 0 ≤ G β a z - G β' a z := fun a z => sub_nonneg.mpr (G_mono hβ' hle a z)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : gCross β S b b - gCross β' S b b =
      ∑ a ∈ S, ∑ z ∈ S, b a * b z * (G β a z - G β' a z) := by
    unfold gCross
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h2 : gCross β U (fun _ => 1) (fun _ => 1) - gCross β' U (fun _ => 1) (fun _ => 1) =
      ∑ a ∈ U, ∑ z ∈ U, (G β a z - G β' a z) := by
    unfold gCross
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h1, h2]
  calc |∑ a ∈ S, ∑ z ∈ S, b a * b z * (G β a z - G β' a z)|
      ≤ ∑ a ∈ S, ∑ z ∈ S, M ^ 2 * (G β a z - G β' a z) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hd a z), sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hM a) (hM z) (abs_nonneg _) hM0) (hd a z)
    _ ≤ ∑ a ∈ U, ∑ z ∈ U, M ^ 2 * (G β a z - G β' a z) :=
        (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hSU
          fun z _ _ => mul_nonneg (sq_nonneg M) (hd a z)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hSU fun a _ _ =>
            Finset.sum_nonneg fun z _ => mul_nonneg (sq_nonneg M) (hd a z))
    _ = M ^ 2 * ∑ a ∈ U, ∑ z ∈ U, (G β a z - G β' a z) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

theorem abs_scale_sub_le {a G G' D M r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hD : r ≤ D)
    (hGG : |G - G'| ≤ M ^ 2) : |a * (G / D) - a * G' / D| ≤ a * M ^ 2 * r⁻¹ := by
  have hD0 : 0 < D := lt_of_lt_of_le hr hD
  have e : a * (G / D) - a * G' / D = a * (G - G') / D := by ring
  rw [e, abs_div, abs_mul, abs_of_pos hD0, abs_of_nonneg ha, div_le_iff₀ hD0]
  calc a * |G - G'| ≤ a * M ^ 2 := mul_le_mul_of_nonneg_left hGG ha
    _ = a * M ^ 2 * r⁻¹ * r := (inv_mul_cancel_right₀ hr.ne' _).symm
    _ ≤ a * M ^ 2 * r⁻¹ * D :=
        mul_le_mul_of_nonneg_left hD
          (mul_nonneg (mul_nonneg ha (sq_nonneg M)) (inv_nonneg.mpr hr.le))

/-- **The critical form at a mesh and the cut-off integral at a nearby
coupling.** As `exists_abs_form_sub_freqInt_le`, with the form at the
coupling `β` in place of the form at `β'`, when the masses of a set `U`
containing the support differ by at most one between the two couplings. -/
theorem exists_abs_cov_sub_freqInt_le {β C : ℝ} (hβ : 0 ≤ β)
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    {f : Space → ℝ} (hf : Continuous f) {L : ℕ} (hfL : SuppIn L f) {Λ M : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖) (hM : ∀ x, |f x| ≤ M) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ K₁ : ℝ, ∀ (β' : ℝ) (R : ℕ) (U : Finset Site), 0 ≤ β' → β' ≤ β → Summable (gK β') →
      1 ≤ R → box (L * R) ⊆ U →
      gCross β U (fun _ => 1) (fun _ => 1) - 1 ≤ gCross β' U (fun _ => 1) (fun _ => 1) →
      |(2 * Real.pi) ^ 3 * (gCross β (box (L * R)) (scaled f R) (scaled f R) /
          ((R : ℝ) ^ 3 * X β R)) - freqInt β β' R (fun q => tent m q * specT f q)| ≤
        K₁ * (R : ℝ)⁻¹ + 3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C *
          ((L : ℝ) + 1) ^ 2 * (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2) := by
  obtain ⟨K₁, hK₁⟩ := exists_abs_form_sub_freqInt_le hβ hC hf hfL hΛ0 hΛ hM hm
  refine ⟨K₁ + (2 * Real.pi) ^ 3 * M ^ 2, fun β' R U hβ' hle hs hR hSU hU => ?_⟩
  have h1 := hK₁ β' R hβ' hle hs hR
  have hRr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hRr
  have hD : (R : ℝ) ≤ (R : ℝ) ^ 3 * X β R :=
    (le_self_pow₀ hRr (by norm_num)).trans
      (le_mul_of_one_le_right (pow_nonneg hR0.le 3) (one_le_X hβ R))
  have hGG : |gCross β (box (L * R)) (scaled f R) (scaled f R) -
      gCross β' (box (L * R)) (scaled f R) (scaled f R)| ≤ M ^ 2 := by
    refine (abs_gCross_sub_le hβ' hle hSU fun a => hM _).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (by linarith : gCross β U (fun _ => 1) (fun _ => 1) -
      gCross β' U (fun _ => 1) (fun _ => 1) ≤ 1) (sq_nonneg M)
    linarith
  have h2 := abs_scale_sub_le (a := (2 * Real.pi) ^ 3) (by positivity) hR0 hD hGG
  have e : (K₁ + (2 * Real.pi) ^ 3 * M ^ 2) * (R : ℝ)⁻¹ =
      K₁ * (R : ℝ)⁻¹ + (2 * Real.pi) ^ 3 * M ^ 2 * (R : ℝ)⁻¹ := by ring
  have habs1 := abs_le.mp h1
  have habs2 := abs_le.mp h2
  rw [e, abs_le]
  constructor <;> linarith [habs1.1, habs1.2, habs2.1, habs2.2]

/-! ### The couplings below the critical one -/

/-- The couplings `β'_n` below `β_c` chosen along the radii `R_n`: close
enough to `β_c` for the lower bound for the transform at the radius `R_n`
and for the forms on the cube of radius `n R_n`. -/
structure MeshCouplings (β c : ℝ) (R : ℕ → ℕ) (β' : ℕ → ℝ) : Prop where
  /-- Below the coupling `β`. -/
  mem : ∀ n, β' n ∈ Set.Ioo 0 β
  /-- The lower bound for the transform at the radius `R n`. -/
  lower : ∀ n, 2 ≤ R n → ∀ θ : Fin 3 → ℝ,
    c * X β (R n) ≤ cosTr (gK (β' n)) θ * ∏ i, (1 + (R n : ℝ) ^ 2 * hsin (θ i))
  /-- The masses of the cube of radius `n R_n` are within one. -/
  close : ∀ n, gCross β (box (n * R n)) (fun _ => 1) (fun _ => 1) - 1 <
    gCross (β' n) (box (n * R n)) (fun _ => 1) (fun _ => 1)

theorem exists_meshCouplings {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) (R : ℕ → ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ β' : ℕ → ℝ, MeshCouplings β c R β' := by
  obtain ⟨c, hc0, hlow⟩ := exists_transform_lower hcrit hS hT hSl
  have hβ0 : 0 < β := hcrit.1
  have hex : ∀ n : ℕ, ∃ b : ℝ, b ∈ Set.Ioo 0 β ∧
      (2 ≤ R n → ∀ θ : Fin 3 → ℝ,
        c * X β (R n) ≤ cosTr (gK b) θ * ∏ i, (1 + (R n : ℝ) ^ 2 * hsin (θ i))) ∧
      gCross β (box (n * R n)) (fun _ => 1) (fun _ => 1) - 1 <
        gCross b (box (n * R n)) (fun _ => 1) (fun _ => 1) := by
    intro n
    have h1 : ∀ᶠ b in 𝓝[<] β, b ∈ Set.Ioo 0 β := Ioo_mem_nhdsLT hβ0
    have h2 : ∀ᶠ b in 𝓝[<] β, 2 ≤ R n → ∀ θ : Fin 3 → ℝ,
        c * X β (R n) ≤ cosTr (gK b) θ * ∏ i, (1 + (R n : ℝ) ^ 2 * hsin (θ i)) := by
      by_cases h : 2 ≤ R n
      · exact (hlow (R n) h).mono fun b hb _ => hb
      · exact Filter.Eventually.of_forall fun b h' => absurd h' h
    have h3 : ∀ᶠ b in 𝓝[<] β, gCross β (box (n * R n)) (fun _ => 1) (fun _ => 1) - 1 <
        gCross b (box (n * R n)) (fun _ => 1) (fun _ => 1) :=
      (tendsto_gCross_left hβ0 _ _ _).eventually (lt_mem_nhds (sub_one_lt _))
    exact (h1.and (h2.and h3)).exists
  choose β' h1 h2 h3 using hex
  exact ⟨c, hc0, β', h1, h2, h3⟩

namespace MeshCouplings

variable {β c : ℝ} {R : ℕ → ℕ} {β' : ℕ → ℝ}

theorem nonneg (h : MeshCouplings β c R β') (n : ℕ) : 0 ≤ β' n := (h.mem n).1.le

theorem le (h : MeshCouplings β c R β') (n : ℕ) : β' n ≤ β := (h.mem n).2.le

theorem summable (h : MeshCouplings β c R β') (hcrit : IsCritical β) (n : ℕ) :
    Summable (gK (β' n)) :=
  summable_gK_of_chi_lt_top (h.nonneg n) (hcrit.2.1 _ (h.nonneg n) (h.mem n).2)

/-- The densities at the meshes have bounded masses on cubes. -/
theorem isVagueBounded (h : MeshCouplings β c R β') (hcrit : IsCritical β) :
    IsVagueBounded fun n g => freqInt β (β' n) (R n) g where
  add n f g hf _ hg _ := freqInt_add (h.summable hcrit n) β (R n) hf hg
  smul n a f _ _ := freqInt_smul β (β' n) (R n) a f
  nonneg n f _ _ hf0 := freqInt_nonneg hcrit.1.le (h.nonneg n) (h.summable hcrit n) (R n) hf0
  bound L := ⟨8 * (2 * Real.pi) ^ 3 * (2 * ((L + 1 : ℕ) : ℝ)) ^ 3, fun n f M hf hfL hM => by
    show |freqInt β (β' n) (R n) f| ≤ _
    by_cases hRn : 1 ≤ R n
    · exact abs_freqInt_le (h.nonneg n) (h.le n) (h.summable hcrit n) hRn (Nat.le_add_left 1 L)
        hf (hfL.mono (Nat.cast_le.mpr (Nat.le_succ L))) hM
    · have h0 : R n = 0 := by omega
      rw [h0, freqInt_radius_zero, abs_zero]
      exact mul_nonneg (by positivity) ((abs_nonneg _).trans (hM 0))⟩

variable {φ : ℕ → ℕ} {ν : Measure Space}

/-- The lower bound passes to the vague limit. -/
theorem le_integral (h : MeshCouplings β c R β') (hcrit : IsCritical β)
    (hRφ : Tendsto (fun n => R (φ n)) atTop atTop)
    (hν : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => freqInt β (β' (φ n)) (R (φ n)) g) atTop (𝓝 (∫ x, g x ∂ν)))
    {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ q, 0 ≤ f q) :
    c * ∫ q, f q * lorentz q ≤ ∫ q, f q ∂ν := by
  obtain ⟨L, hfL⟩ := exists_suppIn hfc
  refine ge_of_tendsto (hν f hf hfc) ?_
  filter_upwards [hRφ.eventually_ge_atTop (max 2 L)] with n hn
  have h2 : 2 ≤ R (φ n) := (le_max_left _ _).trans hn
  have h3 : (L : ℝ) ≤ R (φ n) := by exact_mod_cast (le_max_right _ _).trans hn
  have hL : (L : ℝ) ≤ Real.pi * R (φ n) :=
    h3.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [Real.two_le_pi]))
  exact le_freqInt hcrit.1.le (h.nonneg _) (h.summable hcrit _) (by omega) (h.lower _ h2) hf hf0
    hfL hL

/-- The upper bound off the coordinate planes passes to the vague limit. -/
theorem integral_le (h : MeshCouplings β c R β') (hcrit : IsCritical β)
    (hT : ∀ b, 0 ≤ b → b < β → TransferMoments b)
    (hRφ : Tendsto (fun n => R (φ n)) atTop atTop)
    (hν : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => freqInt β (β' (φ n)) (R (φ n)) g) atTop (𝓝 (∫ x, g x ∂ν)))
    {δ : ℝ} (hδ : 0 < δ) {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ q, 0 ≤ f q) (hfδ : ∀ q, f q ≠ 0 → ∀ i, δ ≤ |q i|) :
    ∫ q, f q ∂ν ≤ (1 + Real.pi ^ 2 / δ ^ 2) ^ 3 *
      (8 * (2 * Real.pi) ^ 3 * (2 * ((2 : ℕ) : ℝ)) ^ 3) * ∫ q, f q := by
  obtain ⟨Cδ, hCδ⟩ : ∃ Cδ : ℝ, Cδ = (1 + Real.pi ^ 2 / δ ^ 2) ^ 3 *
      (8 * (2 * Real.pi) ^ 3 * (2 * ((2 : ℕ) : ℝ)) ^ 3) := ⟨_, rfl⟩
  rw [← hCδ]
  have hCδ0 : 0 ≤ Cδ := by
    rw [hCδ]
    positivity
  have hint : Integrable f := hf.integrable_of_hasCompactSupport hfc
  refine le_of_tendsto (hν f hf hfc) ?_
  filter_upwards [hRφ.eventually_ge_atTop 1] with n hn
  calc freqInt β (β' (φ n)) (R (φ n)) f
      ≤ ∫ q in fcube (R (φ n) : ℝ), f q * Cδ := by
        show ∫ q in fcube (R (φ n) : ℝ), f q * specDens β (β' (φ n)) (R (φ n)) q ≤ _
        refine setIntegral_mono_on (integrableOn_mul_specDens (h.summable hcrit _) β _ hf)
          (hint.mul_const Cδ).integrableOn (measurableSet_fcube _) fun q hq => ?_
        by_cases hq0 : f q = 0
        · simp only [hq0, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left ((specDens_le_off_planes (h.nonneg _) (h.le _)
            (h.summable hcrit _) (hT _ (h.nonneg _) (h.mem _).2) hn hδ hq
            (hfδ q hq0)).trans_eq hCδ.symm) (hf0 q)
    _ ≤ ∫ q, f q * Cδ := setIntegral_le_integral (hint.mul_const Cδ)
        (Filter.Eventually.of_forall fun q => mul_nonneg (hf0 q) hCδ0)
    _ = Cδ * ∫ q, f q := by rw [integral_mul_const, mul_comm]

/-- The bound on the slabs around the coordinate planes passes to the vague
limit. -/
theorem integral_slab_le (h : MeshCouplings β c R β') (hcrit : IsCritical β)
    (hS : SpatialComparison β) (hA : AxialRegular β) {C : ℝ}
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    (hRφ : Tendsto (fun n => R (φ n)) atTop atTop)
    (hν : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => freqInt β (β' (φ n)) (R (φ n)) g) atTop (𝓝 (∫ x, g x ∂ν)))
    (j : Fin 3) {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) {g : Space → ℝ} (hg : Continuous g)
    (hg1 : ∀ q, g q ≤ 1) (hgL : SuppIn L g)
    (hgj : ∀ q, g q ≠ 0 → |q j| * (((K + 2) * (K + 3) ^ 2 * K : ℕ) : ℝ) ≤ L) :
    (∫ q, g q ∂ν) * K ≤ 320000 * (2 * Real.pi) ^ 3 * (L : ℝ) ^ 3 * C := by
  refine le_of_tendsto ((hν g hg hgL.hasCompactSupport).mul_const (K : ℝ)) ?_
  filter_upwards [hRφ.eventually_ge_atTop (2 * L)] with n hn
  exact freqInt_slab_le (h.nonneg _) (h.le _) (h.summable hcrit _) hS hA hC j hK hL hn hg hg1
    hgL hgj

/-- **The form of the limiting measure and the cut-off integrals of the
transform.** For a Lipschitz test `f` supported in `[-L, L]³`,
`|(2π)³ μ(f ⋆ f̃) - ∫ tent_m |f̂|² dν| ≤ 3 π² (2π)³ Λ² C (L+1)² (2L+3)³ / m²`. -/
theorem abs_cov_sub_integral_le (h : MeshCouplings β c R β') (hcrit : IsCritical β) {C : ℝ}
    (hC : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2)
    {α : ℝ} {k : Space → ℝ} (hμ : PairLimit β R α k) (hR : Tendsto R atTop atTop)
    (hφ : StrictMono φ)
    (hν : ∀ g : Space → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun n => freqInt β (β' (φ n)) (R (φ n)) g) atTop (𝓝 (∫ x, g x ∂ν)))
    {f : Space → ℝ} (hf : Continuous f) {L : ℕ} (hfL : SuppIn L f) {Λ M : ℝ} (hΛ0 : 0 ≤ Λ)
    (hΛ : ∀ x y : Space, |f x - f y| ≤ Λ * ‖x - y‖) (hM : ∀ x, |f x| ≤ M) {m : ℕ}
    (hm : 1 ≤ m) :
    |(2 * Real.pi) ^ 3 * covForm α k f f - ∫ q, tent m q * specT f q ∂ν| ≤
      3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
        (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2) := by
  have hβ : 0 ≤ β := hcrit.1.le
  have hfc := hfL.hasCompactSupport
  have hRφ : Tendsto (fun n => R (φ n)) atTop atTop := hR.comp hφ.tendsto_atTop
  obtain ⟨K₁, hK₁⟩ := exists_abs_cov_sub_freqInt_le hβ hC hf hfL hΛ0 hΛ hM hm
  have hcT : Continuous fun q => tent (m : ℝ) q * specT f q :=
    (continuous_tent _).mul (continuous_specT hf hfc)
  have hlimF := hν _ hcT (suppIn_tent_mul_nat hm _).hasCompactSupport
  have hlimA : Tendsto (fun n => (2 * Real.pi) ^ 3 *
      (gCross β (box (L * R (φ n))) (scaled f (R (φ n))) (scaled f (R (φ n))) /
        ((R (φ n) : ℝ) ^ 3 * X β (R (φ n))))) atTop
      (𝓝 ((2 * Real.pi) ^ 3 * covForm α k f f)) :=
    ((hμ.tendsto_cross hβ hR hf hf hfL hfL).comp hφ.tendsto_atTop).const_mul _
  have hlimR : Tendsto (fun n => ((R (φ n) : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hRφ)
  have hlim1 := (hlimA.sub hlimF).abs
  have hlim2 : Tendsto (fun n => K₁ * ((R (φ n) : ℕ) : ℝ)⁻¹ +
      3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
        (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2)) atTop
      (𝓝 (K₁ * 0 + 3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * Λ ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
        (2 * (L : ℝ) + 3) ^ 3 / (m : ℝ) ^ 2))) :=
    (hlimR.const_mul K₁).add_const _
  rw [mul_zero, zero_add] at hlim2
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [hRφ.eventually_ge_atTop 1, eventually_ge_atTop L] with n hn hnL
  exact hK₁ (β' (φ n)) (R (φ n)) (box (φ n * R (φ n))) (h.nonneg _) (h.le _)
    (h.summable hcrit _) hn (box_subset (Nat.mul_le_mul_right _ (hnL.trans (hφ.id_le n))))
    (h.close (φ n)).le

end MeshCouplings

/-! ### (spec) -/

/-- **The density of the transform of the limiting measure**, (spec) of
Lemma 6.1. The function `w ≥ 0` is measurable and locally integrable,
`w(q) ≥ c ∏ᵢ (1 + qᵢ²)⁻¹` almost everywhere, and the covariance form of the
measure `α δ₀ + k(x) dx` on a Lipschitz test `f` of compact support is
`(2π)⁻³ ∫ |f̂(q)|² w(q) dq`, where `f̂(q) = ∫ f(x) e^{i q·x} dx`. -/
structure SpectralDensity (α : ℝ) (k : Space → ℝ) (w : Space → ℝ) : Prop where
  /-- Measurability. -/
  measurable : Measurable w
  /-- Nonnegativity. -/
  nonneg : ∀ q, 0 ≤ w q
  /-- Local integrability. -/
  locallyIntegrable : LocallyIntegrable w
  /-- The lower bound (spec). -/
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᵐ q, c * lorentz q ≤ w q
  /-- `|f̂|² w` is integrable. -/
  integrable : ∀ (f : Space → ℝ) (Kf : ℝ≥0), LipschitzWith Kf f → HasCompactSupport f →
    Integrable fun q => w q * specT f q
  /-- The covariance form is the integral of `|f̂|²` against `w dq / (2π)³`. -/
  form : ∀ (f : Space → ℝ) (Kf : ℝ≥0), LipschitzWith Kf f → HasCompactSupport f →
    covForm α k f f = ((2 * Real.pi) ^ 3)⁻¹ * ∫ q, w q * specT f q

/-- **(spec) of Lemma 6.1 from the three published inputs.** At the
critical coupling, the limit `α δ₀ + k(x) dx` of the measures `μ_R` along
radii tending to infinity has a transform with a density `w`, and
`w(q) ≥ c ∏ᵢ (1 + qᵢ²)⁻¹` almost everywhere. -/
theorem exists_spectralDensity {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) {R : ℕ → ℕ}
    {α : ℝ} {k : Space → ℝ} (hμ : PairLimit β R α k) (hR : Tendsto R atTop atTop) :
    ∃ w : Space → ℝ, SpectralDensity α k w := by
  have hA : AxialRegular β := AxialRegular.of_transferMoments_below hcrit.1 hT
  obtain ⟨c, hc0, β', hmesh⟩ := exists_meshCouplings hcrit hS hT hSl R
  obtain ⟨C, hC⟩ := hSl
  obtain ⟨φ, hφ, ν, hνreg, hν⟩ := (hmesh.isVagueBounded hcrit).exists_measure_tendsto
  have hRφ : Tendsto (fun n => R (φ n)) atTop atTop := hR.comp hφ.tendsto_atTop
  -- the coordinate planes are null
  have hplane : ∀ j : Fin 3, ν {q : Space | q j = 0} = 0 := fun j =>
    measure_plane_eq_zero j fun m =>
      ⟨320000 * (2 * Real.pi) ^ 3 * ((2 * (m + 1) : ℕ) : ℝ) ^ 3 * C, fun K hK => by
        have hKt : 0 < (K + 2) * (K + 3) ^ 2 * K :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by positivity)) hK
        have hKt0 : (0 : ℝ) < (((K + 2) * (K + 3) ^ 2 * K : ℕ) : ℝ) := by exact_mod_cast hKt
        have hL0 : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by
          have hpos : 0 < 2 * (m + 1) := by omega
          exact_mod_cast hpos
        exact ⟨((2 * (m + 1) : ℕ) : ℝ) / (((K + 2) * (K + 3) ^ 2 * K : ℕ) : ℝ),
          div_pos hL0 hKt0, fun g hg hg1 hgL hgj =>
            hmesh.integral_slab_le hcrit hS hA hC hRφ hν j hK (by omega) hg hg1 hgL
              fun q hq => (le_div_iff₀ hKt0).mp (hgj q hq)⟩⟩
  -- absolute continuity
  have hac : ν ≪ volume := absolutelyContinuous_of_planes hplane fun δ hδ =>
    ⟨(1 + Real.pi ^ 2 / δ ^ 2) ^ 3 * (8 * (2 * Real.pi) ^ 3 * (2 * ((2 : ℕ) : ℝ)) ^ 3),
      by positivity, fun f hf hfc hf0 hfδ =>
        hmesh.integral_le hcrit hT hRφ hν hδ hf hfc hf0 hfδ⟩
  -- the transform of a Lipschitz test is square integrable against `ν`
  have hfacts : ∀ (f : Space → ℝ) (Kf : ℝ≥0), LipschitzWith Kf f → HasCompactSupport f →
      Integrable (specT f) ν ∧ ∫ q, specT f q ∂ν = (2 * Real.pi) ^ 3 * covForm α k f f := by
    intro f Kf hLip hfc
    have hf : Continuous f := hLip.continuous
    obtain ⟨L, hfL⟩ := exists_suppIn hfc
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfc
    have hΛ : ∀ x y : Space, |f x - f y| ≤ (Kf : ℝ) * ‖x - y‖ := fun x y => by
      have h0 := hLip.dist_le_mul x y
      rwa [Real.dist_eq, dist_eq_norm] at h0
    exact integrable_and_integral_eq_of_tent (continuous_specT hf hfc) (specT_nonneg f)
      (K := 3 * (Real.pi ^ 2 * (2 * Real.pi) ^ 3 * (Kf : ℝ) ^ 2 * C * ((L : ℝ) + 1) ^ 2 *
        (2 * (L : ℝ) + 3) ^ 3))
      fun m hm => (hmesh.abs_cov_sub_integral_le hcrit hC hμ hR hφ hν hf hfL Kf.coe_nonneg hΛ
        (fun x => hM x) hm).trans (mul_div_assoc _ _ _).symm.le
  refine ⟨fun q => (ν.rnDeriv volume q).toReal,
    (Measure.measurable_rnDeriv _ _).ennreal_toReal, fun q => ENNReal.toReal_nonneg,
    ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    refine integrable_toReal_of_lintegral_ne_top
      (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    rw [Measure.setLIntegral_rnDeriv hac]
    exact (isCompact_closedBall x 1).measure_lt_top.ne
  · refine ⟨c, hc0, ae_le_rnDeriv_of_integral_le hac (continuous_const.mul continuous_lorentz)
      (fun q => mul_nonneg hc0.le (lorentz_pos q).le) fun f hf hfc hf0 => ?_⟩
    have e : ∫ x, f x * (c * lorentz x) = c * ∫ x, f x * lorentz x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show f x * (c * lorentz x) = c * (f x * lorentz x)
      ring
    exact (le_of_eq e).trans (hmesh.le_integral hcrit hRφ hν hf hfc hf0)
  · intro f Kf hLip hfc
    exact (integrable_rnDeriv_smul_iff hac).mpr (hfacts f Kf hLip hfc).1
  · intro f Kf hLip hfc
    rw [integral_toReal_rnDeriv_mul hac, (hfacts f Kf hLip hfc).2,
      inv_mul_cancel_left₀ (by positivity)]

end HigherVoa.Ising
