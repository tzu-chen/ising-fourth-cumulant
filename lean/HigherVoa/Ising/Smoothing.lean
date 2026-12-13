module

public import HigherVoa.Ising.Atom
public import HigherVoa.Ising.PairExistence
public import HigherVoa.Ising.PredictionLimit
public import HigherVoa.Ising.SpectralLower

/-!
# The smoothing bound of Lemma 6.1 from the published inputs

This is the conclusion (smooth) of Lemma 6.1 of the manuscript, for the
average over a lattice cube: at a critical coupling with the inputs (I1)-(I3),
for every `η > 0` there is `C` such that for every radius `R ≥ 2`, every
`m ≥ η R` and every finitely supported `b`,

`‖A_m b‖²_{ℓ²} ≤ C G(b, b) / X_R`,

where `A_m` is the average over the cube of radius `m` about each site.

The proof is the last paragraph of the proof of Lemma 6.1, at a coupling
below the critical one and then in the limit of the coupling. The left side
is the form of the identity kernel averaged over the differences of the
cube (`sum_sq_boxAvg_le`), whose transform is a product of squared Dirichlet
sums and is at most `8 η⁻⁶ ∏ᵢ (1 + R² sin² (θᵢ/2))⁻¹` (`cosTr_boxKer_le`). The
lower bound `exists_transform_lower` for the transform of the pair function
and the comparison of kernels `kerForm_le_of_cosTr_le` give the inequality
below the critical coupling, and the pair form is left continuous in the
coupling.

With Lemma 6.2 (`projectLimit_of_smoothBound`) and Corollary 7.2
(`PairLimit.tightAlong`) this gives (project) and (tight) along every
sequence of radii with a limiting pair measure, and in particular along the
sequence of the argument by contradiction.

## Main statements

* `sum_sq_boxAvg_le`: the `ℓ²` norm of a cube average as a form.
* `cosTr_boxKer_le`: the transform of the averaged identity kernel.
* `smooth_of_inputs`: (smooth) at every radius `R ≥ 2`.
* `smoothBound_of_inputs`: **(smooth) of Lemma 6.1**, as `SmoothBound`.
* `projectLimit_of_inputs`, `tightAlong_of_inputs`: (project) and (tight).
* `exists_pairLimit_tightAlong`: the subsequence of Lemma 5.1 with (smooth),
  (project) and (tight).
* `exists_tight_of_not_pointwiseOn`: the sequence of the argument by
  contradiction with (smooth), (project) and (tight).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace HigherVoa.Ising

/-! ### The norm of a cube average as a form -/

/-- The sum of the squares of a cube average, over any finite set of sites,
is at most the form of the identity kernel averaged over the differences of
the cube. -/
theorem sum_sq_boxAvg_le (m : ℕ) {U : Finset Site} {b : Site → ℝ}
    (hb : ∀ x, x ∉ U → b x = 0) (T : Finset Site) :
    ∑ x ∈ T, boxAvg m b x ^ 2 ≤ kerForm (avgKer (box m) deltaKer) U b := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((2 * (m : ℝ) + 1) ^ 3)⁻¹ := ⟨_, rfl⟩
  -- the squares of the average
  have hsq : ∀ z : Site, boxAvg m b z ^ 2 =
      c ^ 2 * ∑ y ∈ box m, ∑ y' ∈ box m, b (z + y) * b (z + y') := by
    intro z
    rw [boxAvg, ← hc, mul_pow, sq (∑ y ∈ box m, b (z + y)), Finset.sum_mul_sum]
  -- the products of two translates
  have hH : ∀ y y' : Site, Summable fun x : Site => b x * b (x - y + y') := fun y y' =>
    summable_of_ne_finset_zero (s := U) fun x hx => by rw [hb x hx, zero_mul]
  have hfun : ∀ y y' : Site, (fun z : Site => b (z + y) * b (z + y')) =
      fun z => (fun x : Site => b x * b (x - y + y')) (z + y) := by
    intro y y'
    funext z
    change b (z + y) * b (z + y') = b (z + y) * b (z + y - y + y')
    rw [add_sub_cancel_right]
  have hsm : ∀ y y' : Site, Summable fun z : Site => b (z + y) * b (z + y') := by
    intro y y'
    rw [hfun y y']
    exact summable_shift (hH y y') y
  have hterm : ∀ y y' : Site,
      ∑' z : Site, b (z + y) * b (z + y') = ∑ x ∈ U, b x * b (x - y + y') := by
    intro y y'
    calc ∑' z : Site, b (z + y) * b (z + y')
        = ∑' z : Site, (fun x : Site => b x * b (x - y + y')) (z + y) := by rw [hfun y y']
      _ = ∑' x : Site, b x * b (x - y + y') :=
          (Equiv.addRight y).tsum_eq fun x : Site => b x * b (x - y + y')
      _ = ∑ x ∈ U, b x * b (x - y + y') :=
          tsum_eq_sum fun x hx => by rw [hb x hx, zero_mul]
  have hsm1 : ∀ y ∈ box m, Summable fun z : Site => ∑ y' ∈ box m, b (z + y) * b (z + y') :=
    fun y _ => summable_sum fun y' _ => hsm y y'
  have hT1 : ∑' z : Site, ∑ y ∈ box m, ∑ y' ∈ box m, b (z + y) * b (z + y') =
      ∑ y ∈ box m, ∑' z : Site, ∑ y' ∈ box m, b (z + y) * b (z + y') :=
    Summable.tsum_finsetSum hsm1
  have hT2 : ∀ y ∈ box m, ∑' z : Site, ∑ y' ∈ box m, b (z + y) * b (z + y') =
      ∑ y' ∈ box m, ∑' z : Site, b (z + y) * b (z + y') := fun y _ =>
    Summable.tsum_finsetSum fun y' _ => hsm y y'
  have hsummable : Summable fun z : Site => boxAvg m b z ^ 2 :=
    ((summable_sum hsm1).mul_left (c ^ 2)).congr fun z => (hsq z).symm
  -- the form of the averaged identity kernel
  have hδ : ∀ x x' y y' : Site,
      deltaKer (x' - x + (y' - y)) = if x' = x - y' + y then 1 else 0 := by
    intro x x' y y'
    have hiff : x' - x + (y' - y) = 0 ↔ x' = x - y' + y := by
      constructor
      · intro h
        linear_combination h
      · intro h
        linear_combination h
    rw [deltaKer]
    by_cases h : x' = x - y' + y
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun h0 => h (hiff.mp h0)]
  have hinner : ∀ x y y' : Site,
      ∑ x' ∈ U, b x * b x' * deltaKer (x' - x + (y' - y)) = b x * b (x - y' + y) := by
    intro x y y'
    have h1 : ∀ x' ∈ U, b x * b x' * deltaKer (x' - x + (y' - y)) =
        if x' = x - y' + y then b x * b x' else 0 := fun x' _ => by
      rw [hδ]
      by_cases h : x' = x - y' + y
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    by_cases hw : x - y' + y ∈ U
    · rw [ite_eq_left hw]
    · rw [ite_eq_right hw, hb _ hw, mul_zero]
  have hker : kerForm (avgKer (box m) deltaKer) U b =
      c ^ 2 * ∑ y ∈ box m, ∑ y' ∈ box m, ∑ x ∈ U, b x * b (x - y' + y) := by
    have hfun' : avgKer (box m) deltaKer = fun z : Site =>
        c ^ 2 * ∑ y ∈ box m, ∑ y' ∈ box m, deltaKer (z + (y' - y)) := by
      funext z
      rw [avgKer, card_box_cast, ← hc]
    have e1 := kerForm_const_mul (c ^ 2)
      (fun z : Site => ∑ y ∈ box m, ∑ y' ∈ box m, deltaKer (z + (y' - y))) U b
    have e2 := kerForm_sum (box m)
      (fun (y : Site) (z : Site) => ∑ y' ∈ box m, deltaKer (z + (y' - y))) U b
    have e3 : ∀ y ∈ box m,
        kerForm (fun z : Site => ∑ y' ∈ box m, deltaKer (z + (y' - y))) U b =
          ∑ y' ∈ box m, kerForm (fun z : Site => deltaKer (z + (y' - y))) U b := fun y _ =>
      kerForm_sum (box m) (fun (y' : Site) (z : Site) => deltaKer (z + (y' - y))) U b
    have e4 : ∀ y y' : Site, kerForm (fun z : Site => deltaKer (z + (y' - y))) U b =
        ∑ x ∈ U, b x * b (x - y' + y) := fun y y' => by
      rw [kerForm]
      exact Finset.sum_congr rfl fun x _ => hinner x y y'
    rw [hfun', e1, e2, Finset.sum_congr rfl e3]
    congr 1
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => e4 y y'
  calc ∑ x ∈ T, boxAvg m b x ^ 2 ≤ ∑' z : Site, boxAvg m b z ^ 2 :=
        hsummable.sum_le_tsum T fun z _ => sq_nonneg _
    _ = c ^ 2 * ∑' z : Site, ∑ y ∈ box m, ∑ y' ∈ box m, b (z + y) * b (z + y') := by
        rw [tsum_congr hsq, tsum_mul_left]
    _ = c ^ 2 * ∑ y ∈ box m, ∑ y' ∈ box m, ∑ x ∈ U, b x * b (x - y + y') := by
        rw [hT1, Finset.sum_congr rfl hT2]
        congr 1
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => hterm y y'
    _ = c ^ 2 * ∑ y' ∈ box m, ∑ y ∈ box m, ∑ x ∈ U, b x * b (x - y + y') := by
        rw [Finset.sum_comm]
    _ = kerForm (avgKer (box m) deltaKer) U b := hker.symm

/-! ### The transform of the averaged identity kernel -/

/-- One coordinate of the transform: the normalized squared Dirichlet sum of
half-length `m ≥ η R` against the weight `η² (1 + R² sin² (t/2))`. -/
theorem dirSq_weight_le {m R : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm : η * (R : ℝ) ≤ m) (t : ℝ) :
    ((2 * (m : ℝ) + 1)⁻¹) ^ 2 * dirSq m t * (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin t)) ≤ 2 := by
  have hN : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hN2 : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 2 := pow_pos hN 2
  have h1 : dirSq m t ≤ (2 * (m : ℝ) + 1) ^ 2 := by
    have h := dirSq_le m t
    rw [cast_two_mul_add_one] at h
    exact h
  have h2 := dirSq_mul_hsin_le m t
  have h3 := hsin_nonneg t
  have h4 := dirSq_nonneg m t
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1
  have h5 : η ^ 2 * (R : ℝ) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 := by
    have h6 : η * (R : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      have h7 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hη0.le (Nat.cast_nonneg R)) h6 2
  have h8 : dirSq m t * η ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 := by
    have h9 := mul_le_mul_of_nonneg_left hη2 h4
    linarith
  have h10 : dirSq m t * (η ^ 2 * (R : ℝ) ^ 2 * hsin t) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
    calc dirSq m t * (η ^ 2 * (R : ℝ) ^ 2 * hsin t)
        = η ^ 2 * (R : ℝ) ^ 2 * (dirSq m t * hsin t) := by ring
      _ ≤ (2 * (m : ℝ) + 1) ^ 2 * 1 := mul_le_mul h5 h2 (mul_nonneg h4 h3) hN2.le
      _ = (2 * (m : ℝ) + 1) ^ 2 := mul_one _
  have h11 : dirSq m t * (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin t)) ≤
      2 * (2 * (m : ℝ) + 1) ^ 2 := by
    calc dirSq m t * (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin t))
        = dirSq m t * η ^ 2 + dirSq m t * (η ^ 2 * (R : ℝ) ^ 2 * hsin t) := by ring
      _ ≤ 2 * (2 * (m : ℝ) + 1) ^ 2 := by linarith
  calc ((2 * (m : ℝ) + 1)⁻¹) ^ 2 * dirSq m t * (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin t))
      = ((2 * (m : ℝ) + 1)⁻¹) ^ 2 * (dirSq m t * (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin t))) := by
        ring
    _ ≤ ((2 * (m : ℝ) + 1)⁻¹) ^ 2 * (2 * (2 * (m : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h11 (sq_nonneg _)
    _ = 2 := by
        rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hN2.ne', mul_one]

/-- The transform of the identity kernel averaged over the differences of a
cube. -/
theorem cosTr_boxKer (m : ℕ) (θ : Fin 3 → ℝ) :
    cosTr (avgKer (box m) deltaKer) θ =
      ∏ i, ((2 * (m : ℝ) + 1)⁻¹) ^ 2 * dirSq m (θ i) := by
  have hsp : specW (box m) (fun _ => 1) θ = ∏ i, dirSq m (θ i) := specW_cubeZ m θ
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (2 * (m : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hcube : ((2 * (m : ℝ) + 1) ^ 3)⁻¹ = c ^ 3 := by rw [hc, inv_pow]
  rw [cosTr_avgKer (box m) summable_deltaKer deltaKer_neg, cosTr_deltaKer, hsp, card_box_cast,
    hcube, ← hc, Fin.prod_univ_three, Fin.prod_univ_three]
  ring

theorem cosTr_boxKer_nonneg (m : ℕ) (θ : Fin 3 → ℝ) :
    0 ≤ cosTr (avgKer (box m) deltaKer) θ := by
  rw [cosTr_boxKer]
  exact Finset.prod_nonneg fun i _ => mul_nonneg (sq_nonneg _) (dirSq_nonneg _ _)

/-- The transform of the averaged identity kernel of a cube of radius
`m ≥ η R` is at most `8 η⁻⁶ ∏ᵢ (1 + R² sin² (θᵢ/2))⁻¹`. -/
theorem cosTr_boxKer_le {m R : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hm : η * (R : ℝ) ≤ m) (θ : Fin 3 → ℝ) :
    cosTr (avgKer (box m) deltaKer) θ *
      (η ^ 6 * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i))) ≤ 8 := by
  have hfac : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ((2 * (m : ℝ) + 1)⁻¹) ^ 2 * dirSq m (θ i) *
        (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin (θ i))) ≤ 2 :=
    fun i _ => dirSq_weight_le hη0 hη1 hm (θ i)
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      0 ≤ ((2 * (m : ℝ) + 1)⁻¹) ^ 2 * dirSq m (θ i) *
        (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin (θ i))) := fun i _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (dirSq_nonneg _ _))
      (mul_nonneg (sq_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hsin_nonneg _))))
  have hprod := Finset.prod_le_prod₀ hnn hfac
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have heq : cosTr (avgKer (box m) deltaKer) θ *
      (η ^ 6 * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i))) =
      ∏ i, (((2 * (m : ℝ) + 1)⁻¹) ^ 2 * dirSq m (θ i) *
        (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin (θ i)))) := by
    rw [cosTr_boxKer, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
    ring
  rw [heq]
  calc ∏ i, (((2 * (m : ℝ) + 1)⁻¹) ^ 2 * dirSq m (θ i) *
        (η ^ 2 * (1 + (R : ℝ) ^ 2 * hsin (θ i)))) ≤ (2 : ℝ) ^ 3 := hprod
    _ = 8 := by norm_num

/-! ### The smoothing bound -/

/-- **(smooth) of Lemma 6.1 at every radius.** At a critical coupling with
the published inputs, for every `η > 0` there is `C` such that for every
`R ≥ 2`, every `m ≥ η R` and every `b` that vanishes outside a finite set
`U`, the sum of the squares of the cube average `A_m b` over any finite set
of sites is at most `C G(b, b) / X_R`. -/
theorem smooth_of_inputs {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) {η : ℝ}
    (hη : 0 < η) :
    ∃ C : ℝ, ∀ R : ℕ, 2 ≤ R → ∀ m : ℕ, η * (R : ℝ) ≤ m →
      ∀ (U : Finset Site) (b : Site → ℝ), (∀ x, x ∉ U → b x = 0) →
        ∀ T : Finset Site, ∑ x ∈ T, boxAvg m b x ^ 2 ≤ C * gCross β U b b / X β R := by
  obtain ⟨c, hc0, hc⟩ := exists_transform_lower hcrit hS hT hSl
  obtain ⟨η', hη'0, hη'1, hη'le⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ 1 ∧ η' ≤ η :=
    ⟨min η 1, lt_min hη one_pos, min_le_right _ _, min_le_left _ _⟩
  refine ⟨8 / (η' ^ 6 * c), fun R hR m hm U b hb T => ?_⟩
  have hβ0 : 0 < β := hcrit.1
  have hXr : 0 < X β R := X_pos hβ0.le R
  have hm' : η' * (R : ℝ) ≤ m :=
    (mul_le_mul_of_nonneg_right hη'le (Nat.cast_nonneg R)).trans hm
  have hden : 0 < η' ^ 6 * c * X β R := mul_pos (mul_pos (pow_pos hη'0 6) hc0) hXr
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 8 / (η' ^ 6 * c * X β R) := ⟨_, rfl⟩
  have hev : ∀ᶠ β' in 𝓝[<] β,
      kerForm (avgKer (box m) deltaKer) U b ≤ A * gCross β' U b b := by
    filter_upwards [hc R hR, Ioo_mem_nhdsLT hβ0] with β' hlow hmem
    have hβ'0 : 0 ≤ β' := hmem.1.le
    have hs : Summable (gK β') :=
      summable_gK_of_chi_lt_top hβ'0 (hcrit.2.1 β' hβ'0 hmem.2)
    have hle : ∀ θ : Fin 3 → ℝ,
        cosTr (avgKer (box m) deltaKer) θ ≤ cosTr (fun x => A * gK β' x) θ := by
      intro θ
      have h1 := cosTr_boxKer_le hη'0 hη'1 hm' θ
      have h2 := hlow θ
      have hĜ := cosTr_gK_nonneg hβ'0 hs θ
      have hτ := cosTr_boxKer_nonneg m θ
      have h3 : cosTr (avgKer (box m) deltaKer) θ * (η' ^ 6 * c * X β R) ≤
          8 * cosTr (gK β') θ := by
        calc cosTr (avgKer (box m) deltaKer) θ * (η' ^ 6 * c * X β R)
            = cosTr (avgKer (box m) deltaKer) θ * η' ^ 6 * (c * X β R) := by ring
          _ ≤ cosTr (avgKer (box m) deltaKer) θ * η' ^ 6 *
                (cosTr (gK β') θ * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i))) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg hτ (pow_nonneg hη'0.le 6))
          _ = cosTr (avgKer (box m) deltaKer) θ *
                (η' ^ 6 * ∏ i, (1 + (R : ℝ) ^ 2 * hsin (θ i))) * cosTr (gK β') θ := by ring
          _ ≤ 8 * cosTr (gK β') θ := mul_le_mul_of_nonneg_right h1 hĜ
      rw [cosTr_const_mul, hA, div_mul_eq_mul_div, le_div_iff₀ hden]
      exact h3
    have hmain := kerForm_le_of_cosTr_le (summable_avgKer _ summable_deltaKer)
      (hs.mul_left A) hle U b
    rw [kerForm_const_mul, kerForm_gK] at hmain
    exact hmain
  have hlim : Tendsto (fun β' => A * gCross β' U b b) (𝓝[<] β) (𝓝 (A * gCross β U b b)) :=
    (tendsto_gCross_left hβ0 U b b).const_mul A
  have hfinal : kerForm (avgKer (box m) deltaKer) U b ≤ A * gCross β U b b :=
    ge_of_tendsto hlim hev
  calc ∑ x ∈ T, boxAvg m b x ^ 2 ≤ kerForm (avgKer (box m) deltaKer) U b :=
        sum_sq_boxAvg_le m hb T
    _ ≤ A * gCross β U b b := hfinal
    _ = 8 / (η' ^ 6 * c) * gCross β U b b / X β R := by
        rw [hA, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div]

/-- **(smooth) of Lemma 6.1 from the published inputs**, for the average over
a lattice cube: `SmoothBound` holds along every sequence of radii that tends
to infinity, at a critical coupling with the inputs (I1)-(I3). -/
theorem smoothBound_of_inputs {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) {R : ℕ → ℕ}
    (hR : Tendsto R atTop atTop) : SmoothBound β R := by
  intro η hη
  obtain ⟨C, hC⟩ := smooth_of_inputs hcrit hS hT hSl hη
  refine ⟨C, ?_⟩
  filter_upwards [hR.eventually_ge_atTop 2] with n hn m hm U b hb T
  exact hC (R n) hn m hm U b hb T

/-! ### Consequences along a sequence with a limiting pair measure -/

/-- **Lemma 6.2 from the published inputs**: along radii with a limiting
pair measure, exact linear prediction passes to the continuum. -/
theorem projectLimit_of_inputs {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) {R : ℕ → ℕ}
    {α : ℝ} {k : Space → ℝ} (hμ : PairLimit β R α k) (hR : Tendsto R atTop atTop) :
    ProjectLimit β R α k :=
  projectLimit_of_smoothBound hμ hcrit.nonneg hR (smoothBound_of_inputs hcrit hS hT hSl hR)

/-- **(tight) of Corollary 7.2 from the published inputs**: along radii with
a limiting pair measure, the measure has no atom at the origin. -/
theorem tightAlong_of_inputs {β : ℝ} (hcrit : IsCritical β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) {R : ℕ → ℕ}
    {α : ℝ} {k : Space → ℝ} (hμ : PairLimit β R α k) (hR : Tendsto R atTop atTop) :
    TightAlong β R :=
  hμ.tightAlong hcrit.nonneg hR (projectLimit_of_inputs hcrit hS hT hSl hμ hR)

/-- **The subsequence of Lemma 5.1 with (smooth), (project) and (tight).**
At a critical coupling with the inputs (I1)-(I3), every sequence of radii
`2^{j_n}` that satisfy (20), with `j_n → ∞`, has a subsequence with a limiting
pair measure along which the smoothing bound of Lemma 6.1, the conclusion of
Lemma 6.2 and (tight) of Corollary 7.2 hold. -/
theorem exists_pairLimit_tightAlong {β : ℝ} (hcrit : IsCritical β)
    (hS : SpatialComparison β) (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β')
    (hSl : SlidingBound β) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hsc : ∀ n, IsScale β (j n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (α : ℝ) (k : Space → ℝ),
      PairLimit β (fun n => 2 ^ j (φ n)) α k ∧ SmoothBound β (fun n => 2 ^ j (φ n)) ∧
      ProjectLimit β (fun n => 2 ^ j (φ n)) α k ∧ TightAlong β (fun n => 2 ^ j (φ n)) := by
  obtain ⟨φ, hφ, α, k, hμ⟩ := exists_pairLimit hcrit.nonneg hS
    (AxialRegular.of_transferMoments_below hcrit.1 hT) hSl hj hsc
  have hR : Tendsto (fun n => 2 ^ j (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_of_lt (j (φ n)).lt_two_pow_self)
      (hj.comp hφ.tendsto_atTop)
  exact ⟨φ, hφ, α, k, hμ, smoothBound_of_inputs hcrit hS hT hSl hR,
    projectLimit_of_inputs hcrit hS hT hSl hμ hR, tightAlong_of_inputs hcrit hS hT hSl hμ hR⟩

/-- **The sequence of the argument by contradiction, with (smooth),
(project) and (tight).** At a critical coupling with the inputs (I1)-(I3):
if the pointwise bound (3) fails on the radii that satisfy (20), there are
such radii `2^{j_n}`, `j_n → ∞`, with small block sums and a limiting pair
measure, along which the smoothing bound of Lemma 6.1, the conclusion of
Lemma 6.2 and (tight) of Corollary 7.2 hold. -/
theorem exists_tight_of_not_pointwiseOn {β : ℝ} (hcrit : IsCritical β)
    (hS : SpatialComparison β) (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β')
    (hSl : SlidingBound β) (h : ¬ PointwiseOn β (IsScale β)) :
    ∃ (j : ℕ → ℕ) (α : ℝ) (k : Space → ℝ), Tendsto j atTop atTop ∧ (∀ n, IsScale β (j n)) ∧
      BlockSmallAlong β (fun n => 2 ^ j n) ∧ PairLimit β (fun n => 2 ^ j n) α k ∧
      SmoothBound β (fun n => 2 ^ j n) ∧ ProjectLimit β (fun n => 2 ^ j n) α k ∧
      TightAlong β (fun n => 2 ^ j n) := by
  obtain ⟨j, α, k, hj, hsc, hB, hμ⟩ :=
    exists_pairLimit_of_not_pointwiseOn hcrit.1 hS hT hSl h
  have hR : Tendsto (fun n => 2 ^ j n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_of_lt (j n).lt_two_pow_self) hj
  exact ⟨j, α, k, hj, hsc, hB, hμ, smoothBound_of_inputs hcrit hS hT hSl hR,
    projectLimit_of_inputs hcrit hS hT hSl hμ hR, tightAlong_of_inputs hcrit hS hT hSl hμ hR⟩

end HigherVoa.Ising
