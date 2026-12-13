module

public import HigherVoa.Ising.BoxAverage
public import HigherVoa.Ising.GridPartition
public import HigherVoa.Ising.Prediction
public import HigherVoa.Ising.Separator
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Analysis.Real.Sqrt

/-!
# Exact linear prediction in the continuum: Lemma 6.2 from the smoothing bound

`ProjectLimit` in `Prediction.lean` states Lemma 6.2. Here we prove it from
`PairLimit` and the smoothing estimate `SmoothBound` of Lemma 6.1.
`Smoothing.lean` derives that estimate from the three two-point inputs.

The proof follows the text. A fixed smooth predictor gives the upper bound
on the exact minimum. For the lower bound a lattice predictor that is nearly
optimal is averaged twice at scale `η R`; averaging contracts the spin norm,
the bound (smooth) controls the counting norm after one average, and the
second average is regular enough to be carried to the continuum. Three
devices differ from the text.

* The averaging kernel is the indicator of a lattice cube (`boxAvg`), not a
  smooth kernel. `SmoothBound` is stated for it.
* The twice averaged predictor is not differentiated: between sites at
  distance at most `R / M + 2` the square of its difference is at most
  `72 A₀ / (η⁴ M)` (`sq_boxAvg_sub_le`).
* No limit of predictors is extracted along a subsequence. The averaged
  predictor is interpolated on a grid of fixed mesh `1 / M` (`gridInterp`),
  so the continuum predictors lie in the span of finitely many fixed smooth
  functions, on which the convergence of the covariance is uniform for
  bounded coefficients (`PairLimit.eventually_abs_gCross_sum_sub_le`).

The test `f` enters only through its continuity and its support.

## Main definitions

* `Ising.SmoothBound β R`: **the bound (smooth) of Lemma 6.1** along the
  radii `R n`, for the average over a cube.

## Main statements

* `isPredictor_of_forall_mem_shellSet`: a smooth function that vanishes
  outside `U_{h₁}` is a predictor of every width `h₂ > h₁`.
* `exists_interp_predictor`: the averaged and interpolated predictor at one
  radius.
* `PairLimit.covForm_sum_sum`, `PairLimit.eventually_abs_gCross_sum_sub_le`:
  the limiting form on a finite span, and the uniform convergence there.
* `PairLimit.eventually_exactFormInf_lt`, `PairLimit.eventually_lt_exactFormInf`:
  the upper and the lower bound of (project).
* `PairLimit.exists_penFormInf_sub_le`: the penalty.
* `projectLimit_of_smoothBound`: **Lemma 6.2 from (smooth)**.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology ContDiff

namespace HigherVoa.Ising

/-! ### The smoothing bound -/

/-- **The bound (smooth) of Lemma 6.1**, for the average over a lattice cube
in place of the smooth kernel of the manuscript. Along the radii `R n`, for
every `η > 0` there is a constant `C` such that at all large `n`, for every
`m ≥ η R` and all real coefficients `b` that vanish outside a finite set,

`‖boxAvg m b‖²_{ℓ²} ≤ C G(b, b) / X_R`.

The left side is the supremum of the sums over the finite sets of sites. -/
def SmoothBound (β : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ m : ℕ, η * (R n : ℝ) ≤ m →
    ∀ (U : Finset Site) (b : Site → ℝ), (∀ x, x ∉ U → b x = 0) →
      ∀ T : Finset Site, ∑ x ∈ T, boxAvg m b x ^ 2 ≤ C * gCross β U b b / X β (R n)

/-! ### Neighbourhoods of the boundary -/

/-- A point within `δ` of a point of `U_h` lies in `U_{h + δ}`. -/
theorem mem_shellSet_of_near {a b : Space} {h δ : ℝ} {x z : Space} (hz : z ∈ shellSet a b h)
    (hx : ∀ k, |x k - z k| ≤ δ) : x ∈ shellSet a b (h + δ) := by
  refine ⟨fun k => ?_, fun hin => hz.2 fun k => ?_⟩
  · have h1 := abs_le.mp (hx k)
    exact ⟨by linarith [(hz.1 k).1, h1.1], by linarith [(hz.1 k).2, h1.2]⟩
  · have h1 := abs_le.mp (hx k)
    exact ⟨by linarith [(hin k).1, h1.2], by linarith [(hin k).2, h1.1]⟩

theorem abs_le_of_mem_shellSet {a b : Space} {h L : ℝ} (hL : ∀ i, -L ≤ a i - h ∧ b i + h ≤ L)
    {x : Space} (hx : x ∈ shellSet a b h) (k : Fin 3) : |x k| ≤ L :=
  abs_le.mpr ⟨by linarith [(hL k).1, (hx.1 k).1], by linarith [(hL k).2, (hx.1 k).2]⟩

/-- A function that vanishes outside `U_h` vanishes outside every cube that
contains `U_h`. -/
theorem suppIn_of_forall_mem_shellSet {a b : Space} {h L : ℝ}
    (hL : ∀ i, -L ≤ a i - h ∧ b i + h ≤ L) {p : Space → ℝ}
    (hp : ∀ x, p x ≠ 0 → x ∈ shellSet a b h) : SuppIn L p :=
  fun x hx k => abs_le_of_mem_shellSet hL (hp x hx) k

theorem mem_box_of_sitePoint_mem_shellSet {a b : Space} {h : ℝ} {L : ℕ}
    (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L) {R : ℕ} (hR : 0 < R) {i : Site}
    (hi : sitePoint R i ∈ shellSet a b h) : i ∈ box (L * R) := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine mem_box_of_abs_le fun k => ?_
  have h1 : |(i k : ℝ) / R| ≤ L := abs_le_of_mem_shellSet hL hi k
  rw [abs_div, abs_of_pos hRr, div_le_iff₀ hRr] at h1
  rw [Nat.cast_mul]
  exact h1

/-- The scaling of a function that vanishes outside `U_h` vanishes outside
the lattice shell. -/
theorem scaled_eq_zero_of_notMem_cubeShell {a b : Space} {h : ℝ} {p : Space → ℝ}
    (hp : ∀ x, p x ≠ 0 → x ∈ shellSet a b h) {R : ℕ} (hR : 0 < R) {i : Site}
    (hi : i ∉ cubeShell (fun k => (R : ℝ) * a k) (fun k => (R : ℝ) * b k) (h * R)) :
    scaled p R i = 0 := by
  by_contra hne
  have hne' : p (sitePoint R i) ≠ 0 := hne
  exact hi ((mem_cubeShell_iff hR).mpr (hp _ hne'))

theorem sub_ite_scaled_eq {a b : Space} {h : ℝ} {p : Space → ℝ}
    (hp : ∀ x, p x ≠ 0 → x ∈ shellSet a b h) {R : ℕ} (hR : 0 < R) (g : Site → ℝ) :
    (fun i => g i -
      (if i ∈ cubeShell (fun k => (R : ℝ) * a k) (fun k => (R : ℝ) * b k) (h * R)
        then scaled p R i else 0)) = fun i => g i - scaled p R i := by
  funext i
  by_cases hi : i ∈ cubeShell (fun k => (R : ℝ) * a k) (fun k => (R : ℝ) * b k) (h * R)
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, scaled_eq_zero_of_notMem_cubeShell hp hR hi]

/-- **A smooth function that vanishes outside `U_{h₁}` is a predictor of
every larger width.** Its closed support lies in the closure of `U_{h₁}`,
which is compact and inside `U_{h₂}`. -/
theorem isPredictor_of_forall_mem_shellSet {a b : Space} {h₁ h₂ : ℝ} (hh : h₁ < h₂)
    {p : Space → ℝ} (hp : ContDiff ℝ ∞ p) (hsupp : ∀ x, p x ≠ 0 → x ∈ shellSet a b h₁) :
    IsPredictor a b h₂ p := by
  have hclosed : IsClosed ((Set.pi Set.univ fun k => Set.Icc (a k - h₁) (b k + h₁)) \
      Set.pi Set.univ fun k => Set.Ioo (a k + h₁) (b k - h₁)) :=
    (isClosed_set_pi fun k _ => isClosed_Icc).sdiff
      (isOpen_set_pi Set.finite_univ fun k _ => isOpen_Ioo)
  have hsub : Function.support p ⊆ (Set.pi Set.univ fun k => Set.Icc (a k - h₁) (b k + h₁)) \
      Set.pi Set.univ fun k => Set.Ioo (a k + h₁) (b k - h₁) := by
    intro x hx
    have hs := hsupp x hx
    refine ⟨Set.mem_univ_pi.mpr fun k => ⟨(hs.1 k).1.le, (hs.1 k).2.le⟩,
      fun hin => hs.2 fun k => ?_⟩
    have hk := Set.mem_univ_pi.mp hin k
    exact ⟨hk.1.le, hk.2.le⟩
  have hts : tsupport p ⊆ (Set.pi Set.univ fun k => Set.Icc (a k - h₁) (b k + h₁)) \
      Set.pi Set.univ fun k => Set.Ioo (a k + h₁) (b k - h₁) := closure_minimal hsub hclosed
  refine ⟨hp, ?_, fun x hx => ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun k => isCompact_Icc) fun x hx => (hsub hx).1
  · have hx' := hts hx
    refine ⟨fun k => ?_, fun hin => hx'.2 (Set.mem_univ_pi.mpr fun k => ?_)⟩
    · have hk := Set.mem_univ_pi.mp hx'.1 k
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    · exact ⟨by linarith [(hin k).1], by linarith [(hin k).2]⟩

/-! ### Arithmetic -/

theorem exists_pos_le_one_mul_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ K * x ≤ ε := by
  have hK1 : 0 < K + 1 := by linarith
  have h2 : 0 < min 1 (ε / (K + 1)) := lt_min one_pos (div_pos hε hK1)
  refine ⟨min 1 (ε / (K + 1)), h2, min_le_left _ _, ?_⟩
  have h3 : min 1 (ε / (K + 1)) * (K + 1) ≤ ε := (le_div_iff₀ hK1).mp (min_le_right _ _)
  linarith

/-- The supremum of an average of a function of counting norm `A₀ R³` over a
cube of radius `m ≥ η R`. -/
theorem smooth_sup_core {η Rr mr A₀ : ℝ} (hη : 0 < η) (hR : 0 < Rr) (hm : η * Rr ≤ mr)
    (hA : 0 ≤ A₀) : ((2 * mr + 1) ^ 3)⁻¹ * (A₀ * Rr ^ 3) ≤ A₀ / η ^ 3 := by
  have hpos : 0 < η * Rr := mul_pos hη hR
  have hq : η * Rr ≤ 2 * mr + 1 := by linarith
  have h1 : (η * Rr) ^ 3 ≤ (2 * mr + 1) ^ 3 := pow_le_pow_left₀ hpos.le hq 3
  have h2 : ((2 * mr + 1) ^ 3)⁻¹ ≤ ((η * Rr) ^ 3)⁻¹ := inv_anti₀ (pow_pos hpos 3) h1
  calc ((2 * mr + 1) ^ 3)⁻¹ * (A₀ * Rr ^ 3)
      ≤ ((η * Rr) ^ 3)⁻¹ * (A₀ * Rr ^ 3) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg hA (pow_nonneg hR.le 3))
    _ = A₀ / η ^ 3 := by
        field_simp

/-- The oscillation of such an average over the distance `d`, for
`2 d + 1 ≤ 3 R / M`. -/
theorem smooth_osc_core {η Rr mr dr Mr A₀ : ℝ} (hη : 0 < η) (hR : 0 < Rr) (hM : 0 < Mr)
    (hm : η * Rr ≤ mr) (hd0 : 0 ≤ dr) (hd : 2 * dr + 1 ≤ 3 * Rr / Mr) (hA : 0 ≤ A₀) :
    ((2 * mr + 1) ^ 3)⁻¹ ^ 2 * (24 * ((2 * dr + 1) * (2 * mr + 1) ^ 2) * (A₀ * Rr ^ 3)) ≤
      72 * A₀ / (η ^ 4 * Mr) := by
  have hpos : 0 < η * Rr := mul_pos hη hR
  have hq : η * Rr ≤ 2 * mr + 1 := by linarith
  have hq0 : 0 < 2 * mr + 1 := by linarith
  have e : ((2 * mr + 1) ^ 3)⁻¹ ^ 2 * (24 * ((2 * dr + 1) * (2 * mr + 1) ^ 2) * (A₀ * Rr ^ 3)) =
      ((2 * mr + 1) ^ 4)⁻¹ * (24 * (2 * dr + 1) * (A₀ * Rr ^ 3)) := by
    field_simp
  rw [e]
  have h1 : (η * Rr) ^ 4 ≤ (2 * mr + 1) ^ 4 := pow_le_pow_left₀ hpos.le hq 4
  have h2 : ((2 * mr + 1) ^ 4)⁻¹ ≤ ((η * Rr) ^ 4)⁻¹ := inv_anti₀ (pow_pos hpos 4) h1
  have h3 : 0 ≤ 24 * (2 * dr + 1) * (A₀ * Rr ^ 3) := by positivity
  have h4 : 0 ≤ A₀ * Rr ^ 3 := mul_nonneg hA (pow_nonneg hR.le 3)
  calc ((2 * mr + 1) ^ 4)⁻¹ * (24 * (2 * dr + 1) * (A₀ * Rr ^ 3))
      ≤ ((η * Rr) ^ 4)⁻¹ * (24 * (2 * dr + 1) * (A₀ * Rr ^ 3)) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ ≤ ((η * Rr) ^ 4)⁻¹ * (24 * (3 * Rr / Mr) * (A₀ * Rr ^ 3)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_pos hpos 4).le)
        refine mul_le_mul_of_nonneg_right ?_ h4
        linarith
    _ = 72 * A₀ / (η ^ 4 * Mr) := by
        field_simp
        ring

/-- The last step of the lower bound of (project): the errors of the
construction add up to less than `ε`. -/
theorem project_final_core {r r' e g ε θ ε₀ C₆ Y₁ Y₂ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (he0 : 0 ≤ e) (heC : e ≤ C₆) (hθC : 3 * θ * C₆ ≤ ε / 12)
    (hε₀ : ε₀ = ε / 48) (hY₁ : (1 + θ) * Y₁ ≤ ε / 12) (hY₂ : Y₂ ≤ ε / 12)
    (hr : r - ε / 2 < r') (hr' : r' ≤ g + ε / 12)
    (hg : g ≤ (1 + θ) * ((1 + θ) * (e + ε₀) + Y₁) + Y₂) : r - ε < e := by
  have hε₀0 : 0 ≤ ε₀ := by
    rw [hε₀]
    positivity
  have h1 : θ * e ≤ θ * C₆ := mul_le_mul_of_nonneg_left heC hθ0.le
  have h2 := mul_le_mul_of_nonneg_right hθ1 (mul_nonneg hθ0.le he0)
  have h3 : θ * ε₀ ≤ ε₀ := mul_le_of_le_one_left hε₀0 hθ1
  have h4 := mul_le_mul_of_nonneg_right hθ1 (mul_nonneg hθ0.le hε₀0)
  have key : (1 + θ) * ((1 + θ) * (e + ε₀) + Y₁) =
      e + 2 * (θ * e) + θ * (θ * e) + ε₀ + 2 * (θ * ε₀) + θ * (θ * ε₀) + (1 + θ) * Y₁ := by
    ring
  rw [key] at hg
  linarith

/-! ### The pair form of nearby lattice functions -/

theorem gCross_sub_le {β : ℝ} (hβ : 0 ≤ β) (U : Finset Site) (u w : Site → ℝ) :
    gCross β U (fun a => u a - w a) (fun a => u a - w a) ≤
      2 * gCross β U u u + 2 * gCross β U w w := by
  have h1 := gCross_lin β U u w 1 (-1)
  have h2 := gCross_nonneg hβ U (fun a => 1 * u a + 1 * w a)
  rw [gCross_lin] at h2
  have e : (fun a => 1 * u a + -1 * w a) = fun a => u a - w a := by
    funext a
    ring
  rw [e] at h1
  rw [h1]
  linarith

/-- The pair form of a function that is within `δ` of another on a cube. -/
theorem gCross_le_of_abs_sub_le {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} {F F₁ : Site → ℝ} {θ δ : ℝ}
    (hθ : 0 < θ) (h : ∀ a ∈ box s, |F a - F₁ a| ≤ δ) :
    gCross β (box s) F F ≤ (1 + θ) * gCross β (box s) F₁ F₁ +
      (1 + θ⁻¹) * (δ ^ 2 * ((2 * (s : ℝ) + 1) ^ 3 * X β (2 * s))) := by
  have e : (fun a => F₁ a + (F a - F₁ a)) = F := by
    funext a
    ring
  have h1 := gCross_add_le hβ (box s) F₁ (fun a => F a - F₁ a) hθ
  rw [e] at h1
  have h2 := gCross_le_of_abs_le hβ (g := fun a => F a - F₁ a) h
  have hθ' : 0 ≤ 1 + θ⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left h2 hθ']

/-- Two averages contract the spin norm, on every cube that contains the
support of the result. -/
theorem gCross_boxAvg_boxAvg_le {β : ℝ} (hβ : 0 ≤ β) {s s' m : ℕ} (hs : s + m + m ≤ s')
    {v : Site → ℝ} (hv : ∀ a, a ∉ box s → v a = 0) :
    gCross β (box s') (boxAvg m (boxAvg m v)) (boxAvg m (boxAvg m v)) ≤
      gCross β (box s) v v := by
  have hv1 : ∀ a, a ∉ box (s + m) → boxAvg m v a = 0 := fun a ha => boxAvg_eq_zero hv ha
  have hv2 : ∀ a, a ∉ box (s + m + m) → boxAvg m (boxAvg m v) a = 0 := fun a ha =>
    boxAvg_eq_zero hv1 ha
  rw [gCross_of_subset β (box_subset hs) hv2 hv2]
  exact (gCross_boxAvg_le hβ m hv1).trans (gCross_boxAvg_le hβ m hv)

/-- The size of the bounded rows on the cube of radius `(L + 1) R`, in the
unit `N X`. -/
theorem box_form_bound {β : ℝ} (hβ : 0 ≤ β) {L Rn : ℕ} (hRn : 0 < Rn) {CX : ℝ}
    (hCX : X β (2 * ((L + 1) * Rn)) ≤ CX * X β Rn) :
    (2 * (((L + 1) * Rn : ℕ) : ℝ) + 1) ^ 3 * X β (2 * ((L + 1) * Rn)) ≤
      (2 * ((L : ℝ) + 1) + 1) ^ 3 * CX * ((Rn : ℝ) ^ 3 * X β Rn) := by
  have hR1 : (1 : ℝ) ≤ Rn := by exact_mod_cast hRn
  have hX := X_pos hβ (2 * ((L + 1) * Rn))
  have h1 : 2 * (((L + 1) * Rn : ℕ) : ℝ) + 1 ≤ (2 * ((L : ℝ) + 1) + 1) * Rn := by
    push_cast
    nlinarith
  have h2 : (2 * (((L + 1) * Rn : ℕ) : ℝ) + 1) ^ 3 ≤ ((2 * ((L : ℝ) + 1) + 1) * Rn) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  calc (2 * (((L + 1) * Rn : ℕ) : ℝ) + 1) ^ 3 * X β (2 * ((L + 1) * Rn))
      ≤ ((2 * ((L : ℝ) + 1) + 1) * Rn) ^ 3 * (CX * X β Rn) :=
        mul_le_mul h2 hCX hX.le (by positivity)
    _ = (2 * ((L : ℝ) + 1) + 1) ^ 3 * CX * ((Rn : ℝ) ^ 3 * X β Rn) := by ring

/-- The spin norm of a scaled test is at most a constant times `N X`. -/
theorem gCross_scaled_le {β : ℝ} (hβ : 0 ≤ β) {f : Space → ℝ} {L Rn : ℕ} (hfL : SuppIn L f)
    (hRn : 0 < Rn) {Mf CX : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hCX : X β (2 * ((L + 1) * Rn)) ≤ CX * X β Rn) :
    gCross β (box (L * Rn)) (scaled f Rn) (scaled f Rn) ≤
      Mf ^ 2 * ((2 * ((L : ℝ) + 1) + 1) ^ 3 * CX * ((Rn : ℝ) ^ 3 * X β Rn)) := by
  have hsub : box (L * Rn) ⊆ box ((L + 1) * Rn) :=
    box_subset (Nat.mul_le_mul_right Rn (Nat.le_succ L))
  have h0 : ∀ i, i ∉ box (L * Rn) → scaled f Rn i = 0 := fun i hi =>
    hfL.scaled_eq_zero hRn hi
  rw [← gCross_of_subset β hsub h0 h0]
  exact (gCross_le_of_abs_le hβ fun i _ => hMf _).trans
    (mul_le_mul_of_nonneg_left (box_form_bound hβ hRn hCX) (sq_nonneg _))

/-! ### The averaged and interpolated predictor -/

/-- The grid of the cube of radius `L + 2` covers the scaled sites of the
cube of radius `(L + 1) R`. -/
theorem grid_cover {L M Rn : ℕ} (hM : 0 < M) (hRn : 0 < Rn) {i : Site}
    (hi : i ∈ box ((L + 1) * Rn)) (k : Fin 3) :
    -(((L + 2) * M : ℕ) : ℝ) ≤ (M : ℝ) * ((i k : ℝ) / Rn) ∧
      (M : ℝ) * ((i k : ℝ) / Rn) < (((L + 2) * M : ℕ) : ℝ) := by
  have hRr : (0 : ℝ) < Rn := Nat.cast_pos.mpr hRn
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hik := abs_le.mp (abs_le_of_mem_box hi k)
  have e2 : (M : ℝ) * ((i k : ℝ) / Rn) = (M : ℝ) * (i k : ℝ) / Rn := by ring
  have hMR := mul_pos hMr hRr
  have h1 := mul_le_mul_of_nonneg_left hik.1 hMr.le
  have h2 := mul_le_mul_of_nonneg_left hik.2 hMr.le
  push_cast at h1 h2 ⊢
  rw [e2, le_div_iff₀ hRr, div_lt_iff₀ hRr]
  constructor <;> nlinarith

/-- The interpolant of two averages of coefficients on the lattice shell
vanishes outside a slightly wider neighbourhood of the boundary. -/
theorem mem_shellSet_of_gridInterp_ne_zero {a b : Space} {h : ℝ} {R M s m : ℕ} (hM : 0 < M)
    (hR : 0 < R) {w : Site → ℝ} (hw : ∀ i, w i ≠ 0 → sitePoint R i ∈ shellSet a b h)
    {x : Space} (hx : gridInterp R M s (boxAvg m (boxAvg m w)) x ≠ 0) :
    x ∈ shellSet a b (h + ((M : ℝ)⁻¹ + (R : ℝ)⁻¹ + 2 * (m : ℝ) / R)) := by
  obtain ⟨j, -, hu, hb⟩ := gridInterp_ne_zero hx
  obtain ⟨y, hy, hv⟩ := boxAvg_ne_zero hu
  obtain ⟨y', hy', hw'⟩ := boxAvg_ne_zero hv
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine mem_shellSet_of_near (hw _ hw') fun k => ?_
  have h1 := abs_sub_sitePoint_gridSite_lt hM hR hb k
  have hyk : |((y k : ℤ) : ℝ)| ≤ m := by
    have := mem_box.mp hy k
    exact_mod_cast this
  have hyk' : |((y' k : ℤ) : ℝ)| ≤ m := by
    have := mem_box.mp hy' k
    exact_mod_cast this
  have e : x k - sitePoint R (gridSite R M j + y + y') k =
      (x k - sitePoint R (gridSite R M j) k) - ((y k : ℝ) + (y' k : ℝ)) / R := by
    simp only [sitePoint, Pi.add_apply, Int.cast_add]
    ring
  have h2 : |((y k : ℝ) + (y' k : ℝ)) / R| ≤ 2 * (m : ℝ) / R := by
    rw [abs_div, abs_of_pos hRr]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hRr.le
  rw [e]
  exact (abs_sub _ _).trans (by linarith)

/-- **The averaged and interpolated predictor at one radius.** Let `w` be
coefficients on the lattice shell with `G(f_R − w, f_R − w) ≤ Q`. Average
`w` twice over cubes of radius `m ≈ η R` and interpolate the result on the
grid of mesh `1 / M`. The interpolant `p` has bounded coefficients, vanishes
outside `U_{h + 4 η}`, and

`G(f_R − p_R, f_R − p_R) ≤ (1 + θ)² Q + (small) N X`.

The hypothesis `hsm` is the bound (smooth) at this radius. -/
theorem exists_interp_predictor {β : ℝ} (hβ : 0 ≤ β) {a b : Space} {h : ℝ} {f : Space → ℝ}
    {L : ℕ} (hfL : SuppIn L f) (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L) {Rn M m : ℕ}
    (hRn : 0 < Rn) (hM : 0 < M) {η δ ε₁ ε₀ θ C CX Mf C₃ A₀ D Q : ℝ} (hη : 0 < η)
    (hε₀ : 0 ≤ ε₀) (hθ : 0 < θ) (hCX0 : 0 ≤ CX)
    (hC₃ : C₃ = (2 * ((L : ℝ) + 1) + 1) ^ 3 * CX) (hD : D = (Rn : ℝ) ^ 3 * X β Rn)
    (hA₀ : A₀ = max C 0 * (4 * (Mf ^ 2 * C₃) + 2 * ε₀)) (hMf : ∀ x, |f x| ≤ Mf)
    (hmod : ∀ x y : Space, (∀ k, |x k - y k| ≤ δ) → |f x - f y| ≤ ε₁)
    (hCX : X β (2 * ((L + 1) * Rn)) ≤ CX * X β Rn) (hm1 : η * (Rn : ℝ) ≤ m)
    (hm2 : (m : ℝ) ≤ δ * Rn) (hm3 : m + m ≤ Rn) (hRM : 5 * M ≤ Rn)
    (hwidth : (M : ℝ)⁻¹ + (Rn : ℝ)⁻¹ + 2 * (m : ℝ) / Rn ≤ 4 * η)
    (hsm : ∀ (U : Finset Site) (w : Site → ℝ), (∀ x, x ∉ U → w x = 0) →
      ∀ T : Finset Site, ∑ x ∈ T, boxAvg m w x ^ 2 ≤ C * gCross β U w w / X β Rn)
    {w : Site → ℝ} (hwS : ∀ i, w i ≠ 0 → sitePoint Rn i ∈ shellSet a b h)
    (hQ : gCross β (box (L * Rn)) (fun i => scaled f Rn i - w i)
      (fun i => scaled f Rn i - w i) ≤ Q)
    (hQD : Q ≤ (Mf ^ 2 * C₃ + ε₀) * D) :
    ∃ u : Site → ℝ, (∀ i, |u i| ≤ A₀ / η ^ 3 + 1) ∧
      (∀ x, gridInterp Rn M ((L + 2) * M) u x ≠ 0 → x ∈ shellSet a b (h + 4 * η)) ∧
      gCross β (box ((L + 1) * Rn))
          (fun i => scaled f Rn i - gridInterp Rn M ((L + 2) * M) u (sitePoint Rn i))
          (fun i => scaled f Rn i - gridInterp Rn M ((L + 2) * M) u (sitePoint Rn i)) ≤
        (1 + θ) * ((1 + θ) * Q + (1 + θ⁻¹) * ((2 * ε₁) ^ 2 * (C₃ * D))) +
          (1 + θ⁻¹) * (72 * A₀ / (η ^ 4 * M) * (C₃ * D)) := by
  have hRr : (0 : ℝ) < Rn := Nat.cast_pos.mpr hRn
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hX := X_pos hβ Rn
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    positivity
  have hbox : (2 * (((L + 1) * Rn : ℕ) : ℝ) + 1) ^ 3 * X β (2 * ((L + 1) * Rn)) ≤ C₃ * D := by
    rw [hC₃, hD]
    exact box_form_bound hβ hRn hCX
  -- the coefficients vanish outside the box of the test
  have hw0 : ∀ i, i ∉ box (L * Rn) → w i = 0 := by
    intro i hi
    by_contra hne
    exact hi (mem_box_of_sitePoint_mem_shellSet hL hRn (hwS i hne))
  have hf0 : ∀ i, i ∉ box (L * Rn) → scaled f Rn i = 0 := fun i hi =>
    hfL.scaled_eq_zero hRn hi
  have hfw0 : ∀ i, i ∉ box (L * Rn) → scaled f Rn i - w i = 0 := fun i hi => by
    rw [hf0 i hi, hw0 i hi, sub_zero]
  -- the spin norm of the coefficients
  have hGf : gCross β (box (L * Rn)) (scaled f Rn) (scaled f Rn) ≤ Mf ^ 2 * (C₃ * D) := by
    rw [hC₃, hD]
    exact gCross_scaled_le hβ hfL hRn hMf hCX
  have hGw : gCross β (box (L * Rn)) w w ≤ (4 * (Mf ^ 2 * C₃) + 2 * ε₀) * D := by
    have h1 := gCross_sub_le hβ (box (L * Rn)) (scaled f Rn) fun i => scaled f Rn i - w i
    have e : (fun i => scaled f Rn i - (scaled f Rn i - w i)) = w := by
      funext i
      ring
    rw [e] at h1
    linarith
  have hA₀0 : 0 ≤ A₀ := by
    rw [hA₀]
    exact mul_nonneg (le_max_right _ _) (by positivity)
  -- the counting norm after one average, by (smooth)
  have hT : ∀ T : Finset Site, ∑ z ∈ T, boxAvg m w z ^ 2 ≤ A₀ * (Rn : ℝ) ^ 3 := by
    intro T
    refine (hsm (box (L * Rn)) w hw0 T).trans ?_
    have hg0 := gCross_nonneg hβ (box (L * Rn)) w
    have h1 : C * gCross β (box (L * Rn)) w w ≤ max C 0 * gCross β (box (L * Rn)) w w :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hg0
    have h2 : max C 0 * gCross β (box (L * Rn)) w w ≤
        max C 0 * ((4 * (Mf ^ 2 * C₃) + 2 * ε₀) * D) :=
      mul_le_mul_of_nonneg_left hGw (le_max_right _ _)
    rw [hD] at h2
    rw [div_le_iff₀ hX, hA₀]
    linarith
  -- the second average: its supremum and its oscillation over the mesh
  obtain ⟨u, hu⟩ : ∃ u : Site → ℝ, u = boxAvg m (boxAvg m w) := ⟨_, rfl⟩
  have hu_sq : ∀ i, u i ^ 2 ≤ A₀ / η ^ 3 := fun i => by
    rw [hu]
    exact (sq_boxAvg_le hT i).trans (smooth_sup_core hη hRr hm1 hA₀0)
  have hu_abs : ∀ i, |u i| ≤ A₀ / η ^ 3 + 1 := fun i => by
    have h1 := hu_sq i
    have h2 := sq_nonneg (|u i| - 1)
    have h3 := sq_abs (u i)
    have h4 := sq_nonneg (u i)
    nlinarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ⌈(Rn : ℝ) / M⌉₊ + 1 := ⟨_, rfl⟩
  have hd1 : (Rn : ℝ) / M + 1 ≤ d := by
    rw [hd]
    push_cast
    linarith [Nat.le_ceil ((Rn : ℝ) / M)]
  have hd2 : (d : ℝ) < (Rn : ℝ) / M + 2 := by
    rw [hd]
    push_cast
    linarith [Nat.ceil_lt_add_one (div_nonneg hRr.le hMr.le)]
  have hRM' : 5 ≤ (Rn : ℝ) / M := by
    rw [le_div_iff₀ hMr]
    exact_mod_cast hRM
  have hd3 : 2 * (d : ℝ) + 1 ≤ 3 * (Rn : ℝ) / M := by
    have e : 3 * (Rn : ℝ) / M = 3 * ((Rn : ℝ) / M) := by ring
    rw [e]
    linarith
  obtain ⟨osc, hosc⟩ : ∃ osc : ℝ, osc = Real.sqrt (72 * A₀ / (η ^ 4 * M)) := ⟨_, rfl⟩
  have hosc2 : osc ^ 2 = 72 * A₀ / (η ^ 4 * M) := by
    rw [hosc]
    exact Real.sq_sqrt (by positivity)
  have hu_osc : ∀ x y : Site, (∀ k, |x k - y k| ≤ (d : ℤ)) → |u x - u y| ≤ osc := by
    intro x y hxy
    rw [hosc, hu]
    exact Real.abs_le_sqrt ((sq_boxAvg_sub_le hT hxy).trans
      (smooth_osc_core hη hRr hMr hm1 (Nat.cast_nonneg d) hd3 hA₀0))
  refine ⟨u, hu_abs, fun x hx => ?_, ?_⟩
  · rw [hu] at hx
    exact shellSet_mono a b (by linarith) (mem_shellSet_of_gridInterp_ne_zero hM hRn hwS hx)
  · have hθ1 : 0 ≤ 1 + θ := by positivity
    have hθ2 : 0 ≤ 1 + θ⁻¹ := by positivity
    -- the interpolation error at the sites of the box
    have hsite : ∀ i ∈ box ((L + 1) * Rn),
        |(scaled f Rn i - gridInterp Rn M ((L + 2) * M) u (sitePoint Rn i)) -
          (scaled f Rn i - u i)| ≤ osc := by
      intro i hi
      have e : (scaled f Rn i - gridInterp Rn M ((L + 2) * M) u (sitePoint Rn i)) -
          (scaled f Rn i - u i) =
          -(gridInterp Rn M ((L + 2) * M) u (sitePoint Rn i) - u i) := by ring
      rw [e, abs_neg]
      exact abs_gridInterp_sub_le hM hRn hd1 hu_osc fun k => grid_cover hM hRn hi k
    have hstep1 := gCross_le_of_abs_sub_le hβ (θ := θ) hθ hsite
    -- two averages of the test stay near the test
    have hsite2 : ∀ i ∈ box ((L + 1) * Rn),
        |(scaled f Rn i - u i) - boxAvg m (boxAvg m fun j => scaled f Rn j - w j) i| ≤
          2 * ε₁ := by
      intro i _
      have e1 : (boxAvg m fun j => scaled f Rn j - w j) =
          fun j => boxAvg m (scaled f Rn) j - boxAvg m w j := by
        funext j
        exact boxAvg_sub m _ _ j
      have e2 : boxAvg m (boxAvg m fun j => scaled f Rn j - w j) i =
          boxAvg m (boxAvg m (scaled f Rn)) i - u i := by
        rw [e1, hu]
        exact boxAvg_sub m _ _ i
      have e3 : scaled f Rn i - u i - (boxAvg m (boxAvg m (scaled f Rn)) i - u i) =
          -(boxAvg m (boxAvg m (scaled f Rn)) i - scaled f Rn i) := by ring
      rw [e2, e3, abs_neg]
      exact abs_boxAvg_boxAvg_scaled_sub_le hRn hmod hm2 i
    have hstep2 := gCross_le_of_abs_sub_le hβ (θ := θ) hθ hsite2
    -- averaging contracts the spin norm
    have hstep3 : gCross β (box ((L + 1) * Rn))
        (boxAvg m (boxAvg m fun j => scaled f Rn j - w j))
        (boxAvg m (boxAvg m fun j => scaled f Rn j - w j)) ≤ Q := by
      have hle : L * Rn + m + m ≤ (L + 1) * Rn := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
        exact Nat.add_le_add_left hm3 _
      exact (gCross_boxAvg_boxAvg_le hβ hle hfw0).trans hQ
    have a1 := mul_le_mul_of_nonneg_left hstep3 hθ1
    have a2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbox (sq_nonneg (2 * ε₁))) hθ2
    have a3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbox (sq_nonneg osc)) hθ2
    rw [hosc2] at hstep1 a3
    have a4 := mul_le_mul_of_nonneg_left (hstep2.trans (add_le_add a1 a2)) hθ1
    exact hstep1.trans (add_le_add a4 a3)

/-! ### The limiting form on a finite span -/

section Limit

variable {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}

theorem suppIn_sum {ι : Type*} (W : Finset ι) {φ : ι → Space → ℝ} {L : ℝ}
    (hφL : ∀ i ∈ W, SuppIn L (φ i)) (c : ι → ℝ) :
    SuppIn L fun x => ∑ i ∈ W, c i * φ i x := by
  intro x hx k
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact hφL i hi x (right_ne_zero_of_mul hne) k

/-- The pair form of the scaling of a combination of tests. -/
theorem gCross_scaled_sum (β : ℝ) (U : Finset Site) {ι : Type*} (W : Finset ι)
    (φ : ι → Space → ℝ) (c : ι → ℝ) (ρ : ℝ) :
    gCross β U (scaled (fun x => ∑ i ∈ W, c i * φ i x) ρ)
        (scaled (fun x => ∑ i ∈ W, c i * φ i x) ρ) =
      ∑ i ∈ W, ∑ i' ∈ W, c i * c i' * gCross β U (scaled (φ i) ρ) (scaled (φ i') ρ) := by
  have e : scaled (fun x => ∑ i ∈ W, c i * φ i x) ρ =
      fun a => ∑ i ∈ W, c i * scaled (φ i) ρ a := rfl
  rw [e, gCross_sum_sum β U W fun i a => c i * scaled (φ i) ρ a]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ =>
    gCross_smul_smul β U _ _ (c i) (c i')

/-- `PairLimit.tendsto_cross` for the pair form `gCross`. -/
theorem PairLimit.tendsto_gCross (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    {L : ℕ} (hfL : SuppIn L f) (hgL : SuppIn L g) :
    Tendsto (fun n => gCross β (box (L * R n)) (scaled f (R n)) (scaled g (R n)) /
      ((R n : ℝ) ^ 3 * X β (R n))) atTop (𝓝 (covForm α k f g)) :=
  hμ.tendsto_cross hβ hR hf hg hfL hgL

/-- **The limiting form on a finite span of tests** is the quadratic form of
its values on the pairs of tests. -/
theorem PairLimit.covForm_sum_sum (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {ι : Type*} (W : Finset ι) {φ : ι → Space → ℝ}
    (hφ : ∀ i ∈ W, Continuous (φ i)) {L : ℕ} (hφL : ∀ i ∈ W, SuppIn L (φ i)) (c : ι → ℝ) :
    covForm α k (fun x => ∑ i ∈ W, c i * φ i x) (fun x => ∑ i ∈ W, c i * φ i x) =
      ∑ i ∈ W, ∑ i' ∈ W, c i * c i' * covForm α k (φ i) (φ i') := by
  have hF : Continuous fun x => ∑ i ∈ W, c i * φ i x :=
    continuous_finsetSum W fun i hi => continuous_const.mul (hφ i hi)
  have hFL := suppIn_sum W hφL c
  refine tendsto_nhds_unique (hμ.tendsto_gCross hβ hR hF hF hFL hFL) ?_
  have hlim : Tendsto (fun n => ∑ i ∈ W, ∑ i' ∈ W, c i * c i' *
      (gCross β (box (L * R n)) (scaled (φ i) (R n)) (scaled (φ i') (R n)) /
        ((R n : ℝ) ^ 3 * X β (R n)))) atTop
      (𝓝 (∑ i ∈ W, ∑ i' ∈ W, c i * c i' * covForm α k (φ i) (φ i'))) :=
    tendsto_finsetSum W fun i hi => tendsto_finsetSum W fun i' hi' =>
      (hμ.tendsto_gCross hβ hR (hφ i hi) (hφ i' hi') (hφL i hi) (hφL i' hi')).const_mul
        (c i * c i')
  refine hlim.congr fun n => ?_
  rw [gCross_scaled_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i' _ => by ring

/-- **The convergence of the covariance is uniform on a finite span** of
tests, for coefficients bounded by `A`. -/
theorem PairLimit.eventually_abs_gCross_sum_sub_le (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {ι : Type*} (W : Finset ι) {φ : ι → Space → ℝ}
    (hφ : ∀ i ∈ W, Continuous (φ i)) {L : ℕ} (hφL : ∀ i ∈ W, SuppIn L (φ i)) (A : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ι → ℝ, (∀ i ∈ W, |c i| ≤ A) →
      |gCross β (box (L * R n)) (scaled (fun x => ∑ i ∈ W, c i * φ i x) (R n))
          (scaled (fun x => ∑ i ∈ W, c i * φ i x) (R n)) / ((R n : ℝ) ^ 3 * X β (R n)) -
        covForm α k (fun x => ∑ i ∈ W, c i * φ i x) (fun x => ∑ i ∈ W, c i * φ i x)| ≤
          ε := by
  obtain ⟨ε', hε'0, -, hε'⟩ := exists_pos_le_one_mul_le
    (K := (W.card : ℝ) ^ 2 * A ^ 2) (by positivity) hε
  have hall : ∀ᶠ n in atTop, ∀ i ∈ W, ∀ i' ∈ W,
      |gCross β (box (L * R n)) (scaled (φ i) (R n)) (scaled (φ i') (R n)) /
          ((R n : ℝ) ^ 3 * X β (R n)) - covForm α k (φ i) (φ i')| ≤ ε' := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro i' hi'
    have ht := hμ.tendsto_gCross hβ hR (hφ i hi) (hφ i' hi') (hφL i hi) (hφL i' hi')
    filter_upwards [Metric.tendsto_nhds.mp ht ε' hε'0] with n hn
    rw [Real.dist_eq] at hn
    exact hn.le
  filter_upwards [hall] with n hn c hc
  have e : gCross β (box (L * R n)) (scaled (fun x => ∑ i ∈ W, c i * φ i x) (R n))
        (scaled (fun x => ∑ i ∈ W, c i * φ i x) (R n)) / ((R n : ℝ) ^ 3 * X β (R n)) -
      covForm α k (fun x => ∑ i ∈ W, c i * φ i x) (fun x => ∑ i ∈ W, c i * φ i x) =
      ∑ i ∈ W, ∑ i' ∈ W, c i * c i' *
        (gCross β (box (L * R n)) (scaled (φ i) (R n)) (scaled (φ i') (R n)) /
          ((R n : ℝ) ^ 3 * X β (R n)) - covForm α k (φ i) (φ i')) := by
    rw [gCross_scaled_sum, hμ.covForm_sum_sum hβ hR W hφ hφL c, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have hterm : ∀ i ∈ W, ∀ i' ∈ W, |c i * c i' *
      (gCross β (box (L * R n)) (scaled (φ i) (R n)) (scaled (φ i') (R n)) /
        ((R n : ℝ) ^ 3 * X β (R n)) - covForm α k (φ i) (φ i'))| ≤ A * A * ε' := by
    intro i hi i' hi'
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hc i hi)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hc i hi) (hc i' hi') (abs_nonneg _) hA0) (hn i hi i' hi')
      (abs_nonneg _) (mul_nonneg hA0 hA0)
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' =>
    hterm i hi i' hi').trans ?_
  have e2 : ∑ _i ∈ W, ∑ _i' ∈ W, A * A * ε' = (W.card : ℝ) ^ 2 * A ^ 2 * ε' := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [e2]
  exact hε'

/-! ### The two bounds of (project) -/

/-- **The upper bound of (project)**: a fixed predictor of the continuum is
admissible on the lattice at every large radius, so the exact minimum is
eventually below every number above the residual of the continuum. -/
theorem PairLimit.eventually_exactFormInf_lt (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {a b : Space} {h : ℝ} {f : Space → ℝ} {L : ℕ}
    (hf : Continuous f) (hfL : SuppIn L f) (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L)
    {c : ℝ} (hc : contResid α k a b h f < c) :
    ∀ᶠ n in atTop, exactFormInf (nnCoupling β) (box (L * R n))
        (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
        (scaled f (R n)) / ((R n : ℝ) ^ 3 * X β (R n)) < c := by
  have : Nonempty {p : Space → ℝ // IsPredictor a b h p} := ⟨⟨_, isPredictor_zero a b h⟩⟩
  obtain ⟨p, hp⟩ : ∃ p : {p : Space → ℝ // IsPredictor a b h p},
      covForm α k (fun x => f x - p.1 x) (fun x => f x - p.1 x) < c := exists_lt_of_ciInf_lt hc
  have hps : ∀ x, p.1 x ≠ 0 → x ∈ shellSet a b h := fun x hx => p.2.mem_shellSet hx
  have hfpL : SuppIn L fun x => f x - p.1 x := hfL.sub (suppIn_of_forall_mem_shellSet hL hps)
  have hfp : Continuous fun x => f x - p.1 x := hf.sub p.2.continuous
  have ht := hμ.tendsto_gCross hβ hR hfp hfp hfpL hfpL
  filter_upwards [ht.eventually (eventually_lt_nhds hp), hR.eventually_gt_atTop 0] with n hn hRn
  have hD : 0 < (R n : ℝ) ^ 3 * X β (R n) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr hRn) 3) (X_pos hβ _)
  have h1 := exactFormInf_le (nnCoupling_nonneg hβ) (box (L * R n))
    (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
    (scaled f (R n)) (scaled p.1 (R n))
  rw [sub_ite_scaled_eq hps hRn (scaled f (R n))] at h1
  have h2 : exactFormInf (nnCoupling β) (box (L * R n))
      (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
      (scaled f (R n)) ≤ gCross β (box (L * R n)) (scaled (fun x => f x - p.1 x) (R n))
        (scaled (fun x => f x - p.1 x) (R n)) := h1
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right h2 hD.le) hn

/-- **The lower bound of (project)**, from the bound (smooth): at a
continuity point of the residual of the continuum, the exact minimum is
eventually above every number below that residual. -/
theorem PairLimit.eventually_lt_exactFormInf (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) (hsm : SmoothBound β R) {a b : Space} {h : ℝ}
    {f : Space → ℝ} {L : ℕ} (hf : Continuous f) (hfL : SuppIn L f)
    (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L)
    (hcont : ContinuousAt (fun h' => contResid α k a b h' f) h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, contResid α k a b h f - ε <
      exactFormInf (nnCoupling β) (box (L * R n))
        (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
        (scaled f (R n)) / ((R n : ℝ) ^ 3 * X β (R n)) := by
  -- the constants of the box
  obtain ⟨CX, hCX0, hCX⟩ := hμ.eventually_X_mul_le hβ hR (2 * (L + 1))
  obtain ⟨Mf, hMf⟩ := hf.bounded_above_of_compact_support hfL.hasCompactSupport
  have hMf' : ∀ x, |f x| ≤ Mf := fun x => by
    rw [← Real.norm_eq_abs]
    exact hMf x
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = (2 * ((L : ℝ) + 1) + 1) ^ 3 * CX := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    positivity
  obtain ⟨C₆, hC₆⟩ : ∃ C₆ : ℝ, C₆ = Mf ^ 2 * C₃ := ⟨_, rfl⟩
  have hC₆0 : 0 ≤ C₆ := by
    rw [hC₆]
    positivity
  -- the parameters: `θ`, `ε₀`, `ε₁`, the width `η`, the mesh `1 / M`
  obtain ⟨θ, hθ0, hθ1, hθC⟩ := exists_pos_le_one_mul_le (K := 36 * C₆) (by positivity) hε
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = ε / 48 := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀]
    positivity
  obtain ⟨ε₁, hε₁0, hε₁1, hε₁⟩ := exists_pos_le_one_mul_le
    (K := 12 * ((1 + θ) * ((1 + θ⁻¹) * (4 * C₃)))) (by positivity) hε
  have hY₁ : (1 + θ) * ((1 + θ⁻¹) * ((2 * ε₁) ^ 2 * C₃)) ≤ ε / 12 := by
    have h1 : ε₁ ^ 2 ≤ ε₁ := by nlinarith
    have h2 : 0 ≤ (1 + θ) * ((1 + θ⁻¹) * (4 * C₃)) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have e : (1 + θ) * ((1 + θ⁻¹) * ((2 * ε₁) ^ 2 * C₃)) =
        (1 + θ) * ((1 + θ⁻¹) * (4 * C₃)) * ε₁ ^ 2 := by ring
    rw [e]
    linarith
  obtain ⟨R₀, hR₀⟩ := exists_modulus hf hfL.hasCompactSupport hε₁0
  obtain ⟨δf, hδf0, hδf⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : Space, (∀ k, |x k - y k| ≤ δ) → |f x - f y| ≤ ε₁ :=
    ⟨((max R₀ 1 : ℕ) : ℝ)⁻¹,
      inv_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le one_pos (le_max_right R₀ 1))),
      hR₀ (max R₀ 1) (le_max_left _ _)⟩
  obtain ⟨δr, hδr0, hδr⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨η, hη0, hη1, hη2, hη3⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 6 ∧ 2 * η ≤ δf ∧ 5 * η < δr := by
    refine ⟨min (1 / 6) (min (δf / 2) (δr / 6)), by positivity, min_le_left _ _, ?_, ?_⟩
    · have h1 : min (1 / 6) (min (δf / 2) (δr / 6)) ≤ δf / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have h1 : min (1 / 6) (min (δf / 2) (δr / 6)) ≤ δr / 6 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
  obtain ⟨C, hC⟩ := hsm η hη0
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = max C 0 * (4 * (Mf ^ 2 * C₃) + 2 * ε₀) := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by
    rw [hA₀]
    exact mul_nonneg (le_max_right _ _) (by positivity)
  obtain ⟨xM, hxM0, -, hxM⟩ := exists_pos_le_one_mul_le
    (K := 12 * ((1 + θ⁻¹) * (72 * A₀ / η ^ 4 * C₃))) (by positivity) hε
  obtain ⟨M, hM⟩ := exists_nat_ge (max η⁻¹ xM⁻¹)
  have hMr : (0 : ℝ) < M := lt_of_lt_of_le (inv_pos.mpr hη0) ((le_max_left _ _).trans hM)
  have hM0 : 0 < M := Nat.cast_pos.mp hMr
  have hMη : (M : ℝ)⁻¹ ≤ η := inv_le_of_inv_le₀ hη0 ((le_max_left _ _).trans hM)
  have hMx : (M : ℝ)⁻¹ ≤ xM := inv_le_of_inv_le₀ hxM0 ((le_max_right _ _).trans hM)
  have hY₂ : (1 + θ⁻¹) * (72 * A₀ / (η ^ 4 * M) * C₃) ≤ ε / 12 := by
    have h2 : 0 ≤ (1 + θ⁻¹) * (72 * A₀ / η ^ 4 * C₃) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hMx h2
    have e : (1 + θ⁻¹) * (72 * A₀ / (η ^ 4 * M) * C₃) =
        (1 + θ⁻¹) * (72 * A₀ / η ^ 4 * C₃) * (M : ℝ)⁻¹ := by ring
    rw [e]
    linarith
  -- the fixed finite family: the test and the bumps of the grid
  obtain ⟨W, hW⟩ : ∃ W : Finset (Option Site), W = Finset.insertNone (box ((L + 2) * M)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Option Site → Space → ℝ, φ = fun o => o.elim f (gridBump M) :=
    ⟨_, rfl⟩
  have hφc : ∀ o ∈ W, Continuous (φ o) := by
    intro o _
    rw [hφ]
    cases o with
    | none => exact hf
    | some j => exact (contDiff_gridBump M j).continuous
  have hφL : ∀ o ∈ W, SuppIn ((L + 3 : ℕ) : ℝ) (φ o) := by
    intro o ho
    rw [hφ]
    cases o with
    | none =>
      refine hfL.mono ?_
      push_cast
      linarith
    | some j =>
      rw [hW, Finset.some_mem_insertNone] at ho
      refine suppIn_gridBump hM0 ho ?_
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
      push_cast
      nlinarith
  have hunif := hμ.eventually_abs_gCross_sum_sub_le hβ hR W hφc hφL (A₀ / η ^ 3 + 1)
    (ε := ε / 12) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (3 / η)
  filter_upwards [hR.eventually_ge_atTop (max N₁ (5 * M)), hCX, hC, hunif] with n hn hCXn hCn hun
  -- the radius is large
  have hRn2 : 5 * M ≤ R n := (le_max_right _ _).trans hn
  have h3η : 3 / η ≤ (R n : ℝ) := hN₁.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
  have hRr : (0 : ℝ) < R n := lt_of_lt_of_le (by positivity) h3η
  have hRn0 : 0 < R n := Nat.cast_pos.mp hRr
  have hηR : 3 ≤ η * (R n : ℝ) := by
    have h1 := (div_le_iff₀ hη0).mp h3η
    linarith
  -- the radius of the averages
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈η * (R n : ℝ)⌉₊ := ⟨_, rfl⟩
  have hm1 : η * (R n : ℝ) ≤ m := by
    rw [hm]
    exact Nat.le_ceil _
  have hmlt : (m : ℝ) < η * (R n : ℝ) + 1 := by
    rw [hm]
    exact Nat.ceil_lt_add_one (by positivity)
  have hη2R := mul_le_mul_of_nonneg_right hη2 hRr.le
  have hη1R := mul_le_mul_of_nonneg_right hη1 hRr.le
  have hm2 : (m : ℝ) ≤ δf * R n := by linarith
  have hm3 : m + m ≤ R n := by
    have h1 : (m : ℝ) + m ≤ R n := by linarith
    exact_mod_cast h1
  have hwidth : (M : ℝ)⁻¹ + (R n : ℝ)⁻¹ + 2 * (m : ℝ) / R n ≤ 4 * η := by
    have e : (R n : ℝ)⁻¹ + 2 * (m : ℝ) / R n = (1 + 2 * (m : ℝ)) / R n := by ring
    have h1 : (1 + 2 * (m : ℝ)) / R n ≤ 3 * η := by
      rw [div_le_iff₀ hRr]
      linarith
    linarith
  have hCXn' : X β (2 * ((L + 1) * R n)) ≤ CX * X β (R n) := by
    rw [← Nat.mul_assoc]
    exact hCXn
  -- the abbreviations at this radius
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (R n : ℝ) ^ 3 * X β (R n) := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact mul_pos (pow_pos hRr 3) (X_pos hβ _)
  obtain ⟨S, hS⟩ : ∃ S : Finset Site,
      S = cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n) :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = exactFormInf (nnCoupling β) (box (L * R n)) S (scaled f (R n)) := ⟨_, rfl⟩
  rw [← hS, ← hE, ← hD]
  have hK := nnCoupling_nonneg hβ
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact exactFormInf_nonneg hK _ _ _
  have hGf : gCross β (box (L * R n)) (scaled f (R n)) (scaled f (R n)) ≤ C₆ * D := by
    have h1 := gCross_scaled_le hβ hfL hRn0 hMf' hCXn'
    rw [← hC₃, ← hD] at h1
    rw [hC₆]
    linarith
  have hEle : E ≤ C₆ * D := by
    have h1 := exactFormInf_le hK (box (L * R n)) S (scaled f (R n)) fun _ => 0
    have e : (fun i => scaled f (R n) i - (if i ∈ S then (0 : ℝ) else 0)) =
        scaled f (R n) := by
      funext i
      rw [ite_self, sub_zero]
    rw [e, ← gCross_self, ← hE] at h1
    exact h1.trans hGf
  -- a nearly optimal predictor on the lattice shell
  have hlt : E < E + ε₀ * D := lt_add_of_pos_right _ (mul_pos hε₀0 hDpos)
  obtain ⟨x, hx⟩ : ∃ x : Site → ℝ, pairFormInf (nnCoupling β) (box (L * R n))
      (fun i => scaled f (R n) i - (if i ∈ S then x i else 0)) < E + ε₀ * D := by
    rw [hE] at hlt ⊢
    exact exists_lt_of_ciInf_lt hlt
  obtain ⟨w, hw⟩ : ∃ w : Site → ℝ, w = fun i => if i ∈ S then x i else 0 := ⟨_, rfl⟩
  have hwS : ∀ i, w i ≠ 0 → sitePoint (R n) i ∈ shellSet a b h := by
    intro i hi
    by_cases hiS : i ∈ S
    · rw [hS] at hiS
      exact (mem_cubeShell_iff hRn0).mp hiS
    · refine absurd ?_ hi
      rw [hw]
      exact ite_eq_right hiS
  have hQ : gCross β (box (L * R n)) (fun i => scaled f (R n) i - w i)
      (fun i => scaled f (R n) i - w i) ≤ E + ε₀ * D := by
    rw [hw, gCross_self]
    exact hx.le
  have hQD : E + ε₀ * D ≤ (Mf ^ 2 * C₃ + ε₀) * D := by
    rw [← hC₆]
    linarith
  -- its averages, interpolated on the grid
  obtain ⟨u, hu_abs, hu_supp, hu_form⟩ := exists_interp_predictor hβ hfL hL hRn0 hM0 hη0
    hε₀0.le hθ0 hCX0 hC₃ hD hA₀ hMf' hδf hCXn' hm1 hm2 hm3 hRn2 hwidth (hCn m hm1) hwS hQ hQD
  obtain ⟨p, hp⟩ : ∃ p : Space → ℝ, p = gridInterp (R n) M ((L + 2) * M) u := ⟨_, rfl⟩
  rw [← hp] at hu_supp hu_form
  have hpred : IsPredictor a b (h + 5 * η) p :=
    isPredictor_of_forall_mem_shellSet (by linarith) (by
      rw [hp]
      exact contDiff_gridInterp _ _ _ _) hu_supp
  have hr1 := hμ.contResid_le hβ hR hf hfL.hasCompactSupport hpred
  have hr2 : contResid α k a b h f - ε / 2 < contResid α k a b (h + 5 * η) f := by
    have h1 : dist (contResid α k a b (h + 5 * η) f) (contResid α k a b h f) < ε / 2 :=
      hδr (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        exact hη3)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  -- the test less the interpolant, as a combination of the family
  obtain ⟨c, hc⟩ : ∃ c : Option Site → ℝ,
      c = fun o => o.elim 1 fun j => -u (gridSite (R n) M j) := ⟨_, rfl⟩
  have hcA : ∀ o ∈ W, |c o| ≤ A₀ / η ^ 3 + 1 := by
    intro o _
    rw [hc]
    cases o with
    | none =>
      have h1 : 0 ≤ A₀ / η ^ 3 := by positivity
      show |(1 : ℝ)| ≤ A₀ / η ^ 3 + 1
      rw [abs_one]
      linarith
    | some j =>
      show |-u (gridSite (R n) M j)| ≤ A₀ / η ^ 3 + 1
      rw [abs_neg]
      exact hu_abs _
  have hfun : (fun x => ∑ o ∈ W, c o * φ o x) = fun x => f x - p x := by
    funext x
    rw [hW, Finset.sum_insertNone, hc, hφ, hp]
    show 1 * f x + ∑ j ∈ box ((L + 2) * M), -u (gridSite (R n) M j) * gridBump M j x =
      f x - ∑ j ∈ box ((L + 2) * M), u (gridSite (R n) M j) * gridBump M j x
    rw [one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg (fun z => f x + z) (Finset.sum_congr rfl fun j _ => neg_mul _ _)
  have hun' := hun c hcA
  rw [hfun] at hun'
  -- from the box of the family to the box of the estimates
  have hpL : SuppIn ((L + 1 : ℕ) : ℝ) p :=
    suppIn_of_forall_mem_shellSet (h := h + 4 * η) (fun i => by
      push_cast
      exact ⟨by linarith [(hL i).1], by linarith [(hL i).2]⟩) hu_supp
  have hfpL : SuppIn ((L + 1 : ℕ) : ℝ) fun x => f x - p x := by
    refine (hfL.mono ?_).sub hpL
    push_cast
    linarith
  have hzero : ∀ i, i ∉ box ((L + 1) * R n) → scaled (fun x => f x - p x) (R n) i = 0 :=
    fun i hi => hfpL.scaled_eq_zero hRn0 hi
  have hGeq : gCross β (box ((L + 3) * R n)) (scaled (fun x => f x - p x) (R n))
      (scaled (fun x => f x - p x) (R n)) =
      gCross β (box ((L + 1) * R n)) (fun i => scaled f (R n) i - p (sitePoint (R n) i))
        (fun i => scaled f (R n) i - p (sitePoint (R n) i)) :=
    gCross_of_subset β (box_subset (Nat.mul_le_mul_right _ (by omega))) hzero hzero
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = gCross β (box ((L + 1) * R n))
      (fun i => scaled f (R n) i - p (sitePoint (R n) i))
      (fun i => scaled f (R n) i - p (sitePoint (R n) i)) / D := ⟨_, rfl⟩
  rw [hGeq, ← hD, ← hg] at hun'
  -- the final arithmetic
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = E / D := ⟨_, rfl⟩
  have hED : E = e * D := by
    rw [he, div_mul_cancel₀ _ hDpos.ne']
  rw [← he]
  have he0 : 0 ≤ e := by
    rw [he]
    exact div_nonneg hE0 hDpos.le
  have heC : e ≤ C₆ := by
    rw [he, div_le_iff₀ hDpos]
    exact hEle
  have hr' : contResid α k a b (h + 5 * η) f ≤ g + ε / 12 := by
    linarith [(abs_le.mp hun').1]
  have hgle : g ≤ (1 + θ) * ((1 + θ) * (e + ε₀) + (1 + θ⁻¹) * ((2 * ε₁) ^ 2 * C₃)) +
      (1 + θ⁻¹) * (72 * A₀ / (η ^ 4 * M) * C₃) := by
    rw [hg, div_le_iff₀ hDpos]
    refine hu_form.trans (le_of_eq ?_)
    rw [hED]
    ring
  have hθC' : 3 * θ * C₆ ≤ ε / 12 := by linarith
  exact project_final_core hε hθ0 hθ1 he0 heC hθC' hε₀ hY₁ hY₂ hr2 hr' hgle

/-- **(project) of Lemma 6.2**, from the bound (smooth): at a continuity
point of the residual of the continuum, `P_∞(f_R, f_R) / (N X)` tends to
it. -/
theorem PairLimit.tendsto_exactFormInf (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) (hsm : SmoothBound β R) {a b : Space} {h : ℝ}
    {f : Space → ℝ} {L : ℕ} (hf : Continuous f) (hfL : SuppIn L f)
    (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L)
    (hcont : ContinuousAt (fun h' => contResid α k a b h' f) h) :
    Tendsto (fun n => exactFormInf (nnCoupling β) (box (L * R n))
        (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
        (scaled f (R n)) / ((R n : ℝ) ^ 3 * X β (R n))) atTop
      (𝓝 (contResid α k a b h f)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_,
    fun c hc => hμ.eventually_exactFormInf_lt hβ hR hf hfL hL hc⟩
  have h1 := hμ.eventually_lt_exactFormInf hβ hR hsm hf hfL hL hcont (sub_pos.mpr hc)
  filter_upwards [h1] with n hn
  linarith

/-! ### The penalty -/

/-- **The penalty of Lemma 6.2.** Where (project) holds, the excess of the
penalized minimum over the exact one, divided by `N X`, tends to zero in
the order `lim_{t → ∞} limsup_R`: a fixed predictor of the continuum has
bounded counting norm divided by `N`. -/
theorem PairLimit.exists_penFormInf_sub_le (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {a b : Space} {h : ℝ} {f : Space → ℝ} {L : ℕ}
    (hf : Continuous f) (hfL : SuppIn L f) (hL : ∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L)
    (hconv : Tendsto (fun n => exactFormInf (nnCoupling β) (box (L * R n))
        (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
        (scaled f (R n)) / ((R n : ℝ) ^ 3 * X β (R n))) atTop
      (𝓝 (contResid α k a b h f))) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ᶠ n in atTop,
      penFormInf (nnCoupling β) (box (L * R n))
          (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
          (t * (X β (R n))⁻¹) (scaled f (R n)) -
        exactFormInf (nnCoupling β) (box (L * R n))
          (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
          (scaled f (R n)) ≤ ε * ((R n : ℝ) ^ 3 * X β (R n)) := by
  have : Nonempty {p : Space → ℝ // IsPredictor a b h p} := ⟨⟨_, isPredictor_zero a b h⟩⟩
  have hlt : contResid α k a b h f < contResid α k a b h f + ε / 4 := by linarith
  obtain ⟨p, hp⟩ : ∃ p : {p : Space → ℝ // IsPredictor a b h p},
      covForm α k (fun x => f x - p.1 x) (fun x => f x - p.1 x) <
        contResid α k a b h f + ε / 4 := exists_lt_of_ciInf_lt hlt
  obtain ⟨Mp, hMp⟩ := p.2.continuous.bounded_above_of_compact_support p.2.2.1
  have hMp' : ∀ x, |p.1 x| ≤ Mp := fun x => by
    rw [← Real.norm_eq_abs]
    exact hMp x
  have hps : ∀ x, p.1 x ≠ 0 → x ∈ shellSet a b h := fun x hx => p.2.mem_shellSet hx
  have hfpL : SuppIn L fun x => f x - p.1 x := hfL.sub (suppIn_of_forall_mem_shellSet hL hps)
  have hfp : Continuous fun x => f x - p.1 x := hf.sub p.2.continuous
  have ht := hμ.tendsto_gCross hβ hR hfp hfp hfpL hfpL
  have hlt2 : contResid α k a b h f - ε / 4 < contResid α k a b h f := by linarith
  refine ⟨4 * (Mp ^ 2 * (2 * (L : ℝ) + 1) ^ 3) / ε + 1, fun t ht0 => ?_⟩
  have hq : 0 ≤ 4 * (Mp ^ 2 * (2 * (L : ℝ) + 1) ^ 3) / ε := by positivity
  have htpos : 0 < t := by linarith
  have ht1 : 4 * (Mp ^ 2 * (2 * (L : ℝ) + 1) ^ 3) ≤ t * ε :=
    (div_le_iff₀ hε).mp (by linarith)
  filter_upwards [ht.eventually (eventually_lt_nhds hp),
    hconv.eventually (eventually_gt_nhds hlt2), hR.eventually_gt_atTop 0] with n hn1 hn2 hRn
  have hRr : (0 : ℝ) < R n := Nat.cast_pos.mpr hRn
  have hR1 : (1 : ℝ) ≤ R n := by exact_mod_cast hRn
  have hX := X_pos hβ (R n)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (R n : ℝ) ^ 3 * X β (R n) := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact mul_pos (pow_pos hRr 3) hX
  obtain ⟨S, hS⟩ : ∃ S : Finset Site,
      S = cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n) :=
    ⟨_, rfl⟩
  rw [← hD] at hn1
  rw [← hS, ← hD] at hn2 ⊢
  have hc : 0 < t * (X β (R n))⁻¹ := mul_pos htpos (inv_pos.mpr hX)
  have h1 := penFormInf_le_add (nnCoupling_nonneg hβ) (box (L * R n)) S hc (scaled f (R n))
    (scaled p.1 (R n))
  have e : (fun i => scaled f (R n) i - (if i ∈ S then scaled p.1 (R n) i else 0)) =
      fun i => scaled f (R n) i - scaled p.1 (R n) i := by
    rw [hS]
    exact sub_ite_scaled_eq hps hRn (scaled f (R n))
  have e' : pairFormInf (nnCoupling β) (box (L * R n))
      (fun i => scaled f (R n) i - scaled p.1 (R n) i) =
      gCross β (box (L * R n)) (scaled (fun x => f x - p.1 x) (R n))
        (scaled (fun x => f x - p.1 x) (R n)) := rfl
  rw [e, e'] at h1
  -- the counting norm of the fixed predictor
  have hsum : ∑ z ∈ box (L * R n), (if z ∈ S then scaled p.1 (R n) z ^ 2 else 0) ≤
      Mp ^ 2 * ((2 * (L : ℝ) + 1) ^ 3 * (R n : ℝ) ^ 3) := by
    have hterm : ∀ z ∈ box (L * R n),
        (if z ∈ S then scaled p.1 (R n) z ^ 2 else 0) ≤ Mp ^ 2 := by
      intro z _
      split_ifs
      · have h2 := abs_le.mp (hMp' (sitePoint (R n) z))
        exact sq_le_sq' h2.1 h2.2
      · exact sq_nonneg _
    have hcard : (2 * ((L * R n : ℕ) : ℝ) + 1) ^ 3 ≤
        (2 * (L : ℝ) + 1) ^ 3 * (R n : ℝ) ^ 3 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      push_cast
      nlinarith
    calc ∑ z ∈ box (L * R n), (if z ∈ S then scaled p.1 (R n) z ^ 2 else 0)
        ≤ ∑ _z ∈ box (L * R n), Mp ^ 2 := Finset.sum_le_sum hterm
      _ = (2 * ((L * R n : ℕ) : ℝ) + 1) ^ 3 * Mp ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, card_box_cast]
      _ ≤ (2 * (L : ℝ) + 1) ^ 3 * (R n : ℝ) ^ 3 * Mp ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = Mp ^ 2 * ((2 * (L : ℝ) + 1) ^ 3 * (R n : ℝ) ^ 3) := by ring
  have hpen : (t * (X β (R n))⁻¹)⁻¹ *
      ∑ z ∈ box (L * R n), (if z ∈ S then scaled p.1 (R n) z ^ 2 else 0) ≤ ε / 4 * D := by
    have e1 : (t * (X β (R n))⁻¹)⁻¹ = X β (R n) * t⁻¹ := by
      rw [mul_inv, inv_inv, mul_comm]
    have h3 : 0 ≤ X β (R n) * t⁻¹ := mul_nonneg hX.le (inv_nonneg.mpr htpos.le)
    have h4 : Mp ^ 2 * (2 * (L : ℝ) + 1) ^ 3 * t⁻¹ ≤ ε / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ htpos]
      linarith
    calc (t * (X β (R n))⁻¹)⁻¹ *
          ∑ z ∈ box (L * R n), (if z ∈ S then scaled p.1 (R n) z ^ 2 else 0)
        ≤ X β (R n) * t⁻¹ * (Mp ^ 2 * ((2 * (L : ℝ) + 1) ^ 3 * (R n : ℝ) ^ 3)) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left hsum h3
      _ = Mp ^ 2 * (2 * (L : ℝ) + 1) ^ 3 * t⁻¹ * D := by
          rw [hD]
          ring
      _ ≤ ε / 4 * D := mul_le_mul_of_nonneg_right h4 hDpos.le
  have hn1' := (div_lt_iff₀ hDpos).mp hn1
  have hn2' := (lt_div_iff₀ hDpos).mp hn2
  have hεD := mul_pos hε hDpos
  linarith

/-! ### Lemma 6.2 -/

/-- **Lemma 6.2 from the bound (smooth) of Lemma 6.1.** Along radii with a
limiting pair measure (`PairLimit`) on which the smoothing bound holds
(`SmoothBound`), exact linear prediction passes to the continuum:
`ProjectLimit`, that is, (project) at every continuity point of the residual
and the vanishing of the penalty there. -/
theorem projectLimit_of_smoothBound (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) (hsm : SmoothBound β R) : ProjectLimit β R α k := by
  intro a b h f L _ _ hf hfL hL hcont
  have hconv := hμ.tendsto_exactFormInf hβ hR hsm hf.continuous hfL hL hcont
  exact ⟨hconv, fun ε hε => hμ.exists_penFormInf_sub_le hβ hR hf.continuous hfL hL hconv hε⟩

end Limit

end HigherVoa.Ising
