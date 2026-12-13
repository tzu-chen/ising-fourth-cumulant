module

public import HigherVoa.Ising.Variance
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The limiting pair measure and the covariance of scaled tests

Lemma 5.1 concerns a subsequence of radii satisfying (20) along which the
measures

`μ_R = X⁻¹ ∑_x G(0, x) δ_{x / R}`

converge vaguely to a measure `μ = α δ₀ + k(x) dx` with `k` locally
integrable and positive almost everywhere. Section 6 opens with the limit of
the covariance of two scaled tests,

`G(f_R, h_R) / (N X) → (f, h)_μ = ∫ μ(dz) ∫ f(x) h(x + z) dx`.

This file states the first as a property `PairLimit β R α k` of a sequence of
radii, a number `α` and a function `k`, and proves the second from it. The
measure `μ` is not an object of the file: integration against it is the
functional `limitAvg α k φ = α φ(0) + ∫ k φ`.

`PairExistence.lean` proves subsequential existence for compactly supported
continuous tests. `PairBounds.lean` gives the density bounds and the dyadic
lower bounds for tests. Convergence on Schwartz tests remains open.

## Main definitions

* `Ising.pairAvg β R φ`: `∫ φ dμ_R`.
* `Ising.limitAvg α k φ`: `∫ φ dμ` for `μ = α δ₀ + k dx`.
* `Ising.crossCorr f g z = ∫ f(x) g(x + z) dx` and
  `Ising.covForm α k f g = (f, g)_μ`.
* `Ising.PairLimit β R α k`.

## Main statements

* `abs_riemann_sub_integral_le`: a Riemann sum over the lattice of mesh
  `1 / R` differs from the integral by at most the oscillation over a cell
  times the number of cells.
* `PairLimit.tendsto_cross`: **the covariance of two scaled tests divided by
  `N X` tends to `(f, g)_μ`**.
* `PairLimit.covForm_nonneg`, `PairLimit.covForm_sub_sub`: the limiting form
  is positive semidefinite and expands as a bilinear form.
* `X_floor_le_pairAvg`, `PairLimit.eventually_X_mul_le`: the mass of `μ_R` in
  a cube is at most its integral of a tent function, so it stays bounded.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace HigherVoa.Ising

/-! ### Points, supports and averages -/

/-- The space `ℝ³` of the scaled lattice, with the maximum norm. -/
abbrev Space : Type := Fin 3 → ℝ

/-- The point `x / R` of `ℝ³` for a site `x`. -/
def sitePoint (R : ℝ) (x : Site) : Space := fun i => (x i : ℝ) / R

theorem scaled_eq (f : Space → ℝ) (R : ℝ) (x : Site) : scaled f R x = f (sitePoint R x) := rfl

theorem sitePoint_add (R : ℝ) (x y : Site) :
    sitePoint R (x + y) = sitePoint R x + sitePoint R y := by
  funext i
  simp only [sitePoint, Pi.add_apply, Int.cast_add, add_div]

/-- The function `φ` vanishes outside the cube `[-L, L]³`. -/
def SuppIn (L : ℝ) (φ : Space → ℝ) : Prop := ∀ x, φ x ≠ 0 → ∀ k, |x k| ≤ L

theorem SuppIn.mono {L L' : ℝ} {φ : Space → ℝ} (h : SuppIn L φ) (hL : L ≤ L') : SuppIn L' φ :=
  fun x hx k => (h x hx k).trans hL

theorem SuppIn.hasCompactSupport {L : ℝ} {φ : Space → ℝ} (h : SuppIn L φ) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) L) fun x hx => by
    rw [mem_closedBall_zero_iff]
    by_cases hL : 0 ≤ L
    · exact (pi_norm_le_iff_of_nonneg hL).mpr fun k => by
        rw [Real.norm_eq_abs]
        exact h x hx k
    · exact absurd ((abs_nonneg _).trans (h x hx 0)) hL

theorem SuppIn.sub {L : ℝ} {u p : Space → ℝ} (hu : SuppIn L u) (hp : SuppIn L p) :
    SuppIn L fun x => u x - p x := fun x hx k => by
  by_cases h : u x = 0
  · refine hp x (fun hp0 => hx ?_) k
    show u x - p x = 0
    rw [h, hp0, sub_zero]
  · exact hu x h k

theorem SuppIn.add {L : ℝ} {u p : Space → ℝ} (hu : SuppIn L u) (hp : SuppIn L p) :
    SuppIn L fun x => u x + p x := fun x hx k => by
  by_cases h : u x = 0
  · refine hp x (fun hp0 => hx ?_) k
    show u x + p x = 0
    rw [h, hp0, add_zero]
  · exact hu x h k

/-- A function with compact support vanishes outside a cube. -/
theorem exists_suppIn {φ : Space → ℝ} (h : HasCompactSupport φ) : ∃ L : ℕ, SuppIn L φ := by
  obtain ⟨r, hr⟩ := h.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨L, hL⟩ := exists_nat_ge r
  refine ⟨L, fun x hx k => ?_⟩
  have h1 : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp (hr (subset_tsupport φ hx))
  have h2 := norm_le_pi_norm x k
  rw [Real.norm_eq_abs] at h2
  linarith

/-- A scaled test vanishes outside the box of the scaled support. -/
theorem SuppIn.scaled_eq_zero {L : ℕ} {φ : Space → ℝ} (h : SuppIn L φ) {R : ℕ}
    (hR : 0 < R) {x : Site} (hx : x ∉ box (L * R)) : scaled φ R x = 0 := by
  by_contra hne
  refine hx (mem_box_of_abs_le fun k => ?_)
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have h1 : |(x k : ℝ) / R| ≤ L := h _ hne k
  rw [abs_div, abs_of_pos hRr, div_le_iff₀ hRr] at h1
  rw [Nat.cast_mul]
  exact h1

/-- `∫ φ dμ_R` for the measure `μ_R = X_R⁻¹ ∑_x G(0, x) δ_{x / R}` of (21) of
the manuscript. -/
def pairAvg (β : ℝ) (R : ℕ) (φ : Space → ℝ) : ℝ :=
  (X β R)⁻¹ * ∑' x : Site, G β 0 x * scaled φ R x

theorem pairAvg_eq_sum (β : ℝ) {L : ℕ} {φ : Space → ℝ} (h : SuppIn L φ) {R : ℕ} (hR : 0 < R) :
    pairAvg β R φ = (X β R)⁻¹ * ∑ x ∈ box (L * R), G β 0 x * scaled φ R x := by
  rw [pairAvg, tsum_eq_sum fun x hx => by rw [h.scaled_eq_zero hR hx, mul_zero]]

/-- `∫ φ dμ` for the measure `μ = α δ₀ + k(x) dx`. -/
def limitAvg (α : ℝ) (k : Space → ℝ) (φ : Space → ℝ) : ℝ := α * φ 0 + ∫ z, k z * φ z

/-- `∫ f(x) g(x + z) dx`. -/
def crossCorr (f g : Space → ℝ) (z : Space) : ℝ := ∫ x, f x * g (x + z)

/-- The limiting covariance `(f, g)_μ = ∫ μ(dz) ∫ f(x) g(x + z) dx` of
Section 6, for `μ = α δ₀ + k(x) dx`. -/
def covForm (α : ℝ) (k : Space → ℝ) (f g : Space → ℝ) : ℝ := limitAvg α k (crossCorr f g)

/-- **The limiting pair measure** (the part of Lemma 5.1 used by
Corollaries 7.2 and 10.2). Along the radii `R n` the measures `μ_R` converge
vaguely to `α δ₀ + k(x) dx`, where `α ≥ 0` and `k` is nonnegative, locally
integrable and positive almost everywhere. -/
structure PairLimit (β : ℝ) (R : ℕ → ℕ) (α : ℝ) (k : Space → ℝ) : Prop where
  alpha_nonneg : 0 ≤ α
  measurable : Measurable k
  nonneg : ∀ x, 0 ≤ k x
  pos : ∀ᵐ x, 0 < k x
  locallyIntegrable : LocallyIntegrable k
  vague : ∀ φ : Space → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => pairAvg β (R n) φ) atTop (𝓝 (limitAvg α k φ))

/-! ### Riemann sums -/

/-- The cell of the site `a` in the lattice of mesh `1 / R`. -/
def cell (R : ℕ) (a : Site) : Set Space :=
  Set.pi Set.univ fun i => Set.Ico ((a i : ℝ) / R) (((a i : ℝ) + 1) / R)

theorem measurableSet_cell (R : ℕ) (a : Site) : MeasurableSet (cell R a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem mem_cell_iff {R : ℕ} (hR : 0 < R) {a : Site} {x : Space} :
    x ∈ cell R a ↔ ∀ i, ⌊x i * R⌋ = a i := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  rw [cell, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ hRr, lt_div_iff₀ hRr]

theorem volume_cell {R : ℕ} (hR : 0 < R) (a : Site) :
    volume (cell R a) = ENNReal.ofReal ((R : ℝ)⁻¹ ^ 3) := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have e : ∀ i : Fin 3, ((a i : ℝ) + 1) / R - (a i : ℝ) / R = (R : ℝ)⁻¹ := fun i => by ring
  rw [cell, Real.volume_pi_Ico]
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (inv_nonneg.mpr hRr.le)]

theorem volume_real_cell {R : ℕ} (hR : 0 < R) (a : Site) :
    volume.real (cell R a) = (R : ℝ)⁻¹ ^ 3 := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  rw [measureReal_def, volume_cell hR, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hRr.le) 3)]

theorem cell_pairwise {R : ℕ} (hR : 0 < R) (s : Finset Site) :
    Set.Pairwise (↑s) (Function.onFun Disjoint (cell R)) := fun a _ a' _ hne =>
  Set.disjoint_left.mpr fun x hx hx' => hne <| funext fun i => by
    rw [← (mem_cell_iff hR).mp hx i, (mem_cell_iff hR).mp hx' i]

/-- The cells of the sites of the box of radius `L R` cover the cube
`[-L, L]³`. -/
theorem mem_iUnion_cell {L R : ℕ} (hR : 0 < R) {x : Space} (hx : ∀ k, |x k| ≤ L) :
    x ∈ ⋃ a ∈ box (L * R), cell R a := by
  have hRr : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine Set.mem_biUnion (x := fun i => ⌊x i * R⌋) ?_ ((mem_cell_iff hR).mpr fun i => rfl)
  rw [Finset.mem_coe, mem_box]
  intro i
  have h1 := abs_le.mp (hx i)
  rw [abs_le]
  constructor
  · rw [Int.le_floor]
    push_cast
    have := mul_le_mul_of_nonneg_right h1.1 hRr
    linarith
  · have h2 := Int.floor_le (x i * R)
    have h3 := mul_le_mul_of_nonneg_right h1.2 hRr
    have h4 : (⌊x i * (R : ℝ)⌋ : ℝ) ≤ ((L * R : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h4

/-- **Riemann sums.** For a continuous function that vanishes outside the
cube `[-L, L]³` and changes by at most `ω` between two points whose
coordinates differ by at most `1 / R`, the Riemann sum over the lattice of
mesh `1 / R` differs from the integral by at most `(2 L + 1)³ ω`. -/
theorem abs_riemann_sub_integral_le {F : Space → ℝ} (hF : Continuous F) {L R : ℕ} (hR : 0 < R)
    (hL : SuppIn L F) {ω : ℝ}
    (hω : ∀ x y : Space, (∀ k, |x k - y k| ≤ (R : ℝ)⁻¹) → |F x - F y| ≤ ω) :
    |(R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), F (sitePoint R a) - ∫ x, F x| ≤
      (2 * (L : ℝ) + 1) ^ 3 * ω := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hω0 : 0 ≤ ω := (abs_nonneg _).trans (hω 0 0 fun k => by
    rw [sub_self, abs_zero]
    exact inv_nonneg.mpr hRr.le)
  have hint : Integrable F := hF.integrable_of_hasCompactSupport hL.hasCompactSupport
  have hU : ∫ x, F x = ∑ a ∈ box (L * R), ∫ x in cell R a, F x := by
    rw [← integral_biUnion_finset _ (fun a _ => measurableSet_cell R a) (cell_pairwise hR _)
      fun a _ => hint.integrableOn]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    by_contra hne
    exact hx (mem_iUnion_cell hR (hL x hne))
  rw [hU, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcell : ∀ a ∈ box (L * R),
      |(R : ℝ)⁻¹ ^ 3 * F (sitePoint R a) - ∫ x in cell R a, F x| ≤ ω * (R : ℝ)⁻¹ ^ 3 := by
    intro a _
    have hfin : volume (cell R a) < ⊤ := by
      rw [volume_cell hR]
      exact ENNReal.ofReal_lt_top
    have h1 : (R : ℝ)⁻¹ ^ 3 * F (sitePoint R a) = ∫ _ in cell R a, F (sitePoint R a) := by
      rw [setIntegral_const, volume_real_cell hR, smul_eq_mul]
    rw [h1, ← integral_sub (integrableOn_const hfin.ne) hint.integrableOn]
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell R a)
      (f := fun x => F (sitePoint R a) - F x) (C := ω) hfin fun x hx => by
        rw [Real.norm_eq_abs]
        refine hω _ _ fun k => ?_
        have hk := Set.mem_univ_pi.mp hx k
        rw [Set.mem_Ico] at hk
        have e : ((a k : ℝ) + 1) / R = (a k : ℝ) / R + (R : ℝ)⁻¹ := by ring
        have hi : 0 < (R : ℝ)⁻¹ := inv_pos.mpr hRr
        rw [abs_le]
        constructor
        · show -(R : ℝ)⁻¹ ≤ (a k : ℝ) / R - x k
          linarith [hk.2]
        · show (a k : ℝ) / R - x k ≤ (R : ℝ)⁻¹
          linarith [hk.1]
    rwa [Real.norm_eq_abs, volume_real_cell hR] at h2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  rw [Finset.sum_const, card_box, nsmul_eq_mul]
  push_cast
  have h3 : (2 * ((L : ℝ) * R) + 1) * (R : ℝ)⁻¹ ≤ 2 * L + 1 := by
    have h1R : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hRi : (R : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1R
    have e : (2 * ((L : ℝ) * R) + 1) * (R : ℝ)⁻¹ = 2 * L + (R : ℝ)⁻¹ := by
      field_simp
    linarith
  have h4 : 0 ≤ (2 * ((L : ℝ) * R) + 1) * (R : ℝ)⁻¹ := by positivity
  calc (2 * ((L : ℝ) * R) + 1) ^ 3 * (ω * (R : ℝ)⁻¹ ^ 3)
      = ((2 * ((L : ℝ) * R) + 1) * (R : ℝ)⁻¹) ^ 3 * ω := by ring
    _ ≤ (2 * (L : ℝ) + 1) ^ 3 * ω :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h4 h3 3) hω0

/-! ### The correlation of two tests on the lattice and in the continuum -/

/-- `R⁻³ ∑_a f(a / R) g(a / R + z)`, the Riemann sum of `crossCorr f g z`. -/
def latCorr (L R : ℕ) (f g : Space → ℝ) (z : Space) : ℝ :=
  (R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), f (sitePoint R a) * g (sitePoint R a + z)

theorem abs_latCorr_sub_crossCorr_le {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    {L R : ℕ} (hR : 0 < R) (hfL : SuppIn L f) {Mf Mg ωf ωg : ℝ} (hMf : ∀ x, |f x| ≤ Mf)
    (hMg : ∀ x, |g x| ≤ Mg)
    (hωf : ∀ x y : Space, (∀ k, |x k - y k| ≤ (R : ℝ)⁻¹) → |f x - f y| ≤ ωf)
    (hωg : ∀ x y : Space, (∀ k, |x k - y k| ≤ (R : ℝ)⁻¹) → |g x - g y| ≤ ωg) (z : Space) :
    |latCorr L R f g z - crossCorr f g z| ≤ (2 * (L : ℝ) + 1) ^ 3 * (ωf * Mg + Mf * ωg) := by
  unfold latCorr crossCorr
  refine abs_riemann_sub_integral_le (F := fun x => f x * g (x + z))
    (hf.mul (hg.comp (continuous_id.add continuous_const))) hR
    (fun x hx => hfL x (left_ne_zero_of_mul hx)) fun x y hxy => ?_
  have e : f x * g (x + z) - f y * g (y + z) =
      (f x - f y) * g (x + z) + f y * (g (x + z) - g (y + z)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (hωf x y hxy) (hMg _) (abs_nonneg _) ((abs_nonneg _).trans (hωf x y hxy))
  · rw [abs_mul]
    refine mul_le_mul (hMf _) (hωg _ _ fun k => ?_) (abs_nonneg _) ((abs_nonneg _).trans (hMf y))
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    exact hxy k

/-- A continuous function with compact support changes by at most `ε` over
the cells of every fine lattice. -/
theorem exists_modulus {f : Space → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ x y : Space, (∀ k, |x k - y k| ≤ (R : ℝ)⁻¹) →
      |f x - f y| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ :=
    Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨R₀, fun R hR x y hxy => ?_⟩
  have h1 : 1 / δ < (R : ℝ) := hR₀.trans_le (Nat.cast_le.mpr hR)
  have hRpos : (0 : ℝ) < R := (one_div_pos.mpr hδ).trans h1
  have hlt : (R : ℝ)⁻¹ < δ := by
    rw [inv_eq_one_div, div_lt_iff₀ hRpos]
    have := (div_lt_iff₀ hδ).mp h1
    linarith
  have hd : dist x y < δ := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hRpos.le)).mpr fun k => ?_) hlt
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact hxy k
  have h2 := h hd
  rw [Real.dist_eq] at h2
  exact h2.le

/-- The Riemann sums of `crossCorr f g` converge uniformly. -/
theorem exists_latCorr_close {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) {L : ℕ}
    (hfL : SuppIn L f) (hgL : SuppIn L g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → 0 < R → ∀ z, |latCorr L R f g z - crossCorr f g z| ≤ ε := by
  obtain ⟨Mf, hMf⟩ := hf.bounded_above_of_compact_support hfL.hasCompactSupport
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hgL.hasCompactSupport
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  have hc : 0 < (2 * (L : ℝ) + 1) ^ 3 * (Mf + Mg + 1) := by positivity
  obtain ⟨R₁, hR₁⟩ := exists_modulus hf hfL.hasCompactSupport (div_pos hε hc)
  obtain ⟨R₂, hR₂⟩ := exists_modulus hg hgL.hasCompactSupport (div_pos hε hc)
  refine ⟨max R₁ R₂, fun R hR hR0 z => ?_⟩
  have h := abs_latCorr_sub_crossCorr_le hf hg hR0 hfL (fun x => by
    rw [← Real.norm_eq_abs]
    exact hMf x) (fun x => by
    rw [← Real.norm_eq_abs]
    exact hMg x) (hR₁ R ((le_max_left _ _).trans hR)) (hR₂ R ((le_max_right _ _).trans hR)) z
  refine h.trans ?_
  have e : (2 * (L : ℝ) + 1) ^ 3 *
      (ε / ((2 * (L : ℝ) + 1) ^ 3 * (Mf + Mg + 1)) * Mg +
        Mf * (ε / ((2 * (L : ℝ) + 1) ^ 3 * (Mf + Mg + 1)))) = ε * ((Mf + Mg) / (Mf + Mg + 1)) := by
    field_simp
    ring
  rw [e]
  have h1 : (Mf + Mg) / (Mf + Mg + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  calc ε * ((Mf + Mg) / (Mf + Mg + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
    _ = ε := mul_one ε

theorem suppIn_latCorr {f g : Space → ℝ} {L : ℕ} (R : ℕ) (hfL : SuppIn L f) (hgL : SuppIn L g) :
    SuppIn ((2 * L : ℕ) : ℝ) (latCorr L R f g) := by
  intro z hz k
  unfold latCorr at hz
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz)
  have h1 := hfL _ (left_ne_zero_of_mul ha) k
  have h2 := hgL _ (right_ne_zero_of_mul ha) k
  rw [Pi.add_apply] at h2
  have h3 : |z k| ≤ |sitePoint R a k + z k| + |sitePoint R a k| := by
    have e : z k = sitePoint R a k + z k - sitePoint R a k := by ring
    conv_lhs => rw [e]
    exact abs_sub _ _
  push_cast
  linarith

theorem suppIn_crossCorr {f g : Space → ℝ} {L : ℕ} (hfL : SuppIn L f) (hgL : SuppIn L g) :
    SuppIn ((2 * L : ℕ) : ℝ) (crossCorr f g) := by
  intro z hz k
  by_contra hk
  refine hz ?_
  have h0 : ∀ x, f x * g (x + z) = 0 := by
    intro x
    by_contra hne
    refine hk ?_
    have h1 := hfL _ (left_ne_zero_of_mul hne) k
    have h2 := hgL _ (right_ne_zero_of_mul hne) k
    rw [Pi.add_apply] at h2
    have h3 : |z k| ≤ |x k + z k| + |x k| := by
      have e : z k = x k + z k - x k := by ring
      conv_lhs => rw [e]
      exact abs_sub _ _
    push_cast
    linarith
  unfold crossCorr
  simp only [h0, integral_zero]

/-- `crossCorr f g` is continuous: it is a uniform limit of its Riemann
sums. -/
theorem continuous_crossCorr {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g) {L : ℕ}
    (hfL : SuppIn L f) (hgL : SuppIn L g) : Continuous (crossCorr f g) := by
  have hunif : TendstoUniformly (fun n : ℕ => latCorr L (n + 1) f g) (crossCorr f g) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := exists_latCorr_close hf hg hfL hgL (half_pos hε)
    filter_upwards [eventually_ge_atTop R₀] with n hn z
    rw [Real.dist_eq, abs_sub_comm]
    exact (hR₀ (n + 1) (by omega) (Nat.succ_pos n) z).trans_lt (half_lt_self hε)
  refine hunif.continuous (Eventually.of_forall fun n => ?_).frequently
  show Continuous fun z => ((n + 1 : ℕ) : ℝ)⁻¹ ^ 3 *
    ∑ a ∈ box (L * (n + 1)), f (sitePoint ((n + 1 : ℕ) : ℝ) a) *
      g (sitePoint ((n + 1 : ℕ) : ℝ) a + z)
  exact continuous_const.mul (continuous_finsetSum _ fun a _ =>
    continuous_const.mul (hg.comp (continuous_const.add continuous_id)))

/-- A sum over a box of a function that vanishes outside it, reindexed by
the differences from a site of the box. -/
theorem sum_box_eq_sum_shift {L R : ℕ} {H : Site → ℝ} (hH : ∀ z, z ∉ box (L * R) → H z = 0)
    {a : Site} (ha : a ∈ box (L * R)) :
    ∑ z ∈ box (L * R), H z = ∑ y ∈ box (2 * L * R), H (a + y) := by
  rw [← tsum_eq_sum (L := SummationFilter.unconditional Site) hH, ← (Equiv.addLeft a).tsum_eq H]
  simp only [Equiv.coe_addLeft]
  refine tsum_eq_sum fun y hy => hH _ fun hmem => hy ?_
  rw [mem_box] at ha hmem ⊢
  intro i
  have h1 := ha i
  have h2 := hmem i
  rw [Pi.add_apply] at h2
  have h3 : |y i| ≤ |a i + y i| + |a i| := by
    have e : y i = a i + y i - a i := by ring
    conv_lhs => rw [e]
    exact abs_sub _ _
  push_cast at h1 h2 ⊢
  linarith

/-- **The covariance of two scaled tests is an average of the pair
function.** `G(f_R, g_R) / (N X) = ∫ φ_R dμ_R` for the Riemann sum `φ_R` of
`crossCorr f g`. -/
theorem cross_sum_eq_pairAvg (β : ℝ) {f g : Space → ℝ} {L R : ℕ} (hR : 0 < R)
    (hfL : SuppIn L f) (hgL : SuppIn L g) :
    (∑ a ∈ box (L * R), ∑ z ∈ box (L * R), scaled f R a * scaled g R z * G β a z) /
        ((R : ℝ) ^ 3 * X β R) = pairAvg β R (latCorr L R f g) := by
  rw [pairAvg_eq_sum β (suppIn_latCorr R hfL hgL) hR]
  have h1 : ∀ a ∈ box (L * R), ∑ z ∈ box (L * R), scaled f R a * scaled g R z * G β a z =
      ∑ y ∈ box (2 * L * R), scaled f R a * scaled g R (a + y) * G β 0 y := by
    intro a ha
    rw [sum_box_eq_sum_shift (H := fun z => scaled f R a * scaled g R z * G β a z)
      (fun z hz => by rw [hgL.scaled_eq_zero hR hz, mul_zero, zero_mul]) ha]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [G_eq_zero_sub β a (a + y), add_sub_cancel_left]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 : scaled (latCorr L R f g) R y =
      (R : ℝ)⁻¹ ^ 3 * ∑ a ∈ box (L * R), scaled f R a * scaled g R (a + y) := by
    show latCorr L R f g (sitePoint R y) = _
    unfold latCorr
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    rw [scaled_eq, scaled_eq, sitePoint_add]
  rw [h2, ← Finset.sum_mul]
  ring

/-! ### The mass of a cube -/

/-- A continuous function with values in `[0, 1]` that is one on the cube of
radius `ρ` and vanishes outside the cube of radius `2 ρ`. -/
def tent (ρ : ℝ) (x : Space) : ℝ := max 0 (min 1 (2 - ‖x‖ / ρ))

theorem continuous_tent (ρ : ℝ) : Continuous (tent ρ) :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_norm.div_const ρ)))

theorem tent_nonneg (ρ : ℝ) (x : Space) : 0 ≤ tent ρ x := le_max_left _ _

theorem tent_le_one (ρ : ℝ) (x : Space) : tent ρ x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem tent_eq_one {ρ : ℝ} (hρ : 0 < ρ) {x : Space} (hx : ‖x‖ ≤ ρ) : tent ρ x = 1 := by
  have h1 : ‖x‖ / ρ ≤ 1 := (div_le_one hρ).mpr hx
  have h2 : (1 : ℝ) ≤ 2 - ‖x‖ / ρ := by linarith
  rw [tent, min_eq_left h2, max_eq_right zero_le_one]

theorem tent_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : Space} (hx : 2 * ρ ≤ ‖x‖) : tent ρ x = 0 := by
  have h1 : 2 ≤ ‖x‖ / ρ := (le_div_iff₀ hρ).mpr hx
  have h2 : 2 - ‖x‖ / ρ ≤ 0 := by linarith
  rw [tent, max_eq_left ((min_le_right _ _).trans h2)]

theorem suppIn_tent {ρ : ℝ} (hρ : 0 < ρ) : SuppIn (2 * ρ) (tent ρ) := fun x hx k => by
  by_contra hk
  have h1 : 2 * ρ < |x k| := not_le.mp hk
  have h2 := norm_le_pi_norm x k
  rw [Real.norm_eq_abs] at h2
  exact hx (tent_eq_zero hρ (h1.le.trans h2))

/-- The mass of `μ_R` in the cube of radius `ρ` is at most its integral of
the tent function: `X_{⌊ρ R⌋} ≤ X_R ∫ tent_ρ dμ_R`. -/
theorem X_floor_le_pairAvg {β : ℝ} (hβ : 0 ≤ β) {ρ : ℝ} (hρ : 0 < ρ) {R : ℕ} (hR : 0 < R) :
    X β ⌊ρ * (R : ℝ)⌋₊ ≤ X β R * pairAvg β R (tent ρ) := by
  have hX := X_pos hβ R
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * ρ)
  rw [pairAvg_eq_sum β ((suppIn_tent hρ).mono hL) hR, ← mul_assoc, mul_inv_cancel₀ hX.ne',
    one_mul, X]
  have hsub : box ⌊ρ * (R : ℝ)⌋₊ ⊆ box (L * R) := by
    refine box_subset (Nat.floor_le_of_le ?_)
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) hRr.le
  calc ∑ x ∈ box ⌊ρ * (R : ℝ)⌋₊, G β 0 x
      = ∑ x ∈ box ⌊ρ * (R : ℝ)⌋₊, G β 0 x * scaled (tent ρ) R x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [scaled_eq, tent_eq_one hρ, mul_one]
        refine (pi_norm_le_iff_of_nonneg hρ.le).mpr fun k => ?_
        have h1 := abs_le_of_mem_box hx k
        have h2 : ((⌊ρ * (R : ℝ)⌋₊ : ℕ) : ℝ) ≤ ρ * R := Nat.floor_le (by positivity)
        show ‖(x k : ℝ) / R‖ ≤ ρ
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hRr, div_le_iff₀ hRr]
        linarith
    _ ≤ ∑ x ∈ box (L * R), G β 0 x * scaled (tent ρ) R x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
          mul_nonneg (G_nonneg hβ 0 x) (tent_nonneg _ _)

/-- Along a sequence with a limiting pair measure the masses of the cubes of
fixed scaled radius are bounded: `X_{M R} ≤ C X_R` at all large radii. -/
theorem PairLimit.eventually_X_mul_le {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}
    (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, X β (M * R n) ≤ C * X β (R n) := by
  have hρ : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hlim := hμ.vague _ (continuous_tent ((M : ℝ) + 1)) (suppIn_tent hρ).hasCompactSupport
  refine ⟨|limitAvg α k (tent ((M : ℝ) + 1))| + 1, by positivity, ?_⟩
  have hlt : limitAvg α k (tent ((M : ℝ) + 1)) < |limitAvg α k (tent ((M : ℝ) + 1))| + 1 := by
    linarith [le_abs_self (limitAvg α k (tent ((M : ℝ) + 1)))]
  filter_upwards [hlim.eventually (eventually_le_nhds hlt), hR.eventually_gt_atTop 0] with n hn hRn
  have h1 : M * R n ≤ ⌊((M : ℝ) + 1) * (R n : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (R n)]
  calc X β (M * R n) ≤ X β ⌊((M : ℝ) + 1) * (R n : ℝ)⌋₊ := X_mono hβ h1
    _ ≤ X β (R n) * pairAvg β (R n) (tent ((M : ℝ) + 1)) := X_floor_le_pairAvg hβ hρ hRn
    _ ≤ X β (R n) * (|limitAvg α k (tent ((M : ℝ) + 1))| + 1) :=
        mul_le_mul_of_nonneg_left hn (X_pos hβ _).le
    _ = (|limitAvg α k (tent ((M : ℝ) + 1))| + 1) * X β (R n) := mul_comm _ _

/-! ### The limit of the covariance -/

/-- **The covariance of two scaled tests** (Section 6, first display). Along
radii `R n → ∞` with a limiting pair measure, for continuous `f` and `g`
that vanish outside the cube `[-L, L]³`,

`G(f_R, g_R) / (N X) → (f, g)_μ`. -/
theorem PairLimit.tendsto_cross {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}
    (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop) {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) {L : ℕ} (hfL : SuppIn L f) (hgL : SuppIn L g) :
    Tendsto (fun n => (∑ a ∈ box (L * R n), ∑ z ∈ box (L * R n),
        scaled f (R n) a * scaled g (R n) z * G β a z) / ((R n : ℝ) ^ 3 * X β (R n)))
      atTop (𝓝 (covForm α k f g)) := by
  have hsupp := suppIn_crossCorr hfL hgL
  have h0 := hμ.vague _ (continuous_crossCorr hf hg hfL hgL) hsupp.hasCompactSupport
  obtain ⟨C, hC0, hC⟩ := hμ.eventually_X_mul_le hβ hR (2 * L)
  have hpos : ∀ᶠ n in atTop, 0 < R n := hR.eventually_gt_atTop 0
  have hdiff : Tendsto (fun n => pairAvg β (R n) (latCorr L (R n) f g) -
      pairAvg β (R n) (crossCorr f g)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨R₀, hR₀⟩ := exists_latCorr_close hf hg hfL hgL (div_pos hε hC1)
    filter_upwards [hpos, hC, hR.eventually_ge_atTop R₀] with n hn hCn hRn
    have hX := X_pos hβ (R n)
    rw [Real.dist_eq, sub_zero, pairAvg_eq_sum β (suppIn_latCorr _ hfL hgL) hn,
      pairAvg_eq_sum β hsupp hn, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hX)]
    have hb : |∑ y ∈ box (2 * L * R n), (G β 0 y * scaled (latCorr L (R n) f g) (R n) y -
        G β 0 y * scaled (crossCorr f g) (R n) y)| ≤ ε / (C + 1) * X β (2 * L * R n) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [X, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (G_nonneg hβ 0 y), mul_comm]
      exact mul_le_mul_of_nonneg_right (hR₀ _ hRn hn _) (G_nonneg hβ 0 y)
    have h1 : (X β (R n))⁻¹ * (ε / (C + 1) * (C * X β (R n))) = ε * (C / (C + 1)) := by
      field_simp
    have h2 : C / (C + 1) < 1 := (div_lt_one hC1).mpr (lt_add_one C)
    calc (X β (R n))⁻¹ * |∑ y ∈ box (2 * L * R n),
          (G β 0 y * scaled (latCorr L (R n) f g) (R n) y -
            G β 0 y * scaled (crossCorr f g) (R n) y)|
        ≤ (X β (R n))⁻¹ * (ε / (C + 1) * (C * X β (R n))) :=
          mul_le_mul_of_nonneg_left
            (hb.trans (mul_le_mul_of_nonneg_left hCn (div_pos hε hC1).le)) (inv_pos.mpr hX).le
      _ = ε * (C / (C + 1)) := h1
      _ < ε := mul_lt_of_lt_one_right hε h2
  have hsum := h0.add hdiff
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hpos] with n hn
  rw [cross_sum_eq_pairAvg β hn hfL hgL]
  ring

/-- The limiting form is positive semidefinite. -/
theorem PairLimit.covForm_nonneg {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}
    (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : Continuous f) {L : ℕ} (hfL : SuppIn L f) : 0 ≤ covForm α k f f :=
  ge_of_tendsto' (hμ.tendsto_cross hβ hR hf hf hfL hfL) fun n =>
    div_nonneg (pairFormInf_nonneg (nnCoupling_nonneg hβ) (box (L * R n)) (scaled f (R n)))
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (X_pos hβ _).le)

/-- The limiting form of a difference, expanded. -/
theorem PairLimit.covForm_sub_sub {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}
    (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop) {u p : Space → ℝ}
    (hu : Continuous u) (hp : Continuous p) {L : ℕ} (huL : SuppIn L u) (hpL : SuppIn L p) :
    covForm α k (fun x => u x - p x) (fun x => u x - p x) =
      covForm α k u u - covForm α k u p - covForm α k p u + covForm α k p p := by
  have hd := huL.sub hpL
  refine tendsto_nhds_unique (hμ.tendsto_cross hβ hR (f := fun x => u x - p x)
    (g := fun x => u x - p x) (hu.sub hp) (hu.sub hp) hd hd) ?_
  refine ((((hμ.tendsto_cross hβ hR hu hu huL huL).sub
    (hμ.tendsto_cross hβ hR hu hp huL hpL)).sub
    (hμ.tendsto_cross hβ hR hp hu hpL huL)).add
    (hμ.tendsto_cross hβ hR hp hp hpL hpL)).congr fun n => ?_
  rw [← sub_div, ← sub_div, ← add_div]
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  have e : ∀ a : Site, scaled (fun x => u x - p x) (R n) a = scaled u (R n) a - scaled p (R n) a :=
    fun a => rfl
  rw [e, e]
  ring

end HigherVoa.Ising
