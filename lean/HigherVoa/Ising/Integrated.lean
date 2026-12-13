module

public import HigherVoa.Ising.Radii
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# From the pointwise bound to the bound on `D_R`

This is the last step of the proof of Theorem 1.2 of the manuscript (end of
Section 11): "choose `K` larger than the diameter of the union of the four test
supports. Each `F_i` has sum at least `c_i N` for large `R`. Sum (3) with the
nonnegative weights and use `N⁴ g² = (N X)²`."

The four test functions vanish outside a cube of side `2M`, so four sites
with a nonzero weight have diameter at most `2 M R`, where the pointwise
bound (3) applies with `κ = 2M`. Each test function is at least `ε > 0` on
some cube of half-side `η`, which contains at least `(R η)³` points of the
lattice scaled by `R` once `R η ≥ 1`. So
`J(F₁, F₂, F₃, F₄) ≥ c g² ∏_a ε_a (R η_a)³`, with `g = X_R / R³`, and
`D_R ≥ 2 c ∏_a ε_a η_a³`.

Smoothness enters through continuity only, and the disjointness of the
supports is not used. The pointwise bound itself is not proved here.

## Main statements

* `Ising.integratedBound_of_pointwiseBound`: at a coupling `β ≥ 0`, the
  pointwise bound (3) implies the bound (4) on `D_R`.
* `Ising.fourthCumulantStatement_of_pointwiseBound`: Theorem 1.2 follows
  from the pointwise bound at every critical coupling.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

namespace HigherVoa.Ising

/-! ### Test functions -/

/-- A function with compact support vanishes outside a cube. -/
theorem exists_cube_bound {f : (Fin 3 → ℝ) → ℝ} (hf : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ M := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  refine ⟨max r 1, lt_max_of_lt_right one_pos, fun y hy i => ?_⟩
  have hy' : y ∈ Metric.closedBall (0 : Fin 3 → ℝ) r := hr (subset_tsupport f hy)
  rw [mem_closedBall_zero_iff] at hy'
  have h1 : |y i| ≤ ‖y‖ := norm_le_pi_norm y i
  exact (h1.trans hy').trans (le_max_left _ _)

/-- A nonzero, nonnegative, continuous function is bounded below by a
positive constant on some cube. -/
theorem exists_cube_lower {f : (Fin 3 → ℝ) → ℝ} (hc : Continuous f) (h0 : ∀ y, 0 ≤ f y)
    (hne : f ≠ 0) :
    ∃ y₀ : Fin 3 → ℝ, ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
      ∀ y : Fin 3 → ℝ, (∀ i, |y i - y₀ i| ≤ η) → ε ≤ f y := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, f y₀ ≠ 0 := by
    by_contra hcon
    exact hne (funext fun y => not_not.mp fun hy => hcon ⟨y, hy⟩)
  have hpos : 0 < f y₀ := lt_of_le_of_ne (h0 y₀) (Ne.symm hy₀)
  have hev : ∀ᶠ y in nhds y₀, f y₀ / 2 < f y :=
    (hc.tendsto y₀).eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨y₀, δ / 2, f y₀ / 2, half_pos hδ, half_pos hpos, fun y hy => (hball y ?_).le⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro i
  rw [Real.dist_eq]
  exact (hy i).trans_lt (half_lt_self hδ)

/-! ### Lattice points in a cube -/

/-- At least `ρ` integers lie within `ρ ≥ 1` of a real number `c`. -/
theorem le_card_Icc_ceil_floor (c : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ρ ≤ (#(Finset.Icc ⌈c - ρ⌉ ⌊c + ρ⌋) : ℝ) := by
  rw [Int.card_Icc]
  have h1 : (⌊c + ρ⌋ + 1 - ⌈c - ρ⌉ : ℤ) ≤ ((⌊c + ρ⌋ + 1 - ⌈c - ρ⌉).toNat : ℤ) :=
    Int.self_le_toNat _
  have h2 : ((⌊c + ρ⌋ + 1 - ⌈c - ρ⌉ : ℤ) : ℝ) ≤ ((⌊c + ρ⌋ + 1 - ⌈c - ρ⌉).toNat : ℝ) := by
    exact_mod_cast h1
  have h3 := Int.sub_one_lt_floor (c + ρ)
  have h4 := Int.ceil_lt_add_one (c - ρ)
  push_cast at h2
  linarith

/-- The sites `x` with `|x_i - R y_i| ≤ R η` in each coordinate: the points
of the lattice scaled by `R` in the cube of half-side `η` around `y`. -/
def latticeCube (y₀ : Fin 3 → ℝ) (R η : ℝ) : Finset Site :=
  Fintype.piFinset fun i => Finset.Icc ⌈R * y₀ i - R * η⌉ ⌊R * y₀ i + R * η⌋

theorem le_card_latticeCube (y₀ : Fin 3 → ℝ) {R η : ℝ} (h : 1 ≤ R * η) :
    (R * η) ^ 3 ≤ (#(latticeCube y₀ R η) : ℝ) := by
  have h0 : 0 ≤ R * η := by linarith
  unfold latticeCube
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  push_cast
  calc (R * η) ^ 3 = R * η * (R * η) * (R * η) := by ring
    _ ≤ _ := mul_le_mul
        (mul_le_mul (le_card_Icc_ceil_floor _ h) (le_card_Icc_ceil_floor _ h) h0
          (Nat.cast_nonneg _))
        (le_card_Icc_ceil_floor _ h) h0 (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem abs_div_sub_le_of_mem_latticeCube {y₀ : Fin 3 → ℝ} {R η : ℝ} (hR : 0 < R) {x : Site}
    (hx : x ∈ latticeCube y₀ R η) (i : Fin 3) : |(x i : ℝ) / R - y₀ i| ≤ η := by
  unfold latticeCube at hx
  have hxi := Fintype.mem_piFinset.mp hx i
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hxi
  obtain ⟨h1, h2⟩ := hxi
  have e : (x i : ℝ) / R - y₀ i = ((x i : ℝ) - R * y₀ i) / R := by
    rw [sub_div, mul_div_cancel_left₀ _ hR.ne']
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ hR]
    nlinarith [h1]
  · rw [div_le_iff₀ hR]
    nlinarith [h2]

/-! ### Scaled test functions -/

/-- A site with a nonzero value of `f(x/R)` lies in the cube of radius
`M R`, when `f` vanishes outside the cube of radius `M`. -/
theorem abs_le_of_scaled_ne_zero {f : (Fin 3 → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ M) {R : ℝ} (hR : 0 < R) {x : Site}
    (hx : scaled f R x ≠ 0) (i : Fin 3) : |(x i : ℝ)| ≤ M * R := by
  have h1 : |(x i : ℝ) / R| ≤ M := hM _ hx i
  rwa [abs_div, abs_of_pos hR, div_le_iff₀ hR] at h1

theorem scaled_eq_zero_of_notMem_box {f : (Fin 3 → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ y, f y ≠ 0 → ∀ i, |y i| ≤ M) {R : ℝ} (hR : 0 < R) {B : ℕ} (hB : M * R ≤ B)
    {x : Site} (hx : x ∉ box B) : scaled f R x = 0 := by
  by_contra hne
  refine hx (mem_box.mpr fun i => ?_)
  have h2 : |(x i : ℝ)| ≤ (B : ℝ) := (abs_le_of_scaled_ne_zero hM hR hne i).trans hB
  exact_mod_cast h2

/-- If `f ≥ ε > 0` on the cube of half-side `η` around `y₀` and `R η ≥ 1`,
the sum of `f(x/R)` over a set of sites that contains its support is at
least `ε (R η)³`. -/
theorem le_sum_scaled {f : (Fin 3 → ℝ) → ℝ} (h0 : ∀ y, 0 ≤ f y) {y₀ : Fin 3 → ℝ} {η ε : ℝ}
    (hε : 0 < ε) (hcube : ∀ y : Fin 3 → ℝ, (∀ i, |y i - y₀ i| ≤ η) → ε ≤ f y) {R : ℝ}
    (hR : 0 < R) (hRη : 1 ≤ R * η) {S : Finset Site}
    (hS : ∀ x : Site, scaled f R x ≠ 0 → x ∈ S) :
    ε * (R * η) ^ 3 ≤ ∑ x ∈ S, scaled f R x := by
  have hT : ∀ x ∈ latticeCube y₀ R η, ε ≤ scaled f R x := fun x hx =>
    hcube _ fun i => abs_div_sub_le_of_mem_latticeCube hR hx i
  have hsub : latticeCube y₀ R η ⊆ S := fun x hx => hS x (hε.trans_le (hT x hx)).ne'
  calc ε * (R * η) ^ 3 ≤ ε * (#(latticeCube y₀ R η) : ℝ) :=
        mul_le_mul_of_nonneg_left (le_card_latticeCube y₀ hRη) hε.le
    _ = #(latticeCube y₀ R η) • ε := by rw [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ latticeCube y₀ R η, scaled f R x := Finset.card_nsmul_le_sum _ _ _ hT
    _ ≤ ∑ x ∈ S, scaled f R x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => h0 _

/-! ### The bound on `D_R` -/

/-- **The pointwise bound (3) implies the bound (4) on `D_R`**, at a
coupling `β ≥ 0`. This is the last step of the proof of Theorem 1.2 of the
manuscript. -/
theorem integratedBound_of_pointwiseBound {β : ℝ} (hβ : 0 ≤ β) (h : PointwiseBound β) :
    IntegratedBound β := by
  intro f hsm hcs hnn hne _
  choose M hM0 hM using fun a => exists_cube_bound (hcs a)
  choose y₀ η ε hη hε hcube using fun a =>
    exists_cube_lower (hsm a).continuous (hnn a) (hne a)
  have hMle : ∀ a, M a ≤ ∑ b, M b := fun a =>
    Finset.single_le_sum (f := M) (fun b _ => (hM0 b).le) (Finset.mem_univ a)
  have hMpos : 0 < ∑ b, M b := lt_of_lt_of_le (hM0 0) (hMle 0)
  obtain ⟨c, hc, j₀, hj₀⟩ := h (2 * ∑ b, M b) (mul_pos two_pos hMpos)
  choose jη hjη using fun a => pow_unbounded_of_one_lt (1 / η a) (one_lt_two (α := ℝ))
  have hprod : 0 < ∏ a, (ε a * η a ^ 3) :=
    Finset.prod_pos fun a _ => mul_pos (hε a) (pow_pos (hη a) 3)
  refine ⟨2 * c * ∏ a, (ε a * η a ^ 3), mul_pos (mul_pos two_pos hc) hprod,
    max j₀ (∑ a, jη a), fun j hj hrad => ?_⟩
  have hj1 : ∀ a, jη a ≤ j := fun a =>
    (Finset.single_le_sum (f := jη) (fun b _ => Nat.zero_le _) (Finset.mem_univ a)).trans
      ((le_max_right _ _).trans hj)
  have hpt := hj₀ j ((le_max_left _ _).trans hj) hrad
  unfold D
  set R : ℝ := (2 : ℝ) ^ j with hRdef
  set Xv : ℝ := X β (2 ^ j) with hXdef
  set g : ℝ := Xv / R ^ 3 with hgdef
  have hR : 0 < R := by rw [hRdef]; positivity
  have hXv : 0 < Xv := lt_of_lt_of_le one_pos (one_le_X hβ _)
  have hg : g * R ^ 3 = Xv := div_mul_cancel₀ _ (pow_ne_zero 3 hR.ne')
  have hRη : ∀ a, 1 ≤ R * η a := by
    intro a
    have h2 : (2 : ℝ) ^ jη a ≤ R := pow_le_pow_right₀ (one_le_two (α := ℝ)) (hj1 a)
    have h3 : 1 / η a ≤ R := (hjη a).le.trans h2
    rwa [div_le_iff₀ (hη a)] at h3
  -- The supports lie in one box.
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌈(∑ b, M b) * R⌉₊ := ⟨_, rfl⟩
  have hB : ∀ a, M a * R ≤ (B : ℝ) := fun a => by
    rw [hBdef]
    exact (mul_le_mul_of_nonneg_right (hMle a) hR.le).trans (Nat.le_ceil _)
  have hzero : ∀ a (x : Site), x ∉ box B → scaled (f a) R x = 0 := fun a x hx =>
    scaled_eq_zero_of_notMem_box (hM a) hR (hB a) hx
  -- `J(F₁,F₂,F₃,F₄)` is a finite sum.
  have hJsum : Jsum β (fun a => scaled (f a) R) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => box B),
        (∏ a, scaled (f a) R (x a)) * J β (x 0) (x 1) (x 2) (x 3) := by
    unfold Jsum
    refine tsum_eq_sum fun x hx => ?_
    obtain ⟨a, ha⟩ := not_forall.mp fun hall => hx (Fintype.mem_piFinset.mpr hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (hzero a _ ha), zero_mul]
  -- The pointwise bound applies to every term with a nonzero weight.
  have hterm : ∀ x ∈ Fintype.piFinset (fun _ : Fin 4 => box B),
      (∏ a, scaled (f a) R (x a)) * (c * g ^ 2) ≤
        (∏ a, scaled (f a) R (x a)) * J β (x 0) (x 1) (x 2) (x 3) := by
    intro x _
    by_cases hx : ∀ a, scaled (f a) R (x a) ≠ 0
    · refine mul_le_mul_of_nonneg_left (hpt x fun a b i => ?_)
        (Finset.prod_nonneg fun a _ => hnn a _)
      have ha : |(x a i : ℝ)| ≤ (∑ b, M b) * R :=
        (abs_le_of_scaled_ne_zero (hM a) hR (hx a) i).trans
          (mul_le_mul_of_nonneg_right (hMle a) hR.le)
      have hb : |(x b i : ℝ)| ≤ (∑ b, M b) * R :=
        (abs_le_of_scaled_ne_zero (hM b) hR (hx b) i).trans
          (mul_le_mul_of_nonneg_right (hMle b) hR.le)
      push_cast
      calc |(x a i : ℝ) - (x b i : ℝ)| ≤ |(x a i : ℝ)| + |(x b i : ℝ)| := abs_sub _ _
        _ ≤ (2 * ∑ b, M b) * R := by linarith
    · obtain ⟨a, ha⟩ := not_forall.mp hx
      rw [not_not] at ha
      rw [Finset.prod_eq_zero (Finset.mem_univ a) ha, zero_mul, zero_mul]
  -- Each test function has sum at least `ε (R η)³`.
  have hsum : ∀ a, ε a * (R * η a) ^ 3 ≤ ∑ y ∈ box B, scaled (f a) R y := fun a =>
    le_sum_scaled (hnn a) (hε a) (hcube a) hR (hRη a) fun x hx => by
      by_contra hmem
      exact hx (hzero a x hmem)
  have hfact : ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => box B), ∏ a, scaled (f a) R (x a) =
      ∏ a, ∑ y ∈ box B, scaled (f a) R y :=
    (Finset.prod_univ_sum (fun _ : Fin 4 => box B) fun a y => scaled (f a) R y).symm
  have hlow : (∏ a, (ε a * η a ^ 3)) * R ^ 12 ≤ ∏ a, ∑ y ∈ box B, scaled (f a) R y := by
    have e : (∏ a, (ε a * η a ^ 3)) * R ^ 12 = ∏ a, (ε a * (R * η a) ^ 3) := by
      simp only [Fin.prod_univ_four]
      ring
    rw [e]
    exact Finset.prod_le_prod₀
      (fun a _ => mul_nonneg (hε a).le (pow_nonneg (mul_nonneg hR.le (hη a).le) 3))
      fun a _ => hsum a
  have hJlow : (∏ a, (ε a * η a ^ 3)) * R ^ 12 * (c * g ^ 2) ≤
      Jsum β fun a => scaled (f a) R := by
    rw [hJsum]
    calc (∏ a, (ε a * η a ^ 3)) * R ^ 12 * (c * g ^ 2)
        ≤ (∏ a, ∑ y ∈ box B, scaled (f a) R y) * (c * g ^ 2) :=
          mul_le_mul_of_nonneg_right hlow (mul_nonneg hc.le (sq_nonneg g))
      _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => box B),
            (∏ a, scaled (f a) R (x a)) * (c * g ^ 2) := by
          rw [← hfact, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum hterm
  have hden : 0 < (R ^ 3 * Xv) ^ 2 := pow_pos (mul_pos (pow_pos hR 3) hXv) 2
  rw [le_div_iff₀ hden]
  calc 2 * c * (∏ a, (ε a * η a ^ 3)) * (R ^ 3 * Xv) ^ 2
      = 2 * ((∏ a, (ε a * η a ^ 3)) * R ^ 12 * (c * g ^ 2)) := by
        rw [← hg]
        ring
    _ ≤ 2 * Jsum β fun a => scaled (f a) R := mul_le_mul_of_nonneg_left hJlow two_pos.le

/-- **Theorem 1.2 of the manuscript follows from its second part**: the
pointwise bound (3) at every critical coupling gives the whole statement.
The first part is `Ising.radii_unbounded` and the third follows from the
second. -/
theorem fourthCumulantStatement_of_pointwiseBound
    (h : ∀ β : ℝ, IsCritical β → PointwiseBound β) : FourthCumulantStatement :=
  fourthCumulantStatement_iff.mpr fun β hβ =>
    ⟨h β hβ, integratedBound_of_pointwiseBound hβ.nonneg (h β hβ)⟩

end HigherVoa.Ising
