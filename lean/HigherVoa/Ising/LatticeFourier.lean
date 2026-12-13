module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Summable kernels on a lattice: positive forms and the cosine transform

This file is the Fourier analysis used for Lemma 6.1 of the manuscript. It is
stated on the lattice `ι → ℤ` of any finite rank and does not mention the
Ising model.

A kernel is a real function `h` on the lattice. Its form on finitely
supported functions is `kerForm h S b = ∑_{x, y ∈ S} b_x b_y h (y - x)`, and
its cosine transform is `cosTr h θ = ∑_x h x cos (θ · x)`. For a summable
kernel the form is nonnegative exactly when the transform is. Both directions
are proved without integrals over the torus.

* From the form to the transform: the average of the form over the cubes of
  radius `K`, on the functions `cos (θ · x)` and `sin (θ · x)`, tends to the
  transform.
* From the transform to the form: the average of `cosTr h · specW S b` over
  the grid of mesh `2π / N` in the torus equals the form of the kernel summed
  over the sublattice `N ℤ^ι`, and the terms away from the origin disappear
  as `N → ∞`. Here `specW S b θ` is the square modulus of `∑_x b_x e^{i θ · x}`.

## Main definitions

* `Ising.dotZ`, `Ising.cosTr`, `Ising.kerForm`, `Ising.specW`.
* `Ising.cubeZ K`: the cube of radius `K`; `Ising.gridPt N k`: a grid point.
* `Ising.deltaKer`: the kernel of the identity.
* `Ising.avgKer A g`: the kernel `g` averaged over the differences of the
  points of a finite set `A`.

## Main statements

* `cosTr_nonneg_of_kerForm_nonneg`: a summable kernel with a nonnegative
  form has a nonnegative transform.
* `kerForm_nonneg_of_cosTr_nonneg`: a summable kernel with a nonnegative
  transform has a nonnegative form.
* `kerForm_le_of_cosTr_le`, `cosTr_le_of_kerForm_le`: the comparison of two
  kernels.
* `cosTr_shift`, `cosTr_avgKer`: the transform of a translate and of an
  average of an even kernel.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace HigherVoa.Ising

variable {ι : Type*} [Fintype ι]

/-! ### The pairing, the transform, the form and the weight -/

/-- The pairing of a frequency with a lattice point. -/
def dotZ (θ : ι → ℝ) (x : ι → ℤ) : ℝ := ∑ i, θ i * (x i : ℝ)

theorem dotZ_add (θ : ι → ℝ) (x y : ι → ℤ) : dotZ θ (x + y) = dotZ θ x + dotZ θ y := by
  simp only [dotZ, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem dotZ_neg (θ : ι → ℝ) (x : ι → ℤ) : dotZ θ (-x) = -dotZ θ x := by
  simp only [dotZ, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

theorem dotZ_sub (θ : ι → ℝ) (x y : ι → ℤ) : dotZ θ (x - y) = dotZ θ x - dotZ θ y := by
  rw [sub_eq_add_neg, dotZ_add, dotZ_neg, ← sub_eq_add_neg]

theorem dotZ_zero (θ : ι → ℝ) : dotZ θ 0 = 0 := by
  simp only [dotZ, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero]

/-- The cosine transform of a kernel. -/
def cosTr (h : (ι → ℤ) → ℝ) (θ : ι → ℝ) : ℝ := ∑' x, h x * Real.cos (dotZ θ x)

/-- The form of a kernel on the functions supported in a finite set. -/
def kerForm (h : (ι → ℤ) → ℝ) (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, b x * b y * h (y - x)

/-- The square modulus of the Fourier sum of `b` over `S`. -/
def specW (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) (θ : ι → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, b x * b y * Real.cos (dotZ θ (y - x))

theorem specW_eq (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) (θ : ι → ℝ) :
    specW S b θ = (∑ x ∈ S, b x * Real.cos (dotZ θ x)) ^ 2 +
      (∑ x ∈ S, b x * Real.sin (dotZ θ x)) ^ 2 := by
  unfold specW
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dotZ_sub, Real.cos_sub]
  ring

theorem specW_nonneg (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) (θ : ι → ℝ) : 0 ≤ specW S b θ := by
  rw [specW_eq]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- A summable family times a family bounded by one is summable. -/
theorem summable_mul_of_abs_le_one {α : Type*} {h c : α → ℝ} (hh : Summable h)
    (hc : ∀ x, |c x| ≤ 1) : Summable fun x => h x * c x :=
  hh.abs.of_norm_bounded fun x => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hc x)

theorem summable_mul_cos {h : (ι → ℤ) → ℝ} (hh : Summable h) (θ : ι → ℝ) :
    Summable fun x => h x * Real.cos (dotZ θ x) :=
  summable_mul_of_abs_le_one hh fun _ => Real.abs_cos_le_one _

theorem summable_mul_sin {h : (ι → ℤ) → ℝ} (hh : Summable h) (θ : ι → ℝ) :
    Summable fun x => h x * Real.sin (dotZ θ x) :=
  summable_mul_of_abs_le_one hh fun _ => Real.abs_sin_le_one _

/-! ### Linear combinations of kernels -/

theorem cosTr_sub {f g : (ι → ℤ) → ℝ} (hf : Summable f) (hg : Summable g) (θ : ι → ℝ) :
    cosTr (fun x => f x - g x) θ = cosTr f θ - cosTr g θ := by
  unfold cosTr
  rw [← Summable.tsum_sub (summable_mul_cos hf θ) (summable_mul_cos hg θ)]
  exact tsum_congr fun x => sub_mul _ _ _

theorem cosTr_const_mul (c : ℝ) (f : (ι → ℤ) → ℝ) (θ : ι → ℝ) :
    cosTr (fun x => c * f x) θ = c * cosTr f θ := by
  unfold cosTr
  rw [← tsum_mul_left]
  exact tsum_congr fun x => mul_assoc _ _ _

theorem cosTr_sum {κ : Type*} (s : Finset κ) {F : κ → (ι → ℤ) → ℝ}
    (hF : ∀ i ∈ s, Summable (F i)) (θ : ι → ℝ) :
    cosTr (fun x => ∑ i ∈ s, F i x) θ = ∑ i ∈ s, cosTr (F i) θ := by
  unfold cosTr
  rw [← Summable.tsum_finsetSum fun i hi => summable_mul_cos (hF i hi) θ]
  exact tsum_congr fun x => Finset.sum_mul _ _ _

omit [Fintype ι] in
theorem kerForm_sub (f g : (ι → ℤ) → ℝ) (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) :
    kerForm (fun x => f x - g x) S b = kerForm f S b - kerForm g S b := by
  unfold kerForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [Fintype ι] in
theorem kerForm_const_mul (c : ℝ) (f : (ι → ℤ) → ℝ) (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) :
    kerForm (fun x => c * f x) S b = c * kerForm f S b := by
  unfold kerForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [Fintype ι] in
/-- The form with the difference taken in the other order. -/
theorem kerForm_eq_swap (h : (ι → ℤ) → ℝ) (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) :
    kerForm h S b = ∑ x ∈ S, ∑ y ∈ S, b x * b y * h (x - y) := by
  unfold kerForm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-! ### From the form to the transform: averages over cubes -/

/-- The cube of radius `K`. -/
def cubeZ [DecidableEq ι] (K : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K

theorem mem_cubeZ [DecidableEq ι] {K : ℕ} {x : ι → ℤ} :
    x ∈ cubeZ K ↔ ∀ i, -(K : ℤ) ≤ x i ∧ x i ≤ K := by
  simp only [cubeZ, Fintype.mem_piFinset, Finset.mem_Icc]

theorem card_cubeZ [DecidableEq ι] (K : ℕ) :
    (cubeZ (ι := ι) K).card = (2 * K + 1) ^ Fintype.card ι := by
  rw [cubeZ, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

/-- A smaller cube stays in the cube after a short translation. -/
theorem cubeZ_sub_subset_filter [DecidableEq ι] {K r : ℕ} (hK : r ≤ K) {z : ι → ℤ}
    (hz : ∀ i, |z i| ≤ (r : ℤ)) :
    cubeZ (K - r) ⊆ (cubeZ K).filter fun x => x + z ∈ cubeZ K := by
  intro x hx
  rw [mem_cubeZ] at hx
  rw [Finset.mem_filter, mem_cubeZ, mem_cubeZ]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h1 := hx i
    omega
  · have h1 := hx i
    have h2 := abs_le.mp (hz i)
    rw [Pi.add_apply]
    omega

theorem card_filter_cubeZ_div_le_one [DecidableEq ι] (K : ℕ) (z : ι → ℤ) :
    (((cubeZ K).filter fun x => x + z ∈ cubeZ K).card : ℝ) /
      ((2 * K + 1 : ℕ) : ℝ) ^ Fintype.card ι ≤ 1 := by
  rw [div_le_one (by positivity)]
  have h := Finset.card_le_card (Finset.filter_subset (fun x => x + z ∈ cubeZ K) (cubeZ K))
  rw [card_cubeZ] at h
  exact_mod_cast h

/-- The proportion of the cube that stays in the cube after a fixed translation tends
to one. -/
theorem tendsto_card_filter_cubeZ [DecidableEq ι] (z : ι → ℤ) :
    Tendsto (fun K : ℕ => (((cubeZ K).filter fun x => x + z ∈ cubeZ K).card : ℝ) /
      ((2 * K + 1 : ℕ) : ℝ) ^ Fintype.card ι) atTop (𝓝 1) := by
  set r : ℕ := ∑ i, (z i).natAbs with hr
  have hz : ∀ i, |z i| ≤ (r : ℤ) := fun i => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun i => (z i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlow : Tendsto (fun K : ℕ => (1 - 2 * (r : ℝ) / (2 * (K : ℝ) + 1)) ^ Fintype.card ι)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun K : ℕ => 2 * (K : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    have h2 := (tendsto_const_nhds (x := 2 * (r : ℝ))).div_atTop h1
    have h3 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h2).pow (Fintype.card ι)
    rwa [sub_zero, one_pow] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun K => card_filter_cubeZ_div_le_one K z)
  filter_upwards [eventually_ge_atTop r] with K hK
  have hsub := Finset.card_le_card (cubeZ_sub_subset_filter hK hz)
  rw [card_cubeZ] at hsub
  have hK' : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  have e1 : (1 - 2 * (r : ℝ) / (2 * (K : ℝ) + 1)) * (2 * (K : ℝ) + 1) =
      2 * ((K : ℝ) - r) + 1 := by
    field_simp
    ring
  have e2 : (1 - 2 * (r : ℝ) / (2 * (K : ℝ) + 1)) ^ Fintype.card ι *
      ((2 * K + 1 : ℕ) : ℝ) ^ Fintype.card ι = (((2 * (K - r) + 1) ^ Fintype.card ι : ℕ) : ℝ) := by
    rw [← mul_pow]
    push_cast [Nat.cast_sub hK]
    rw [e1]
  rw [le_div_iff₀ (by positivity), e2]
  exact_mod_cast hsub

/-- The sum of a summable function over the differences of the points of a finite
set, as a series with the multiplicities. -/
theorem sum_sum_sub_eq_tsum {f : (ι → ℤ) → ℝ} (hf : Summable f) (C : Finset (ι → ℤ)) :
    ∑ x ∈ C, ∑ y ∈ C, f (y - x) =
      ∑' z, f z * ((C.filter fun x => x + z ∈ C).card : ℝ) := by
  have h1 : ∀ x, ∑ y ∈ C, f (y - x) = ∑' z, if x + z ∈ C then f z else 0 := by
    intro x
    have hF : ∑' y, (if y ∈ C then f (y - x) else 0) = ∑ y ∈ C, f (y - x) := by
      rw [tsum_eq_sum (s := C) fun y hy => ite_eq_right hy]
      exact Finset.sum_congr rfl fun y hy => ite_eq_left hy
    rw [← hF, ← (Equiv.addLeft x).tsum_eq fun y => if y ∈ C then f (y - x) else 0]
    refine tsum_congr fun z => ?_
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  have h2 : ∀ x ∈ C, Summable fun z => if x + z ∈ C then f z else 0 := fun x _ =>
    hf.abs.of_norm_bounded fun z => by
      split_ifs
      · exact le_of_eq (Real.norm_eq_abs _)
      · rw [norm_zero]
        exact abs_nonneg _
  rw [Finset.sum_congr rfl fun x _ => h1 x, ← Summable.tsum_finsetSum h2]
  refine tsum_congr fun z => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem kerForm_cos_add_sin (h : (ι → ℤ) → ℝ) (S : Finset (ι → ℤ)) (θ : ι → ℝ) :
    kerForm h S (fun x => Real.cos (dotZ θ x)) + kerForm h S (fun x => Real.sin (dotZ θ x)) =
      ∑ x ∈ S, ∑ y ∈ S, h (y - x) * Real.cos (dotZ θ (y - x)) := by
  unfold kerForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dotZ_sub, Real.cos_sub]
  ring

/-- **A summable kernel with a nonnegative form has a nonnegative cosine transform.** -/
theorem cosTr_nonneg_of_kerForm_nonneg {h : (ι → ℤ) → ℝ} (hh : Summable h)
    (hpd : ∀ (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ), 0 ≤ kerForm h S b) (θ : ι → ℝ) :
    0 ≤ cosTr h θ := by
  classical
  unfold cosTr
  set f : (ι → ℤ) → ℝ := fun z => h z * Real.cos (dotZ θ z) with hfdef
  have hf : Summable f := summable_mul_cos hh θ
  have hlim : Tendsto (fun K : ℕ => ∑' z, f z *
      ((((cubeZ K).filter fun x => x + z ∈ cubeZ K).card : ℝ) /
        ((2 * K + 1 : ℕ) : ℝ) ^ Fintype.card ι)) atTop (𝓝 (∑' z, f z)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun z => |f z|) hf.abs (fun z => ?_)
      (Eventually.of_forall fun K z => ?_)
    · have h1 := (tendsto_card_filter_cubeZ z).const_mul (f z)
      rwa [mul_one] at h1
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity)]
      exact card_filter_cubeZ_div_le_one K z
  refine ge_of_tendsto' hlim fun K => ?_
  have h1 : ∑' z, f z * ((((cubeZ K).filter fun x => x + z ∈ cubeZ K).card : ℝ) /
      ((2 * K + 1 : ℕ) : ℝ) ^ Fintype.card ι) =
      (∑ x ∈ cubeZ K, ∑ y ∈ cubeZ K, f (y - x)) / ((2 * K + 1 : ℕ) : ℝ) ^ Fintype.card ι := by
    rw [sum_sum_sub_eq_tsum hf, ← tsum_div_const]
    exact tsum_congr fun z => (mul_div_assoc _ _ _).symm
  rw [h1]
  refine div_nonneg ?_ (by positivity)
  have h2 := kerForm_cos_add_sin h (cubeZ K) θ
  have h3 := add_nonneg (hpd (cubeZ K) fun x => Real.cos (dotZ θ x))
    (hpd (cubeZ K) fun x => Real.sin (dotZ θ x))
  rw [h2] at h3
  exact h3

/-! ### From the transform to the form: averages over a grid in the torus -/

/-- The points of the grid of mesh `2π / N` in the torus. -/
def gridPt (N : ℕ) (k : ι → Fin N) : ι → ℝ := fun i => 2 * Real.pi * ((k i : ℕ) : ℝ) / N

/-- The indicator of the lattice points all of whose coordinates are multiples of `N`. -/
def perInd (N : ℕ) (u : ι → ℤ) : ℝ := if ∀ i, (N : ℤ) ∣ u i then 1 else 0

theorem abs_perInd_le_one (N : ℕ) (u : ι → ℤ) : |perInd N u| ≤ 1 := by
  unfold perInd
  split_ifs
  · rw [abs_one]
  · rw [abs_zero]
    exact zero_le_one

/-- The sum of the characters of `ℤ / N` at an integer. -/
theorem sum_exp_fin {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ j : Fin N, Complex.exp ((2 * Real.pi * ((j : ℕ) : ℝ) / N * (m : ℝ) : ℝ) * Complex.I) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * m / N) with hζ
  have hterm : ∀ j : ℕ,
      Complex.exp ((2 * Real.pi * (j : ℝ) / N * (m : ℝ) : ℝ) * Complex.I) = ζ ^ j := by
    intro j
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow : ζ ^ N = 1 := by
    rw [hζ, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I m]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl fun (j : Fin N) _ => hterm j, ← Finset.sum_range fun j => ζ ^ j]
  by_cases hdvd : (N : ℤ) ∣ m
  · rw [ite_eq_left hdvd]
    obtain ⟨c, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ, ← Complex.exp_int_mul_two_pi_mul_I c]
      congr 1
      push_cast
      field_simp
    rw [hζ1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hdvd]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have h2 : (2 * Real.pi * Complex.I : ℂ) * ((m : ℂ) / N - n) = 0 := by
        rw [mul_sub, ← mul_div_assoc, hn]
        ring
      have h3 : (m : ℂ) / N = n :=
        sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero)
      have h4 : (m : ℂ) = n * N := (div_eq_iff hN').mp h3
      have h5 : m = n * N := by exact_mod_cast h4
      exact hdvd ⟨n, by rw [h5, mul_comm]⟩
    rw [geom_sum_eq hζ1, hpow, sub_self, zero_div]

/-- The sum of a character of the lattice over the grid. -/
theorem sum_cos_gridPt [DecidableEq ι] {N : ℕ} (hN : 0 < N) (v : ι → ℤ) :
    ∑ k : ι → Fin N, Real.cos (dotZ (gridPt N k) v) =
      (N : ℝ) ^ Fintype.card ι * perInd N v := by
  have hre : ∀ k : ι → Fin N, Real.cos (dotZ (gridPt N k) v) =
      (∏ i, Complex.exp
        ((2 * Real.pi * ((k i : ℕ) : ℝ) / N * (v i : ℝ) : ℝ) * Complex.I)).re := by
    intro k
    simp only [dotZ, gridPt]
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re]
  have hprod := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (Fin N)))
    (fun (i : ι) (j : Fin N) =>
      Complex.exp ((2 * Real.pi * ((j : ℕ) : ℝ) / N * (v i : ℝ) : ℝ) * Complex.I))
  simp only [Fintype.piFinset_univ] at hprod
  rw [Finset.sum_congr rfl fun k _ => hre k, ← Complex.re_sum, ← hprod,
    Finset.prod_congr rfl fun i _ => sum_exp_fin hN (v i), Fintype.prod_ite_zero]
  unfold perInd
  by_cases h : ∀ i, (N : ℤ) ∣ v i
  · rw [ite_eq_left h, ite_eq_left h, Finset.prod_const, Finset.card_univ, mul_one,
      ← Nat.cast_pow, Complex.natCast_re, Nat.cast_pow]
  · rw [ite_eq_right h, ite_eq_right h, Complex.zero_re, mul_zero]

/-- The sum over the grid of the transform against one character. -/
theorem sum_cosTr_mul_cos_gridPt [DecidableEq ι] {h : (ι → ℤ) → ℝ} (hh : Summable h) {N : ℕ}
    (hN : 0 < N) (w : ι → ℤ) :
    ∑ k : ι → Fin N, cosTr h (gridPt N k) * Real.cos (dotZ (gridPt N k) w) =
      (N : ℝ) ^ Fintype.card ι *
        ((∑' z, h z * perInd N (z - w) + ∑' z, h z * perInd N (z + w)) / 2) := by
  have hcos : ∀ (θ : ι → ℝ) (z : ι → ℤ), Real.cos (dotZ θ z) * Real.cos (dotZ θ w) =
      (Real.cos (dotZ θ (z - w)) + Real.cos (dotZ θ (z + w))) / 2 := by
    intro θ z
    rw [dotZ_sub, dotZ_add, Real.cos_sub, Real.cos_add]
    ring
  have hterm : ∀ k : ι → Fin N, cosTr h (gridPt N k) * Real.cos (dotZ (gridPt N k) w) =
      ∑' z, h z * ((Real.cos (dotZ (gridPt N k) (z - w)) +
        Real.cos (dotZ (gridPt N k) (z + w))) / 2) := by
    intro k
    rw [cosTr, ← tsum_mul_right]
    exact tsum_congr fun z => by rw [mul_assoc, hcos]
  have hsum : ∀ k ∈ (Finset.univ : Finset (ι → Fin N)), Summable fun z =>
      h z * ((Real.cos (dotZ (gridPt N k) (z - w)) +
        Real.cos (dotZ (gridPt N k) (z + w))) / 2) := fun k _ =>
    summable_mul_of_abs_le_one hh fun z => by
      rw [abs_le]
      constructor <;>
        linarith [Real.neg_one_le_cos (dotZ (gridPt N k) (z - w)),
          Real.cos_le_one (dotZ (gridPt N k) (z - w)),
          Real.neg_one_le_cos (dotZ (gridPt N k) (z + w)),
          Real.cos_le_one (dotZ (gridPt N k) (z + w))]
  have hz : ∀ z, ∑ k : ι → Fin N, h z * ((Real.cos (dotZ (gridPt N k) (z - w)) +
        Real.cos (dotZ (gridPt N k) (z + w))) / 2) =
      (N : ℝ) ^ Fintype.card ι / 2 * (h z * perInd N (z - w)) +
        (N : ℝ) ^ Fintype.card ι / 2 * (h z * perInd N (z + w)) := by
    intro z
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, sum_cos_gridPt hN,
      sum_cos_gridPt hN]
    ring
  have s1 : Summable fun z => h z * perInd N (z - w) :=
    summable_mul_of_abs_le_one hh fun z => abs_perInd_le_one N _
  have s2 : Summable fun z => h z * perInd N (z + w) :=
    summable_mul_of_abs_le_one hh fun z => abs_perInd_le_one N _
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Summable.tsum_finsetSum hsum, tsum_congr hz,
    Summable.tsum_add (s1.mul_left _) (s2.mul_left _), tsum_mul_left, tsum_mul_left]
  ring

/-- The sum of a summable kernel over a translate of the sublattice `N ℤ^ι` tends to
its value at the point of the translate in the fundamental cube. -/
theorem tendsto_tsum_mul_perInd {h : (ι → ℤ) → ℝ} (hh : Summable h) (w : ι → ℤ) :
    Tendsto (fun N : ℕ => ∑' z, h z * perInd N (z - w)) atTop (𝓝 (h w)) := by
  have hlim : ∀ z, Tendsto (fun N : ℕ => h z * perInd N (z - w)) atTop
      (𝓝 (if z = w then h z else 0)) := by
    intro z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (∑ i, (z i - w i).natAbs)] with N hN
    by_cases hzw : z = w
    · have hper : perInd N (z - w) = 1 := by
        unfold perInd
        refine ite_eq_left fun i => ?_
        rw [hzw, sub_self]
        exact dvd_zero _
      rw [hper, mul_one, ite_eq_left hzw]
    · have hper : perInd N (z - w) = 0 := by
        unfold perInd
        refine ite_eq_right fun hall => hzw ?_
        funext i
        have h1 : (z i - w i).natAbs ≤ ∑ i, (z i - w i).natAbs :=
          Finset.single_le_sum (f := fun i => (z i - w i).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have hi : |z i - w i| < (N : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast lt_of_le_of_lt h1 hN
        exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (hall i) hi)
      rw [hper, mul_zero, ite_eq_right hzw]
  have h1 := tendsto_tsum_of_dominated_convergence (bound := fun z => |h z|) hh.abs hlim
    (Eventually.of_forall fun N z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_perInd_le_one N _))
  rwa [tsum_ite_eq] at h1

/-- **A summable kernel with a nonnegative cosine transform has a nonnegative form.** -/
theorem kerForm_nonneg_of_cosTr_nonneg {h : (ι → ℤ) → ℝ} (hh : Summable h)
    (hpos : ∀ θ, 0 ≤ cosTr h θ) (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) :
    0 ≤ kerForm h S b := by
  classical
  have hT : ∀ w : ι → ℤ, Tendsto (fun N : ℕ =>
      (∑' z, h z * perInd N (z - w) + ∑' z, h z * perInd N (z + w)) / 2) atTop
      (𝓝 ((h w + h (-w)) / 2)) := by
    intro w
    have h1 := tendsto_tsum_mul_perInd hh w
    have h2 := tendsto_tsum_mul_perInd hh (-w)
    simp only [sub_neg_eq_add] at h2
    exact (h1.add h2).div_const 2
  have hlim : Tendsto (fun N : ℕ => ∑ x ∈ S, ∑ y ∈ S, b x * b y *
      ((∑' z, h z * perInd N (z - (y - x)) + ∑' z, h z * perInd N (z + (y - x))) / 2)) atTop
      (𝓝 (∑ x ∈ S, ∑ y ∈ S, b x * b y * ((h (y - x) + h (-(y - x))) / 2))) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (hT (y - x)).const_mul _
  have hval : ∑ x ∈ S, ∑ y ∈ S, b x * b y * ((h (y - x) + h (-(y - x))) / 2) =
      kerForm h S b := by
    have hswap : ∑ x ∈ S, ∑ y ∈ S, b x * b y * h (-(y - x)) = kerForm h S b := by
      unfold kerForm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [neg_sub, mul_comm (b x)]
    have hhalf : ∑ x ∈ S, ∑ y ∈ S, b x * b y * ((h (y - x) + h (-(y - x))) / 2) =
        (kerForm h S b + ∑ x ∈ S, ∑ y ∈ S, b x * b y * h (-(y - x))) / 2 := by
      unfold kerForm
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hhalf, hswap]
    ring
  rw [← hval]
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hexp : ∀ k : ι → Fin N, cosTr h (gridPt N k) * specW S b (gridPt N k) =
      ∑ x ∈ S, ∑ y ∈ S, b x * b y *
        (cosTr h (gridPt N k) * Real.cos (dotZ (gridPt N k) (y - x))) := by
    intro k
    unfold specW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hgrid : ∑ k : ι → Fin N, cosTr h (gridPt N k) * specW S b (gridPt N k) =
      (N : ℝ) ^ Fintype.card ι * ∑ x ∈ S, ∑ y ∈ S, b x * b y *
        ((∑' z, h z * perInd N (z - (y - x)) + ∑' z, h z * perInd N (z + (y - x))) / 2) := by
    rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum, sum_cosTr_mul_cos_gridPt hh hN]
    ring
  have hnn : 0 ≤ ∑ k : ι → Fin N, cosTr h (gridPt N k) * specW S b (gridPt N k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hpos _) (specW_nonneg S b _)
  rw [hgrid] at hnn
  exact nonneg_of_mul_nonneg_right hnn (by positivity)

/-- The comparison of the forms of two summable kernels from their transforms. -/
theorem kerForm_le_of_cosTr_le {f g : (ι → ℤ) → ℝ} (hf : Summable f) (hg : Summable g)
    (hle : ∀ θ, cosTr f θ ≤ cosTr g θ) (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) :
    kerForm f S b ≤ kerForm g S b := by
  have h := kerForm_nonneg_of_cosTr_nonneg (hg.sub hf)
    (fun θ => by rw [cosTr_sub hg hf]; linarith [hle θ]) S b
  rw [kerForm_sub] at h
  linarith

/-- The comparison of the transforms of two summable kernels from their forms. -/
theorem cosTr_le_of_kerForm_le {f g : (ι → ℤ) → ℝ} (hf : Summable f) (hg : Summable g)
    (hle : ∀ (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ), kerForm f S b ≤ kerForm g S b)
    (θ : ι → ℝ) : cosTr f θ ≤ cosTr g θ := by
  have h := cosTr_nonneg_of_kerForm_nonneg (hg.sub hf)
    (fun S b => by rw [kerForm_sub]; linarith [hle S b]) θ
  rw [cosTr_sub hg hf] at h
  linarith

/-! ### The kernel of the identity -/

/-- The kernel of the identity. -/
def deltaKer : (ι → ℤ) → ℝ := fun x => if x = 0 then 1 else 0

theorem summable_deltaKer : Summable (deltaKer (ι := ι)) :=
  summable_of_ne_finset_zero (s := {0}) fun _ hx =>
    ite_eq_right fun h0 => hx (Finset.mem_singleton.mpr h0)

theorem deltaKer_neg (x : ι → ℤ) : deltaKer (-x) = deltaKer x := by
  unfold deltaKer
  simp only [neg_eq_zero]

theorem cosTr_deltaKer (θ : ι → ℝ) : cosTr (deltaKer (ι := ι)) θ = 1 := by
  unfold cosTr
  rw [tsum_eq_single 0 fun x hx => by rw [deltaKer, ite_eq_right hx, zero_mul], deltaKer,
    ite_eq_left rfl, dotZ_zero, Real.cos_zero, mul_one]

theorem kerForm_deltaKer (S : Finset (ι → ℤ)) (b : (ι → ℤ) → ℝ) :
    kerForm deltaKer S b = ∑ x ∈ S, b x ^ 2 := by
  unfold kerForm
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by
    rw [deltaKer, ite_eq_right fun h0 => hy (sub_eq_zero.mp h0), mul_zero])
    (fun hx' => absurd hx hx'), deltaKer, ite_eq_left (sub_self x), mul_one, sq]

/-! ### Translates and averages of an even kernel -/

/-- The sine transform of an even summable kernel vanishes. -/
theorem tsum_mul_sin_eq_zero {g : (ι → ℤ) → ℝ} (heven : ∀ x, g (-x) = g x) (θ : ι → ℝ) :
    ∑' x, g x * Real.sin (dotZ θ x) = 0 := by
  have h := (Equiv.neg (ι → ℤ)).tsum_eq fun x => g x * Real.sin (dotZ θ x)
  simp only [Equiv.neg_apply, heven, dotZ_neg, Real.sin_neg, mul_neg] at h
  rw [tsum_neg] at h
  linarith

/-- The transform of a translate of an even summable kernel. -/
theorem cosTr_shift {g : (ι → ℤ) → ℝ} (hg : Summable g) (heven : ∀ x, g (-x) = g x)
    (v : ι → ℤ) (θ : ι → ℝ) :
    cosTr (fun x => g (x + v)) θ = Real.cos (dotZ θ v) * cosTr g θ := by
  unfold cosTr
  have h1 : ∑' x, g (x + v) * Real.cos (dotZ θ x) =
      ∑' y, g y * Real.cos (dotZ θ (y - v)) := by
    rw [← (Equiv.addRight v).tsum_eq fun y => g y * Real.cos (dotZ θ (y - v))]
    exact tsum_congr fun x => by simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have h2 : ∀ y, g y * Real.cos (dotZ θ (y - v)) =
      Real.cos (dotZ θ v) * (g y * Real.cos (dotZ θ y)) +
        Real.sin (dotZ θ v) * (g y * Real.sin (dotZ θ y)) := by
    intro y
    rw [dotZ_sub, Real.cos_sub]
    ring
  rw [h1, tsum_congr h2, Summable.tsum_add ((summable_mul_cos hg θ).mul_left _)
    ((summable_mul_sin hg θ).mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_mul_sin_eq_zero heven, mul_zero, add_zero]

/-- The kernel `g` averaged over the differences of the points of a finite set `A`:
the convolution of `g` with the self-correlation of the normalized indicator of `A`. -/
def avgKer (A : Finset (ι → ℤ)) (g : (ι → ℤ) → ℝ) (x : ι → ℤ) : ℝ :=
  ((A.card : ℝ)⁻¹) ^ 2 * ∑ y ∈ A, ∑ y' ∈ A, g (x + (y' - y))

omit [Fintype ι] in
theorem summable_shift {g : (ι → ℤ) → ℝ} (hg : Summable g) (v : ι → ℤ) :
    Summable fun x => g (x + v) :=
  hg.comp_injective (add_left_injective v)

omit [Fintype ι] in
theorem summable_avgKer (A : Finset (ι → ℤ)) {g : (ι → ℤ) → ℝ} (hg : Summable g) :
    Summable (avgKer A g) :=
  (summable_sum fun y _ => summable_sum fun y' _ => summable_shift hg (y' - y)).mul_left _

/-- The transform of an average of an even summable kernel. -/
theorem cosTr_avgKer (A : Finset (ι → ℤ)) {g : (ι → ℤ) → ℝ} (hg : Summable g)
    (heven : ∀ x, g (-x) = g x) (θ : ι → ℝ) :
    cosTr (avgKer A g) θ = ((A.card : ℝ)⁻¹) ^ 2 * specW A (fun _ => 1) θ * cosTr g θ := by
  have h1 : cosTr (avgKer A g) θ = ((A.card : ℝ)⁻¹) ^ 2 *
      ∑ y ∈ A, ∑ y' ∈ A, cosTr (fun x => g (x + (y' - y))) θ := by
    have e1 := cosTr_const_mul (((A.card : ℝ)⁻¹) ^ 2)
      (fun x => ∑ y ∈ A, ∑ y' ∈ A, g (x + (y' - y))) θ
    have e2 := cosTr_sum A (F := fun y x => ∑ y' ∈ A, g (x + (y' - y)))
      (fun y _ => summable_sum fun y' _ => summable_shift hg (y' - y)) θ
    have e3 : ∀ y ∈ A, cosTr (fun x => ∑ y' ∈ A, g (x + (y' - y))) θ =
        ∑ y' ∈ A, cosTr (fun x => g (x + (y' - y))) θ := fun y _ =>
      cosTr_sum A (F := fun y' x => g (x + (y' - y))) (fun y' _ => summable_shift hg (y' - y)) θ
    rw [Finset.sum_congr rfl e3] at e2
    rw [← e2]
    exact e1
  rw [h1, specW, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [cosTr_shift hg heven, one_mul, one_mul]

end HigherVoa.Ising
