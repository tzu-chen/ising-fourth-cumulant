module

public import HigherVoa.Ising.Field
public import HigherVoa.Ising.SoftComparison
public import Mathlib.Analysis.Complex.Exponential

/-!
# The fourth cumulant against a signed test

The proof of Proposition 7.1 of the manuscript uses that `J(u, v, W, W) ≥ 0`
for every real vector `W`, of either sign. The text takes it from Corollary 1.3
of arXiv:2107.09243v3: the covariance of the spins at `u` and `v` in the field
`s W` is largest at `s = 0`, and its second derivative in `s` at zero is
`U₄(u, v, W, W) = -2 J(u, v, W, W)`.

This file takes the second-order consequence without derivatives. After
multiplication by the square of the partition function, the covariance bound
says that a finite sum of exponentials `∑ c_i exp (s k_i)` is nonnegative
for every real `s`. The sum vanishes at `s = 0`, because a single spin has
mean zero at zero field. The values at `s` and at `-s` then bound the
coefficient of `s²` from below.

## Main statements

* `sum_mul_sq_nonneg_of_exp`: if `∑ c_i exp (s k_i) ≥ 0` for every real `s`
  and `∑ c_i = 0`, then `∑ c_i k_i² ≥ 0`.
* `second_order_of_cov_le`: the consequence for a covariance bound in a
  family of tilted weights.
* `sum_spin_mul_exp_energy`: a single spin has mean zero at zero field.
* `sum_mul_J4_nonneg_of_cov`: on a finite region, a bound on the covariance
  of the spins at `u`, `v` in every real field by their pair function gives
  `∑ W_x W_y J(u, v, x, y) ≥ 0` for every real `W`.
* `sum_mul_J4_nonneg`: the same on `ℤ³` from the hypothesis
  `FieldCovarianceBound`, with the sums over a subset of the region.
-/

@[expose] public section

noncomputable section

open Finset

namespace HigherVoa.Ising

/-! ### A sum of exponentials that is smallest at zero -/

/-- The second-order remainder of the exponential on `[-1, 1]`. -/
theorem abs_exp_sub_quad_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

/-- A finite sum of exponentials `∑ c_i exp (s k_i)` that is nonnegative for
every real `s` and vanishes at `s = 0` has a nonnegative coefficient of
`s²`. -/
theorem sum_mul_sq_nonneg_of_exp {ι : Type*} (I : Finset ι) (c k : ι → ℝ)
    (h0 : ∑ i ∈ I, c i = 0) (h : ∀ s : ℝ, 0 ≤ ∑ i ∈ I, c i * Real.exp (s * k i)) :
    0 ≤ ∑ i ∈ I, c i * k i ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i ∈ I, |k i| := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ i ∈ I, |c i| * |k i| ^ 3 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 3)
  have hkM : ∀ i ∈ I, |k i| ≤ M := by
    intro i hi
    rw [hM]
    exact Finset.single_le_sum (f := fun j => |k j|) (fun j _ => abs_nonneg _) hi
  have key : ∀ s : ℝ, 0 < s → s * M ≤ 1 → 0 ≤ ∑ i ∈ I, c i * k i ^ 2 + 2 * s * B := by
    intro s hs hsM
    have hterm : ∀ i ∈ I, c i * Real.exp (s * k i) + c i * Real.exp (-s * k i) ≤
        2 * c i + s ^ 2 * (c i * k i ^ 2) + 2 * s ^ 3 * (|c i| * |k i| ^ 3) := by
      intro i hi
      obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = s * k i := ⟨_, rfl⟩
      have hx : |x| ≤ 1 := by
        rw [hxdef, abs_mul, abs_of_pos hs]
        exact (mul_le_mul_of_nonneg_left (hkM i hi) hs.le).trans hsM
      have e1 := abs_exp_sub_quad_le hx
      have e2 := abs_exp_sub_quad_le (x := -x) (by rwa [abs_neg])
      rw [abs_neg] at e2
      have hx3 : |x| ^ 3 = s ^ 3 * |k i| ^ 3 := by
        rw [hxdef, abs_mul, abs_of_pos hs, mul_pow]
      have hc1 : c i * (Real.exp x - (1 + x + x ^ 2 / 2)) ≤ |c i| * |x| ^ 3 :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
      have hc2 : c i * (Real.exp (-x) - (1 + -x + (-x) ^ 2 / 2)) ≤ |c i| * |x| ^ 3 :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
      have hneg : -s * k i = -x := by rw [hxdef, neg_mul]
      have hsq : s ^ 2 * (c i * k i ^ 2) = c i * x ^ 2 := by
        rw [hxdef]
        ring
      rw [hx3] at hc1 hc2
      rw [hneg, ← hxdef, hsq]
      linarith
    have hsum := Finset.sum_le_sum hterm
    have hL : 0 ≤ ∑ i ∈ I, (c i * Real.exp (s * k i) + c i * Real.exp (-s * k i)) := by
      rw [Finset.sum_add_distrib]
      exact add_nonneg (h s) (h (-s))
    have hR : ∑ i ∈ I, (2 * c i + s ^ 2 * (c i * k i ^ 2) + 2 * s ^ 3 * (|c i| * |k i| ^ 3)) =
        s ^ 2 * (∑ i ∈ I, c i * k i ^ 2 + 2 * s * B) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, h0, hB]
      ring
    rw [hR] at hsum
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp (hL.trans hsum)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hM1 : 0 < M + 1 := by linarith
  have hB1 : 0 < 2 * B + 1 := by linarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min (1 / (M + 1)) (ε / (2 * B + 1)) := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [hsdef]
    exact lt_min (one_div_pos.mpr hM1) (div_pos hε hB1)
  have hs1 : s * (M + 1) ≤ 1 := by
    have h1 : s ≤ 1 / (M + 1) := by
      rw [hsdef]
      exact min_le_left _ _
    rwa [le_div_iff₀ hM1] at h1
  have hs2 : s * (2 * B + 1) ≤ ε := by
    have h1 : s ≤ ε / (2 * B + 1) := by
      rw [hsdef]
      exact min_le_right _ _
    rwa [le_div_iff₀ hB1] at h1
  have hk := key s hs (by linarith)
  linarith

/-- The same for a double sum. -/
theorem sum_sum_mul_sq_nonneg_of_exp {α : Type*} (P : Finset α) (c k : α → α → ℝ)
    (h0 : ∑ S ∈ P, ∑ T ∈ P, c S T = 0)
    (h : ∀ s : ℝ, 0 ≤ ∑ S ∈ P, ∑ T ∈ P, c S T * Real.exp (s * k S T)) :
    0 ≤ ∑ S ∈ P, ∑ T ∈ P, c S T * k S T ^ 2 := by
  have h3 := sum_mul_sq_nonneg_of_exp (P ×ˢ P) (fun q => c q.1 q.2) (fun q => k q.1 q.2)
    (by
      rw [Finset.sum_product]
      exact h0)
    (fun s => by
      rw [Finset.sum_product]
      exact h s)
  rw [Finset.sum_product] at h3
  exact h3

/-- A double sum against a product weight. -/
theorem sum_sum_mul_three {α : Type*} (P : Finset α) (ω₁ ω₂ a b d : α → ℝ) (p : ℝ) :
    ∑ S ∈ P, ∑ T ∈ P, ω₁ S * ω₂ T * (p - a S + b S * d T) =
      p * ((∑ S ∈ P, ω₁ S) * ∑ T ∈ P, ω₂ T) - (∑ S ∈ P, a S * ω₁ S) * (∑ T ∈ P, ω₂ T) +
        (∑ S ∈ P, b S * ω₁ S) * ∑ T ∈ P, d T * ω₂ T := by
  calc ∑ S ∈ P, ∑ T ∈ P, ω₁ S * ω₂ T * (p - a S + b S * d T)
      = ∑ S ∈ P, ∑ T ∈ P, (p * (ω₁ S * ω₂ T) - a S * ω₁ S * ω₂ T +
          b S * ω₁ S * (d T * ω₂ T)) :=
        Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
    _ = p * (∑ S ∈ P, ∑ T ∈ P, ω₁ S * ω₂ T) - ∑ S ∈ P, ∑ T ∈ P, a S * ω₁ S * ω₂ T +
          ∑ S ∈ P, ∑ T ∈ P, b S * ω₁ S * (d T * ω₂ T) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]

/-- **A second-order consequence of a covariance bound.** Let `ω` be a
weight on a finite set and let `a`, `b`, `d`, `h` be functions on it, with
`b`, `d` and `h` of mean zero and `a` of mean `p`. If in every tilted weight
`ω exp (s h)` the covariance of `b` and `d`, with second moment `a`, is at
most `p`, then `⟨a h²⟩ ≤ p ⟨h²⟩ + 2 ⟨b h⟩ ⟨d h⟩`. All sums are unnormalized. -/
theorem second_order_of_cov_le {α : Type*} (P : Finset α) (ω h a b d : α → ℝ) (p : ℝ)
    (hcov : ∀ s : ℝ, (∑ S ∈ P, a S * (ω S * Real.exp (s * h S))) *
        (∑ S ∈ P, ω S * Real.exp (s * h S)) ≤
      p * ((∑ S ∈ P, ω S * Real.exp (s * h S)) * ∑ S ∈ P, ω S * Real.exp (s * h S)) +
        (∑ S ∈ P, b S * (ω S * Real.exp (s * h S))) *
          ∑ S ∈ P, d S * (ω S * Real.exp (s * h S)))
    (ha : ∑ S ∈ P, a S * ω S = p * ∑ S ∈ P, ω S) (hb : ∑ S ∈ P, b S * ω S = 0)
    (hd : ∑ S ∈ P, d S * ω S = 0) (hh : ∑ S ∈ P, ω S * h S = 0) :
    (∑ S ∈ P, a S * (ω S * h S ^ 2)) * (∑ S ∈ P, ω S) ≤
      p * ((∑ S ∈ P, ω S * h S ^ 2) * ∑ S ∈ P, ω S) +
        2 * ((∑ S ∈ P, b S * (ω S * h S)) * ∑ S ∈ P, d S * (ω S * h S)) := by
  have e0 : ∑ S ∈ P, ∑ T ∈ P, ω S * ω T * (p - a S + b S * d T) = 0 := by
    rw [sum_sum_mul_three, ha, hb]
    ring
  have epos : ∀ s : ℝ, 0 ≤ ∑ S ∈ P, ∑ T ∈ P,
      ω S * ω T * (p - a S + b S * d T) * Real.exp (s * (h S + h T)) := by
    intro s
    have e : ∑ S ∈ P, ∑ T ∈ P,
        ω S * ω T * (p - a S + b S * d T) * Real.exp (s * (h S + h T)) =
        ∑ S ∈ P, ∑ T ∈ P, ω S * Real.exp (s * h S) * (ω T * Real.exp (s * h T)) *
          (p - a S + b S * d T) :=
      Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by
        rw [mul_add s, Real.exp_add]
        ring
    rw [e, sum_sum_mul_three]
    linarith [hcov s]
  have hmain := sum_sum_mul_sq_nonneg_of_exp P (fun S T => ω S * ω T * (p - a S + b S * d T))
    (fun S T => h S + h T) e0 epos
  have e2 : ∑ S ∈ P, ∑ T ∈ P, ω S * ω T * (p - a S + b S * d T) * (h S + h T) ^ 2 =
      ∑ S ∈ P, ∑ T ∈ P, ω S * h S ^ 2 * ω T * (p - a S + b S * d T) +
        2 * ∑ S ∈ P, ∑ T ∈ P, ω S * h S * (ω T * h T) * (p - a S + b S * d T) +
        ∑ S ∈ P, ∑ T ∈ P, ω S * (ω T * h T ^ 2) * (p - a S + b S * d T) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [e2, sum_sum_mul_three P (fun S => ω S * h S ^ 2) ω a b d p,
    sum_sum_mul_three P (fun S => ω S * h S) (fun T => ω T * h T) a b d p,
    sum_sum_mul_three P ω (fun T => ω T * h T ^ 2) a b d p, hd, hh, ha, hb] at hmain
  linarith

/-- A sum against a linear combination, with the sums exchanged. -/
theorem sum_mul_lin {α β : Type*} (P : Finset α) (Λ : Finset β) (W : β → ℝ) (σ : α → β → ℝ)
    (F : α → ℝ) :
    ∑ S ∈ P, F S * ∑ x ∈ Λ, W x * σ S x = ∑ x ∈ Λ, W x * ∑ S ∈ P, F S * σ S x := by
  calc ∑ S ∈ P, F S * ∑ x ∈ Λ, W x * σ S x
      = ∑ S ∈ P, ∑ x ∈ Λ, W x * (F S * σ S x) :=
        Finset.sum_congr rfl fun S _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x ∈ Λ, ∑ S ∈ P, W x * (F S * σ S x) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm

/-- A sum against the square of a linear combination, with the sums
exchanged. -/
theorem sum_mul_quad {α β : Type*} (P : Finset α) (Λ : Finset β) (W : β → ℝ) (σ : α → β → ℝ)
    (F : α → ℝ) :
    ∑ S ∈ P, F S * (∑ x ∈ Λ, W x * σ S x) ^ 2 =
      ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * ∑ S ∈ P, F S * (σ S x * σ S y) := by
  have h1 : ∀ S, F S * (∑ x ∈ Λ, W x * σ S x) ^ 2 =
      ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (F S * (σ S x * σ S y)) := by
    intro S
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  calc ∑ S ∈ P, F S * (∑ x ∈ Λ, W x * σ S x) ^ 2
      = ∑ S ∈ P, ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (F S * (σ S x * σ S y)) :=
        Finset.sum_congr rfl fun S _ => h1 S
    _ = ∑ x ∈ Λ, ∑ S ∈ P, ∑ y ∈ Λ, W x * W y * (F S * (σ S x * σ S y)) := Finset.sum_comm
    _ = ∑ x ∈ Λ, ∑ y ∈ Λ, ∑ S ∈ P, W x * W y * (F S * (σ S x * σ S y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        (Finset.mul_sum _ _ _).symm

variable {V : Type*} [DecidableEq V]

/-! ### The spin flip and the moments at zero field -/

/-- Flipping every spin of the region. -/
theorem spin_sdiff {Λ : Finset V} (S : Finset V) {x : V} (hx : x ∈ Λ) :
    spin (Λ \ S) x = -spin S x := by
  by_cases h : x ∈ S
  · rw [spin_of_mem h, spin_of_notMem fun h' => (Finset.mem_sdiff.mp h').2 h, neg_neg]
  · rw [spin_of_notMem h, spin_of_mem (Finset.mem_sdiff.mpr ⟨hx, h⟩)]

/-- The energy is invariant under the flip of every spin. -/
theorem energy_sdiff (K : Sym2 V → ℝ) (Λ S : Finset V) :
    energy K Λ (Λ \ S) = energy K Λ S := by
  unfold energy
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hx, hy, -⟩ := mk_mem_edges.mp he
    rw [bond_mk, bond_mk, spin_sdiff S hx, spin_sdiff S hy, neg_mul_neg]

/-- A single spin has mean zero at zero field. -/
theorem sum_spin_mul_exp_energy (K : Sym2 V → ℝ) {Λ : Finset V} {u : V} (hu : u ∈ Λ) :
    ∑ S ∈ Λ.powerset, spin S u * Real.exp (energy K Λ S) = 0 := by
  refine Finset.sum_involution (fun S _ => Λ \ S) ?_ ?_ ?_ ?_
  · intro S _
    rw [energy_sdiff, spin_sdiff S hu]
    ring
  · intro S _ _ h
    have h1 : spin (Λ \ S) u = -spin S u := spin_sdiff S hu
    rw [h] at h1
    rcases spin_eq_one_or S u with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  · intro S _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro S hS
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)

/-- The second moment at zero field, unnormalized. -/
theorem sum_spin_two (K : Sym2 V → ℝ) {Λ : Finset V} {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    ∑ S ∈ Λ.powerset, spin S x * spin S y * Real.exp (energy K Λ S) =
      pair K Λ x y * spinSum K Λ ∅ := by
  rw [pair_of_mem K hx hy, corr_of_subset K (pair_subset hx hy),
    div_mul_cancel₀ _ (spinSum_empty_pos K Λ).ne', spinSum]
  exact Finset.sum_congr rfl fun S _ => by rw [prod_spin_symmDiff_pair]

/-- The fourth moment at zero field, unnormalized. -/
theorem sum_spin_four (K : Sym2 V → ℝ) {Λ : Finset V} {u v x y : V} (hu : u ∈ Λ) (hv : v ∈ Λ)
    (hx : x ∈ Λ) (hy : y ∈ Λ) :
    ∑ S ∈ Λ.powerset, spin S u * spin S v * (spin S x * spin S y) * Real.exp (energy K Λ S) =
      four K Λ u v x y * spinSum K Λ ∅ := by
  rw [four_of_mem K hu hv hx hy, corr_of_subset K (four_subset hu hv hx hy),
    div_mul_cancel₀ _ (spinSum_empty_pos K Λ).ne', spinSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← prod_spin_mul, ← prod_spin_mul, ← prod_spin_mul, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
  ring

/-! ### The sign of the fourth cumulant against a signed test -/

/-- **The fourth cumulant against a signed test.** On a finite region, let
the covariance of the spins at `u` and `v` in every real external field be at
most their pair function at zero field. Then `∑ W_x W_y J(u, v, x, y) ≥ 0`
for every real `W`: this is `J(u, v, W, W) ≥ 0` of the proof of Proposition
7.1, the second-order consequence of the bound at the field `s W`. -/
theorem sum_mul_J4_nonneg_of_cov (K : Sym2 V → ℝ) {Λ : Finset V} {u v : V} (hu : u ∈ Λ)
    (hv : v ∈ Λ) (W : V → ℝ) (hcov : ∀ g : V → ℝ, fieldCov K Λ g u v ≤ pair K Λ u v) :
    0 ≤ ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * J4 K Λ u v x y := by
  have hZsum : ∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) = spinSum K Λ ∅ := by
    rw [spinSum]
    exact Finset.sum_congr rfl fun S _ => by rw [Finset.prod_empty, one_mul]
  have Hcov : ∀ s : ℝ,
      (∑ S ∈ Λ.powerset, spin S u * spin S v *
          (Real.exp (energy K Λ S) * Real.exp (s * ∑ x ∈ Λ, W x * spin S x))) *
        (∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) *
          Real.exp (s * ∑ x ∈ Λ, W x * spin S x)) ≤
      pair K Λ u v *
          ((∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) *
              Real.exp (s * ∑ x ∈ Λ, W x * spin S x)) *
            ∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) *
              Real.exp (s * ∑ x ∈ Λ, W x * spin S x)) +
        (∑ S ∈ Λ.powerset, spin S u *
            (Real.exp (energy K Λ S) * Real.exp (s * ∑ x ∈ Λ, W x * spin S x))) *
          ∑ S ∈ Λ.powerset, spin S v *
            (Real.exp (energy K Λ S) * Real.exp (s * ∑ x ∈ Λ, W x * spin S x)) := by
    intro s
    have hw : ∀ S, fieldWeight K Λ (fun x => s * W x) S =
        Real.exp (energy K Λ S) * Real.exp (s * ∑ x ∈ Λ, W x * spin S x) := by
      intro S
      unfold fieldWeight
      rw [Real.exp_add, Finset.mul_sum]
      simp only [mul_assoc]
    have hc := hcov fun x => s * W x
    unfold fieldCov fieldMean at hc
    have h1 := cov_mix_aux one_pos (fieldSum_one_pos K Λ fun x => s * W x) hc
    simp only [one_mul, fieldSum, hw] at h1
    exact h1
  have Ha : ∑ S ∈ Λ.powerset, spin S u * spin S v * Real.exp (energy K Λ S) =
      pair K Λ u v * ∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) := by
    rw [sum_spin_two K hu hv, hZsum]
  have Hh : ∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) * ∑ x ∈ Λ, W x * spin S x = 0 := by
    rw [sum_mul_lin Λ.powerset Λ W (fun S x => spin S x) fun S => Real.exp (energy K Λ S)]
    refine Finset.sum_eq_zero fun x hx => ?_
    have e : ∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) * spin S x =
        ∑ S ∈ Λ.powerset, spin S x * Real.exp (energy K Λ S) :=
      Finset.sum_congr rfl fun S _ => mul_comm _ _
    rw [e, sum_spin_mul_exp_energy K hx, mul_zero]
  have key := second_order_of_cov_le Λ.powerset (fun S => Real.exp (energy K Λ S))
    (fun S => ∑ x ∈ Λ, W x * spin S x) (fun S => spin S u * spin S v) (fun S => spin S u)
    (fun S => spin S v) (pair K Λ u v) Hcov Ha (sum_spin_mul_exp_energy K hu)
    (sum_spin_mul_exp_energy K hv) Hh
  have m1 : ∑ S ∈ Λ.powerset, spin S u * spin S v *
        (Real.exp (energy K Λ S) * (∑ x ∈ Λ, W x * spin S x) ^ 2) =
      (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * four K Λ u v x y) * spinSum K Λ ∅ := by
    calc ∑ S ∈ Λ.powerset, spin S u * spin S v *
          (Real.exp (energy K Λ S) * (∑ x ∈ Λ, W x * spin S x) ^ 2)
        = ∑ S ∈ Λ.powerset, spin S u * spin S v * Real.exp (energy K Λ S) *
            (∑ x ∈ Λ, W x * spin S x) ^ 2 := Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * ∑ S ∈ Λ.powerset,
            spin S u * spin S v * Real.exp (energy K Λ S) * (spin S x * spin S y) :=
          sum_mul_quad Λ.powerset Λ W (fun S x => spin S x)
            fun S => spin S u * spin S v * Real.exp (energy K Λ S)
      _ = ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (four K Λ u v x y * spinSum K Λ ∅) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
            rw [← sum_spin_four K hu hv hx hy]
            congr 1
            exact Finset.sum_congr rfl fun S _ => by ring
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
  have m2 : ∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) * (∑ x ∈ Λ, W x * spin S x) ^ 2 =
      (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * pair K Λ x y) * spinSum K Λ ∅ := by
    calc ∑ S ∈ Λ.powerset, Real.exp (energy K Λ S) * (∑ x ∈ Λ, W x * spin S x) ^ 2
        = ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * ∑ S ∈ Λ.powerset,
            Real.exp (energy K Λ S) * (spin S x * spin S y) :=
          sum_mul_quad Λ.powerset Λ W (fun S x => spin S x) fun S => Real.exp (energy K Λ S)
      _ = ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (pair K Λ x y * spinSum K Λ ∅) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
            rw [← sum_spin_two K hx hy]
            congr 1
            exact Finset.sum_congr rfl fun S _ => by ring
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
  have m3 : ∀ w ∈ Λ, ∑ S ∈ Λ.powerset, spin S w *
        (Real.exp (energy K Λ S) * ∑ x ∈ Λ, W x * spin S x) =
      (∑ x ∈ Λ, W x * pair K Λ w x) * spinSum K Λ ∅ := by
    intro w hw
    calc ∑ S ∈ Λ.powerset, spin S w * (Real.exp (energy K Λ S) * ∑ x ∈ Λ, W x * spin S x)
        = ∑ S ∈ Λ.powerset, spin S w * Real.exp (energy K Λ S) * ∑ x ∈ Λ, W x * spin S x :=
          Finset.sum_congr rfl fun S _ => by ring
      _ = ∑ x ∈ Λ, W x * ∑ S ∈ Λ.powerset, spin S w * Real.exp (energy K Λ S) * spin S x :=
          sum_mul_lin Λ.powerset Λ W (fun S x => spin S x)
            fun S => spin S w * Real.exp (energy K Λ S)
      _ = ∑ x ∈ Λ, W x * (pair K Λ w x * spinSum K Λ ∅) :=
          Finset.sum_congr rfl fun x hx => by
            rw [← sum_spin_two K hw hx]
            congr 1
            exact Finset.sum_congr rfl fun S _ => by ring
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  rw [m1, m2, m3 u hu, m3 v hv, hZsum] at key
  have hZ := spinSum_empty_pos K Λ
  have hfin : ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * four K Λ u v x y ≤
      pair K Λ u v * (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * pair K Λ x y) +
        2 * ((∑ x ∈ Λ, W x * pair K Λ u x) * ∑ y ∈ Λ, W y * pair K Λ v y) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hZ hZ)
    linarith
  have hst : (∑ x ∈ Λ, W x * pair K Λ u x) * ∑ y ∈ Λ, W y * pair K Λ v y =
      ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (pair K Λ u x * pair K Λ v y) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hsw : (∑ x ∈ Λ, W x * pair K Λ u x) * ∑ y ∈ Λ, W y * pair K Λ v y =
      ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (pair K Λ u y * pair K Λ v x) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have eJ : ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * J4 K Λ u v x y =
      (pair K Λ u v * (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * pair K Λ x y) +
        2 * ((∑ x ∈ Λ, W x * pair K Λ u x) * ∑ y ∈ Λ, W y * pair K Λ v y) -
        ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * four K Λ u v x y) / 2 := by
    calc ∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * J4 K Λ u v x y
        = ∑ x ∈ Λ, ∑ y ∈ Λ, (pair K Λ u v * (W x * W y * pair K Λ x y) / 2 +
            W x * W y * (pair K Λ u x * pair K Λ v y) / 2 +
            W x * W y * (pair K Λ u y * pair K Λ v x) / 2 -
            W x * W y * four K Λ u v x y / 2) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            unfold J4
            ring
      _ = pair K Λ u v * (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * pair K Λ x y) / 2 +
            (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (pair K Λ u x * pair K Λ v y)) / 2 +
            (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * (pair K Λ u y * pair K Λ v x)) / 2 -
            (∑ x ∈ Λ, ∑ y ∈ Λ, W x * W y * four K Λ u v x y) / 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div,
            Finset.mul_sum]
      _ = _ := by
          rw [← hst, ← hsw]
          ring
  rw [eJ]
  linarith

/-- **The fourth cumulant against a signed test, on `ℤ³`**: with the input
`FieldCovarianceBound`, for nonnegative couplings on a finite region, two of
its sites `u`, `v`, a subset `T` of it and a real `W` of either sign,
`∑_{x, y ∈ T} W_x W_y J(u, v, x, y) ≥ 0`. -/
theorem sum_mul_J4_nonneg (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ} (hK : ∀ e, 0 ≤ K e)
    {Λ T : Finset Site} {u v : Site} (hu : u ∈ Λ) (hv : v ∈ Λ) (hT : T ⊆ Λ) (W : Site → ℝ) :
    0 ≤ ∑ x ∈ T, ∑ y ∈ T, W x * W y * J4 K Λ u v x y := by
  obtain ⟨W', hW'⟩ : ∃ W' : Site → ℝ, W' = fun x => if x ∈ T then W x else 0 := ⟨_, rfl⟩
  have h1 : ∀ x ∈ T, W' x = W x := fun x hx => by
    rw [hW']
    exact ite_eq_left hx
  have h0 : ∀ x, x ∉ T → W' x = 0 := fun x hx => by
    rw [hW']
    exact ite_eq_right hx
  have hmain := sum_mul_J4_nonneg_of_cov K hu hv W' fun g => hD K hK Λ g u v hu hv
  have e : ∑ x ∈ T, ∑ y ∈ T, W x * W y * J4 K Λ u v x y =
      ∑ x ∈ Λ, ∑ y ∈ Λ, W' x * W' y * J4 K Λ u v x y := by
    calc ∑ x ∈ T, ∑ y ∈ T, W x * W y * J4 K Λ u v x y
        = ∑ x ∈ T, ∑ y ∈ T, W' x * W' y * J4 K Λ u v x y :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
            rw [h1 x hx, h1 y hy]
      _ = ∑ x ∈ T, ∑ y ∈ Λ, W' x * W' y * J4 K Λ u v x y :=
          Finset.sum_congr rfl fun x _ => Finset.sum_subset hT fun y _ hy => by
            rw [h0 y hy, mul_zero, zero_mul]
      _ = _ := Finset.sum_subset hT fun x _ hx => Finset.sum_eq_zero fun y _ => by
            rw [h0 x hx, zero_mul, zero_mul]
  rw [e]
  exact hmain

end HigherVoa.Ising
