module

public import HigherVoa.Ising.Inputs
public import HigherVoa.Ising.LogConvex

/-!
# Bulk estimates on the record radii

The record case of Section 5 uses the last bound of (16), the sum of squared
pair correlations over a cube at a radius satisfying (19), and the lower bound
(17) at that radius.

The hypotheses are the spatial comparison `Ising.SpatialComparison` and the
statement `Ising.AxialRegular` that the pair function along an axis is
nonincreasing and log convex. The second is derived from the transfer
moments in `HigherVoa.Ising.Axial`. The sliding bound is not used.

Write `a_n = G(0, n e₁)`, `R = 2^j` and `g = X_R / R³`.

## Main statements

* `Ising.ax_mul_cube_le`: `a_n n³ ≤ 27 X_n`.
* `Ising.sqSum_le_add`: `∑_{Λ_t} G² ≤ ∑_{Λ_s} G² + a_s X_t` for `s ≤ t`.
* `Ising.sqSum_record`: on a record radius, `∑_{Λ_R} G² ≤ 648 X_R² / R³`.
* `Ising.floor_record`: on a record radius, `a_n ≥ c_k g` for
  `n ≤ (k + 2) R / 4`, with `c_k = (2/81)^{k+1} / 1728^k`.
-/

@[expose] public section

noncomputable section

open Finset

namespace HigherVoa.Ising

/-! ### The pair function along an axis -/

/-- The pair function along the first axis: `a_n = G(0, n e₁)`. -/
def ax (β : ℝ) (n : ℕ) : ℝ := G β 0 (axis n)

/-- The pair function along the first axis is nonincreasing and log
convex. -/
def AxialRegular (β : ℝ) : Prop :=
  (∀ n, ax β (n + 1) ≤ ax β n) ∧ ∀ n, ax β (n + 1) ^ 2 ≤ ax β n * ax β (n + 2)

theorem ax_zero (β : ℝ) : ax β 0 = 1 := by
  rw [ax, axis_zero, G_self]

theorem ax_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ ax β n := G_nonneg hβ _ _

theorem AxialRegular.antitone {β : ℝ} (h : AxialRegular β) : Antitone (ax β) :=
  antitone_nat_of_succ_le h.1

/-! ### Cubes -/

theorem box_subset {s t : ℕ} (h : s ≤ t) : box s ⊆ box t := fun x hx => by
  rw [mem_box_iff_nrm] at hx ⊢
  omega

theorem card_box (s : ℕ) : (box s).card = (2 * s + 1) ^ 3 := by
  unfold box
  rw [Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem norm1_le_of_mem_box {s : ℕ} {x : Site} (hx : x ∈ box s) : norm1 x ≤ 3 * s := by
  rw [mem_box_iff_nrm, nrm_le] at hx
  unfold norm1
  rw [Fin.sum_univ_three]
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  omega

theorem le_nrm_of_notMem_box {s : ℕ} {x : Site} (hx : x ∉ box s) : s ≤ nrm x := by
  rw [mem_box_iff_nrm] at hx
  omega

/-! ### The last bound of (16) -/

/-- `a_n n³ ≤ 27 X_n`: the last spatial bound of (16), from the lower
comparison summed over the cube of radius `⌊n/3⌋`. -/
theorem ax_mul_cube_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    (n : ℕ) : ax β n * (n : ℝ) ^ 3 ≤ 27 * X β n := by
  obtain ⟨m, hm⟩ : ∃ m, m = n / 3 := ⟨_, rfl⟩
  have hterm : ∀ x ∈ box m, ax β n ≤ G β 0 x := fun x hx =>
    (hA.antitone (by have := norm1_le_of_mem_box hx; omega)).trans (hS x).1
  have hsum : ((box m).card : ℝ) * ax β n ≤ X β m := by
    have h := Finset.card_nsmul_le_sum (box m) (fun x => G β 0 x) (ax β n) hterm
    rw [nsmul_eq_mul] at h
    exact h
  have hcard : (n : ℝ) ^ 3 ≤ 27 * ((box m).card : ℝ) := by
    rw [card_box]
    have h1 : (n : ℝ) ≤ 3 * (2 * (m : ℝ) + 1) := by
      have h : n ≤ 3 * (2 * m + 1) := by omega
      exact_mod_cast h
    calc (n : ℝ) ^ 3 ≤ (3 * (2 * (m : ℝ) + 1)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 3
      _ = 27 * (((2 * m + 1) ^ 3 : ℕ) : ℝ) := by
          push_cast
          ring
  have hX : X β m ≤ X β n := X_mono hβ (by omega)
  calc ax β n * (n : ℝ) ^ 3 ≤ ax β n * (27 * ((box m).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard (ax_nonneg hβ n)
    _ = 27 * (((box m).card : ℝ) * ax β n) := by ring
    _ ≤ 27 * X β n := by linarith

/-- The same bound at a power of two: `a_{2^m} 8^m ≤ 27 X_{2^m}`. -/
theorem ax_two_pow_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    (m : ℕ) : ax β (2 ^ m) * 8 ^ m ≤ 27 * X β (2 ^ m) := by
  have h := ax_mul_cube_le hβ hS hA (2 ^ m)
  have e : (((2 ^ m : ℕ) : ℝ)) ^ 3 = 8 ^ m := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e] at h
  exact h

/-! ### Shells -/

/-- The sum of the squares of the pair function over the cube of radius
`s`. -/
def sqSum (β : ℝ) (s : ℕ) : ℝ := ∑ x ∈ box s, G β 0 x ^ 2

theorem sqSum_le_X {β : ℝ} (hβ : 0 ≤ β) (s : ℕ) : sqSum β s ≤ X β s :=
  Finset.sum_le_sum fun x _ => by
    have h0 := G_nonneg hβ 0 x
    have h1 := G_le_one β 0 x
    nlinarith

/-- Outside the cube of radius `s` the pair function is at most `a_s`. -/
theorem G_le_ax {β : ℝ} (hS : SpatialComparison β) (hA : AxialRegular β) {s : ℕ} {x : Site}
    (hx : s ≤ nrm x) : G β 0 x ≤ ax β s :=
  (hS x).2.trans (hA.antitone hx)

/-- The shell between two cubes costs at most `a_s X_t` in the sum of
squares. -/
theorem sqSum_le_add {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {s t : ℕ} (hst : s ≤ t) : sqSum β t ≤ sqSum β s + ax β s * X β t := by
  have hsplit : sqSum β t = ∑ x ∈ box t \ box s, G β 0 x ^ 2 + sqSum β s :=
    (Finset.sum_sdiff (box_subset hst)).symm
  have hshell : ∑ x ∈ box t \ box s, G β 0 x ^ 2 ≤ ax β s * X β t := by
    calc ∑ x ∈ box t \ box s, G β 0 x ^ 2 ≤ ∑ x ∈ box t \ box s, ax β s * G β 0 x := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (G_le_ax hS hA (le_nrm_of_notMem_box (Finset.mem_sdiff.mp hx).2)) (G_nonneg hβ 0 x)
      _ = ax β s * ∑ x ∈ box t \ box s, G β 0 x := (Finset.mul_sum _ _ _).symm
      _ ≤ ax β s * X β t :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              fun x _ _ => G_nonneg hβ 0 x) (ax_nonneg hβ s)
  linarith

/-- The pair mass of the shell between two cubes is at most its number of
sites times `a_s`. -/
theorem X_le_add {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {s t : ℕ} (hst : s ≤ t) :
    X β t ≤ X β s + (((2 * t + 1) ^ 3 : ℕ) : ℝ) * ax β s := by
  have hsplit : X β t = ∑ x ∈ box t \ box s, G β 0 x + X β s :=
    (Finset.sum_sdiff (box_subset hst)).symm
  have hshell : ∑ x ∈ box t \ box s, G β 0 x ≤ (((2 * t + 1) ^ 3 : ℕ) : ℝ) * ax β s := by
    calc ∑ x ∈ box t \ box s, G β 0 x ≤ ∑ _x ∈ box t \ box s, ax β s :=
          Finset.sum_le_sum fun x hx =>
            G_le_ax hS hA (le_nrm_of_notMem_box (Finset.mem_sdiff.mp hx).2)
      _ = ((box t \ box s).card : ℝ) * ax β s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * t + 1) ^ 3 : ℕ) : ℝ) * ax β s := by
          refine mul_le_mul_of_nonneg_right ?_ (ax_nonneg hβ s)
          rw [← card_box]
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  linarith

/-! ### The sum of squares on a record radius -/

/-- The induction behind the geometric series of the record case: if
`u_i P^{j-i} ≤ u_j` for `i ≤ j` with `P ≥ 3`, and the sums `T` grow by at most
`α_m u_{m+1}` with `α_m 8^m ≤ 27 u_m`, then `T_m 8^m P^{2(j-m)} ≤ 648 u_j²`. -/
theorem record_sum {P : ℝ} (hP : 3 ≤ P) {u T α : ℕ → ℝ} {j : ℕ} (hu : ∀ i, 0 ≤ u i)
    (hrec : ∀ i ≤ j, u i * P ^ (j - i) ≤ u j) (hT0 : T 0 ≤ u 0 ^ 2)
    (hα : ∀ m, α m * 8 ^ m ≤ 27 * u m)
    (hT : ∀ m < j, T (m + 1) ≤ T m + α m * u (m + 1)) :
    ∀ m ≤ j, T m * 8 ^ m * P ^ (2 * (j - m)) ≤ 648 * u j ^ 2 := by
  have hP0 : 0 < P := by linarith
  intro m
  induction m with
  | zero =>
    intro _
    have h1 := hrec 0 (Nat.zero_le j)
    rw [Nat.sub_zero] at h1 ⊢
    have h2 : (u 0 * P ^ j) ^ 2 ≤ u j ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (hu 0) (pow_nonneg hP0.le j)) h1 2
    have h3 : T 0 * P ^ (2 * j) ≤ u 0 ^ 2 * P ^ (2 * j) :=
      mul_le_mul_of_nonneg_right hT0 (pow_nonneg hP0.le _)
    have h4 : u 0 ^ 2 * P ^ (2 * j) = (u 0 * P ^ j) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j 2]
    have h5 : 0 ≤ u j ^ 2 := sq_nonneg _
    rw [pow_zero, mul_one]
    linarith
  | succ m ih =>
    intro hm
    obtain ⟨e, he⟩ : ∃ e, j = m + 1 + e := Nat.exists_eq_add_of_le hm
    have e1 : j - m = e + 1 := by omega
    have e2 : j - (m + 1) = e := by omega
    have ih' := ih (by omega)
    have h1 := hrec m (by omega)
    have h2 := hrec (m + 1) hm
    have h3 := hT m (by omega)
    rw [e1] at ih' h1
    rw [e2] at h2 ⊢
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = P ^ e := ⟨_, rfl⟩
    have hQ0 : 0 ≤ Q := by rw [hQ]; exact pow_nonneg hP0.le e
    have hpow1 : P ^ (2 * (e + 1)) = Q ^ 2 * P ^ 2 := by rw [hQ]; ring
    have hpow2 : P ^ (e + 1) = Q * P := by rw [hQ]; ring
    have hpow3 : P ^ (2 * e) = Q ^ 2 := by rw [hQ]; ring
    rw [hpow1] at ih'
    rw [hpow2] at h1
    rw [← hQ] at h2
    rw [hpow3]
    have s1 : T (m + 1) * 8 ^ (m + 1) ≤ 8 * (T m * 8 ^ m) + 216 * (u m * u (m + 1)) := by
      have a1 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 8 ^ (m + 1))
      have a2 := mul_le_mul_of_nonneg_right (hα m) (hu (m + 1))
      have a3 : (T m + α m * u (m + 1)) * 8 ^ (m + 1) =
          8 * (T m * 8 ^ m) + 8 * (α m * 8 ^ m * u (m + 1)) := by ring
      linarith
    have s2 : u m * (Q * P) * (u (m + 1) * Q) ≤ u j * u j :=
      mul_le_mul h1 h2 (mul_nonneg (hu _) hQ0) (hu j)
    have hU : 0 ≤ u j ^ 2 := sq_nonneg _
    have s3 : P ^ 2 * (T (m + 1) * 8 ^ (m + 1) * Q ^ 2) ≤ P ^ 2 * (648 * u j ^ 2) := by
      calc P ^ 2 * (T (m + 1) * 8 ^ (m + 1) * Q ^ 2)
          ≤ P ^ 2 * ((8 * (T m * 8 ^ m) + 216 * (u m * u (m + 1))) * Q ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s1 (sq_nonneg Q)) (sq_nonneg P)
        _ = 8 * (T m * 8 ^ m * (Q ^ 2 * P ^ 2)) +
              216 * P * (u m * (Q * P) * (u (m + 1) * Q)) := by ring
        _ ≤ 8 * (648 * u j ^ 2) + 216 * P * (u j * u j) := by
            have a4 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 216 * P)
            linarith
        _ ≤ P ^ 2 * (648 * u j ^ 2) := by
            nlinarith [mul_nonneg (sq_nonneg (P - 3)) hU, mul_nonneg (sub_nonneg.mpr hP) hU]
    exact le_of_mul_le_mul_left s3 (pow_pos hP0 2)

/-- `P = 2^{13/8}`, the ratio in the record condition (19). -/
def recP : ℝ := (2 : ℝ) ^ (13 / 8 : ℝ)

theorem three_le_recP : 3 ≤ recP := by
  have h8 : recP ^ 8 = 2 ^ 13 := by
    unfold recP
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (13 / 8 : ℝ)) 8,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have e : (13 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_natCast]
  have hpos : 0 ≤ recP := Real.rpow_nonneg (by norm_num) _
  by_contra hlt
  have h : recP ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ (not_le.mp hlt) hpos (by norm_num)
  rw [h8] at h
  norm_num at h

theorem recP_pos : 0 < recP := by linarith [three_le_recP]

theorem two_rpow_eq_recP_pow (i : ℕ) : (2 : ℝ) ^ ((13 / 8 : ℝ) * (i : ℝ)) = recP ^ i := by
  unfold recP
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

/-- The record condition (19) in the form `X_{2^i} P^{j-i} ≤ X_{2^j}`. -/
theorem IsRecord.mul_pow_le {β : ℝ} {j : ℕ} (h : IsRecord β j) {i : ℕ} (hi : i ≤ j) :
    X β (2 ^ i) * recP ^ (j - i) ≤ X β (2 ^ j) := by
  have h1 := h i hi
  rw [two_rpow_eq_recP_pow, two_rpow_eq_recP_pow,
    div_le_div_iff₀ (pow_pos recP_pos i) (pow_pos recP_pos j)] at h1
  have h2 : recP ^ j = recP ^ (j - i) * recP ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  rw [h2, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 (pow_pos recP_pos i)

theorem X_pos {β : ℝ} (hβ : 0 ≤ β) (s : ℕ) : 0 < X β s :=
  lt_of_lt_of_le one_pos (one_le_X hβ s)

/-- On a record radius `R = 2^j` the sum of the squares of the pair function
over the cube of radius `R` is at most `648 X_R² / R³`. This is the
geometric series of the record case, with ratio `P² / 8 > 1`. -/
theorem sqSum_record {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hrec : IsRecord β j) : sqSum β (2 ^ j) * 8 ^ j ≤ 648 * X β (2 ^ j) ^ 2 := by
  have hu : ∀ i, 0 ≤ X β (2 ^ i) := fun i => (X_pos hβ _).le
  have hT0 : sqSum β (2 ^ 0) ≤ X β (2 ^ 0) ^ 2 := by
    have h1 := sqSum_le_X hβ (2 ^ 0)
    have h2 := one_le_X hβ (2 ^ 0)
    nlinarith
  have hT : ∀ m < j,
      sqSum β (2 ^ (m + 1)) ≤ sqSum β (2 ^ m) + ax β (2 ^ m) * X β (2 ^ (m + 1)) :=
    fun m _ => sqSum_le_add hβ hS hA (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
  have h := record_sum three_le_recP (u := fun i => X β (2 ^ i))
    (T := fun m => sqSum β (2 ^ m)) (α := fun m => ax β (2 ^ m)) hu
    (fun i hi => hrec.mul_pow_le hi) hT0 (ax_two_pow_le hβ hS hA) hT j le_rfl
  simpa using h

/-! ### The floor on a record radius -/

/-- On a record radius `R = 2^j` with `j ≥ 1`: `a_{R/2} ≥ (2/81) X_R / R³`.
The shell between the cubes of radii `R/2` and `R` carries at least
`2 X_R / 3`. -/
theorem ax_half_record {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hj : 1 ≤ j) (hrec : IsRecord β j) :
    2 * X β (2 ^ j) ≤ 81 * 8 ^ j * ax β (2 ^ (j - 1)) := by
  have h1 := hrec.mul_pow_le (Nat.sub_le j 1)
  have e : j - (j - 1) = 1 := by omega
  rw [e, pow_one] at h1
  have h2 : 3 * X β (2 ^ (j - 1)) ≤ X β (2 ^ j) := by
    have h := mul_le_mul_of_nonneg_left three_le_recP (X_pos hβ (2 ^ (j - 1))).le
    linarith
  have h3 := X_le_add hβ hS hA (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.sub_le j 1))
  have h4 : (((2 * 2 ^ j + 1) ^ 3 : ℕ) : ℝ) ≤ 27 * 8 ^ j := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have e8 : (8 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e8]
    push_cast
    calc (2 * (2 : ℝ) ^ j + 1) ^ 3 ≤ (3 * 2 ^ j) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 27 * ((2 : ℝ) ^ j) ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right h4 (ax_nonneg hβ (2 ^ (j - 1)))
  linarith

/-- For `j ≥ 2`: `a_{R/4} ≤ 1728 X_R / R³` at `R = 2^j`. -/
theorem ax_quarter_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hj : 2 ≤ j) : ax β (2 ^ (j - 2)) * 8 ^ j ≤ 1728 * X β (2 ^ j) := by
  have h := ax_two_pow_le hβ hS hA (j - 2)
  have e : (8 : ℝ) ^ j = 8 ^ (j - 2) * 64 := by
    have h2 : (8 : ℝ) ^ j = 8 ^ (j - 2) * 8 ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hj]
    rw [h2]
    norm_num
  have hX := X_mono hβ (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.sub_le j 2))
  rw [e]
  linarith

/-- **The floor (17) on a record radius.** At `R = 2^j`, `j ≥ 2`, satisfying
(19): `a_n ≥ c_k X_R / R³` for every `n ≤ (k + 2) R / 4`, with
`c_k = (2/81)^{k+1} / 1728^k`. Up to `R/2` this is monotonicity. Beyond it,
log convexity continues the secant through the values at `R/4` and `R/2`. -/
theorem floor_record {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hj : 2 ≤ j) (hrec : IsRecord β j) (k : ℕ) {n : ℕ}
    (hn : n ≤ (k + 2) * 2 ^ (j - 2)) :
    (2 / 81) ^ (k + 1) / 1728 ^ k * (X β (2 ^ j) / 8 ^ j) ≤ ax β n := by
  have h8 : (0 : ℝ) < 8 ^ j := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = X β (2 ^ j) / 8 ^ j := ⟨_, rfl⟩
  rw [← hg]
  have hgpos : 0 < g := by
    rw [hg]
    exact div_pos (X_pos hβ _) h8
  have hXg : X β (2 ^ j) = g * 8 ^ j := by rw [hg, div_mul_cancel₀ _ h8.ne']
  have h2d : 2 * 2 ^ (j - 2) = 2 ^ (j - 1) := by
    have e : j - 1 = (j - 2) + 1 := by omega
    rw [e, pow_succ']
  have hL : 2 / 81 * g ≤ ax β (2 * 2 ^ (j - 2)) := by
    rw [h2d]
    have h := ax_half_record hβ hS hA (by omega) hrec
    rw [hXg] at h
    have h' : 2 * g * 8 ^ j ≤ 81 * ax β (2 ^ (j - 1)) * 8 ^ j := by linarith
    have h'' := le_of_mul_le_mul_right h' h8
    linarith
  have hU : ax β (2 ^ (j - 2)) ≤ 1728 * g := by
    have h := ax_quarter_le hβ hS hA hj
    rw [hXg] at h
    have h' : ax β (2 ^ (j - 2)) * 8 ^ j ≤ 1728 * g * 8 ^ j := by linarith
    exact le_of_mul_le_mul_right h' h8
  have hpos2d : 0 < ax β (2 * 2 ^ (j - 2)) := lt_of_lt_of_le (by positivity) hL
  have h1 : 0 < ax β 1 := by
    refine lt_of_lt_of_le hpos2d (hA.antitone ?_)
    have := Nat.one_le_two_pow (n := j - 2)
    omega
  have hpos : ∀ n, 0 < ax β n :=
    pos_of_logConvex (by rw [ax_zero]; exact one_pos) h1 hA.2
  have hlow := logConvex_lower hpos hA.2 (2 ^ (j - 2)) k (by positivity) hL hU
  have hmono : ax β ((k + 2) * 2 ^ (j - 2)) ≤ ax β n := hA.antitone hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hgpos k)
  calc (2 / 81) ^ (k + 1) * g * g ^ k = (2 / 81 * g) ^ (k + 1) := by ring
    _ ≤ ax β ((k + 2) * 2 ^ (j - 2)) * (1728 * g) ^ k := hlow
    _ ≤ ax β n * (1728 * g) ^ k := mul_le_mul_of_nonneg_right hmono (by positivity)
    _ = ax β n * 1728 ^ k * g ^ k := by ring

end HigherVoa.Ising
