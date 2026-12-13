module

public import HigherVoa.Ising.Bulk
public import HigherVoa.Ising.SpinSums

/-!
# The pointwise bound on the record radii

This file proves the pointwise bound (3) in Section 5 on the radii satisfying
the record condition (19).

The two-site inequality (13) is applied with the four sites as arguments,
the diagonal weight `b(u, v) = 1_{u = v}` and `U` a cube of radius `R/2`
whose distance from the four sites is between `R` and a fixed multiple of
`R`. On the left `J(x₂, u, x₃, u) = G(x₂, u) G(x₃, u)` and the four rows are
at least the floor. On the right the diagram is at most
`4 M⁴ ∑_{u,w ∈ U} G(u, w)²` with `M` the upper bound on the rows, and the sum
of squares over the cube of radius `R` is at most `648 X_R² / R³`.

The manuscript takes a cube of radius `R` and controls the shells up to
`2R` with the sliding bound. With radius `R/2` the differences of two sites
of `U` stay in the cube of radius `R`, and the sliding bound is not needed.

## Main statements

* `Ising.transport_diag`: (13) with the diagonal weight.
* `Ising.J_lower_of_rows`: the lower bound on `J` from bounds on four rows.
* `Ising.pointwise_record`, `Ising.pointwiseOn_record`: the bound (3) on the
  record radii, from the spatial comparison and the regularity of the pair
  function along an axis.
* `Ising.pointwiseBound_iff`: (3) is the conjunction of its two cases.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### The two-site inequality with the diagonal weight -/

section General

variable {V : Type*} [DecidableEq V]

theorem fourInf_swap_last (K : Sym2 V → ℝ) (x y z w : V) :
    fourInf K x y z w = fourInf K x y w z := by
  rw [fourInf, fourInf, symmDiff_right_comm]

theorem J4Inf_swap_last (K : Sym2 V → ℝ) (x y z w : V) : J4Inf K x y z w = J4Inf K x y w z := by
  unfold J4Inf
  rw [fourInf_swap_last K x y z w, pairInf_comm K z w]
  ring

/-- `J(a, z, b, z) = G(a, z) G(b, z)` in the free state. -/
theorem J4Inf_repeat_last {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (a z b : V) :
    J4Inf K a z b z = pairInf K a z * pairInf K b z := by
  rw [J4Inf_swap_last, J4Inf_repeat hK, pairInf_comm K z b]

/-- The diagram of (13) for the diagonal weight is a double sum. -/
theorem diagram_diag (U : Finset V) (G : V → V → ℝ) (a₁ a₂ a₃ a₄ : V → ℝ) :
    diagram U (fun u v => if u = v then 1 else 0) G a₁ a₂ a₃ a₄ =
      ∑ u ∈ U, ∑ w ∈ U, visitBound G a₁ a₂ u w * visitBound G a₃ a₄ u w := by
  unfold diagram
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
  have h1 : ∀ v ∈ U, (∑ z ∈ U, (if u = v then (1 : ℝ) else 0) * (if w = z then 1 else 0) *
      (visitBound G a₁ a₂ u w * visitBound G a₃ a₄ v z)) =
      (if u = v then 1 else 0) * (visitBound G a₁ a₂ u w * visitBound G a₃ a₄ v w) := by
    intro v _
    rw [Finset.sum_eq_single w]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · intro h
      exact absurd hw h
  rw [Finset.sum_congr rfl h1, Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · intro h
    exact absurd hu h

/-- The two-site inequality (13) in the free state for four sites and the
diagonal weight `b(u, v) = 1_{u = v}` on a finite set `U`. -/
theorem transport_diag {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (y₁ y₂ y₃ y₄ : V) (U : Finset V) :
    (∑ u ∈ U, pairInf K y₁ u * pairInf K y₄ u * (pairInf K y₂ u * pairInf K y₃ u)) ^ 2 ≤
      J4Inf K y₁ y₂ y₃ y₄ *
        ((∑ u ∈ U, ∑ w ∈ U, visitBound (pairInf K) (pairInf K y₁) (pairInf K y₂) u w *
            visitBound (pairInf K) (pairInf K y₃) (pairInf K y₄) u w) +
          ∑ u ∈ U, ∑ w ∈ U, visitBound (pairInf K) (pairInf K y₁) (pairInf K y₃) u w *
            visitBound (pairInf K) (pairInf K y₂) (pairInf K y₄) u w) := by
  have h := transport_sites_inf hK y₁ y₂ y₃ y₄ U (b := fun u v => if u = v then 1 else 0)
    (fun u v => by split_ifs <;> norm_num)
  rw [diagram_diag, diagram_diag] at h
  have hL : (∑ u ∈ U, ∑ v ∈ U, (if u = v then (1 : ℝ) else 0) *
      (pairInf K y₁ u * pairInf K y₄ v * J4Inf K y₂ u y₃ v)) =
      ∑ u ∈ U, pairInf K y₁ u * pairInf K y₄ u * (pairInf K y₂ u * pairInf K y₃ u) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_eq_single u]
    · rw [J4Inf_repeat_last hK]
      simp
    · intro v _ hv
      simp [Ne.symm hv]
    · intro h'
      exact absurd hu h'
  rw [← hL]
  exact h

end General

/-! ### A lower bound on `J` from bounds on four rows -/

/-- The squares of the pair function from a site of the cube of radius `h`
to the cube sum to at most the sum over the cube of radius `2h` at the
origin. -/
theorem sum_sq_row_le {β : ℝ} (h : ℕ) {u : Site} (hu : u ∈ box h) :
    ∑ w ∈ box h, G β u w ^ 2 ≤ sqSum β (2 * h) := by
  have e : ∑ w ∈ box h, G β u w ^ 2 = ∑ y ∈ (box h).image (fun w => w - u), G β 0 y ^ 2 := by
    rw [Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
    exact Finset.sum_congr rfl fun w _ => by rw [G_eq_zero_sub]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => sq_nonneg _
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_box] at hu hw ⊢
  intro i
  have h1 := hu i
  have h2 := hw i
  rw [Pi.sub_apply]
  rw [abs_le] at h1 h2 ⊢
  refine ⟨by omega, by omega⟩

/-- If the four rows `G(y_a, ·)` lie between `cg` and `M` on the cube of
radius `h`, and the squares of the pair function over the cube of radius
`2h` sum to at most `S`, then `|Λ_h| cg⁸ ≤ 8 M⁴ S · J(y₁, y₂, y₃, y₄)`. -/
theorem J_lower_of_rows {β : ℝ} (hβ : 0 ≤ β) {h : ℕ} {y : Fin 4 → Site} {cg M S : ℝ}
    (hcg : 0 ≤ cg) (hlow : ∀ a, ∀ u ∈ box h, cg ≤ G β (y a) u)
    (hup : ∀ a, ∀ u ∈ box h, G β (y a) u ≤ M) (hS : sqSum β (2 * h) ≤ S) :
    ((box h).card : ℝ) * (cg ^ 4) ^ 2 ≤ J β (y 0) (y 1) (y 2) (y 3) * (8 * M ^ 4 * S) := by
  have hGn : ∀ u w, 0 ≤ G β u w := G_nonneg hβ
  have hM : 0 ≤ M :=
    (hcg.trans (hlow 0 0 (zero_mem_box h))).trans (hup 0 0 (zero_mem_box h))
  have hN : (0 : ℝ) < (box h).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_box h⟩
  have ht := transport_diag (nnCoupling_nonneg hβ) (y 0) (y 1) (y 2) (y 3) (box h)
  change (∑ u ∈ box h, G β (y 0) u * G β (y 3) u * (G β (y 1) u * G β (y 2) u)) ^ 2 ≤
      J β (y 0) (y 1) (y 2) (y 3) *
        ((∑ u ∈ box h, ∑ w ∈ box h, visitBound (G β) (G β (y 0)) (G β (y 1)) u w *
            visitBound (G β) (G β (y 2)) (G β (y 3)) u w) +
          ∑ u ∈ box h, ∑ w ∈ box h, visitBound (G β) (G β (y 0)) (G β (y 2)) u w *
            visitBound (G β) (G β (y 1)) (G β (y 3)) u w) at ht
  have hleft : ((box h).card : ℝ) * cg ^ 4 ≤
      ∑ u ∈ box h, G β (y 0) u * G β (y 3) u * (G β (y 1) u * G β (y 2) u) := by
    have h' := Finset.card_nsmul_le_sum (box h)
      (fun u => G β (y 0) u * G β (y 3) u * (G β (y 1) u * G β (y 2) u)) (cg ^ 4)
      fun u hu => by
        have h0 := hlow 0 u hu
        have h1 := hlow 1 u hu
        have h2 := hlow 2 u hu
        have h3 := hlow 3 u hu
        calc cg ^ 4 = cg * cg * (cg * cg) := by ring
          _ ≤ G β (y 0) u * G β (y 3) u * (G β (y 1) u * G β (y 2) u) :=
              mul_le_mul (mul_le_mul h0 h3 hcg (hcg.trans h0))
                (mul_le_mul h1 h2 hcg (hcg.trans h1)) (mul_nonneg hcg hcg)
                (mul_nonneg (hcg.trans h0) (hcg.trans h3))
    rw [nsmul_eq_mul] at h'
    exact h'
  have hvb : ∀ a b : Fin 4, ∀ u ∈ box h, ∀ w ∈ box h,
      visitBound (G β) (G β (y a)) (G β (y b)) u w ≤ G β u w * (2 * M ^ 2) := by
    intro a b u hu w hw
    unfold visitBound
    refine mul_le_mul_of_nonneg_left ?_ (hGn u w)
    have h1 := mul_le_mul (hup a u hu) (hup b w hw) (hGn _ _) hM
    have h2 := mul_le_mul (hup a w hw) (hup b u hu) (hGn _ _) hM
    nlinarith
  have hD : ∀ a b c e : Fin 4, ∑ u ∈ box h, ∑ w ∈ box h,
      visitBound (G β) (G β (y a)) (G β (y b)) u w *
        visitBound (G β) (G β (y c)) (G β (y e)) u w ≤
        4 * M ^ 4 * (((box h).card : ℝ) * S) := by
    intro a b c e
    calc ∑ u ∈ box h, ∑ w ∈ box h, visitBound (G β) (G β (y a)) (G β (y b)) u w *
          visitBound (G β) (G β (y c)) (G β (y e)) u w
        ≤ ∑ u ∈ box h, ∑ w ∈ box h, 4 * M ^ 4 * G β u w ^ 2 := by
          refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => ?_
          have h1 := hvb a b u hu w hw
          have h2 := hvb c e u hu w hw
          have h3 := mul_le_mul h1 h2
            (visitBound_nonneg hGn (hGn (y c)) (hGn (y e)) u w)
            (mul_nonneg (hGn u w) (by positivity))
          calc visitBound (G β) (G β (y a)) (G β (y b)) u w *
                visitBound (G β) (G β (y c)) (G β (y e)) u w
              ≤ G β u w * (2 * M ^ 2) * (G β u w * (2 * M ^ 2)) := h3
            _ = 4 * M ^ 4 * G β u w ^ 2 := by ring
      _ = 4 * M ^ 4 * ∑ u ∈ box h, ∑ w ∈ box h, G β u w ^ 2 := by
          simp only [Finset.mul_sum]
      _ ≤ 4 * M ^ 4 * (((box h).card : ℝ) * S) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ∑ u ∈ box h, ∑ w ∈ box h, G β u w ^ 2 ≤ ∑ _u ∈ box h, S :=
                Finset.sum_le_sum fun u hu => (sum_sq_row_le h hu).trans hS
            _ = ((box h).card : ℝ) * S := by rw [Finset.sum_const, nsmul_eq_mul]
  have hJ := J_nonneg hβ (y 0) (y 1) (y 2) (y 3)
  have hsq : (((box h).card : ℝ) * cg ^ 4) ^ 2 ≤
      J β (y 0) (y 1) (y 2) (y 3) * (2 * (4 * M ^ 4 * (((box h).card : ℝ) * S))) :=
    calc (((box h).card : ℝ) * cg ^ 4) ^ 2
        ≤ (∑ u ∈ box h, G β (y 0) u * G β (y 3) u * (G β (y 1) u * G β (y 2) u)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hN.le (pow_nonneg hcg 4)) hleft 2
      _ ≤ _ := ht
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hD 0 1 2 3, hD 0 2 1 3]) hJ
  refine le_of_mul_le_mul_left ?_ hN
  calc ((box h).card : ℝ) * (((box h).card : ℝ) * (cg ^ 4) ^ 2)
      = (((box h).card : ℝ) * cg ^ 4) ^ 2 := by ring
    _ ≤ J β (y 0) (y 1) (y 2) (y 3) * (2 * (4 * M ^ 4 * (((box h).card : ℝ) * S))) := hsq
    _ = ((box h).card : ℝ) * (J β (y 0) (y 1) (y 2) (y 3) * (8 * M ^ 4 * S)) := by ring

/-! ### The position of the cube -/

/-- A site `u + z + t e₁` with `|u_i| ≤ 2d`, `|z_i| ≤ 4m` and `t = 4m + 8d` has
maximum norm at least `4d` and `ℓ¹` norm at most `16m + 14d`. -/
theorem geom_bounds {d m t : ℕ} (ht : t = 4 * m + 8 * d) {u z : Site}
    (hu : ∀ i, (u i).natAbs ≤ 2 * d) (hz : ∀ i, (z i).natAbs ≤ 4 * m) :
    4 * d ≤ nrm (u + z + axis t) ∧ norm1 (u + z + axis t) ≤ 16 * m + 14 * d := by
  constructor
  · refine le_trans ?_ (le_nrm _ 0)
    have h1 := hu 0
    have h2 := hz 0
    simp only [Pi.add_apply, axis_apply_zero]
    omega
  · unfold norm1
    rw [Fin.sum_univ_three]
    have h0 := hu 0
    have h0' := hz 0
    have h1 := hu 1
    have h1' := hz 1
    have h2 := hu 2
    have h2' := hz 2
    simp only [Pi.add_apply, axis_apply_zero, axis_apply_one, axis_apply_two]
    omega

/-! ### The pointwise bound -/

/-- The pointwise bound (3) on the radii `2^j` that satisfy `p`. -/
def PointwiseOn (β : ℝ) (p : ℕ → Prop) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧ ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → p j →
    ∀ x : Fin 4 → Site, (∀ a b i, |((x a i - x b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j) →
      c * (X β (2 ^ j) / ((2 : ℝ) ^ j) ^ 3) ^ 2 ≤ J β (x 0) (x 1) (x 2) (x 3)

/-- The pointwise bound (3) holds on the set of radii exactly when it holds
on the radii that satisfy (19) and on those that satisfy (20). -/
theorem pointwiseBound_iff (β : ℝ) :
    PointwiseBound β ↔ PointwiseOn β (IsRecord β) ∧ PointwiseOn β (IsScale β) := by
  constructor
  · intro h
    refine ⟨fun κ hκ => ?_, fun κ hκ => ?_⟩
    · obtain ⟨c, hc, j₀, hj⟩ := h κ hκ
      exact ⟨c, hc, j₀, fun j hj₀ hp => hj j hj₀ (Or.inl hp)⟩
    · obtain ⟨c, hc, j₀, hj⟩ := h κ hκ
      exact ⟨c, hc, j₀, fun j hj₀ hp => hj j hj₀ (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ κ hκ
    obtain ⟨c₁, hc₁, j₁, hj₁⟩ := h1 κ hκ
    obtain ⟨c₂, hc₂, j₂, hj₂⟩ := h2 κ hκ
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max j₁ j₂, fun j hj hp x hx => ?_⟩
    have hq : 0 ≤ (X β (2 ^ j) / ((2 : ℝ) ^ j) ^ 3) ^ 2 := sq_nonneg _
    rcases hp with hp | hp
    · exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hq).trans
        (hj₁ j ((le_max_left j₁ j₂).trans hj) hp x hx)
    · exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hq).trans
        (hj₂ j ((le_max_right j₁ j₂).trans hj) hp x hx)

/-- **The pointwise bound (3) on the record radii**, with its constant. For
`κ ≤ k₀` and `k = 16 k₀ + 12`, at every radius `R = 2^j`, `j ≥ 2`, that
satisfies (19), four sites of diameter at most `κ R` have
`J ≥ c (X_R / R³)²` with `c = c_k⁸ / (8 · 27⁴ · 648)` and
`c_k = (2/81)^{k+1} / 1728^k`. -/
theorem pointwise_record {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {κ : ℝ} {k₀ : ℕ} (hk₀ : κ ≤ k₀) {j : ℕ} (hj : 2 ≤ j) (hrec : IsRecord β j)
    (x : Fin 4 → Site) (hx : ∀ a b i, |((x a i - x b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j) :
    ((2 / 81) ^ (16 * k₀ + 12 + 1) / 1728 ^ (16 * k₀ + 12)) ^ 8 / (8 * 27 ^ 4 * 648) *
        (X β (2 ^ j) / ((2 : ℝ) ^ j) ^ 3) ^ 2 ≤ J β (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 16 * k₀ + 12 := ⟨_, rfl⟩
  rw [← hk]
  obtain ⟨cfl, hcfl⟩ : ∃ c : ℝ, c = (2 / 81) ^ (k + 1) / 1728 ^ k := ⟨_, rfl⟩
  rw [← hcfl]
  have hcfl0 : 0 < cfl := by
    rw [hcfl]
    positivity
  have h8 : (0 : ℝ) < 8 ^ j := by positivity
  have e8 : ((2 : ℝ) ^ j) ^ 3 = 8 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [e8]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = X β (2 ^ j) / 8 ^ j := ⟨_, rfl⟩
  rw [← hg]
  have hgpos : 0 < g := by
    rw [hg]
    exact div_pos (X_pos hβ _) h8
  have hXg : X β (2 ^ j) = g * 8 ^ j := by rw [hg, div_mul_cancel₀ _ h8.ne']
  -- the scales `d = R/4`, `h = R/2`
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2 ^ (j - 2) := ⟨_, rfl⟩
  have hR : 2 ^ j = 4 * d := by
    have e : j = (j - 2) + 2 := by omega
    rw [hd]
    conv_lhs => rw [e, pow_add]
    ring
  have hh : 2 ^ (j - 1) = 2 * d := by
    have e : j - 1 = (j - 2) + 1 := by omega
    rw [hd, e, pow_succ']
  -- the position of the cube and the shifted sites
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = k₀ * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 4 * m + 8 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → Site, ∀ a, y a = x a - (x 0 + axis t) :=
    ⟨fun a => x a - (x 0 + axis t), fun _ => rfl⟩
  have hJ : J β (x 0) (x 1) (x 2) (x 3) = J β (y 0) (y 1) (y 2) (y 3) := by
    have h := J_add_right β (y 0) (y 1) (y 2) (y 3) (x 0 + axis t)
    simp only [hy, sub_add_cancel] at h
    rw [h]
    simp only [hy]
  have hz : ∀ a i, (x 0 i - x a i).natAbs ≤ 4 * m := by
    intro a i
    have h1 := hx 0 a i
    have h2 : κ * (2 : ℝ) ^ j ≤ k₀ * (2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right hk₀ (by positivity)
    have h3 : (((x 0 i - x a i).natAbs : ℕ) : ℝ) = |((x 0 i - x a i : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h4 : (((x 0 i - x a i).natAbs : ℕ) : ℝ) ≤ ((k₀ * 2 ^ j : ℕ) : ℝ) := by
      have e : ((k₀ * 2 ^ j : ℕ) : ℝ) = (k₀ : ℝ) * (2 : ℝ) ^ j := by norm_cast
      rw [h3, e]
      exact h1.trans h2
    have h5 : (x 0 i - x a i).natAbs ≤ k₀ * 2 ^ j := by exact_mod_cast h4
    have h6 : k₀ * 2 ^ j = 4 * m := by
      rw [hR, hm]
      ring
    omega
  have hgeo : ∀ a, ∀ u ∈ box (2 ^ (j - 1)),
      2 ^ j ≤ nrm (u - y a) ∧ norm1 (u - y a) ≤ (k + 2) * 2 ^ (j - 2) := by
    intro a u hu
    rw [mem_box_iff_nrm, nrm_le, hh] at hu
    have hv : u - y a = u + (x 0 - x a) + axis t := by
      rw [hy]
      abel
    have hb := geom_bounds ht (u := u) (z := x 0 - x a) hu fun i => by
      rw [Pi.sub_apply]
      exact hz a i
    rw [hv, hR, ← hd]
    have e : (k + 2) * d = 16 * m + 14 * d := by
      rw [hk, hm]
      ring
    rw [e]
    exact hb
  have hrow_low : ∀ a, ∀ u ∈ box (2 ^ (j - 1)), cfl * g ≤ G β (y a) u := by
    intro a u hu
    have h := floor_record hβ hS hA hj hrec k (hgeo a u hu).2
    rw [← hcfl, ← hg] at h
    rw [G_eq_zero_sub]
    exact h.trans (hS (u - y a)).1
  have hrow_up : ∀ a, ∀ u ∈ box (2 ^ (j - 1)), G β (y a) u ≤ 27 * g := by
    intro a u hu
    rw [G_eq_zero_sub]
    refine (G_le_ax hS hA (hgeo a u hu).1).trans ?_
    have h := ax_two_pow_le hβ hS hA j
    rw [hXg] at h
    have h' : ax β (2 ^ j) * 8 ^ j ≤ 27 * g * 8 ^ j := by linarith
    exact le_of_mul_le_mul_right h' h8
  have e2 : 2 * 2 ^ (j - 1) = 2 ^ j := by
    rw [hh, hR]
    ring
  have hsq : sqSum β (2 * 2 ^ (j - 1)) ≤ 648 * g ^ 2 * 8 ^ j := by
    rw [e2]
    have h := sqSum_record hβ hS hA hrec
    rw [hXg] at h
    refine le_of_mul_le_mul_right ?_ h8
    calc sqSum β (2 ^ j) * 8 ^ j ≤ 648 * (g * 8 ^ j) ^ 2 := h
      _ = 648 * g ^ 2 * 8 ^ j * 8 ^ j := by ring
  have hNge : (8 : ℝ) ^ j ≤ ((box (2 ^ (j - 1))).card : ℝ) := by
    rw [card_box, e2, ← e8]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hmain := J_lower_of_rows hβ (y := y) (cg := cfl * g) (M := 27 * g)
    (S := 648 * g ^ 2 * 8 ^ j) (by positivity) hrow_low hrow_up hsq
  rw [hJ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hpos : (0 : ℝ) < 8 ^ j * g ^ 6 := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc cfl ^ 8 * g ^ 2 * (8 ^ j * g ^ 6) = 8 ^ j * ((cfl * g) ^ 4) ^ 2 := by ring
    _ ≤ ((box (2 ^ (j - 1))).card : ℝ) * ((cfl * g) ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_right hNge (by positivity)
    _ ≤ J β (y 0) (y 1) (y 2) (y 3) * (8 * (27 * g) ^ 4 * (648 * g ^ 2 * 8 ^ j)) := hmain
    _ = J β (y 0) (y 1) (y 2) (y 3) * (8 * 27 ^ 4 * 648) * (8 ^ j * g ^ 6) := by ring

/-- **The record case of the pointwise bound (3)**: at a coupling where the
spatial comparison holds and the pair function along an axis is
nonincreasing and log convex, the bound (3) holds on the radii that satisfy
(19). -/
theorem pointwiseOn_record {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) : PointwiseOn β (IsRecord β) := by
  intro κ _
  refine ⟨((2 / 81) ^ (16 * ⌈κ⌉₊ + 12 + 1) / 1728 ^ (16 * ⌈κ⌉₊ + 12)) ^ 8 / (8 * 27 ^ 4 * 648),
    by positivity, 2, fun j hj hrec x hx => ?_⟩
  exact pointwise_record hβ hS hA (Nat.le_ceil κ) hj hrec x hx

end HigherVoa.Ising
