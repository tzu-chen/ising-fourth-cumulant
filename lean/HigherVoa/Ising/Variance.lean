module

public import HigherVoa.Ising.LossBulk
public import HigherVoa.Ising.CubeCut

/-!
# Theorem 10.1 along a sequence of radii

Section 10 obtains the second variance comparison of Theorem 10.1 with a
uniform `o(1)` error.

`abs_penForm_sub_le_of_intact` (module `LossBulk`) bounds the difference of
the penalized forms across the cube cut, less the cut integral, by quantities
of the free state and numbers of sites. This file puts the units of the text
into that bound and takes the limit.

* Geometry of the cube cut. `mem_box_of_cut`: the ends of the varied bonds
  lie in the box. `cutCoupling_eq_of_intact`: around a site outside the shell
  of width `w` of the rectangle, the cube of radius `m < w` is intact in the
  cut couplings. `card_inter_cubeShell_le`: a set of sites of the cube of
  radius `H` has at most `6 (2 w + 1) (2 H + 1)²` sites in that shell; this is
  the count of the sites within `κ R` of the six faces in the proof of
  Proposition 8.5.

* `abs_penForm_sub_le_of_scale`: the inequality at one radius `R`, for the
  box `V = Λ_{L R}`, the penalty `t / X_R` and real parameters `κ`, `ρ`,
  `ρ₁`, `ρ₂`, `θ`. Its right side is `N X = R³ X_R` times a number `F` that
  depends on `R` only through the four ratios in its hypotheses:
  `t X_{⌊ρ₁ R⌋} ≤ X_R / 2`, `X_{⌊ρ₂ R⌋} ≤ x₂ X_R`, and the two block sums
  `J(Y, Y, Y, Y) ≤ δ (N X)²`.

* `TightAlong β R`: (tight) of Corollary 7.2 along a sequence of radii.
  `BlockSmallAlong β R`: the block sums of every fixed multiple of the radius
  are `o((N X)²)`. `blockSmallAlong_of_quartets` proves the second from the
  block bound (18) on a sequence of radii that satisfy (20) with four sites
  whose normalized fourth function tends to zero.
  `exists_blockSmallAlong_of_not_pointwiseOn`: such a sequence exists when
  the pointwise bound (3) fails on the radii that satisfy (20). This is the
  start of the argument by contradiction in Section 6. Both properties pass
  to subsequences (`TightAlong.comp`, `BlockSmallAlong.comp`).

* `eventually_abs_penForm_sub_le`: **Theorem 10.1.** Along a sequence of
  radii with (tight) and small block sums, for every `t ≥ 0` and `ε > 0`,
  for all large `n`, every finite region that contains the box, every set
  `S` of observed sites in the box of radius `(L - 2) R` and every test with
  `|f| ≤ 1` on the box,

    `|P_t¹(f, f) - P_t⁰(f, f) - ∫ f_a f_z e^{-t (|C ∩ S| + |C' ∩ S|) / X} dν| ≤ ε N X`.

* `eventually_penForm_le_add`: for `f ≥ 0`, `P_t⁰(f, f) ≤ P_t¹(f, f) + ε N X`,
  the statement that the left side of (inc) has nonnegative lower limit.

The order of the choices in the proof of the limit is that of the text:
first `ρ₁` from (tight), which bounds the rows of `P_t`; then `κ`; then `ρ`
depending on `κ`; then `ρ₂` from (tight); then `n`.

Not in this file: (tight) itself, which is Corollary 7.2. It is a hypothesis
of the two limit statements.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology

namespace HigherVoa.Ising

/-! ### Cubes and their translates -/

/-- A site whose coordinates are at most `s` in absolute value lies in the
cube of radius `s`. -/
theorem mem_box_of_abs_le {s : ℕ} {x : Site} (h : ∀ k, |(x k : ℝ)| ≤ (s : ℝ)) : x ∈ box s := by
  rw [mem_box]
  intro k
  have h1 := h k
  rw [← Int.cast_abs] at h1
  exact_mod_cast h1

theorem abs_le_of_mem_box {s : ℕ} {x : Site} (h : x ∈ box s) (k : Fin 3) :
    |(x k : ℝ)| ≤ (s : ℝ) := by
  have h1 := mem_box.mp h k
  rw [← Int.cast_abs]
  exact_mod_cast h1

/-- A site of the cube of radius `m` about `z` differs from `z` by at most
`m` in each coordinate. -/
theorem abs_sub_le_of_mem_map {m : ℕ} {z u : Site}
    (hu : u ∈ (box m).map (Equiv.addRight z).toEmbedding) (k : Fin 3) :
    |(u k : ℝ) - (z k : ℝ)| ≤ (m : ℝ) := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
  have h1 := abs_le_of_mem_box hx k
  have h2 : (((Equiv.addRight z).toEmbedding x) k : ℝ) - (z k : ℝ) = (x k : ℝ) := by
    show ((x k + z k : ℤ) : ℝ) - (z k : ℝ) = (x k : ℝ)
    push_cast
    ring
  rw [h2]
  exact h1

/-! ### The cube cut: the varied bonds, intact cubes, the sites near the cut -/

/-- **The varied bonds lie in the box.** A bond on which the
nearest-neighbour coupling and the coupling cut along a rectangle differ has
both ends in the cube of radius `H`, when the rectangle lies in the cube of
radius `H - 1`. -/
theorem mem_box_of_cut {β : ℝ} {lo hi : Fin 3 → ℝ} {H : ℕ}
    (hlo : ∀ k, -(H : ℝ) + 1 ≤ lo k) (hhi : ∀ k, hi k ≤ (H : ℝ) - 1) {u v : Site}
    (hne : nnCoupling β s(u, v) - cutCoupling (nnCoupling β) (cubeSites lo hi) s(u, v) ≠ 0) :
    u ∈ box H ∧ v ∈ box H := by
  rw [cutCoupling_mk] at hne
  by_cases hiff : (u ∈ cubeSites lo hi ↔ v ∈ cubeSites lo hi)
  · rw [ite_eq_left hiff, sub_self] at hne
    exact absurd rfl hne
  · rw [ite_eq_right hiff, sub_zero, nnCoupling_mk] at hne
    have hd : dist1 u v = 1 := by
      by_contra h
      exact hne (ite_eq_right h)
    have hk : ∀ k, -1 ≤ (u k : ℝ) - (v k : ℝ) ∧ (u k : ℝ) - (v k : ℝ) ≤ 1 := fun k =>
      abs_le.mp (abs_sub_le_one_of_dist1 hd k)
    have hmem : u ∈ cubeSites lo hi ∨ v ∈ cubeSites lo hi := by
      by_contra h
      rw [not_or] at h
      exact hiff ⟨fun hu => absurd hu h.1, fun hv => absurd hv h.2⟩
    rcases hmem with hu | hv
    · rw [mem_cubeSites] at hu
      exact ⟨mem_box_of_abs_le fun k =>
          abs_le.mpr ⟨by linarith [hlo k, (hu k).1], by linarith [hhi k, (hu k).2]⟩,
        mem_box_of_abs_le fun k =>
          abs_le.mpr ⟨by linarith [hlo k, (hu k).1, (hk k).2],
            by linarith [hhi k, (hu k).2, (hk k).1]⟩⟩
    · rw [mem_cubeSites] at hv
      exact ⟨mem_box_of_abs_le fun k =>
          abs_le.mpr ⟨by linarith [hlo k, (hv k).1, (hk k).1],
            by linarith [hhi k, (hv k).2, (hk k).2]⟩,
        mem_box_of_abs_le fun k =>
          abs_le.mpr ⟨by linarith [hlo k, (hv k).1], by linarith [hhi k, (hv k).2]⟩⟩

/-- A site within `m < w` of a site outside the shell of width `w` of a
rectangle is on the same side of the rectangle. -/
theorem mem_cubeSites_iff_of_notMem_cubeShell {lo hi : Fin 3 → ℝ} {w : ℝ} {z u : Site} {m : ℕ}
    (hm : (m : ℝ) < w) (hz : z ∉ cubeShell lo hi w)
    (hu : ∀ k, |(u k : ℝ) - (z k : ℝ)| ≤ (m : ℝ)) :
    u ∈ cubeSites lo hi ↔ z ∈ cubeSites lo hi := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [mem_cubeShell] at hz
  rw [mem_cubeSites, mem_cubeSites]
  by_cases hdeep : ∀ k, lo k + w ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ hi k - w
  · have h1 : ∀ k, lo k ≤ (u k : ℝ) ∧ (u k : ℝ) ≤ hi k := fun k => by
      have h2 := abs_le.mp (hu k)
      have h3 := hdeep k
      exact ⟨by linarith [h2.1, h3.1], by linarith [h2.2, h3.2]⟩
    have h2 : ∀ k, lo k ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ hi k := fun k => by
      have h3 := hdeep k
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have hout : ¬ ∀ k, lo k - w < (z k : ℝ) ∧ (z k : ℝ) < hi k + w := fun h => hz ⟨h, hdeep⟩
    obtain ⟨k, hk⟩ : ∃ k, ¬ (lo k - w < (z k : ℝ) ∧ (z k : ℝ) < hi k + w) := by
      by_contra h
      exact hout fun k => by
        by_contra hk
        exact h ⟨k, hk⟩
    have h2 := abs_le.mp (hu k)
    have hzk : ¬ (lo k ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ hi k) := fun h =>
      hk ⟨by linarith [h.1], by linarith [h.2]⟩
    have huk : ¬ (lo k ≤ (u k : ℝ) ∧ (u k : ℝ) ≤ hi k) := fun h =>
      hk ⟨by linarith [h.1, h2.2], by linarith [h.2, h2.1]⟩
    exact ⟨fun h => absurd (h k) huk, fun h => absurd (h k) hzk⟩

/-- **Intact cubes away from the cut.** Around a site outside the shell of
width `w` of a rectangle, the couplings cut along the rectangle agree with
the full couplings on the bonds of the cube of radius `m < w`. -/
theorem cutCoupling_eq_of_intact (K : Sym2 Site → ℝ) {lo hi : Fin 3 → ℝ} {w : ℝ} {z : Site}
    {m : ℕ} (hm : (m : ℝ) < w) (hz : z ∉ cubeShell lo hi w) :
    ∀ e ∈ edges ((box m).map (Equiv.addRight z).toEmbedding),
      cutCoupling K (cubeSites lo hi) e = K e := by
  intro e
  induction e using Sym2.ind with
  | _ u v =>
    intro he
    rw [mk_mem_edges] at he
    have hu := mem_cubeSites_iff_of_notMem_cubeShell hm hz (abs_sub_le_of_mem_map he.1)
    have hv := mem_cubeSites_iff_of_notMem_cubeShell hm hz (abs_sub_le_of_mem_map he.2.1)
    rw [cutCoupling_mk, ite_eq_left (hu.trans hv.symm)]

/-- The sites of the cube of radius `H` whose `k`-th coordinate is at
distance less than `w` from `c`. -/
def slab (H : ℕ) (k : Fin 3) (c w : ℝ) : Finset Site := {z ∈ box H | |(z k : ℝ) - c| < w}

theorem prod_ite_eq_three (k : Fin 3) (a b : ℕ) :
    ∏ i : Fin 3, (if i = k then a else b) = a * b ^ 2 := by
  rw [Fin.prod_univ_three]
  fin_cases k <;> simp <;> ring

theorem card_slab_le (H : ℕ) (k : Fin 3) (c : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ((slab H k c w).card : ℝ) ≤ (2 * w + 1) * (2 * (H : ℝ) + 1) ^ 2 := by
  have hsub : slab H k c w ⊆ Fintype.piFinset fun i : Fin 3 =>
      if i = k then Finset.Icc ⌈c - w⌉ ⌊c + w⌋ else Finset.Icc (-(H : ℤ)) H := by
    intro z hz
    rw [slab, Finset.mem_filter] at hz
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hik : i = k
    · rw [ite_eq_left hik, Finset.mem_Icc, Int.ceil_le, Int.le_floor, hik]
      have h1 := abs_lt.mp hz.2
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rw [ite_eq_right hik, Finset.mem_Icc]
      exact abs_le.mp (mem_box.mp hz.1 i)
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hprod : ∏ i : Fin 3, (if i = k then Finset.Icc ⌈c - w⌉ ⌊c + w⌋
      else Finset.Icc (-(H : ℤ)) H).card =
      (Finset.Icc ⌈c - w⌉ ⌊c + w⌋).card * (Finset.Icc (-(H : ℤ)) H).card ^ 2 := by
    rw [← prod_ite_eq_three k]
    exact Finset.prod_congr rfl fun i _ => apply_ite Finset.card _ _ _
  rw [hprod, Int.card_Icc, Int.card_Icc] at hcard
  have hH : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
  rw [hH] at hcard
  have hA : (((⌊c + w⌋ + 1 - ⌈c - w⌉).toNat : ℕ) : ℝ) ≤ 2 * w + 1 := by
    have h1 : ((⌊c + w⌋ : ℤ) : ℝ) ≤ c + w := Int.floor_le _
    have h2 : c - w ≤ ((⌈c - w⌉ : ℤ) : ℝ) := Int.le_ceil _
    by_cases h0 : 0 ≤ ⌊c + w⌋ + 1 - ⌈c - w⌉
    · have h4 : (((⌊c + w⌋ + 1 - ⌈c - w⌉).toNat : ℕ) : ℝ) =
          ((⌊c + w⌋ + 1 - ⌈c - w⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [h4]
      push_cast
      linarith
    · have h3 : (⌊c + w⌋ + 1 - ⌈c - w⌉).toNat = 0 := by omega
      rw [h3, Nat.cast_zero]
      linarith
  have hreal : ((slab H k c w).card : ℝ) ≤
      (((⌊c + w⌋ + 1 - ⌈c - w⌉).toNat * (2 * H + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_mul] at hreal
  refine hreal.trans ?_
  have hH2 : (((2 * H + 1) ^ 2 : ℕ) : ℝ) = (2 * (H : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  rw [hH2]
  exact mul_le_mul_of_nonneg_right hA (by positivity)

/-- **The sites near the cut.** A set of sites of the cube of radius `H` has
at most `6 (2 w + 1) (2 H + 1)²` sites in the shell of width `w` of a
rectangle: each of them has a coordinate within `w` of one of the six
faces. -/
theorem card_inter_cubeShell_le {lo hi : Fin 3 → ℝ} {w : ℝ} (hw : 0 ≤ w) {H : ℕ}
    {S : Finset Site} (hS : S ⊆ box H) :
    ((S ∩ cubeShell lo hi w).card : ℝ) ≤ 6 * ((2 * w + 1) * (2 * (H : ℝ) + 1) ^ 2) := by
  have hsub : S ∩ cubeShell lo hi w ⊆
      (Finset.univ : Finset (Fin 3)).biUnion fun k => slab H k (lo k) w ∪ slab H k (hi k) w := by
    intro z hz
    rw [Finset.mem_inter, mem_cubeShell] at hz
    obtain ⟨hzS, hin, hnot⟩ := hz
    obtain ⟨k, hk⟩ : ∃ k, ¬ (lo k + w ≤ (z k : ℝ) ∧ (z k : ℝ) ≤ hi k - w) := by
      by_contra h
      exact hnot fun k => by
        by_contra hk
        exact h ⟨k, hk⟩
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_univ k, ?_⟩
    rw [Finset.mem_union, slab, slab, Finset.mem_filter, Finset.mem_filter]
    have h1 := hin k
    by_cases hlo : lo k + w ≤ (z k : ℝ)
    · right
      have h2 : hi k - w < (z k : ℝ) := lt_of_not_ge fun h => hk ⟨hlo, h⟩
      exact ⟨hS hzS, abs_lt.mpr ⟨by linarith, by linarith [h1.2]⟩⟩
    · left
      have h2 : (z k : ℝ) < lo k + w := lt_of_not_ge hlo
      exact ⟨hS hzS, abs_lt.mpr ⟨by linarith [h1.1], by linarith⟩⟩
  have hone : ∀ k : Fin 3, ((slab H k (lo k) w ∪ slab H k (hi k) w).card : ℝ) ≤
      2 * ((2 * w + 1) * (2 * (H : ℝ) + 1) ^ 2) := fun k => by
    have h1 : ((slab H k (lo k) w ∪ slab H k (hi k) w).card : ℝ) ≤
        (((slab H k (lo k) w).card + (slab H k (hi k) w).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    rw [Nat.cast_add] at h1
    linarith [card_slab_le H k (lo k) hw, card_slab_le H k (hi k) hw]
  calc ((S ∩ cubeShell lo hi w).card : ℝ)
      ≤ ((∑ k : Fin 3, (slab H k (lo k) w ∪ slab H k (hi k) w).card : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ k : Fin 3, ((slab H k (lo k) w ∪ slab H k (hi k) w).card : ℝ) := by
        rw [Nat.cast_sum]
    _ ≤ ∑ _k : Fin 3, 2 * ((2 * w + 1) * (2 * (H : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun k _ => hone k
    _ = 6 * ((2 * w + 1) * (2 * (H : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### Sizes from the sliding bound -/

/-- The constant of the sliding bound is at least one. -/
theorem one_le_sliding {β : ℝ} (hβ : 0 ≤ β) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2) :
    1 ≤ Cs := by
  have h := hCs 1 1 le_rfl le_rfl
  simp only [Nat.cast_one, one_pow, mul_one] at h
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (X_pos hβ 1)

/-- `X_{c R} ≤ C_s c² X_R`. -/
theorem X_mul_le_of_sliding {β : ℝ} {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {R : ℕ} (hR : 1 ≤ R) (c : ℕ) (hc : 1 ≤ c) :
    X β (c * R) ≤ Cs * (c : ℝ) ^ 2 * X β R := by
  have h := hCs R (c * R) hR (Nat.le_mul_of_pos_left R hc)
  have hR0 : (0 : ℝ) < (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    positivity
  have h' : X β (c * R) * (R : ℝ) ^ 2 ≤ Cs * (c : ℝ) ^ 2 * X β R * (R : ℝ) ^ 2 := by
    calc X β (c * R) * (R : ℝ) ^ 2 ≤ Cs * X β R * ((c * R : ℕ) : ℝ) ^ 2 := h
      _ = Cs * (c : ℝ) ^ 2 * X β R * (R : ℝ) ^ 2 := by
          push_cast
          ring
  exact le_of_mul_le_mul_right h' hR0

/-- The integer part of `ρ R` lies between `ρ R / 2` and `ρ R` when
`ρ R ≥ 2`. -/
theorem floor_scale_bounds {ρ : ℝ} (hρ : 0 < ρ) {R : ℕ} (h2 : 2 ≤ ρ * R) :
    1 ≤ ⌊ρ * (R : ℝ)⌋₊ ∧ ρ * R / 2 ≤ (⌊ρ * (R : ℝ)⌋₊ : ℝ) ∧
      (⌊ρ * (R : ℝ)⌋₊ : ℝ) ≤ ρ * R := by
  have h0 : 0 ≤ ρ * (R : ℝ) := mul_nonneg hρ.le (Nat.cast_nonneg R)
  have hle : (⌊ρ * (R : ℝ)⌋₊ : ℝ) ≤ ρ * R := Nat.floor_le h0
  have hlt : ρ * (R : ℝ) < ⌊ρ * (R : ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
  have h1 : (1 : ℝ) ≤ (⌊ρ * (R : ℝ)⌋₊ : ℝ) := by linarith
  exact ⟨by exact_mod_cast h1, by linarith, hle⟩

/-- The axial pair function at the radius `⌊ρ R⌋`, `0 < ρ ≤ 1`:
`a_{⌊ρ R⌋} R³ ≤ (216 / ρ³) X_R`. -/
theorem ax_floor_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {R : ℕ} (h2 : 2 ≤ ρ * R) :
    ax β ⌊ρ * (R : ℝ)⌋₊ * (R : ℝ) ^ 3 ≤ 216 / ρ ^ 3 * X β R := by
  obtain ⟨-, hlo, hhi⟩ := floor_scale_bounds hρ h2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊ρ * (R : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hn] at hlo hhi ⊢
  have ha := ax_mul_cube_le hβ hS hA n
  have hnR : n ≤ R := by
    have h3 : (n : ℝ) ≤ R := hhi.trans (mul_le_of_le_one_left (Nat.cast_nonneg R) hρ1)
    exact_mod_cast h3
  have hX := X_mono hβ hnR
  have ha0 := ax_nonneg hβ n
  have hρ3 : (0 : ℝ) < ρ ^ 3 := by positivity
  have hcube : ρ ^ 3 * (R : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
    have h3 : (ρ * R / 2) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hlo 3
    have e : (ρ * R / 2) ^ 3 = ρ ^ 3 * (R : ℝ) ^ 3 / 8 := by ring
    rw [e] at h3
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ3]
  calc ax β n * (R : ℝ) ^ 3 * ρ ^ 3 = ax β n * (ρ ^ 3 * (R : ℝ) ^ 3) := by ring
    _ ≤ ax β n * (8 * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hcube ha0
    _ = 8 * (ax β n * (n : ℝ) ^ 3) := by ring
    _ ≤ 8 * (27 * X β n) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ ≤ 8 * (27 * X β R) := by linarith
    _ = 216 * X β R := by ring

/-! ### The arithmetic of the sizes -/

section Arithmetic

/-- The bound on the rows of `P_t`: `W_m ≤ 1 + 2 t c_M (1 + t c_V c₁)`. -/
theorem wm_le_core {Xr N M Vc a t r cM cV c₁ : ℝ} (hXr : 0 < Xr) (hN : 0 < N)
    (hr : r = Xr⁻¹) (ht : 0 ≤ t) (hM0 : 0 ≤ M) (hM : M ≤ cM * Xr) (hV0 : 0 ≤ Vc)
    (hV : Vc ≤ cV * N) (ha0 : 0 ≤ a) (ha : a * N ≤ c₁ * Xr) :
    1 + t * r * (2 * M * (1 + t * r * Vc * a)) ≤ 1 + 2 * t * cM * (1 + t * cV * c₁) := by
  have hrX : r * Xr = 1 := by
    rw [hr]
    exact inv_mul_cancel₀ hXr.ne'
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact (inv_pos.mpr hXr).le
  have hcM0 : 0 ≤ cM := le_of_mul_le_mul_right (by rw [zero_mul]; exact hM0.trans hM) hXr
  have hcV0 : 0 ≤ cV := le_of_mul_le_mul_right (by rw [zero_mul]; exact hV0.trans hV) hN
  have h1 : r * M ≤ cM := by
    calc r * M ≤ r * (cM * Xr) := mul_le_mul_of_nonneg_left hM hr0
      _ = cM * (r * Xr) := by ring
      _ = cM := by rw [hrX, mul_one]
  have h2 : r * Vc * a ≤ cV * c₁ := by
    calc r * Vc * a ≤ r * (cV * N) * a := by gcongr
      _ = r * cV * (a * N) := by ring
      _ ≤ r * cV * (c₁ * Xr) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = cV * c₁ * (r * Xr) := by ring
      _ = cV * c₁ := by rw [hrX, mul_one]
  calc 1 + t * r * (2 * M * (1 + t * r * Vc * a))
      = 1 + 2 * t * (r * M) * (1 + t * (r * Vc * a)) := by ring
    _ ≤ 1 + 2 * t * cM * (1 + t * (cV * c₁)) := by gcongr
    _ = 1 + 2 * t * cM * (1 + t * cV * c₁) := by ring

/-- The bound of (noise): `Ξ ≤ (x₂ c_M² + c₂ δ) X³`. -/
theorem xi_le_core {Xr N M Xρ a B Vq cM x₂ c₂ δ : ℝ} (hXr : 0 < Xr) (hN : 0 < N)
    (hM0 : 0 ≤ M) (hM : M ≤ cM * Xr) (hXρ0 : 0 ≤ Xρ) (hXρ : Xρ ≤ x₂ * Xr) (ha0 : 0 ≤ a)
    (ha : a * N ≤ c₂ * Xr) (hB0 : 0 ≤ B) (hB : B ≤ δ * (N * Xr) ^ 2) (hVq : N ≤ Vq) :
    Xρ * M ^ 2 + a * (B / Vq) ≤ (x₂ * cM ^ 2 + c₂ * δ) * Xr ^ 3 := by
  have hNX : 0 < (N * Xr) ^ 2 := by positivity
  have hδ0 : 0 ≤ δ := le_of_mul_le_mul_right (by rw [zero_mul]; exact hB0.trans hB) hNX
  have hx₂0 : 0 ≤ x₂ := le_of_mul_le_mul_right (by rw [zero_mul]; exact hXρ0.trans hXρ) hXr
  have h1 : Xρ * M ^ 2 ≤ x₂ * Xr * (cM * Xr) ^ 2 := by gcongr
  have h2 : B / Vq ≤ δ * N * Xr ^ 2 := by
    calc B / Vq ≤ B / N := div_le_div₀ hB0 le_rfl hN hVq
      _ ≤ δ * (N * Xr) ^ 2 / N := div_le_div₀ (hB0.trans hB) hB hN le_rfl
      _ = δ * N * Xr ^ 2 * (N / N) := by ring
      _ = δ * N * Xr ^ 2 := by rw [div_self hN.ne', mul_one]
  have h3 : a * (B / Vq) ≤ c₂ * δ * Xr ^ 3 := by
    calc a * (B / Vq) ≤ a * (δ * N * Xr ^ 2) := mul_le_mul_of_nonneg_left h2 ha0
      _ = δ * Xr ^ 2 * (a * N) := by ring
      _ ≤ δ * Xr ^ 2 * (c₂ * Xr) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = c₂ * δ * Xr ^ 3 := by ring
  calc Xρ * M ^ 2 + a * (B / Vq) ≤ x₂ * Xr * (cM * Xr) ^ 2 + c₂ * δ * Xr ^ 3 :=
        add_le_add h1 h3
    _ = (x₂ * cM ^ 2 + c₂ * δ) * Xr ^ 3 := by ring

/-- The error of the clock comparison: `ε ≤ t W √(ξ t e^{2 c_M t})`. -/
theorem eps_le_core {Xr M Wm Wb Ξ ξ t r cM : ℝ} (hXr : 0 < Xr) (hr : r = Xr⁻¹) (ht : 0 ≤ t)
    (hM : M ≤ cM * Xr) (hW0 : 0 ≤ Wm) (hW : Wm ≤ Wb) (hΞ0 : 0 ≤ Ξ)
    (hΞ : Ξ ≤ ξ * Xr ^ 3) :
    t * r * Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t)) ≤
      t * Wb * Real.sqrt (ξ * t * Real.exp (2 * cM * t)) := by
  have hrX : r * Xr = 1 := by
    rw [hr]
    exact inv_mul_cancel₀ hXr.ne'
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact (inv_pos.mpr hXr).le
  have hWb0 : 0 ≤ Wb := hW0.trans hW
  have hξ0 : 0 ≤ ξ :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact hΞ0.trans hΞ) (pow_pos hXr 3)
  have h1 : r * M ≤ cM := by
    calc r * M ≤ r * (cM * Xr) := mul_le_mul_of_nonneg_left hM hr0
      _ = cM * (r * Xr) := by ring
      _ = cM := by rw [hrX, mul_one]
  have hexp : Real.exp (2 * r * M * t) ≤ Real.exp (2 * cM * t) := by
    refine Real.exp_le_exp.mpr ?_
    calc 2 * r * M * t = 2 * (r * M) * t := by ring
      _ ≤ 2 * cM * t := by gcongr
  have hin : r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t) ≤
      (Wb * Xr) ^ 2 * (ξ * t * Real.exp (2 * cM * t)) := by
    calc r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t)
        ≤ r * Wb ^ 2 * (ξ * Xr ^ 3) * t * Real.exp (2 * cM * t) := by gcongr
      _ = (Wb * Xr) ^ 2 * (ξ * t * Real.exp (2 * cM * t)) * (r * Xr) := by ring
      _ = (Wb * Xr) ^ 2 * (ξ * t * Real.exp (2 * cM * t)) := by rw [hrX, mul_one]
  calc t * r * Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t))
      ≤ t * r * Real.sqrt ((Wb * Xr) ^ 2 * (ξ * t * Real.exp (2 * cM * t))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hin) (by positivity)
    _ = t * r * (Wb * Xr * Real.sqrt (ξ * t * Real.exp (2 * cM * t))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ = t * Wb * Real.sqrt (ξ * t * Real.exp (2 * cM * t)) * (r * Xr) := by ring
    _ = t * Wb * Real.sqrt (ξ * t * Real.exp (2 * cM * t)) := by rw [hrX, mul_one]

theorem omega_identity {Cs cV cM q ρ κ N Xr : ℝ} (hCs : Cs ≠ 0) (hρ : ρ ≠ 0) :
    8 * Cs * cV * (q / ρ ^ 2 + 8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) * (N * Xr ^ 2) *
        (ρ ^ 2 * Xr / (8 * Cs)) =
      cV * N * Xr ^ 3 * q + (cM * Xr) ^ 2 * (cV * N * (8748 * Cs * (ρ ^ 3 / κ ^ 3) * Xr)) := by
  have e1 : ρ ^ 2 / ρ ^ 2 = 1 := div_self (pow_ne_zero 2 hρ)
  have e2 : Cs / Cs = 1 := div_self hCs
  calc 8 * Cs * cV * (q / ρ ^ 2 + 8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) * (N * Xr ^ 2) *
        (ρ ^ 2 * Xr / (8 * Cs))
      = cV * N * Xr ^ 3 * (q * (ρ ^ 2 / ρ ^ 2) + 8748 * cM ^ 2 * Cs * (ρ ^ 3 / κ ^ 3)) *
          (Cs / Cs) := by ring
    _ = cV * N * Xr ^ 3 * q + (cM * Xr) ^ 2 * (cV * N * (8748 * Cs * (ρ ^ 3 / κ ^ 3) * Xr)) := by
        rw [e1, e2]
        ring

/-- The bound on the loss at the endpoint (Proposition 8.5) in the units of
the text. -/
theorem omega_le_core {Xr N M Vc Tc Ξ ξ lw le ST cM cV Cs ρ κ cnt : ℝ} (hXr : 0 < Xr)
    (hN : 0 < N) (hM0 : 0 ≤ M) (hM : M ≤ cM * Xr) (hV0 : 0 ≤ Vc) (hV : Vc ≤ cV * N)
    (hT0 : 0 ≤ Tc) (hT : Tc ≤ Vc) (hΞ0 : 0 ≤ Ξ) (hΞ : Ξ ≤ ξ * Xr ^ 3) (hCs : 0 < Cs)
    (hρ : 0 < ρ) (hκ : 0 < κ) (hle0 : 0 ≤ le)
    (hle : le ≤ 8748 * Cs * (ρ ^ 3 / κ ^ 3) * Xr) (hlw : ρ ^ 2 * Xr / (8 * Cs) ≤ lw)
    (hST0 : 0 ≤ ST) (hST : ST ≤ cnt * N) :
    (Real.sqrt (Vc * M * (2 * M ^ 2 * (Vc * Ξ))) + M ^ 2 * (Tc * le)) / lw + M ^ 2 * ST ≤
      (8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 + 8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) +
        cM ^ 2 * cnt) * (N * Xr ^ 2) := by
  have hcM0 : 0 ≤ cM := le_of_mul_le_mul_right (by rw [zero_mul]; exact hM0.trans hM) hXr
  have hcV0 : 0 ≤ cV := le_of_mul_le_mul_right (by rw [zero_mul]; exact hV0.trans hV) hN
  have hξ0 : 0 ≤ ξ :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact hΞ0.trans hΞ) (pow_pos hXr 3)
  have hcnt0 : 0 ≤ cnt := le_of_mul_le_mul_right (by rw [zero_mul]; exact hST0.trans hST) hN
  have hlw0 : 0 < lw := lt_of_lt_of_le (by positivity) hlw
  have hA : Real.sqrt (Vc * M * (2 * M ^ 2 * (Vc * Ξ))) ≤
      cV * N * Xr ^ 3 * Real.sqrt (2 * cM ^ 3 * ξ) := by
    have hin : Vc * M * (2 * M ^ 2 * (Vc * Ξ)) ≤ (cV * N * Xr ^ 3) ^ 2 * (2 * cM ^ 3 * ξ) := by
      calc Vc * M * (2 * M ^ 2 * (Vc * Ξ))
          ≤ cV * N * (cM * Xr) * (2 * (cM * Xr) ^ 2 * (cV * N * (ξ * Xr ^ 3))) := by gcongr
        _ = (cV * N * Xr ^ 3) ^ 2 * (2 * cM ^ 3 * ξ) := by ring
    calc Real.sqrt (Vc * M * (2 * M ^ 2 * (Vc * Ξ)))
        ≤ Real.sqrt ((cV * N * Xr ^ 3) ^ 2 * (2 * cM ^ 3 * ξ)) := Real.sqrt_le_sqrt hin
      _ = cV * N * Xr ^ 3 * Real.sqrt (2 * cM ^ 3 * ξ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hTle : Tc ≤ cV * N := hT.trans hV
  have hB : M ^ 2 * (Tc * le) ≤
      (cM * Xr) ^ 2 * (cV * N * (8748 * Cs * (ρ ^ 3 / κ ^ 3) * Xr)) := by gcongr
  have hnum : Real.sqrt (Vc * M * (2 * M ^ 2 * (Vc * Ξ))) + M ^ 2 * (Tc * le) ≤
      8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 + 8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) *
        (N * Xr ^ 2) * (ρ ^ 2 * Xr / (8 * Cs)) := by
    rw [omega_identity hCs.ne' hρ.ne']
    exact add_le_add hA hB
  have h1 : (Real.sqrt (Vc * M * (2 * M ^ 2 * (Vc * Ξ))) + M ^ 2 * (Tc * le)) / lw ≤
      8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 + 8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) *
        (N * Xr ^ 2) := by
    rw [div_le_iff₀ hlw0]
    exact hnum.trans (mul_le_mul_of_nonneg_left hlw (by positivity))
  have h2 : M ^ 2 * ST ≤ cM ^ 2 * cnt * (N * Xr ^ 2) := by
    calc M ^ 2 * ST ≤ (cM * Xr) ^ 2 * (cnt * N) := by gcongr
      _ = cM ^ 2 * cnt * (N * Xr ^ 2) := by ring
  calc (Real.sqrt (Vc * M * (2 * M ^ 2 * (Vc * Ξ))) + M ^ 2 * (Tc * le)) / lw + M ^ 2 * ST
      ≤ 8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 +
            8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) * (N * Xr ^ 2) +
          cM ^ 2 * cnt * (N * Xr ^ 2) := add_le_add h1 h2
    _ = (8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 + 8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) +
          cM ^ 2 * cnt) * (N * Xr ^ 2) := by ring

/-- The right side of Theorem 10.1 in the bulk, in the units of the text: it
is `N X` times a number that depends on the radius only through the ratios
`x₂`, `δ`, `ω` and `e₁`. -/
theorem scale_core {Xr N M Vc Wm Wb Xρ aρ Bh Ω εL t r cM cV x₂ c₂ δ ω e₁ : ℝ}
    (hXr : 0 < Xr) (hN : 0 < N) (hr : r = Xr⁻¹) (ht : 0 ≤ t) (hM0 : 0 ≤ M)
    (hM : M ≤ cM * Xr) (hV0 : 0 ≤ Vc) (hV : Vc ≤ cV * N) (hW0 : 0 ≤ Wm) (hW : Wm ≤ Wb)
    (hXρ0 : 0 ≤ Xρ) (hXρ : Xρ ≤ x₂ * Xr) (haρ0 : 0 ≤ aρ) (haρ : aρ * N ≤ c₂ * Xr)
    (hBh0 : 0 ≤ Bh) (hBh : Bh ≤ δ * (N * Xr) ^ 2) (hΩ : Ω ≤ ω * (N * Xr ^ 2))
    (hεL : εL ≤ e₁) (hεL0 : 0 ≤ εL) (hω0 : 0 ≤ ω) :
    (Wm + 1) * (t * r * Wm) * Ω +
        (Wm + 1) * (t * r * Wm * (t * r * (Xρ * Wm * M)) + εL) * (Vc * M) +
        (Wm + 1) * (t * r * Wm * (t * r * (aρ * Wm))) * Bh ≤
      ((Wb + 1) * (t * Wb) * ω + (Wb + 1) * (t ^ 2 * Wb ^ 2 * x₂ * cM + e₁) * (cV * cM) +
        (Wb + 1) * (t ^ 2 * Wb ^ 2) * (c₂ * δ)) * (N * Xr) := by
  have hrX : r * Xr = 1 := by
    rw [hr]
    exact inv_mul_cancel₀ hXr.ne'
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact (inv_pos.mpr hXr).le
  have hWb0 : 0 ≤ Wb := hW0.trans hW
  have hcM0 : 0 ≤ cM := le_of_mul_le_mul_right (by rw [zero_mul]; exact hM0.trans hM) hXr
  have hcV0 : 0 ≤ cV := le_of_mul_le_mul_right (by rw [zero_mul]; exact hV0.trans hV) hN
  have hx₂0 : 0 ≤ x₂ := le_of_mul_le_mul_right (by rw [zero_mul]; exact hXρ0.trans hXρ) hXr
  have hNX : 0 < (N * Xr) ^ 2 := by positivity
  have hδ0 : 0 ≤ δ := le_of_mul_le_mul_right (by rw [zero_mul]; exact hBh0.trans hBh) hNX
  have he₁0 : 0 ≤ e₁ := hεL0.trans hεL
  have T1 : (Wm + 1) * (t * r * Wm) * Ω ≤ (Wb + 1) * (t * Wb) * ω * (N * Xr) := by
    calc (Wm + 1) * (t * r * Wm) * Ω ≤ (Wm + 1) * (t * r * Wm) * (ω * (N * Xr ^ 2)) :=
          mul_le_mul_of_nonneg_left hΩ (by positivity)
      _ ≤ (Wb + 1) * (t * r * Wb) * (ω * (N * Xr ^ 2)) := by gcongr
      _ = (Wb + 1) * (t * Wb) * ω * (N * Xr) * (r * Xr) := by ring
      _ = (Wb + 1) * (t * Wb) * ω * (N * Xr) := by rw [hrX, mul_one]
  have T2 : (Wm + 1) * (t * r * Wm * (t * r * (Xρ * Wm * M)) + εL) * (Vc * M) ≤
      (Wb + 1) * (t ^ 2 * Wb ^ 2 * x₂ * cM + e₁) * (cV * cM) * (N * Xr) := by
    calc (Wm + 1) * (t * r * Wm * (t * r * (Xρ * Wm * M)) + εL) * (Vc * M)
        ≤ (Wb + 1) * (t * r * Wb * (t * r * (x₂ * Xr * Wb * (cM * Xr))) + e₁) *
            (cV * N * (cM * Xr)) := by gcongr
      _ = (Wb + 1) * (t ^ 2 * Wb ^ 2 * x₂ * cM * (r * Xr) ^ 2 + e₁) * (cV * cM) *
            (N * Xr) := by ring
      _ = (Wb + 1) * (t ^ 2 * Wb ^ 2 * x₂ * cM + e₁) * (cV * cM) * (N * Xr) := by
          rw [hrX, one_pow, mul_one]
  have T3 : (Wm + 1) * (t * r * Wm * (t * r * (aρ * Wm))) * Bh ≤
      (Wb + 1) * (t ^ 2 * Wb ^ 2) * (c₂ * δ) * (N * Xr) := by
    calc (Wm + 1) * (t * r * Wm * (t * r * (aρ * Wm))) * Bh
        ≤ (Wb + 1) * (t * r * Wb * (t * r * (aρ * Wb))) * (δ * (N * Xr) ^ 2) := by gcongr
      _ = (Wb + 1) * (t ^ 2 * Wb ^ 2) * δ * N * (r * Xr) ^ 2 * (aρ * N) := by ring
      _ ≤ (Wb + 1) * (t ^ 2 * Wb ^ 2) * δ * N * (r * Xr) ^ 2 * (c₂ * Xr) :=
          mul_le_mul_of_nonneg_left haρ (by positivity)
      _ = (Wb + 1) * (t ^ 2 * Wb ^ 2) * (c₂ * δ) * (N * Xr) := by
          rw [hrX]
          ring
  calc (Wm + 1) * (t * r * Wm) * Ω +
        (Wm + 1) * (t * r * Wm * (t * r * (Xρ * Wm * M)) + εL) * (Vc * M) +
        (Wm + 1) * (t * r * Wm * (t * r * (aρ * Wm))) * Bh
      ≤ (Wb + 1) * (t * Wb) * ω * (N * Xr) +
          (Wb + 1) * (t ^ 2 * Wb ^ 2 * x₂ * cM + e₁) * (cV * cM) * (N * Xr) +
          (Wb + 1) * (t ^ 2 * Wb ^ 2) * (c₂ * δ) * (N * Xr) :=
        add_le_add (add_le_add T1 T2) T3
    _ = ((Wb + 1) * (t * Wb) * ω + (Wb + 1) * (t ^ 2 * Wb ^ 2 * x₂ * cM + e₁) * (cV * cM) +
          (Wb + 1) * (t ^ 2 * Wb ^ 2) * (c₂ * δ)) * (N * Xr) := by ring

/-- A positive number below `u` whose product with `c ≥ 0` is at most `ε`. -/
theorem exists_pos_le_mul_le {c ε u : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hu : 0 < u) :
    ∃ x : ℝ, 0 < x ∧ x ≤ u ∧ c * x ≤ ε := by
  have hc1 : 0 < c + 1 := by linarith
  refine ⟨min u (ε / (c + 1)), lt_min hu (by positivity), min_le_left _ _, ?_⟩
  have h1 : c / (c + 1) ≤ 1 := by
    rw [div_le_one hc1]
    linarith
  calc c * min u (ε / (c + 1)) ≤ c * (ε / (c + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc
    _ = ε * (c / (c + 1)) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
    _ = ε := mul_one ε

theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.sqrt (x ^ 4)) = x := by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg x), Real.sqrt_sq hx]

end Arithmetic

/-! ### Theorem 10.1 at one radius, in the units of the text -/

/-- The geometry of the cube cut at one radius. The rectangle has corners in
the cube of radius `(L - 1) R` and the observed sites lie in the cube of
radius `(L - 2) R`. For an observed site outside the shell of width `w` of
the rectangle, the cubes of radius `s, m ≤ R` about it lie in the box of
radius `L R`, and the cut changes no coupling in its cube of radius `m < w`.
The cut changes couplings only inside the box. -/
theorem scale_geometry (β : ℝ) {R L : ℕ} (hR : 1 ≤ R) (hL : 2 ≤ L) {lo hi : Fin 3 → ℝ}
    (hlo : ∀ k, -(((L : ℝ) - 1) * R) ≤ lo k) (hhi : ∀ k, hi k ≤ ((L : ℝ) - 1) * R)
    {Λ S : Finset Site} (hΛ : box (L * R) ⊆ Λ) (hSb : S ⊆ box ((L - 2) * R))
    {w : ℝ} {m s : ℕ} (hmlt : (m : ℝ) < w) (hmR : (m : ℝ) ≤ R) (hsR : (s : ℝ) ≤ R) :
    (∀ z ∈ S \ cubeShell lo hi w, (box s).map (Equiv.addRight z).toEmbedding ⊆ box (L * R)) ∧
    (∀ z ∈ S \ cubeShell lo hi w, (box m).map (Equiv.addRight z).toEmbedding ⊆ Λ) ∧
    (∀ z ∈ S \ cubeShell lo hi w, ∀ e ∈ edges ((box m).map (Equiv.addRight z).toEmbedding),
      cutCoupling (nnCoupling β) (cubeSites lo hi) e = nnCoupling β e) ∧
    ∀ u v, nnCoupling β s(u, v) - cutCoupling (nnCoupling β) (cubeSites lo hi) s(u, v) ≠ 0 →
      u ∈ box (L * R) ∧ v ∈ box (L * R) := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hL2 : (((L - 2 : ℕ)) : ℝ) = (L : ℝ) - 2 := by
    rw [Nat.cast_sub hL]
    norm_num
  have hnear : ∀ i : ℕ, (i : ℝ) ≤ R → ∀ z ∈ S \ cubeShell lo hi w,
      (box i).map (Equiv.addRight z).toEmbedding ⊆ box (L * R) := by
    intro i hiR z hz u hu
    refine mem_box_of_abs_le fun k => ?_
    have h1 := abs_le.mp (abs_sub_le_of_mem_map hu k)
    have h2 := abs_le_of_mem_box (hSb (Finset.mem_sdiff.mp hz).1) k
    rw [Nat.cast_mul, hL2] at h2
    have h3 := abs_le.mp h2
    rw [Nat.cast_mul]
    exact abs_le.mpr ⟨by linarith only [h1.1, h3.1, hiR, hRr],
      by linarith only [h1.2, h3.2, hiR, hRr]⟩
  refine ⟨hnear s hsR, fun z hz => (hnear m hmR z hz).trans hΛ, fun z hz =>
    cutCoupling_eq_of_intact (nnCoupling β) hmlt (Finset.mem_sdiff.mp hz).2, fun u v hne => ?_⟩
  exact mem_box_of_cut (H := L * R)
    (fun k => by
      rw [Nat.cast_mul]
      linarith only [hlo k, hRr])
    (fun k => by
      rw [Nat.cast_mul]
      linarith only [hhi k, hRr]) hne

/-- The row of the bound of Lemma 8.4 over the small cube at one radius. With
`err = 324 C_s X_{m+1} / (m+1)³`, `κ R ≤ m + 1 ≤ R`, `ρ R / 2 ≤ s ≤ ρ R` and
`69984 C_s² ρ ≤ κ³`: the row `|Λ_s| err` is at most `8748 C_s (ρ/κ)³ X_R`,
and `X_s - |Λ_s| err ≥ ρ² X_R / (8 C_s)`. -/
theorem scale_row_bounds {β : ℝ} (hβ : 0 ≤ β) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {R m s : ℕ} (hR : 1 ≤ R) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hρκ3 : 69984 * Cs ^ 2 * ρ ≤ κ ^ 3) (hmge : κ * R ≤ ((m + 1 : ℕ) : ℝ)) (hmR : m + 1 ≤ R)
    (hs1 : 1 ≤ s) (hsR : s ≤ R) (hslo : ρ * R / 2 ≤ (s : ℝ)) (hshi : (s : ℝ) ≤ ρ * R)
    {err : ℝ} (herr : err = 324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3) :
    0 ≤ err ∧ ((box s).card : ℝ) * err ≤ 8748 * Cs * (ρ ^ 3 / κ ^ 3) * X β R ∧
      ρ ^ 2 * X β R / (8 * Cs) ≤ X β s - ((box s).card : ℝ) * err := by
  have hCs1 : 1 ≤ Cs := one_le_sliding hβ hCs
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos hCs1
  have hXr : 0 < X β R := X_pos hβ R
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hκR : 0 < κ * (R : ℝ) := by positivity
  have hs1r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hm3 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 3 := by positivity
  have hXm : 0 ≤ X β (m + 1) := (X_pos hβ (m + 1)).le
  have herr0 : 0 ≤ err := by
    rw [herr]
    positivity
  have herrle : err * (κ ^ 3 * (R : ℝ) ^ 3) ≤ 324 * Cs * X β R := by
    have h1 : κ ^ 3 * (R : ℝ) ^ 3 ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := by
      calc κ ^ 3 * (R : ℝ) ^ 3 = (κ * R) ^ 3 := by ring
        _ ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ hκR.le hmge 3
    have h2 : X β (m + 1) ≤ X β R := X_mono hβ hmR
    calc err * (κ ^ 3 * (R : ℝ) ^ 3) ≤ err * ((m + 1 : ℕ) : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left h1 herr0
      _ = 324 * Cs * X β (m + 1) := by rw [herr, div_mul_cancel₀ _ hm3.ne']
      _ ≤ 324 * Cs * X β R := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hVsle : ((box s).card : ℝ) ≤ 27 * (ρ ^ 3 * (R : ℝ) ^ 3) := by
    rw [card_box]
    push_cast
    calc (2 * (s : ℝ) + 1) ^ 3 ≤ (3 * (ρ * R)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith only [hs1r, hshi]) 3
      _ = 27 * (ρ ^ 3 * (R : ℝ) ^ 3) := by ring
  have hκ3 : κ ^ 3 / κ ^ 3 = 1 := div_self (by positivity)
  have hle : ((box s).card : ℝ) * err ≤ 8748 * Cs * (ρ ^ 3 / κ ^ 3) * X β R := by
    calc ((box s).card : ℝ) * err ≤ 27 * (ρ ^ 3 * (R : ℝ) ^ 3) * err :=
          mul_le_mul_of_nonneg_right hVsle herr0
      _ = 27 * (ρ ^ 3 * (R : ℝ) ^ 3) * err * (κ ^ 3 / κ ^ 3) := by rw [hκ3, mul_one]
      _ = 27 * (ρ ^ 3 / κ ^ 3) * (err * (κ ^ 3 * (R : ℝ) ^ 3)) := by ring
      _ ≤ 27 * (ρ ^ 3 / κ ^ 3) * (324 * Cs * X β R) :=
          mul_le_mul_of_nonneg_left herrle (by positivity)
      _ = 8748 * Cs * (ρ ^ 3 / κ ^ 3) * X β R := by ring
  have hXs : ρ ^ 2 / (4 * Cs) * X β R ≤ X β s := by
    have h1 := hCs s R hs1 hsR
    have h2 : (ρ * R / 2) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hslo 2
    have hR2 : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
    have h3 : ρ ^ 2 * X β R * (R : ℝ) ^ 2 ≤ X β s * (4 * Cs) * (R : ℝ) ^ 2 := by
      calc ρ ^ 2 * X β R * (R : ℝ) ^ 2 = 4 * (X β R * (ρ * R / 2) ^ 2) := by ring
        _ ≤ 4 * (X β R * (s : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hXr.le) (by norm_num)
        _ ≤ 4 * (Cs * X β s * (R : ℝ) ^ 2) := by linarith only [h1]
        _ = X β s * (4 * Cs) * (R : ℝ) ^ 2 := by ring
    have h4 : ρ ^ 2 * X β R ≤ X β s * (4 * Cs) := le_of_mul_le_mul_right h3 hR2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact h4
  have h8 : 8748 * Cs * (ρ ^ 3 / κ ^ 3) ≤ ρ ^ 2 / (8 * Cs) := by
    rw [le_div_iff₀ (by positivity)]
    have hκ3' : (0 : ℝ) < κ ^ 3 := by positivity
    calc 8748 * Cs * (ρ ^ 3 / κ ^ 3) * (8 * Cs) = 69984 * Cs ^ 2 * ρ * ρ ^ 2 / κ ^ 3 := by ring
      _ ≤ κ ^ 3 * ρ ^ 2 / κ ^ 3 := by gcongr
      _ = ρ ^ 2 := mul_div_cancel_left₀ _ hκ3'.ne'
  refine ⟨herr0, hle, ?_⟩
  have h5 : ((box s).card : ℝ) * err ≤ ρ ^ 2 / (8 * Cs) * X β R :=
    hle.trans (mul_le_mul_of_nonneg_right h8 hXr.le)
  have h6 : ρ ^ 2 / (4 * Cs) * X β R = 2 * (ρ ^ 2 / (8 * Cs) * X β R) := by ring
  have h7 : ρ ^ 2 * X β R / (8 * Cs) = ρ ^ 2 / (8 * Cs) * X β R := by ring
  linarith only [h5, h6, h7, hXs]

/-- The number of observed sites within `κ R` of the faces of the rectangle:
at most `54 L² (2 κ + θ) R³` for observed sites in the box of radius `L R`,
when `θ R ≥ 1`. -/
theorem card_sdiff_cubeShell_le {lo hi : Fin 3 → ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {S : Finset Site} (hSU : S ⊆ box (L * R)) {κ θ : ℝ} (hκ : 0 ≤ κ) (hθ : 1 ≤ θ * R) :
    ((S \ (S \ cubeShell lo hi (κ * R))).card : ℝ) ≤
      54 * (L : ℝ) ^ 2 * (2 * κ + θ) * (R : ℝ) ^ 3 := by
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLR : (1 : ℝ) ≤ (L : ℝ) * R := by nlinarith only [hRr, hLr]
  have hθ0 : 0 ≤ θ := by
    by_contra h
    nlinarith only [not_le.mp h, hRr, hθ]
  have hκR : 0 ≤ κ * (R : ℝ) := mul_nonneg hκ (Nat.cast_nonneg R)
  have e : S \ (S \ cubeShell lo hi (κ * R)) = S ∩ cubeShell lo hi (κ * R) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [e]
  have h1 := card_inter_cubeShell_le (lo := lo) (hi := hi) hκR hSU
  rw [Nat.cast_mul] at h1
  refine h1.trans ?_
  have h2 : 2 * (κ * R) + 1 ≤ (2 * κ + θ) * R := by linarith only [hθ]
  have h3 : 2 * ((L : ℝ) * R) + 1 ≤ 3 * ((L : ℝ) * R) := by linarith only [hLR]
  calc 6 * ((2 * (κ * R) + 1) * (2 * ((L : ℝ) * R) + 1) ^ 2)
      ≤ 6 * ((2 * κ + θ) * R * (3 * ((L : ℝ) * R)) ^ 2) := by gcongr
    _ = 54 * (L : ℝ) ^ 2 * (2 * κ + θ) * (R : ℝ) ^ 3 := by ring

/-- **Theorem 10.1 at one radius, in the units of the text.** The
nearest-neighbour model at `β ≥ 0` with the inputs (I1), the regularity of
the axial pair function, (I5) and the sliding bound with constant `C_s`. Let
`R ≥ 1`, `L ≥ 3`, a rectangle with corners `lo`, `hi` in the cube of radius
`(L - 1) R`, the box `V = Λ_{L R}` in a finite region `Λ`, a set `S` of
observed sites in the cube of radius `(L - 2) R`, a test with `|f| ≤ 1` on
`V`, the penalty `t / X_R`, and real parameters `0 < 2 ρ ≤ κ ≤ 1` with
`69984 C_s² ρ ≤ κ³`, `0 < ρ₁, ρ₂ ≤ 1`, `θ ≥ 1 / R`, with `ρ R, ρ₁ R, ρ₂ R ≥ 2`.
Suppose `t X_{⌊ρ₁ R⌋} ≤ X_R / 2`, `X_{⌊ρ₂ R⌋} ≤ x₂ X_R`, and that the block
sums of the cubes of radius `L R` and `(L + 1) R` are at most `δ (N X)²` and
`δ' (N X)²`, `N = R³`, `X = X_R`. Then the difference of the penalized forms
across the cube cut, less the cut integral, is at most `F N X` with

  `F = (W+1) t W ω + (W+1) (t² W² x₂ c_M + t W √(ξ t e^{2 c_M t})) c_V c_M`
  `      + (W+1) t² W² (216 / ρ₂³) δ`,

where `c_M = 4 C_s L²`, `c_V = 27 L³`, `W = 1 + 2 t c_M (1 + 216 t c_V / ρ₁³)`,
`ξ = x₂ c_M² + (216 / ρ₂³) δ'` and

  `ω = 8 C_s c_V (√(2 c_M³ ξ) / ρ² + 8748 c_M² C_s ρ / κ³) + 54 c_M² L² (2 κ + θ)`.

The three parts of `ω` are the three terms of the bound on `Ω_R` in the
proof of Proposition 8.5: `C ρ⁻² ∫ ℓ p dν`, `C_κ ρ` and `C (κ + 1/R)`. -/
theorem abs_penForm_sub_le_of_scale {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {R L : ℕ} (hR : 1 ≤ R) (hL : 3 ≤ L) {lo hi : Fin 3 → ℝ}
    (hlo : ∀ k, -(((L : ℝ) - 1) * R) ≤ lo k) (hhi : ∀ k, hi k ≤ ((L : ℝ) - 1) * R)
    {Λ S : Finset Site} (hΛ : box (L * R) ⊆ Λ) (hSb : S ⊆ box ((L - 2) * R))
    {t : ℝ} (ht : 0 ≤ t) {f : Site → ℝ} (hf : ∀ a ∈ box (L * R), |f a| ≤ 1)
    {κ ρ ρ₁ ρ₂ θ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hρ : 0 < ρ) (hρκ : 2 * ρ ≤ κ)
    (hρκ3 : 69984 * Cs ^ 2 * ρ ≤ κ ^ 3) (hρ₁ : 0 < ρ₁) (hρ₁1 : ρ₁ ≤ 1) (hρ₂ : 0 < ρ₂)
    (hρ₂1 : ρ₂ ≤ 1) (hRρ : 2 ≤ ρ * R) (hRρ₁ : 2 ≤ ρ₁ * R) (hRρ₂ : 2 ≤ ρ₂ * R)
    (hθ : 1 ≤ θ * R) {x₂ δ δ' : ℝ}
    (htight₁ : t * X β ⌊ρ₁ * (R : ℝ)⌋₊ ≤ X β R / 2)
    (htight₂ : X β ⌊ρ₂ * (R : ℝ)⌋₊ ≤ x₂ * X β R)
    (hδ : blockJ (nnCoupling β) (box (L * R)) ≤ δ * ((R : ℝ) ^ 3 * X β R) ^ 2)
    (hδ' : blockJ (nnCoupling β) (box (L * R + R)) ≤ δ' * ((R : ℝ) ^ 3 * X β R) ^ 2)
    {cM cV Wb ξ ω : ℝ} (hcM : cM = 4 * Cs * (L : ℝ) ^ 2) (hcV : cV = 27 * (L : ℝ) ^ 3)
    (hWb : Wb = 1 + 2 * t * cM * (1 + t * cV * (216 / ρ₁ ^ 3)))
    (hξ : ξ = x₂ * cM ^ 2 + 216 / ρ₂ ^ 3 * δ')
    (hω : ω = 8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 +
        8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) + cM ^ 2 * (54 * (L : ℝ) ^ 2 * (2 * κ + θ))) :
    |penForm (nnCoupling β) Λ (box (L * R)) S (t * (X β R)⁻¹) f -
        penForm (cutCoupling (nnCoupling β) (cubeSites lo hi)) Λ (box (L * R)) S
          (t * (X β R)⁻¹) f -
        cutInt (cutCoupling (nnCoupling β) (cubeSites lo hi)) (nnCoupling β) Λ (box (L * R))
          (fun _ _ _ a z C C' => f a * f z *
            (shellExp (t * (X β R)⁻¹) S C * shellExp (t * (X β R)⁻¹) S C'))| ≤
      ((Wb + 1) * (t * Wb) * ω +
        (Wb + 1) * (t ^ 2 * Wb ^ 2 * x₂ * cM +
          t * Wb * Real.sqrt (ξ * t * Real.exp (2 * cM * t))) * (cV * cM) +
        (Wb + 1) * (t ^ 2 * Wb ^ 2) * (216 / ρ₂ ^ 3 * δ)) * ((R : ℝ) ^ 3 * X β R) := by
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos (one_le_sliding hβ hCs)
  have hXr : 0 < X β R := X_pos hβ R
  have hRr : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hLr : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hN : (0 : ℝ) < (R : ℝ) ^ 3 := by positivity
  have hLR : (1 : ℝ) ≤ (L : ℝ) * R := by nlinarith only [hRr, hLr]
  have hκR : 0 < κ * (R : ℝ) := by positivity
  have hθ0 : 0 ≤ θ := by
    by_contra h
    nlinarith only [not_le.mp h, hRr, hθ]
  -- the natural numbers of the construction
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌊ρ * (R : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = ⌊ρ₁ * (R : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, n₂ = ⌊ρ₂ * (R : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈κ * (R : ℝ)⌉₊ - 1 := ⟨_, rfl⟩
  have hm1 : m + 1 = ⌈κ * (R : ℝ)⌉₊ := by
    rw [hm]
    exact Nat.sub_add_cancel (Nat.ceil_pos.mpr hκR)
  have hmge : κ * R ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [hm1]
    exact Nat.le_ceil _
  have hmlt : (m : ℝ) < κ * R := by
    have h1 : ((m + 1 : ℕ) : ℝ) < κ * R + 1 := by
      rw [hm1]
      exact Nat.ceil_lt_add_one hκR.le
    push_cast at h1
    linarith only [h1]
  have hmR : m + 1 ≤ R := by
    rw [hm1]
    exact Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg R) hκ1)
  have hmRr : (m : ℝ) ≤ R := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast hmR
    push_cast at h1
    linarith only [h1]
  obtain ⟨hs1, hslo, hshi⟩ := floor_scale_bounds hρ hRρ
  rw [← hs] at hs1 hslo hshi
  have hρR : ρ * (R : ℝ) ≤ R :=
    mul_le_of_le_one_left (Nat.cast_nonneg R) (by linarith only [hρκ, hκ1])
  have hsR : (s : ℝ) ≤ R := hshi.trans hρR
  have hsRn : s ≤ R := by exact_mod_cast hsR
  have hs2 : 2 * s ≤ m + 1 := by
    have h1 : 2 * ρ * (R : ℝ) ≤ κ * R := mul_le_mul_of_nonneg_right hρκ (Nat.cast_nonneg R)
    have h2 : (2 : ℝ) * s ≤ ((m + 1 : ℕ) : ℝ) := by linarith only [h1, hshi, hmge]
    exact_mod_cast h2
  -- the endpoints with an intact neighbourhood
  have hSU : S ⊆ box (L * R) :=
    hSb.trans (box_subset (Nat.mul_le_mul_right R (Nat.sub_le L 2)))
  have hTU : S \ cubeShell lo hi (κ * R) ⊆ box (L * R) := Finset.sdiff_subset.trans hSU
  obtain ⟨hball, hcube, hint, hcut⟩ :=
    scale_geometry β hR (by omega) hlo hhi hΛ hSb hmlt hmRr hsR
  -- the sizes
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = X β (2 * (L * R)) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact (X_pos hβ _).le
  have hMle : M ≤ cM * X β R := by
    have h1 := X_mul_le_of_sliding hCs hR (2 * L) (by omega)
    rw [hM, hcM, ← Nat.mul_assoc]
    calc X β (2 * L * R) ≤ Cs * ((2 * L : ℕ) : ℝ) ^ 2 * X β R := h1
      _ = 4 * Cs * (L : ℝ) ^ 2 * X β R := by
          push_cast
          ring
  obtain ⟨Vc, hVc⟩ : ∃ Vc : ℝ, Vc = ((box (L * R)).card : ℝ) := ⟨_, rfl⟩
  have hVc0 : 0 ≤ Vc := by
    rw [hVc]
    exact Nat.cast_nonneg _
  have hVle : Vc ≤ cV * (R : ℝ) ^ 3 := by
    rw [hVc, hcV, card_box]
    push_cast
    have h1 : 2 * ((L : ℝ) * R) + 1 ≤ 3 * ((L : ℝ) * R) := by linarith only [hLR]
    calc (2 * ((L : ℝ) * R) + 1) ^ 3 ≤ (3 * ((L : ℝ) * R)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1 3
      _ = 27 * (L : ℝ) ^ 3 * (R : ℝ) ^ 3 := by ring
  have han₁ : 0 ≤ ax β n₁ := ax_nonneg hβ n₁
  have han₂ : 0 ≤ ax β n₂ := ax_nonneg hβ n₂
  have ha₁ : ax β n₁ * (R : ℝ) ^ 3 ≤ 216 / ρ₁ ^ 3 * X β R := by
    rw [hn₁]
    exact ax_floor_le hβ hS hA hρ₁ hρ₁1 hRρ₁
  have ha₂ : ax β n₂ * (R : ℝ) ^ 3 ≤ 216 / ρ₂ ^ 3 * X β R := by
    rw [hn₂]
    exact ax_floor_le hβ hS hA hρ₂ hρ₂1 hRρ₂
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (X β R)⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact (inv_pos.mpr hXr).le
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 * M * (1 + t * r * Vc * ax β n₁) := ⟨_, rfl⟩
  obtain ⟨Wm, hWm⟩ : ∃ Wm : ℝ, Wm = 1 + t * r * p := ⟨_, rfl⟩
  have hWmle : Wm ≤ Wb := by
    rw [hWm, hp, hWb]
    exact wm_le_core hXr hN hr ht hM0 hMle hVc0 hVle han₁ ha₁
  have hWm0 : 0 ≤ Wm := by
    rw [hWm, hp]
    positivity
  -- the bound of (noise)
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℝ, Ξ = X β n₂ * M ^ 2 +
      ax β n₂ * (blockJ (nnCoupling β) (box (L * R + R)) / ((box R).card : ℝ)) := ⟨_, rfl⟩
  have hB'0 : 0 ≤ blockJ (nnCoupling β) (box (L * R + R)) :=
    blockJ_nonneg (nnCoupling_nonneg hβ) _
  have hXn₂ : 0 ≤ X β n₂ := (X_pos hβ n₂).le
  have hVq : (R : ℝ) ^ 3 ≤ ((box R).card : ℝ) := by
    rw [card_box]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hRr]) 3
  have hΞ0 : 0 ≤ Ξ := by
    rw [hΞ]
    positivity
  have htight₂' : X β n₂ ≤ x₂ * X β R := by
    rw [hn₂]
    exact htight₂
  have hΞle : Ξ ≤ ξ * X β R ^ 3 := by
    rw [hΞ, hξ]
    exact xi_le_core hXr hN hM0 hMle hXn₂ htight₂' han₂ ha₂ hB'0 hδ' hVq
  obtain ⟨εL, hεL⟩ : ∃ εL : ℝ, εL = t * r *
      Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t)) := ⟨_, rfl⟩
  have hεL0 : 0 ≤ εL := by
    rw [hεL]
    positivity
  have hεLle : εL ≤ t * Wb * Real.sqrt (ξ * t * Real.exp (2 * cM * t)) := by
    rw [hεL]
    exact eps_le_core hXr hr ht hMle hWm0 hWmle hΞ0 hΞle
  -- the bound of Lemma 8.4 and the row over the small cube
  obtain ⟨err, herr⟩ : ∃ err : ℝ, err = 324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3 :=
    ⟨_, rfl⟩
  obtain ⟨herr0, hle, hlwge⟩ :=
    scale_row_bounds hβ hCs hR hκ hρ hρκ3 hmge hmR hs1 hsRn hslo hshi herr
  obtain ⟨lw, hlw⟩ : ∃ lw : ℝ, lw = X β s - ((box s).card : ℝ) * err := ⟨_, rfl⟩
  rw [← hlw] at hlwge
  have hlw0 : 0 < lw := lt_of_lt_of_le (by positivity) hlwge
  -- the loss at the endpoint
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℝ, Ω = (Real.sqrt (Vc * M * (2 * M ^ 2 * (Vc * Ξ))) +
      M ^ 2 * (((S \ cubeShell lo hi (κ * R)).card : ℝ) * (((box s).card : ℝ) * err))) / lw +
      M ^ 2 * ((S \ (S \ cubeShell lo hi (κ * R))).card : ℝ) := ⟨_, rfl⟩
  have hTc : ((S \ cubeShell lo hi (κ * R)).card : ℝ) ≤ Vc := by
    rw [hVc]
    exact_mod_cast Finset.card_le_card hTU
  have hST := card_sdiff_cubeShell_le (lo := lo) (hi := hi) hR (by omega) hSU hκ.le hθ
  have hΩle : Ω ≤ ω * ((R : ℝ) ^ 3 * X β R ^ 2) := by
    rw [hΩ, hω]
    exact omega_le_core hXr hN hM0 hMle hVc0 hVle (Nat.cast_nonneg _) hTc hΞ0 hΞle hCs0 hρ hκ
      (mul_nonneg (Nat.cast_nonneg _) herr0) hle hlwge (Nat.cast_nonneg _) hST
  have hω0 : 0 ≤ ω := by
    have hcM0 : 0 ≤ cM := by
      rw [hcM]
      positivity
    have hcV0 : 0 ≤ cV := by
      rw [hcV]
      positivity
    rw [hω]
    positivity
  have hζ₁ : t * r * X β n₁ ≤ 1 / 2 := by
    rw [hr, hn₁]
    calc t * (X β R)⁻¹ * X β ⌊ρ₁ * (R : ℝ)⌋₊
        = t * X β ⌊ρ₁ * (R : ℝ)⌋₊ * (X β R)⁻¹ := by ring
      _ ≤ X β R / 2 * (X β R)⁻¹ := mul_le_mul_of_nonneg_right htight₁ (inv_pos.mpr hXr).le
      _ = 1 / 2 := by rw [div_mul_eq_mul_div, mul_inv_cancel₀ hXr.ne']
  subst hVc
  have key := abs_penForm_sub_le_of_intact hβ hS hA hD hCs
    (fun e => cutCoupling_nonneg (nnCoupling_nonneg hβ) (cubeSites lo hi) e)
    (fun e => cutCoupling_le (nnCoupling_nonneg hβ) (cubeSites lo hi) e) (fun e => le_rfl) hΛ hSU
    (fun u v _ hne => hcut u v hne) hTU hs2 hball hcube hint hr0 ht hf n₁ n₂ R hζ₁ hM hp hWm hΞ
    hεL herr hlw hlw0 hΩ
  subst hr
  refine key.trans ?_
  exact scale_core hXr hN rfl ht hM0 hMle hVc0 hVle hWm0 hWmle hXn₂ htight₂' han₂ ha₂
    (blockJ_nonneg (nnCoupling_nonneg hβ) _) hδ hΩle hεLle hεL0 hω0

/-! ### Tightness and small block sums along a sequence of radii -/

/-- (tight) of Corollary 7.2 along a sequence of radii `R n`: for every
`ε > 0` there is `ρ > 0` with `X_{⌊ρ R⌋} ≤ ε X_R` at all large `n`. -/
def TightAlong (β : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ᶠ n in atTop, X β ⌊ρ * (R n : ℝ)⌋₊ ≤ ε * X β (R n)

/-- The block sums are small along a sequence of radii: for every fixed `L`,
`J(Y, Y, Y, Y) = o((N X)²)` for `Y` the indicator of the cube of radius
`L R`. -/
def BlockSmallAlong (β : ℝ) (R : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, Tendsto (fun n => blockJ (nnCoupling β) (box (L * R n)) /
    ((R n : ℝ) ^ 3 * X β (R n)) ^ 2) atTop (𝓝 0)

/-- In (tight) the number `ρ` can be taken below any given positive
number. -/
theorem TightAlong.exists_le {β : ℝ} {R : ℕ → ℕ} (h : TightAlong β R) (hβ : 0 ≤ β) {ε : ℝ}
    (hε : 0 < ε) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ᶠ n in atTop, X β ⌊ρ * (R n : ℝ)⌋₊ ≤ ε * X β (R n) := by
  obtain ⟨ρ, hρ, hev⟩ := h ε hε
  refine ⟨min ρ ρ₀, lt_min hρ hρ₀, min_le_right _ _, ?_⟩
  filter_upwards [hev] with n hn
  refine (X_mono hβ (Nat.floor_mono ?_)).trans hn
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)

/-- **The block sums along a sequence on which the pointwise bound fails.**
At a coupling with the inputs (I1)–(I3): along radii `2^{j_n}` that satisfy
(20), with `j_n → ∞` and four sites of diameter at most `κ 2^{j_n}` whose
fourth function divided by `(X / N)²` tends to zero, the block sums of every
fixed multiple of the radius are `o((N X)²)`. This is the use of the block
bound (18) at the start of Section 6. -/
theorem blockSmallAlong_of_quartets {β : ℝ} (hβ : 0 < β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (hsc : ∀ n, IsScale β (j n)) {κ : ℝ}
    {x : ℕ → Fin 4 → Site}
    (hx : ∀ n a b i, |((x n a i - x n b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j n)
    (hJ : Tendsto (fun n => J β (x n 0) (x n 1) (x n 2) (x n 3) /
      (X β (2 ^ j n) / ((2 : ℝ) ^ j n) ^ 3) ^ 2) atTop (𝓝 0)) :
    BlockSmallAlong β fun n => 2 ^ j n := by
  intro L
  show Tendsto (fun n => blockJ (nnCoupling β) (box (L * 2 ^ j n)) /
    (((2 ^ j n : ℕ) : ℝ) ^ 3 * X β (2 ^ j n)) ^ 2) atTop (𝓝 0)
  obtain ⟨C, -, hC⟩ := block_scale_of_inputs hβ hS hT hSl κ (l₀ := 2 * L + 1) (by omega)
  have hlim : Tendsto (fun n => C * (J β (x n 0) (x n 1) (x n 2) (x n 3) /
      (X β (2 ^ j n) / ((2 : ℝ) ^ j n) ^ 3) ^ 2)) atTop (𝓝 0) := by
    have h := hJ.const_mul C
    rwa [mul_zero] at h
  have hnn : ∀ n, 0 ≤ blockJ (nnCoupling β) (box (L * 2 ^ j n)) /
      (((2 ^ j n : ℕ) : ℝ) ^ 3 * X β (2 ^ j n)) ^ 2 := fun n =>
    div_nonneg (blockJ_nonneg (nnCoupling_nonneg hβ.le) _) (sq_nonneg _)
  have h4 : Tendsto (fun n => (blockJ (nnCoupling β) (box (L * 2 ^ j n)) /
      (((2 ^ j n : ℕ) : ℝ) ^ 3 * X β (2 ^ j n)) ^ 2) ^ 4) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => pow_nonneg (hnn n) 4) ?_
    filter_upwards [hj.eventually_ge_atTop 1] with n hn
    have e8 : ((2 : ℝ) ^ j n) ^ 3 = (8 : ℝ) ^ j n := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have ec : ((2 ^ j n : ℕ) : ℝ) = (2 : ℝ) ^ j n := by norm_cast
    have hle : L * 2 ^ j n ≤ (2 * L + 1) * 2 ^ (j n - 1) := by
      have e' : 2 ^ j n = 2 * 2 ^ (j n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      calc L * 2 ^ j n = 2 * L * 2 ^ (j n - 1) := by
            rw [e']
            ring
        _ ≤ (2 * L + 1) * 2 ^ (j n - 1) := Nat.mul_le_mul_right _ (by omega)
    have h := hC (j n) hn (hsc n) (L * 2 ^ j n) hle (x n) (hx n)
    have hXp : 0 < X β (2 ^ j n) := X_pos hβ.le _
    have hP : 0 < (8 : ℝ) ^ j n * X β (2 ^ j n) := by positivity
    have hg : 0 < (X β (2 ^ j n) / (8 : ℝ) ^ j n) ^ 2 := by positivity
    have hP8 : ((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 8 ≠ 0 := (pow_pos hP 8).ne'
    have h' : blockJ (nnCoupling β) (box (L * 2 ^ j n)) ^ 4 ≤
        C * ((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 8 * J β (x n 0) (x n 1) (x n 2) (x n 3) /
          (X β (2 ^ j n) / (8 : ℝ) ^ j n) ^ 2 := by
      rw [le_div_iff₀ hg]
      exact h
    show (blockJ (nnCoupling β) (box (L * 2 ^ j n)) /
        (((2 ^ j n : ℕ) : ℝ) ^ 3 * X β (2 ^ j n)) ^ 2) ^ 4 ≤
      C * (J β (x n 0) (x n 1) (x n 2) (x n 3) / (X β (2 ^ j n) / ((2 : ℝ) ^ j n) ^ 3) ^ 2)
    rw [ec, e8]
    calc (blockJ (nnCoupling β) (box (L * 2 ^ j n)) /
          ((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 2) ^ 4
        = blockJ (nnCoupling β) (box (L * 2 ^ j n)) ^ 4 /
            ((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 8 := by rw [div_pow, ← pow_mul]
      _ ≤ C * ((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 8 * J β (x n 0) (x n 1) (x n 2) (x n 3) /
            (X β (2 ^ j n) / (8 : ℝ) ^ j n) ^ 2 / ((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 8 :=
          div_le_div₀ ((pow_nonneg (blockJ_nonneg (nnCoupling_nonneg hβ.le) _) 4).trans h') h'
            (pow_pos hP 8) le_rfl
      _ = C * (J β (x n 0) (x n 1) (x n 2) (x n 3) / (X β (2 ^ j n) / (8 : ℝ) ^ j n) ^ 2) *
            (((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 8 / ((8 : ℝ) ^ j n * X β (2 ^ j n)) ^ 8) := by
          ring
      _ = C * (J β (x n 0) (x n 1) (x n 2) (x n 3) / (X β (2 ^ j n) / (8 : ℝ) ^ j n) ^ 2) := by
          rw [div_self hP8, mul_one]
  have h5 := (Real.continuous_sqrt.tendsto _).comp ((Real.continuous_sqrt.tendsto _).comp h4)
  rw [Real.sqrt_zero, Real.sqrt_zero] at h5
  refine h5.congr fun n => ?_
  simp only [Function.comp_apply]
  exact sqrt_sqrt_pow_four (hnn n)

/-- (tight) passes to subsequences. -/
theorem TightAlong.comp {β : ℝ} {R : ℕ → ℕ} (h : TightAlong β R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TightAlong β (R ∘ φ) := fun ε hε => by
  obtain ⟨ρ, hρ, hev⟩ := h ε hε
  exact ⟨ρ, hρ, hφ.eventually hev⟩

/-- Smallness of the block sums passes to subsequences. -/
theorem BlockSmallAlong.comp {β : ℝ} {R : ℕ → ℕ} (h : BlockSmallAlong β R) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : BlockSmallAlong β (R ∘ φ) := fun L => (h L).comp hφ

/-- **The quartets of the argument by contradiction** (start of Section 6).
If the pointwise bound (3) fails on the radii that satisfy (20), there are
`κ > 0`, radii `2^{j_n}` that satisfy (20) with `j_n → ∞`, and four sites of
diameter at most `κ 2^{j_n}` whose fourth function divided by `(X / N)²`
tends to zero. -/
theorem exists_quartets_of_not_pointwiseOn {β : ℝ} (hβ : 0 ≤ β)
    (h : ¬ PointwiseOn β (IsScale β)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ (j : ℕ → ℕ) (x : ℕ → Fin 4 → Site), Tendsto j atTop atTop ∧
      (∀ n, IsScale β (j n)) ∧
      (∀ n a b i, |((x n a i - x n b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j n) ∧
      Tendsto (fun n => J β (x n 0) (x n 1) (x n 2) (x n 3) /
        (X β (2 ^ j n) / ((2 : ℝ) ^ j n) ^ 3) ^ 2) atTop (𝓝 0) := by
  unfold PointwiseOn at h
  push Not at h
  obtain ⟨κ, hκ, hfail⟩ := h
  have hstep : ∀ n : ℕ, ∃ j, n ≤ j ∧ IsScale β j ∧ ∃ x : Fin 4 → Site,
      (∀ a b i, |((x a i - x b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j) ∧
      J β (x 0) (x 1) (x 2) (x 3) <
        1 / ((n : ℝ) + 1) * (X β (2 ^ j) / ((2 : ℝ) ^ j) ^ 3) ^ 2 :=
    fun n => hfail (1 / ((n : ℝ) + 1)) (by positivity) n
  choose j hjn hsc x hx hJ using hstep
  refine ⟨κ, hκ, j, x, tendsto_atTop_mono hjn tendsto_id, hsc, hx, ?_⟩
  have hpos : ∀ n, 0 < (X β (2 ^ j n) / ((2 : ℝ) ^ j n) ^ 3) ^ 2 := fun n => by
    have hX := X_pos hβ (2 ^ j n)
    positivity
  exact squeeze_zero (fun n => div_nonneg (J_nonneg hβ _ _ _ _) (hpos n).le)
    (fun n => (div_le_iff₀ (hpos n)).mpr (hJ n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The sequence of the argument by contradiction** (start of Section 6).
At a coupling with the inputs (I1)–(I3): if the pointwise bound (3) fails on
the radii that satisfy (20), there are such radii `2^{j_n}`, `j_n → ∞`, along
which the block sums of every fixed multiple of the radius are `o((N X)²)`.
Sections 6 to 11 of the text work on a subsequence of this sequence. -/
theorem exists_blockSmallAlong_of_not_pointwiseOn {β : ℝ} (hβ : 0 < β)
    (hS : SpatialComparison β) (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β')
    (hSl : SlidingBound β) (h : ¬ PointwiseOn β (IsScale β)) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ (∀ n, IsScale β (j n)) ∧
      BlockSmallAlong β fun n => 2 ^ j n := by
  obtain ⟨κ, -, j, x, hj, hsc, hx, hJ⟩ := exists_quartets_of_not_pointwiseOn hβ.le h
  exact ⟨j, hj, hsc, blockSmallAlong_of_quartets hβ hS hT hSl hj hsc hx hJ⟩

/-! ### Theorem 10.1 -/

/-- **Theorem 10.1 (the second variance comparison).** The nearest-neighbour
model at `β ≥ 0` with the inputs (I1), the regularity of the axial pair
function, (I5) and the sliding bound (I3). Let `R n → ∞` be radii along which
(tight) holds and the block sums are small. Fix `L ≥ 3`, a rectangle with
corners `a`, `b` in the cube of radius `L - 1`, and `t ≥ 0`. For every
`ε > 0`, at all large `n`: for every finite region `Λ` that contains the box
`V = Λ_{L R}`, every set `S` of observed sites in the cube of radius
`(L - 2) R`, and every test with `|f| ≤ 1` on `V`,

  `|P_t¹(f, f) - P_t⁰(f, f) - ∫ f_a f_z e^{-t (|C ∩ S| + |C' ∩ S|) / X} dν| ≤ ε N X`,

where `P_t¹` belongs to the nearest-neighbour couplings, `P_t⁰` to the
couplings cut along the rectangle scaled by `R`, the penalty is `t / X_R`, and
the integral is against the measure `ν` before its normalization by
`(N X)⁻¹`. This is (inc) of the text, uniformly in the region, the observed
set and the test. -/
theorem eventually_abs_penForm_sub_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) (hSl : SlidingBound β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hT : TightAlong β R)
    (hB : BlockSmallAlong β R) {L : ℕ} (hL : 3 ≤ L) {a b : Fin 3 → ℝ}
    (hab : ∀ k, -((L : ℝ) - 1) ≤ a k ∧ b k ≤ (L : ℝ) - 1) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Λ S : Finset Site) (f : Site → ℝ), box (L * R n) ⊆ Λ →
      S ⊆ box ((L - 2) * R n) → (∀ x ∈ box (L * R n), |f x| ≤ 1) →
      |penForm (nnCoupling β) Λ (box (L * R n)) S (t * (X β (R n))⁻¹) f -
          penForm (cutCoupling (nnCoupling β)
            (cubeSites (fun k => (R n : ℝ) * a k) fun k => (R n : ℝ) * b k)) Λ
            (box (L * R n)) S (t * (X β (R n))⁻¹) f -
          cutInt (cutCoupling (nnCoupling β)
            (cubeSites (fun k => (R n : ℝ) * a k) fun k => (R n : ℝ) * b k))
            (nnCoupling β) Λ (box (L * R n))
            (fun _ _ _ x z C C' => f x * f z *
              (shellExp (t * (X β (R n))⁻¹) S C * shellExp (t * (X β (R n))⁻¹) S C'))| ≤
        ε * ((R n : ℝ) ^ 3 * X β (R n)) := by
  obtain ⟨Cs, hCs⟩ := hSl
  have hCs1 : 1 ≤ Cs := one_le_sliding hβ hCs
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos hCs1
  obtain ⟨cM, hcM⟩ : ∃ cM : ℝ, cM = 4 * Cs * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨cV, hcV⟩ : ∃ cV : ℝ, cV = 27 * (L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hcM0 : 0 ≤ cM := by
    rw [hcM]
    positivity
  have hcV0 : 0 ≤ cV := by
    rw [hcV]
    positivity
  have hε6 : 0 < ε / 6 := by positivity
  -- the rows of `P_t`: the first use of (tight)
  obtain ⟨ρ₁, hρ₁, hρ₁1, hev₁⟩ := hT.exists_le hβ (ε := 1 / (2 * t + 1)) (by positivity) one_pos
  obtain ⟨Wb, hWb⟩ : ∃ Wb : ℝ, Wb = 1 + 2 * t * cM * (1 + t * cV * (216 / ρ₁ ^ 3)) :=
    ⟨_, rfl⟩
  have hWb0 : 0 ≤ Wb := by
    rw [hWb]
    positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (2 * cM * t) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact (Real.exp_pos _).le
  -- the distance from the cut
  obtain ⟨κ, hκ, hκ1, hκε⟩ := exists_pos_le_mul_le
    (c := (Wb + 1) * (t * Wb) * (cM ^ 2 * (54 * (L : ℝ) ^ 2 * 2))) (by positivity) hε6 one_pos
  obtain ⟨θ, hθ, -, hθε⟩ := exists_pos_le_mul_le
    (c := (Wb + 1) * (t * Wb) * (cM ^ 2 * (54 * (L : ℝ) ^ 2))) (by positivity) hε6 one_pos
  -- the radius of the small cube
  obtain ⟨ρ, hρ, hρu, hρε⟩ := exists_pos_le_mul_le
    (c := (Wb + 1) * (t * Wb) * (8 * Cs * cV * (8748 * cM ^ 2 * Cs)) / κ ^ 3) (by positivity)
    hε6 (u := min (κ / 2) (κ ^ 3 / (69984 * Cs ^ 2))) (lt_min (by positivity) (by positivity))
  have hρκ : 2 * ρ ≤ κ := by
    have h1 := hρu.trans (min_le_left _ _)
    linarith
  have hρκ3 : 69984 * Cs ^ 2 * ρ ≤ κ ^ 3 := by
    have h1 := (le_div_iff₀ (by positivity)).mp (hρu.trans (min_le_right _ _))
    linarith
  -- the size allowed for the bound of (noise)
  obtain ⟨s₀, hs₀, -, hs₀ε⟩ := exists_pos_le_mul_le
    (c := (Wb + 1) * (t * Wb) * (8 * Cs * cV * (Real.sqrt (2 * cM ^ 3) / ρ ^ 2)) +
      (Wb + 1) * (t * Wb * Real.sqrt (t * E)) * (cV * cM)) (by positivity) hε6 one_pos
  -- the second use of (tight)
  obtain ⟨D, hD'⟩ : ∃ D : ℝ, D = (Wb + 1) * (t ^ 2 * Wb ^ 2 * cM) * (cV * cM) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD']
    positivity
  obtain ⟨e₂, he₂, -, he₂c⟩ := exists_pos_le_mul_le (c := cM ^ 2 + D) (by positivity)
    (ε := min (s₀ ^ 2 / 2) (ε / 6)) (lt_min (by positivity) hε6) one_pos
  obtain ⟨ρ₂, hρ₂, hρ₂1, hev₂⟩ := hT.exists_le hβ he₂ one_pos
  -- the sizes allowed for the block sums
  obtain ⟨η₂, hη₂, -, hη₂c⟩ := exists_pos_le_mul_le (c := 216 / ρ₂ ^ 3) (by positivity)
    (ε := s₀ ^ 2 / 2) (by positivity) one_pos
  obtain ⟨η₁, hη₁, -, hη₁c⟩ := exists_pos_le_mul_le
    (c := (Wb + 1) * (t ^ 2 * Wb ^ 2) * (216 / ρ₂ ^ 3)) (by positivity) hε6 one_pos
  -- the number `F` of `abs_penForm_sub_le_of_scale` is at most `ε`
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = e₂ * cM ^ 2 + 216 / ρ₂ ^ 3 * η₂ := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = 8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 +
      8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) + cM ^ 2 * (54 * (L : ℝ) ^ 2 * (2 * κ + θ)) := ⟨_, rfl⟩
  have hξ0 : 0 ≤ ξ := by
    rw [hξ]
    positivity
  have he₂1 : cM ^ 2 * e₂ ≤ s₀ ^ 2 / 2 := by
    have h1 := he₂c.trans (min_le_left _ _)
    linarith [mul_nonneg hD0 he₂.le]
  have he₂2 : D * e₂ ≤ ε / 6 := by
    have h1 := he₂c.trans (min_le_right _ _)
    linarith [mul_nonneg (sq_nonneg cM) he₂.le]
  have hξle : ξ ≤ s₀ ^ 2 := by
    rw [hξ]
    linarith
  have hsq : Real.sqrt ξ ≤ s₀ := (Real.sqrt_le_sqrt hξle).trans_eq (Real.sqrt_sq hs₀.le)
  have hq1 : Real.sqrt (2 * cM ^ 3 * ξ) ≤ Real.sqrt (2 * cM ^ 3) * s₀ := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hq2 : Real.sqrt (ξ * t * E) ≤ Real.sqrt (t * E) * s₀ := by
    rw [mul_assoc, Real.sqrt_mul hξ0, mul_comm]
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hF : (Wb + 1) * (t * Wb) * ω +
      (Wb + 1) * (t ^ 2 * Wb ^ 2 * e₂ * cM + t * Wb * Real.sqrt (ξ * t * E)) * (cV * cM) +
      (Wb + 1) * (t ^ 2 * Wb ^ 2) * (216 / ρ₂ ^ 3 * η₁) ≤ ε := by
    rw [hω]
    calc (Wb + 1) * (t * Wb) * (8 * Cs * cV * (Real.sqrt (2 * cM ^ 3 * ξ) / ρ ^ 2 +
              8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) + cM ^ 2 * (54 * (L : ℝ) ^ 2 * (2 * κ + θ))) +
          (Wb + 1) * (t ^ 2 * Wb ^ 2 * e₂ * cM + t * Wb * Real.sqrt (ξ * t * E)) * (cV * cM) +
          (Wb + 1) * (t ^ 2 * Wb ^ 2) * (216 / ρ₂ ^ 3 * η₁)
        ≤ (Wb + 1) * (t * Wb) * (8 * Cs * cV * (Real.sqrt (2 * cM ^ 3) * s₀ / ρ ^ 2 +
              8748 * cM ^ 2 * Cs * (ρ / κ ^ 3)) + cM ^ 2 * (54 * (L : ℝ) ^ 2 * (2 * κ + θ))) +
          (Wb + 1) * (t ^ 2 * Wb ^ 2 * e₂ * cM + t * Wb * (Real.sqrt (t * E) * s₀)) *
            (cV * cM) +
          (Wb + 1) * (t ^ 2 * Wb ^ 2) * (216 / ρ₂ ^ 3 * η₁) := by gcongr
      _ = ((Wb + 1) * (t * Wb) * (8 * Cs * cV * (Real.sqrt (2 * cM ^ 3) / ρ ^ 2)) +
              (Wb + 1) * (t * Wb * Real.sqrt (t * E)) * (cV * cM)) * s₀ +
            (Wb + 1) * (t * Wb) * (8 * Cs * cV * (8748 * cM ^ 2 * Cs)) / κ ^ 3 * ρ +
            (Wb + 1) * (t * Wb) * (cM ^ 2 * (54 * (L : ℝ) ^ 2 * 2)) * κ +
            (Wb + 1) * (t * Wb) * (cM ^ 2 * (54 * (L : ℝ) ^ 2)) * θ +
            D * e₂ + (Wb + 1) * (t ^ 2 * Wb ^ 2) * (216 / ρ₂ ^ 3) * η₁ := by
          rw [hD']
          ring
      _ ≤ ε / 6 + ε / 6 + ε / 6 + ε / 6 + ε / 6 + ε / 6 :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hs₀ε hρε) hκε) hθε) he₂2)
            hη₁c
      _ = ε := by ring
  -- all large `n`
  have hRr : ∀ c : ℝ, ∀ᶠ n in atTop, c ≤ (R n : ℝ) := fun c =>
    (tendsto_natCast_atTop_atTop.comp hR).eventually_ge_atTop c
  have hδ₁ : ∀ᶠ n in atTop, blockJ (nnCoupling β) (box (L * R n)) /
      ((R n : ℝ) ^ 3 * X β (R n)) ^ 2 < η₁ := (tendsto_order.1 (hB L)).2 η₁ hη₁
  have hδ₂ : ∀ᶠ n in atTop, blockJ (nnCoupling β) (box ((L + 1) * R n)) /
      ((R n : ℝ) ^ 3 * X β (R n)) ^ 2 < η₂ := (tendsto_order.1 (hB (L + 1))).2 η₂ hη₂
  filter_upwards [hev₁, hev₂, hδ₁, hδ₂, hRr (2 / ρ + 2 / ρ₁ + 2 / ρ₂ + 1 / θ + 1)] with
    n h1 h2 h3 h4 h5
  intro Λ S f hΛ hSb hf
  have hp0 : (0 : ℝ) ≤ 2 / ρ := by positivity
  have hp1 : (0 : ℝ) ≤ 2 / ρ₁ := by positivity
  have hp2 : (0 : ℝ) ≤ 2 / ρ₂ := by positivity
  have hp3 : (0 : ℝ) ≤ 1 / θ := by positivity
  have hRn1 : (1 : ℝ) ≤ (R n : ℝ) := by linarith
  have hRn : 1 ≤ R n := by exact_mod_cast hRn1
  have hXr : 0 < X β (R n) := X_pos hβ _
  have hRρ : 2 ≤ ρ * (R n : ℝ) := by
    have h6 : 2 / ρ ≤ (R n : ℝ) := by linarith
    rwa [div_le_iff₀ hρ, mul_comm] at h6
  have hRρ₁ : 2 ≤ ρ₁ * (R n : ℝ) := by
    have h6 : 2 / ρ₁ ≤ (R n : ℝ) := by linarith
    rwa [div_le_iff₀ hρ₁, mul_comm] at h6
  have hRρ₂ : 2 ≤ ρ₂ * (R n : ℝ) := by
    have h6 : 2 / ρ₂ ≤ (R n : ℝ) := by linarith
    rwa [div_le_iff₀ hρ₂, mul_comm] at h6
  have hθR : 1 ≤ θ * (R n : ℝ) := by
    have h6 : 1 / θ ≤ (R n : ℝ) := by linarith
    rwa [div_le_iff₀ hθ, mul_comm] at h6
  have hlo : ∀ k, -(((L : ℝ) - 1) * (R n : ℝ)) ≤ (R n : ℝ) * a k := fun k => by
    have h6 := mul_le_mul_of_nonneg_left (hab k).1 (Nat.cast_nonneg (α := ℝ) (R n))
    linarith
  have hhi : ∀ k, (R n : ℝ) * b k ≤ ((L : ℝ) - 1) * (R n : ℝ) := fun k => by
    have h6 := mul_le_mul_of_nonneg_left (hab k).2 (Nat.cast_nonneg (α := ℝ) (R n))
    linarith
  have htight₁ : t * X β ⌊ρ₁ * (R n : ℝ)⌋₊ ≤ X β (R n) / 2 := by
    have h6 : t * (1 / (2 * t + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc t * X β ⌊ρ₁ * (R n : ℝ)⌋₊ ≤ t * (1 / (2 * t + 1) * X β (R n)) :=
          mul_le_mul_of_nonneg_left h1 ht
      _ = t * (1 / (2 * t + 1)) * X β (R n) := by ring
      _ ≤ 1 / 2 * X β (R n) := mul_le_mul_of_nonneg_right h6 hXr.le
      _ = X β (R n) / 2 := by ring
  have hP : (0 : ℝ) < ((R n : ℝ) ^ 3 * X β (R n)) ^ 2 := by positivity
  have hδa : blockJ (nnCoupling β) (box (L * R n)) ≤ η₁ * ((R n : ℝ) ^ 3 * X β (R n)) ^ 2 :=
    ((div_lt_iff₀ hP).mp h3).le
  have hδb : blockJ (nnCoupling β) (box (L * R n + R n)) ≤
      η₂ * ((R n : ℝ) ^ 3 * X β (R n)) ^ 2 := by
    have e : (L + 1) * R n = L * R n + R n := by ring
    rw [e] at h4
    exact ((div_lt_iff₀ hP).mp h4).le
  have key := abs_penForm_sub_le_of_scale hβ hS hA hD hCs hRn hL hlo hhi hΛ hSb ht hf hκ hκ1 hρ
    hρκ hρκ3 hρ₁ hρ₁1 hρ₂ hρ₂1 hRρ hRρ₁ hRρ₂ hθR htight₁ h2 hδa hδb hcM hcV hWb hξ hω
  rw [← hE] at key
  exact key.trans (mul_le_mul_of_nonneg_right hF (by positivity))

/-- **The lower limit in Theorem 10.1.** In the setting of
`eventually_abs_penForm_sub_le`, for a nonnegative test at most one on the
box, `P_t⁰(f, f) ≤ P_t¹(f, f) + ε N X` at all large `n`: the left side of
(inc) has nonnegative lower limit, uniformly in the region, the observed
set and the test. -/
theorem eventually_penForm_le_add {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) (hSl : SlidingBound β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hT : TightAlong β R)
    (hB : BlockSmallAlong β R) {L : ℕ} (hL : 3 ≤ L) {a b : Fin 3 → ℝ}
    (hab : ∀ k, -((L : ℝ) - 1) ≤ a k ∧ b k ≤ (L : ℝ) - 1) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Λ S : Finset Site) (f : Site → ℝ), box (L * R n) ⊆ Λ →
      S ⊆ box ((L - 2) * R n) → (∀ x, 0 ≤ f x) → (∀ x ∈ box (L * R n), f x ≤ 1) →
      penForm (cutCoupling (nnCoupling β)
          (cubeSites (fun k => (R n : ℝ) * a k) fun k => (R n : ℝ) * b k)) Λ
          (box (L * R n)) S (t * (X β (R n))⁻¹) f ≤
        penForm (nnCoupling β) Λ (box (L * R n)) S (t * (X β (R n))⁻¹) f +
          ε * ((R n : ℝ) ^ 3 * X β (R n)) := by
  filter_upwards [eventually_abs_penForm_sub_le hβ hS hA hD hSl hR hT hB hL hab ht hε] with n hn
  intro Λ S f hΛ hSb hf0 hf1
  have h1 := hn Λ S f hΛ hSb fun x hx => by
    rw [abs_of_nonneg (hf0 x)]
    exact hf1 x hx
  have h2 : 0 ≤ cutInt (cutCoupling (nnCoupling β)
      (cubeSites (fun k => (R n : ℝ) * a k) fun k => (R n : ℝ) * b k))
      (nnCoupling β) Λ (box (L * R n))
      (fun _ _ _ x z C C' => f x * f z *
        (shellExp (t * (X β (R n))⁻¹) S C * shellExp (t * (X β (R n))⁻¹) S C')) :=
    cutInt_nonneg (fun e => cutCoupling_nonneg (nnCoupling_nonneg hβ) _ e)
      (fun e => cutCoupling_le (nnCoupling_nonneg hβ) _ e) Λ _
      fun _ _ _ _ x z C C' => mul_nonneg (mul_nonneg (hf0 x) (hf0 z))
        (mul_nonneg (shellExp_pos _ S C).le (shellExp_pos _ S C').le)
  have h3 := (abs_le.mp h1).1
  linarith

end HigherVoa.Ising
