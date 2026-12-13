module

public import HigherVoa.Ising.Field
public import HigherVoa.Ising.Bulk

/-!
# Lemma 8.4: the pair function of a free cube

Lemma 8.4 compares the pair function on a graph containing an intact cube of
radius `m` about `z` with that of the free state. From `z` to any site within
`m/2`, the difference is at most `C X_m / m³`.

The proof grows the free cube to the whole lattice. A step adjoins the plane
of sites next to one face and the mirror image of the rectangle beyond it.
By the reflection step of `HigherVoa.Ising.Field` the pair function grows by
at most the pair function with the second site reflected, which the spatial
comparison bounds by the axial pair function at twice the distance to the
plane. The enlargements double the distances, and the sliding bound makes
the increments summable.

Here each round enlarges the upper end and then the lower end of one
coordinate, and the rounds go through the three coordinates. The manuscript
alternates the ends between successive rounds. The distances to the planes
are bounded below by the same powers of two, up to the constant.

## Main definitions

* `Ising.reflect i c`: the reflection of the coordinate `i` through the
  plane `x_i = c`.
* `Ising.rect lo hi`: the rectangle `∏ [lo_j, hi_j]`.
* `Ising.ext M n`: the distances from the origin to the planes next to the
  lower and the upper face after `n` rounds, starting from `(M, M)`.

## Main statements

* `Ising.pair_rect_step`: one enlargement of a rectangle, from the input of
  Ding, Song and Sun and the spatial comparison.
* `Ising.G_le_pair_box_add`: Lemma 8.4 at the origin.
  `G(x, y) ≤ ⟨σ_x σ_y⟩_{Λ_m} + 324 C X_{m+1} / (m+1)³` for `x`, `y` in the
  cube of radius `h` with `2h ≤ m + 1`; `C` is the constant of the sliding
  bound.
* `Ising.G_le_pair_of_intact`: the same on any finite region and for any
  nonnegative couplings that agree with the nearest-neighbour couplings on
  the cube of radius `m` about `z`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### Reflections -/

/-- The reflection of the coordinate `i` through the plane `x_i = c`. -/
def reflect (i : Fin 3) (c : ℤ) : Site ≃ Site where
  toFun x := Function.update x i (2 * c - x i)
  invFun x := Function.update x i (2 * c - x i)
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

theorem reflect_apply_self (i : Fin 3) (c : ℤ) (x : Site) : reflect i c x i = 2 * c - x i :=
  Function.update_self i _ x

theorem reflect_apply_ne (c : ℤ) (x : Site) {i j : Fin 3} (h : j ≠ i) : reflect i c x j = x j :=
  Function.update_of_ne h _ x

theorem reflect_symm_apply_self (i : Fin 3) (c : ℤ) (x : Site) :
    (reflect i c).symm x i = 2 * c - x i :=
  Function.update_self i _ x

theorem reflect_symm_apply_ne (c : ℤ) (x : Site) {i j : Fin 3} (h : j ≠ i) :
    (reflect i c).symm x j = x j :=
  Function.update_of_ne h _ x

theorem dist1_reflect (i : Fin 3) (c : ℤ) (x y : Site) :
    dist1 (reflect i c x) (reflect i c y) = dist1 x y := by
  unfold dist1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · rw [h, reflect_apply_self, reflect_apply_self,
      show 2 * c - x i - (2 * c - y i) = -(x i - y i) by ring, abs_neg]
  · rw [reflect_apply_ne c x h, reflect_apply_ne c y h]

/-! ### Rectangles -/

/-- The rectangle of the sites `x` with `lo j ≤ x j ≤ hi j` in each
coordinate. -/
def rect (lo hi : Site) : Finset Site := Fintype.piFinset fun j => Finset.Icc (lo j) (hi j)

theorem mem_rect {lo hi x : Site} : x ∈ rect lo hi ↔ ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by
  simp only [rect, Fintype.mem_piFinset, Finset.mem_Icc]

theorem mem_rect_split {lo hi x : Site} (i : Fin 3) :
    x ∈ rect lo hi ↔ (lo i ≤ x i ∧ x i ≤ hi i) ∧ ∀ j, j ≠ i → lo j ≤ x j ∧ x j ≤ hi j := by
  rw [mem_rect]
  refine ⟨fun h => ⟨h i, fun j _ => h j⟩, fun h j => ?_⟩
  by_cases hj : j = i
  · rw [hj]
    exact h.1
  · exact h.2 j hj

theorem mem_rect_update {lo hi x : Site} (i : Fin 3) (p q : ℤ) :
    x ∈ rect (Function.update lo i p) (Function.update hi i q) ↔
      (p ≤ x i ∧ x i ≤ q) ∧ ∀ j, j ≠ i → lo j ≤ x j ∧ x j ≤ hi j := by
  rw [mem_rect_split i, Function.update_self, Function.update_self]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [Function.update_of_ne hj, Function.update_of_ne hj]

theorem mem_rect_reflect_symm {lo hi x : Site} (i : Fin 3) (c : ℤ) :
    (reflect i c).symm x ∈ rect lo hi ↔
      (lo i ≤ 2 * c - x i ∧ 2 * c - x i ≤ hi i) ∧ ∀ j, j ≠ i → lo j ≤ x j ∧ x j ≤ hi j := by
  rw [mem_rect_split i, reflect_symm_apply_self]
  refine and_congr_right fun _ => forall₂_congr fun j hj => ?_
  rw [reflect_symm_apply_ne c x hj]

/-- A rectangle enlarged at one end of the coordinate `i`: the old rectangle,
the plane `x_i = c` next to that face, and the mirror image of the old
rectangle. In the first case of `hc` the upper end is enlarged, in the second
the lower end. -/
theorem rect_step {lo hi : Site} (i : Fin 3) {c p' q' : ℤ} (hlh : lo i ≤ hi i)
    (hc : (p' = lo i ∧ q' = 2 * c - lo i ∧ c = hi i + 1) ∨
      (q' = hi i ∧ p' = 2 * c - hi i ∧ c = lo i - 1)) :
    rect (Function.update lo i p') (Function.update hi i q') =
      rect lo hi ∪ rect (Function.update lo i c) (Function.update hi i c) ∪
        (rect lo hi).map (reflect i c).toEmbedding := by
  ext x
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_map_equiv, mem_rect_update, mem_rect_update,
    mem_rect_split i, mem_rect_reflect_symm]
  constructor
  · rintro ⟨h1, hR⟩
    have h : (lo i ≤ x i ∧ x i ≤ hi i) ∨ (c ≤ x i ∧ x i ≤ c) ∨
        (lo i ≤ 2 * c - x i ∧ 2 * c - x i ≤ hi i) := by omega
    rcases h with h | h | h
    · exact Or.inl (Or.inl ⟨h, hR⟩)
    · exact Or.inl (Or.inr ⟨h, hR⟩)
    · exact Or.inr ⟨h, hR⟩
  · rintro ((⟨h, hR⟩ | ⟨h, hR⟩) | ⟨h, hR⟩) <;> exact ⟨by omega, hR⟩

theorem rect_subset_step {lo hi : Site} (i : Fin 3) {c p' q' : ℤ} (hlh : lo i ≤ hi i)
    (hc : (p' = lo i ∧ q' = 2 * c - lo i ∧ c = hi i + 1) ∨
      (q' = hi i ∧ p' = 2 * c - hi i ∧ c = lo i - 1)) :
    rect lo hi ⊆ rect (Function.update lo i p') (Function.update hi i q') := by
  rw [rect_step i hlh hc]
  exact fun u hu => Finset.mem_union_left _ (Finset.mem_union_left _ hu)

/-- **One enlargement of a free rectangle.** The pair function of the
enlarged rectangle is at most that of the old rectangle plus the axial pair
function of the free state at any distance `s` up to that of the two sites
after reflecting one of them through the adjoined plane. -/
theorem pair_rect_step {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    (hD : FieldCovarianceBound) {lo hi : Site} (i : Fin 3) {c p' q' : ℤ} (hlh : lo i ≤ hi i)
    (hc : (p' = lo i ∧ q' = 2 * c - lo i ∧ c = hi i + 1) ∨
      (q' = hi i ∧ p' = 2 * c - hi i ∧ c = lo i - 1))
    {x y : Site} (hx : x ∈ rect lo hi) (hy : y ∈ rect lo hi) {s : ℕ}
    (hs : s ≤ (2 * c - y i - x i).natAbs) :
    pair (nnCoupling β) (rect (Function.update lo i p') (Function.update hi i q')) x y ≤
      pair (nnCoupling β) (rect lo hi) x y + ax β s := by
  have hci : c = hi i + 1 ∨ c = lo i - 1 := by omega
  have hAP : Disjoint (rect lo hi) (rect (Function.update lo i c) (Function.update hi i c)) := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    have h1 := ((mem_rect_split i).mp hu).1
    have h2 := ((mem_rect_update i c c).mp hu').1
    omega
  have hAB : Disjoint (rect lo hi) ((rect lo hi).map (reflect i c).toEmbedding) := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    have h1 := ((mem_rect_split i).mp hu).1
    have h2 := ((mem_rect_reflect_symm i c).mp (Finset.mem_map_equiv.mp hu')).1
    omega
  have hPB : Disjoint (rect (Function.update lo i c) (Function.update hi i c))
      ((rect lo hi).map (reflect i c).toEmbedding) := by
    refine Finset.disjoint_left.mpr fun u hu hu' => ?_
    have h1 := ((mem_rect_update i c c).mp hu).1
    have h2 := ((mem_rect_reflect_symm i c).mp (Finset.mem_map_equiv.mp hu')).1
    omega
  have hP : ∀ u ∈ rect (Function.update lo i c) (Function.update hi i c),
      reflect i c u = u := by
    intro u hu
    have h1 := ((mem_rect_update i c c).mp hu).1
    funext j
    by_cases hj : j = i
    · rw [hj, reflect_apply_self]
      omega
    · exact reflect_apply_ne c u hj
  have hK : ∀ u ∈ rect lo hi, ∀ v ∈ rect lo hi, nnCoupling β s(u, reflect i c v) = 0 := by
    intro u hu v hv
    have h1 := ((mem_rect_split i).mp hu).1
    have h2 := ((mem_rect_split i).mp hv).1
    rw [nnCoupling_mk]
    refine ite_eq_right_iff.mpr fun hd => ?_
    exfalso
    have h3 : |u i - reflect i c v i| ≤ dist1 u (reflect i c v) :=
      Finset.single_le_sum (f := fun j => |u j - reflect i c v j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    rw [hd, reflect_apply_self, abs_le] at h3
    omega
  have h := pair_reflect_le (K := nnCoupling β) (reflect i c)
    (nnCoupling_map β (reflect i c) (dist1_reflect i c)) rfl hAP hAB hPB hP hK hx hy
    fun g => hD (nnCoupling β) (nnCoupling_nonneg hβ) (rect lo hi) g x y hx hy
  rw [rect_step i hlh hc]
  refine h.trans (add_le_add le_rfl ?_)
  have hn : s ≤ nrm (reflect i c y - x) := by
    have h4 := le_nrm (reflect i c y - x) i
    rw [Pi.sub_apply, reflect_apply_self] at h4
    exact hs.trans h4
  calc pair (nnCoupling β) _ x (reflect i c y)
      ≤ G β x (reflect i c y) := pair_le_pairInf (nnCoupling_nonneg hβ) _ _ _
    _ = G β 0 (reflect i c y - x) := G_eq_zero_sub β x _
    _ ≤ ax β s := G_le_ax hS hA hn

/-! ### The growing rectangles -/

/-- The distances from the origin to the planes next to the lower and the
upper face of the rectangle after `n` rounds. A round enlarges the upper end
and then the lower end. -/
def ext (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (M, M)
  | n + 1 => (3 * (ext M n).1 + 2 * (ext M n).2, 2 * (ext M n).2 + (ext M n).1)

theorem ext_zero (M : ℕ) : ext M 0 = (M, M) := rfl

theorem ext_succ (M n : ℕ) :
    ext M (n + 1) = (3 * (ext M n).1 + 2 * (ext M n).2, 2 * (ext M n).2 + (ext M n).1) :=
  rfl

theorem le_ext (M n : ℕ) : 2 ^ n * M ≤ (ext M n).1 ∧ 2 ^ n * M ≤ (ext M n).2 := by
  induction n with
  | zero => simp [ext_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : 2 ^ (n + 1) * M = 2 * (2 ^ n * M) := by ring
    rw [ext_succ]
    refine ⟨?_, ?_⟩
    · show 2 ^ (n + 1) * M ≤ 3 * (ext M n).1 + 2 * (ext M n).2
      omega
    · show 2 ^ (n + 1) * M ≤ 2 * (ext M n).2 + (ext M n).1
      omega

theorem add_le_ext {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    n + M ≤ (ext M n).1 ∧ n + M ≤ (ext M n).2 := by
  induction n with
  | zero => simp [ext_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [ext_succ]
    refine ⟨?_, ?_⟩
    · show n + 1 + M ≤ 3 * (ext M n).1 + 2 * (ext M n).2
      omega
    · show n + 1 + M ≤ 2 * (ext M n).2 + (ext M n).1
      omega

/-- The lower corner of the rectangle after `n j` rounds in the coordinate
`j`. -/
def regLo (M : ℕ) (n : Fin 3 → ℕ) : Site := fun j => 1 - ((ext M (n j)).1 : ℤ)

/-- The upper corner of the rectangle after `n j` rounds in the coordinate
`j`. -/
def regHi (M : ℕ) (n : Fin 3 → ℕ) : Site := fun j => ((ext M (n j)).2 : ℤ) - 1

/-- The rectangle after `n j` rounds in the coordinate `j`. With no round it
is the cube of radius `M - 1`. -/
def reg (M : ℕ) (n : Fin 3 → ℕ) : Finset Site := rect (regLo M n) (regHi M n)

theorem regLo_apply (M : ℕ) (n : Fin 3 → ℕ) (j : Fin 3) :
    regLo M n j = 1 - ((ext M (n j)).1 : ℤ) := rfl

theorem regHi_apply (M : ℕ) (n : Fin 3 → ℕ) (j : Fin 3) :
    regHi M n j = ((ext M (n j)).2 : ℤ) - 1 := rfl

theorem regLo_update (M : ℕ) (n : Fin 3 → ℕ) (i : Fin 3) (k : ℕ) :
    regLo M (Function.update n i k) =
      Function.update (regLo M n) i (1 - ((ext M k).1 : ℤ)) := by
  funext j
  by_cases hj : j = i
  · rw [hj, regLo_apply, Function.update_self, Function.update_self]
  · rw [regLo_apply, Function.update_of_ne hj, Function.update_of_ne hj, regLo_apply]

theorem regHi_update (M : ℕ) (n : Fin 3 → ℕ) (i : Fin 3) (k : ℕ) :
    regHi M (Function.update n i k) =
      Function.update (regHi M n) i (((ext M k).2 : ℤ) - 1) := by
  funext j
  by_cases hj : j = i
  · rw [hj, regHi_apply, Function.update_self, Function.update_self]
  · rw [regHi_apply, Function.update_of_ne hj, Function.update_of_ne hj, regHi_apply]

theorem box_subset_reg {M : ℕ} (hM : 1 ≤ M) (n : Fin 3 → ℕ) {s : ℕ} (hs : ∀ j, s < n j + M) :
    box s ⊆ reg M n := by
  intro x hx
  rw [mem_box] at hx
  refine mem_rect.mpr fun j => ?_
  have h1 := add_le_ext hM (n j)
  have h2 := abs_le.mp (hx j)
  have h3 := hs j
  rw [regLo_apply, regHi_apply]
  omega

theorem reg_zero (m : ℕ) : reg (m + 1) (fun _ => 0) = box m := by
  ext x
  rw [mem_box]
  unfold reg
  rw [mem_rect]
  refine forall_congr' fun j => ?_
  simp only [regLo_apply, regHi_apply, ext_zero, abs_le]
  omega

/-- **One round in one coordinate**: the upper end and then the lower end.
The two planes are at distance at least `2^{n_i} M` from the origin, and the
two sites are within `M/2` of it. -/
theorem pair_reg_step {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    (hD : FieldCovarianceBound) {M : ℕ} (hM : 1 ≤ M) (n : Fin 3 → ℕ) (i : Fin 3) {h : ℕ}
    (hh : 2 * h ≤ M) {x y : Site} (hx : x ∈ box h) (hy : y ∈ box h) :
    pair (nnCoupling β) (reg M (Function.update n i (n i + 1))) x y ≤
      pair (nnCoupling β) (reg M n) x y + 2 * ax β (2 ^ n i * M) := by
  obtain ⟨hL, hU⟩ := le_ext M (n i)
  have hpos : M ≤ 2 ^ n i * M := Nat.le_mul_of_pos_left M (pow_pos (by norm_num) _)
  have hs1 : (ext M (n i + 1)).1 = 3 * (ext M (n i)).1 + 2 * (ext M (n i)).2 := rfl
  have hs2 : (ext M (n i + 1)).2 = 2 * (ext M (n i)).2 + (ext M (n i)).1 := rfl
  have hxi := abs_le.mp (mem_box.mp hx i)
  have hyi := abs_le.mp (mem_box.mp hy i)
  have hxr : x ∈ rect (regLo M n) (regHi M n) :=
    box_subset_reg hM n (fun j => by omega) hx
  have hyr : y ∈ rect (regLo M n) (regHi M n) :=
    box_subset_reg hM n (fun j => by omega) hy
  have hlo : regLo M n i = 1 - ((ext M (n i)).1 : ℤ) := rfl
  have hhi : regHi M n i = ((ext M (n i)).2 : ℤ) - 1 := rfl
  have hlh : regLo M n i ≤ regHi M n i := by omega
  obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℤ, q₁ = 2 * (regHi M n i + 1) - regLo M n i := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p₂ : ℤ, p₂ = 2 * (regLo M n i - 1) - q₁ := ⟨_, rfl⟩
  -- the upper end
  have hc₁ : (regLo M n i = regLo M n i ∧ q₁ = 2 * (regHi M n i + 1) - regLo M n i ∧
      regHi M n i + 1 = regHi M n i + 1) ∨
      (q₁ = regHi M n i ∧ regLo M n i = 2 * (regHi M n i + 1) - regHi M n i ∧
        regHi M n i + 1 = regLo M n i - 1) := Or.inl ⟨rfl, hq₁, rfl⟩
  have h1 := pair_rect_step hβ hS hA hD i hlh hc₁ hxr hyr (s := 2 ^ n i * M) (by omega)
  have hx₂ := rect_subset_step i hlh hc₁ hxr
  have hy₂ := rect_subset_step i hlh hc₁ hyr
  rw [Function.update_eq_self] at h1 hx₂ hy₂
  -- the lower end
  have hlh₂ : regLo M n i ≤ Function.update (regHi M n) i q₁ i := by
    rw [Function.update_self]
    omega
  have hc₂ : (p₂ = regLo M n i ∧ q₁ = 2 * (regLo M n i - 1) - regLo M n i ∧
      regLo M n i - 1 = Function.update (regHi M n) i q₁ i + 1) ∨
      (q₁ = Function.update (regHi M n) i q₁ i ∧
        p₂ = 2 * (regLo M n i - 1) - Function.update (regHi M n) i q₁ i ∧
        regLo M n i - 1 = regLo M n i - 1) :=
    Or.inr ⟨(Function.update_self i q₁ (regHi M n)).symm, by
      rw [Function.update_self]
      exact hp₂, rfl⟩
  have h2 := pair_rect_step hβ hS hA hD i hlh₂ hc₂ hx₂ hy₂ (s := 2 ^ n i * M) (by omega)
  rw [Function.update_idem] at h2
  -- the rectangle of the next round
  have hq₁' : q₁ = ((ext M (n i + 1)).2 : ℤ) - 1 := by omega
  have hp₂' : p₂ = 1 - ((ext M (n i + 1)).1 : ℤ) := by omega
  unfold reg
  rw [regLo_update, regHi_update, ← hp₂', ← hq₁']
  linarith

/-- The rounds through the three coordinates, `k` times. -/
theorem pair_reg_diag {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    (hD : FieldCovarianceBound) {M : ℕ} (hM : 1 ≤ M) {h : ℕ} (hh : 2 * h ≤ M) {x y : Site}
    (hx : x ∈ box h) (hy : y ∈ box h) (k : ℕ) :
    pair (nnCoupling β) (reg M fun _ => k) x y ≤
      pair (nnCoupling β) (reg M fun _ => 0) x y +
        6 * ∑ j ∈ Finset.range k, ax β (2 ^ j * M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := pair_reg_step hβ hS hA hD hM (fun _ => k) 0 hh hx hy
    have h2 := pair_reg_step hβ hS hA hD hM (Function.update (fun _ => k) 0 (k + 1)) 1 hh hx hy
    have h3 := pair_reg_step hβ hS hA hD hM
      (Function.update (Function.update (fun _ => k) 0 (k + 1)) 1 (k + 1)) 2 hh hx hy
    have e2 : Function.update (fun _ : Fin 3 => k) 0 (k + 1) 1 = k :=
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide) _ _
    have e3 : Function.update (Function.update (fun _ : Fin 3 => k) 0 (k + 1)) 1 (k + 1) 2 = k :=
      (Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide) _ _).trans
        (Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide) _ _)
    have e4 : Function.update (Function.update (Function.update (fun _ : Fin 3 => k) 0 (k + 1))
        1 (k + 1)) 2 (k + 1) = fun _ => k + 1 := by
      funext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by
        revert j
        decide
      rcases hj with rfl | rfl | rfl
      · rw [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
          Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide), Function.update_self]
      · rw [Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Function.update_self]
      · rw [Function.update_self]
    rw [e2] at h2
    rw [e3, e4] at h3
    rw [Finset.sum_range_succ]
    linarith

/-! ### The sum of the increments -/

theorem geom_half_le (k : ℕ) : ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  have h : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ j = 2 - 2 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h k]
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  linarith

/-- The increments are summable: by the ceiling `a_n n³ ≤ 27 X_n` and the
sliding bound, `a_{2^j M} ≤ 27 C X_M / (2^j M³)`. -/
theorem sum_ax_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∑ j ∈ Finset.range k, ax β (2 ^ j * M) ≤ 54 * Cs * X β M / (M : ℝ) ^ 3 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hX := X_pos hβ M
  have hCs0 : 0 ≤ Cs := by
    have h := hCs 1 1 le_rfl le_rfl
    simp only [Nat.cast_one, one_pow, mul_one] at h
    nlinarith [X_pos hβ 1]
  have key : ∀ j : ℕ, ax β (2 ^ j * M) * ((M : ℝ) ^ 3 * 2 ^ j) ≤ 27 * Cs * X β M := by
    intro j
    have hn : M ≤ 2 ^ j * M := Nat.le_mul_of_pos_left M (pow_pos (by norm_num) _)
    have h1 := ax_mul_cube_le hβ hS hA (2 ^ j * M)
    have h2 := hCs M (2 ^ j * M) hM hn
    push_cast at h1 h2
    have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 * (M : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hpos2
    calc ax β (2 ^ j * M) * ((M : ℝ) ^ 3 * 2 ^ j) * (((2 : ℝ) ^ j) ^ 2 * (M : ℝ) ^ 2)
        = ax β (2 ^ j * M) * ((2 : ℝ) ^ j * (M : ℝ)) ^ 3 * (M : ℝ) ^ 2 := by ring
      _ ≤ 27 * X β (2 ^ j * M) * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 27 * (X β (2 ^ j * M) * (M : ℝ) ^ 2) := by ring
      _ ≤ 27 * (Cs * X β M * ((2 : ℝ) ^ j * (M : ℝ)) ^ 2) := by linarith
      _ = 27 * Cs * X β M * (((2 : ℝ) ^ j) ^ 2 * (M : ℝ) ^ 2) := by ring
  have key' : ∀ j : ℕ, ax β (2 ^ j * M) ≤ 27 * Cs * X β M / (M : ℝ) ^ 3 * (1 / 2) ^ j := by
    intro j
    calc ax β (2 ^ j * M) ≤ 27 * Cs * X β M / ((M : ℝ) ^ 3 * 2 ^ j) :=
          (le_div_iff₀ (by positivity)).mpr (key j)
      _ = 27 * Cs * X β M / (M : ℝ) ^ 3 * (1 / 2) ^ j := by
          rw [one_div, inv_pow, ← div_eq_mul_inv, div_div]
  have hc0 : 0 ≤ 27 * Cs * X β M / (M : ℝ) ^ 3 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs0) hX.le) (by positivity)
  calc ∑ j ∈ Finset.range k, ax β (2 ^ j * M)
      ≤ ∑ j ∈ Finset.range k, 27 * Cs * X β M / (M : ℝ) ^ 3 * (1 / 2) ^ j :=
        Finset.sum_le_sum fun j _ => key' j
    _ = 27 * Cs * X β M / (M : ℝ) ^ 3 * ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 27 * Cs * X β M / (M : ℝ) ^ 3 * 2 := mul_le_mul_of_nonneg_left (geom_half_le k) hc0
    _ = 54 * Cs * X β M / (M : ℝ) ^ 3 := by ring

/-! ### Lemma 8.4 -/

/-- **Lemma 8.4 at the origin.** For two sites of the cube of radius `h`
with `2h ≤ m + 1`, the pair function of the free state exceeds that of the
free cube of radius `m` by at most `324 C X_{m+1} / (m+1)³`, where `C` is the
constant of the sliding bound. -/
theorem G_le_pair_box_add {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {m h : ℕ} (hh : 2 * h ≤ m + 1) {x y : Site} (hx : x ∈ box h) (hy : y ∈ box h) :
    G β x y ≤ pair (nnCoupling β) (box m) x y +
      324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3 := by
  have hM : 1 ≤ m + 1 := Nat.le_add_left 1 m
  show (⨆ Λ : Finset Site, corr (nnCoupling β) Λ ({x} ∆ {y})) ≤ _
  refine ciSup_le fun Λ => ?_
  have hk : Λ ⊆ box (Λ.sup nrm) := fun z hz => mem_box_iff_nrm.mpr (Finset.le_sup hz)
  have hsub : Λ ⊆ reg (m + 1) fun _ => Λ.sup nrm :=
    hk.trans (box_subset_reg hM _ fun _ => Nat.lt_add_of_pos_right (Nat.succ_pos m))
  have hxk : x ∈ reg (m + 1) fun _ => Λ.sup nrm :=
    box_subset_reg hM _ (fun _ => show h < Λ.sup nrm + (m + 1) by omega) hx
  have hyk : y ∈ reg (m + 1) fun _ => Λ.sup nrm :=
    box_subset_reg hM _ (fun _ => show h < Λ.sup nrm + (m + 1) by omega) hy
  have hsum := sum_ax_le hβ hS hA hCs hM (Λ.sup nrm)
  have hdiag := pair_reg_diag hβ hS hA hD hM hh hx hy (Λ.sup nrm)
  rw [reg_zero] at hdiag
  have e : 6 * (54 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3) =
      324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3 := by ring
  calc corr (nnCoupling β) Λ ({x} ∆ {y})
      ≤ corr (nnCoupling β) (reg (m + 1) fun _ => Λ.sup nrm) ({x} ∆ {y}) :=
        corr_mono_region (nnCoupling_nonneg hβ) hsub _
    _ = pair (nnCoupling β) (reg (m + 1) fun _ => Λ.sup nrm) x y :=
        (pair_of_mem _ hxk hyk).symm
    _ ≤ pair (nnCoupling β) (box m) x y +
          324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3 := by linarith

/-- **Lemma 8.4.** Let nonnegative couplings on a finite region agree with
the nearest-neighbour couplings on the cube of radius `m` about `z`, which
the region contains. For `w` within `h` of `z`, with `2h ≤ m + 1`, the pair
function of the free state at `z`, `w` exceeds that of the region by at most
`324 C X_{m+1} / (m+1)³`. -/
theorem G_le_pair_of_intact {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {K : Sym2 Site → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset Site} {z : Site} {m h : ℕ}
    (hh : 2 * h ≤ m + 1) (hcube : (box m).map (Equiv.addRight z).toEmbedding ⊆ Λ)
    (hint : ∀ e ∈ edges ((box m).map (Equiv.addRight z).toEmbedding), K e = nnCoupling β e)
    {w : Site} (hw : w - z ∈ box h) :
    G β z w ≤ pair K Λ z w + 324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3 := by
  have hhm : h ≤ m := by omega
  have h0 : (0 : Site) ∈ box m := zero_mem_box m
  have hwm : w - z ∈ box m := box_subset hhm hw
  have hzQ : z ∈ (box m).map (Equiv.addRight z).toEmbedding := by
    have h1 := Finset.mem_map_of_mem (Equiv.addRight z).toEmbedding h0
    rwa [show (Equiv.addRight z).toEmbedding 0 = z from zero_add z] at h1
  have hwQ : w ∈ (box m).map (Equiv.addRight z).toEmbedding := by
    have h1 := Finset.mem_map_of_mem (Equiv.addRight z).toEmbedding hwm
    rwa [show (Equiv.addRight z).toEmbedding (w - z) = w from sub_add_cancel w z] at h1
  have hmain := G_le_pair_box_add hβ hS hA hD hCs hh (zero_mem_box h) hw
  have hG : G β z w = G β 0 (w - z) := by
    have h1 := G_add_right β 0 (w - z) z
    rwa [zero_add, sub_add_cancel] at h1
  have hmap : pair (nnCoupling β) ((box m).map (Equiv.addRight z).toEmbedding) z w =
      pair (nnCoupling β) (box m) 0 (w - z) := by
    have h1 := corr_map (Equiv.addRight z)
      (nnCoupling_map β (Equiv.addRight z) fun a b => dist1_add_right a b z) (box m)
      (({0} : Finset Site) ∆ {w - z})
    rw [map_pair_sources, show (Equiv.addRight z) 0 = z from zero_add z,
      show (Equiv.addRight z) (w - z) = w from sub_add_cancel w z] at h1
    rw [pair_of_mem _ hzQ hwQ, pair_of_mem _ h0 hwm, h1]
  have hcongr : pair K ((box m).map (Equiv.addRight z).toEmbedding) z w =
      pair (nnCoupling β) ((box m).map (Equiv.addRight z).toEmbedding) z w := by
    rw [pair_of_mem _ hzQ hwQ, pair_of_mem _ hzQ hwQ]
    exact corr_congr hint _
  have hmono : pair K ((box m).map (Equiv.addRight z).toEmbedding) z w ≤ pair K Λ z w := by
    rw [pair_of_mem _ hzQ hwQ, pair_of_mem _ (hcube hzQ) (hcube hwQ)]
    exact corr_mono_region hK hcube _
  rw [hG]
  rw [hcongr, hmap] at hmono
  linarith

end HigherVoa.Ising
