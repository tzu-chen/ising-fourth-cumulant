module

public import HigherVoa.Ising.Connectivity

/-!
# One visit, four marks, and the inequalities of Lebowitz and Simon

Section 2.2, formulas (7) and (8).

In the manuscript a formula with a probability under two currents is read
after multiplication by the mass of the source sets. Here `dcMean K Λ Φ A B`
is that product: the expectation of `Φ` of the occupied set under two
currents with sources `A` and `B`, times `⟨σ_A⟩ ⟨σ_B⟩`.

## Main statements

* `Ising.dcMean_visit`: formula (7),
  `G(i,j) P^{ij,0}(l ∈ C_ij) = G(i,l) G(l,j)`.
* `Ising.J4_eq_dcMean`: formula (8),
  `J(i,j,k,l) = G(i,j) G(k,l) P^{ij,kl}(i, j, k, l in one component)`.
* `Ising.J4_nonneg`: Lebowitz' inequality `U₄ ≤ 0` for site arguments.
* `Ising.J4_repeat`: `J(a,z,z,b) = G(a,z) G(z,b)`.
* `Ising.pair_simon`: Simon's inequality for a set that separates two
  sites.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Identities for symmetric differences -/

omit [DecidableEq V] in
theorem symmDiff_cancel_middle {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    (X ∆ Y) ∆ (Y ∆ Z) = X ∆ Z := by
  ext e
  simp only [mem_symmDiff]
  tauto

omit [DecidableEq V] in
theorem symmDiff_four_swap {α : Type*} [DecidableEq α] (X Y Z W : Finset α) :
    (X ∆ Z) ∆ (Y ∆ W) = X ∆ Y ∆ Z ∆ W := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ Z <;> by_cases h4 : e ∈ W <;>
    simp [mem_symmDiff, h1, h2, h3, h4]

omit [DecidableEq V] in
theorem symmDiff_four_swap' {α : Type*} [DecidableEq α] (X Y Z W : Finset α) :
    (X ∆ W) ∆ (Y ∆ Z) = X ∆ Y ∆ Z ∆ W := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ Z <;> by_cases h4 : e ∈ W <;>
    simp [mem_symmDiff, h1, h2, h3, h4]

omit [DecidableEq V] in
theorem symmDiff_four_cancel {α : Type*} [DecidableEq α] (X Y Z W : Finset α) :
    (X ∆ Y ∆ Z ∆ W) ∆ (X ∆ Y) = Z ∆ W := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ Z <;> by_cases h4 : e ∈ W <;>
    simp [mem_symmDiff, h1, h2, h3, h4]

theorem pair_subset {Λ : Finset V} {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    ({x} ∆ {y} : Finset V) ⊆ Λ :=
  symmDiff_subset_union.trans
    (union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy))

theorem mem_of_mem_symmDiff_four {i j k l y : V}
    (hy : y ∈ ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)) : y = i ∨ y = j ∨ y = k ∨ y = l := by
  simp only [mem_symmDiff, mem_singleton] at hy
  tauto

theorem mem_symmDiff_four_of_ne {i j k l : V} (hj : i ≠ j) (hk : i ≠ k) (hl : i ≠ l) :
    i ∈ ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) := by
  simp [mem_symmDiff, hj, hk, hl]

/-! ### The indicator of a connection -/

open Classical in
/-- The indicator of the event that `x` and `y` are joined in `H`. -/
def connInd (H : Finset (Sym2 V)) (x y : V) : ℝ := if Conn H x y then 1 else 0

omit [DecidableEq V] in
theorem connInd_of_conn {H : Finset (Sym2 V)} {x y : V} (h : Conn H x y) : connInd H x y = 1 := by
  simp [connInd, h]

omit [DecidableEq V] in
theorem connInd_of_not_conn {H : Finset (Sym2 V)} {x y : V} (h : ¬ Conn H x y) :
    connInd H x y = 0 := by
  simp [connInd, h]

omit [DecidableEq V] in
theorem connInd_nonneg (H : Finset (Sym2 V)) (x y : V) : 0 ≤ connInd H x y := by
  unfold connInd
  split_ifs <;> norm_num

omit [DecidableEq V] in
theorem connInd_le_one (H : Finset (Sym2 V)) (x y : V) : connInd H x y ≤ 1 := by
  unfold connInd
  split_ifs <;> norm_num

/-- The indicator of the event that four sites lie in one component of
`H`. -/
def meetInd (H : Finset (Sym2 V)) (i j k l : V) : ℝ :=
  connInd H i j * connInd H i k * connInd H i l

omit [DecidableEq V] in
theorem meetInd_nonneg (H : Finset (Sym2 V)) (i j k l : V) : 0 ≤ meetInd H i j k l :=
  mul_nonneg (mul_nonneg (connInd_nonneg _ _ _) (connInd_nonneg _ _ _)) (connInd_nonneg _ _ _)

omit [DecidableEq V] in
theorem meetInd_le_one (H : Finset (Sym2 V)) (i j k l : V) : meetInd H i j k l ≤ 1 := by
  unfold meetInd
  have h1 := connInd_nonneg H i j
  have h2 := connInd_nonneg H i k
  have h3 := connInd_nonneg H i l
  have h1' := connInd_le_one H i j
  have h2' := connInd_le_one H i k
  have h3' := connInd_le_one H i l
  calc connInd H i j * connInd H i k * connInd H i l ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-! ### Feasible and infeasible sources at a fixed occupied set -/

theorem dcInner_eq_zero {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {A : Finset V}
    (h : ¬ ∃ F ∈ H.powerset, bdry F = A) (B : Finset V) : dcInner K H A B = 0 := by
  have hempty : {F₁ ∈ H.powerset | bdry F₁ = A} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun F hF hb => h ⟨F, hF, hb⟩
  rw [dcInner, hempty, Finset.sum_empty]

/-- All feasible choices of the first source set have the same weight. -/
theorem dcInner_eq_of_exists (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} {A : Finset V}
    (h : ∃ F ∈ H.powerset, bdry F = A) (B : Finset V) :
    dcInner K H A B = dcInner K H ∅ (A ∆ B) := by
  obtain ⟨F₀, hF₀, rfl⟩ := h
  have := dcInner_switch K (mem_powerset.mp hF₀) (bdry F₀) B
  rw [symmDiff_self, Finset.bot_eq_empty, symmDiff_comm B] at this
  exact this.symm

theorem dcInner_pair (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (x y : V) (B : Finset V) :
    dcInner K H ({x} ∆ {y}) B = connInd H x y * dcInner K H ∅ (({x} ∆ {y}) ∆ B) := by
  by_cases h : Conn H x y
  · rw [connInd_of_conn h, one_mul]
    exact dcInner_eq_of_exists K (exists_bdry_of_conn h) B
  · rw [connInd_of_not_conn h, zero_mul]
    exact dcInner_eq_zero (fun hex => h ((exists_bdry_pair_iff hH).mp hex)) B

/-! ### One visit -/

/-- Formula (7) at a fixed occupied set. -/
theorem dcInner_visit (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (i j l : V) :
    connInd H i l * dcInner K H ({i} ∆ {j}) ∅ = dcInner K H ({i} ∆ {l}) ({l} ∆ {j}) := by
  rw [dcInner_pair K hH i l, symmDiff_cancel_middle, dcInner_comm K H ({i} ∆ {j}) ∅]

/-- Formula (7) before normalization: the two-current weight of the event
that `l` lies in the component of `i`, for sources `ij` and none. -/
theorem dcSum_visit (K : Sym2 V → ℝ) (Λ : Finset V) (i j l : V) :
    dcSum K Λ (fun H => connInd H i l) ({i} ∆ {j}) ∅ =
      htSum K Λ ({i} ∆ {l}) * htSum K Λ ({l} ∆ {j}) := by
  rw [htSum_mul_htSum]
  unfold dcSum
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [one_mul]
  exact dcInner_visit K (not_isDiag_of_subset_edges (mem_powerset.mp hH)) i j l

/-! ### Four marks -/

theorem dcInner_eq_zero_right {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {B : Finset V}
    (h : ¬ ∃ F ∈ H.powerset, bdry F = B) (A : Finset V) : dcInner K H A B = 0 := by
  rw [dcInner_comm]
  exact dcInner_eq_zero h A

/-- When some set of edges of `H` has the four marks as its odd sites, either
exactly one of the three pairings is joined in `H`, or all three are and the
four marks are together. -/
theorem connInd_sum_eq_two_meetInd {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    {i j k l : V} (hex : ∃ F ∈ H.powerset, bdry F = ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)) :
    connInd H i j + connInd H i k + connInd H i l - 1 = 2 * meetInd H i j k l := by
  obtain ⟨F₂, hF₂, hb₂⟩ := hex
  have hF₂' := mem_powerset.mp hF₂
  -- A feasible pair leaves a feasible complementary pair.
  have key : ∀ {x y z w : V}, ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({x} ∆ {y}) ∆ ({z} ∆ {w}) →
      Conn H x y → Conn H z w := by
    intro x y z w hS hxy
    obtain ⟨F₁, hF₁, hb₁⟩ := exists_bdry_of_conn hxy
    refine conn_of_bdry_eq hH (F := F₂ ∆ F₁)
      (symmDiff_subset_union.trans (union_subset hF₂' (mem_powerset.mp hF₁))) ?_
    rw [bdry_symmDiff, hb₂, hb₁, hS, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  have h1 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({i} ∆ {j}) ∆ ({k} ∆ {l}) :=
    symmDiff_assoc _ _ _
  have h2 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({i} ∆ {k}) ∆ ({j} ∆ {l}) :=
    (symmDiff_four_swap _ _ _ _).symm
  have h3 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({i} ∆ {l}) ∆ ({j} ∆ {k}) :=
    (symmDiff_four_swap' _ _ _ _).symm
  have hjk : Conn H i j → Conn H k l := key (x := i) (y := j) (z := k) (w := l) h1
  have hkj : Conn H i k → Conn H j l := key (x := i) (y := k) (z := j) (w := l) h2
  have hlj : Conn H i l → Conn H j k := key (x := i) (y := l) (z := j) (w := k) h3
  -- Some pairing is feasible.
  have hsome : Conn H i j ∨ Conn H i k ∨ Conn H i l := by
    by_cases hi : i ∈ ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)
    · obtain ⟨y, hy, hyi, hc⟩ := exists_conn_of_mem_bdry hH hF₂' (hb₂ ▸ hi)
      rw [hb₂] at hy
      rcases mem_of_mem_symmDiff_four hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hyi
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
    · by_cases hj : i = j
      · exact Or.inl (hj ▸ Conn.refl H i)
      · by_cases hk : i = k
        · exact Or.inr (Or.inl (hk ▸ Conn.refl H i))
        · by_cases hl : i = l
          · exact Or.inr (Or.inr (hl ▸ Conn.refl H i))
          · exact absurd (mem_symmDiff_four_of_ne hj hk hl) hi
  unfold meetInd
  by_cases hp : Conn H i j <;> by_cases hq : Conn H i k <;> by_cases hr : Conn H i l
  · rw [connInd_of_conn hp, connInd_of_conn hq, connInd_of_conn hr]; ring
  · exact absurd (hq.trans (hjk hp)) hr
  · exact absurd (hr.trans (hjk hp).symm) hq
  · rw [connInd_of_conn hp, connInd_of_not_conn hq, connInd_of_not_conn hr]; ring
  · exact absurd (hr.trans (hkj hq).symm) hp
  · rw [connInd_of_not_conn hp, connInd_of_conn hq, connInd_of_not_conn hr]; ring
  · rw [connInd_of_not_conn hp, connInd_of_not_conn hq, connInd_of_conn hr]; ring
  · rcases hsome with h | h | h <;> contradiction

/-- Formula (8) at a fixed occupied set: the three pairings less the
four-source split count twice the allocations in which the four marks are
together. -/
theorem dcInner_meet (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (i j k l : V) :
    dcInner K H ({i} ∆ {j}) ({k} ∆ {l}) + dcInner K H ({i} ∆ {k}) ({j} ∆ {l}) +
        dcInner K H ({i} ∆ {l}) ({j} ∆ {k}) - dcInner K H ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) =
      2 * (meetInd H i j k l * dcInner K H ({i} ∆ {j}) ({k} ∆ {l})) := by
  have e1 := dcInner_pair K hH i j ({k} ∆ {l})
  have e2 := dcInner_pair K hH i k ({j} ∆ {l})
  have e3 := dcInner_pair K hH i l ({j} ∆ {k})
  rw [← symmDiff_assoc] at e1
  rw [symmDiff_four_swap] at e2
  rw [symmDiff_four_swap'] at e3
  rw [e1, e2, e3]
  by_cases hex : ∃ F ∈ H.powerset, bdry F = ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)
  · have h := connInd_sum_eq_two_meetInd hH hex
    have hm : meetInd H i j k l * connInd H i j = meetInd H i j k l := by
      unfold meetInd
      by_cases hp : Conn H i j
      · rw [connInd_of_conn hp]; ring
      · rw [connInd_of_not_conn hp]; ring
    linear_combination dcInner K H ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) * h -
      2 * dcInner K H ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) * hm
  · rw [dcInner_eq_zero_right hex]
    ring

/-- Formula (8) before normalization. -/
theorem dcSum_meet (K : Sym2 V → ℝ) (Λ : Finset V) (i j k l : V) :
    htSum K Λ ({i} ∆ {j}) * htSum K Λ ({k} ∆ {l}) +
        htSum K Λ ({i} ∆ {k}) * htSum K Λ ({j} ∆ {l}) +
        htSum K Λ ({i} ∆ {l}) * htSum K Λ ({j} ∆ {k}) -
        htSum K Λ ∅ * htSum K Λ ({i} ∆ {j} ∆ {k} ∆ {l}) =
      2 * dcSum K Λ (fun H => meetInd H i j k l) ({i} ∆ {j}) ({k} ∆ {l}) := by
  rw [htSum_mul_htSum, htSum_mul_htSum, htSum_mul_htSum, htSum_mul_htSum]
  unfold dcSum
  simp only [one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH => ?_
  exact dcInner_meet K (not_isDiag_of_subset_edges (mem_powerset.mp hH)) i j k l

/-! ### Normalized forms -/

/-- The expectation of `Φ` of the occupied set under two currents with
sources `A` and `B`, multiplied by `⟨σ_A⟩ ⟨σ_B⟩`. -/
def dcMean (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (A B : Finset V) : ℝ :=
  dcSum K Λ Φ A B / htSum K Λ ∅ ^ 2

theorem dcSum_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ : Finset (Sym2 V) → ℝ} (hΦ : ∀ H, 0 ≤ Φ H) (A B : Finset V) : 0 ≤ dcSum K Λ Φ A B :=
  Finset.sum_nonneg fun H _ => mul_nonneg (hΦ H) (dcInner_nonneg hK H A B)

theorem dcSum_mono {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ Ψ : Finset (Sym2 V) → ℝ} (h : ∀ H, Φ H ≤ Ψ H) (A B : Finset V) :
    dcSum K Λ Φ A B ≤ dcSum K Λ Ψ A B :=
  Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_right (h H) (dcInner_nonneg hK H A B)

theorem dcMean_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ : Finset (Sym2 V) → ℝ} (hΦ : ∀ H, 0 ≤ Φ H) (A B : Finset V) : 0 ≤ dcMean K Λ Φ A B :=
  div_nonneg (dcSum_nonneg hK Λ hΦ A B) (sq_nonneg _)

theorem dcMean_mono {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ Ψ : Finset (Sym2 V) → ℝ} (h : ∀ H, Φ H ≤ Ψ H) (A B : Finset V) :
    dcMean K Λ Φ A B ≤ dcMean K Λ Ψ A B :=
  div_le_div_of_nonneg_right (dcSum_mono hK Λ h A B) (sq_nonneg _)

theorem dcMean_one (K : Sym2 V → ℝ) {Λ A B : Finset V} (hA : A ⊆ Λ) (hB : B ⊆ Λ) :
    dcMean K Λ (fun _ => 1) A B = corr K Λ A * corr K Λ B := by
  rw [dcMean, ← htSum_mul_htSum, corr_eq_htSum K hA, corr_eq_htSum K hB, div_mul_div_comm, sq]

/-- The pair function of the region `Λ`. It is zero when one of the two
sites is outside `Λ`, also for a repeated site. -/
def pair (K : Sym2 V → ℝ) (Λ : Finset V) (x y : V) : ℝ :=
  if x ∈ Λ ∧ y ∈ Λ then corr K Λ ({x} ∆ {y}) else 0

/-- The four-point function of the region `Λ`, zero when a site is outside
`Λ`. -/
def four (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) : ℝ :=
  if x ∈ Λ ∧ y ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ then corr K Λ ({x} ∆ {y} ∆ {z} ∆ {w}) else 0

/-- `J = -U₄/2` for four sites: half of the sum over the three pairings of
the products of pair functions, less the four-point function. This is
(1) of the manuscript. -/
def J4 (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) : ℝ :=
  (pair K Λ x y * pair K Λ z w + pair K Λ x z * pair K Λ y w + pair K Λ x w * pair K Λ y z -
    four K Λ x y z w) / 2

theorem pair_of_mem (K : Sym2 V → ℝ) {Λ : Finset V} {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pair K Λ x y = corr K Λ ({x} ∆ {y}) := by
  simp [pair, hx, hy]

theorem pair_self (K : Sym2 V → ℝ) {Λ : Finset V} {x : V} (hx : x ∈ Λ) : pair K Λ x x = 1 := by
  rw [pair_of_mem K hx hx, symmDiff_self, Finset.bot_eq_empty, corr_empty]

theorem pair_comm (K : Sym2 V → ℝ) (Λ : Finset V) (x y : V) : pair K Λ x y = pair K Λ y x := by
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · rw [pair_of_mem K hx hy, pair_of_mem K hy hx, symmDiff_comm]
    · simp [pair, hy]
  · simp [pair, hx]

theorem pair_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (x y : V) :
    0 ≤ pair K Λ x y := by
  unfold pair
  split_ifs
  · exact corr_nonneg hK _ _
  · exact le_rfl

theorem pair_le_one (K : Sym2 V → ℝ) (Λ : Finset V) (x y : V) : pair K Λ x y ≤ 1 := by
  unfold pair
  split_ifs
  · exact corr_le_one K _ _
  · exact zero_le_one

/-- Formula (7): `G(i,j) P^{ij,0}(l ∈ C_ij) = G(i,l) G(l,j)`. -/
theorem dcMean_visit (K : Sym2 V → ℝ) {Λ : Finset V} {i j l : V} (hi : i ∈ Λ) (hj : j ∈ Λ)
    (hl : l ∈ Λ) :
    dcMean K Λ (fun H => connInd H i l) ({i} ∆ {j}) ∅ = pair K Λ i l * pair K Λ l j := by
  rw [dcMean, dcSum_visit, pair_of_mem K hi hl, pair_of_mem K hl hj,
    corr_eq_htSum K (pair_subset hi hl), corr_eq_htSum K (pair_subset hl hj), div_mul_div_comm, sq]

/-- Formula (8):
`J(i,j,k,l) = G(i,j) G(k,l) P^{ij,kl}(i, j, k, l in one component)`. -/
theorem J4_eq_dcMean (K : Sym2 V → ℝ) {Λ : Finset V} {i j k l : V} (hi : i ∈ Λ) (hj : j ∈ Λ)
    (hk : k ∈ Λ) (hl : l ∈ Λ) :
    J4 K Λ i j k l = dcMean K Λ (fun H => meetInd H i j k l) ({i} ∆ {j}) ({k} ∆ {l}) := by
  have h0 := htSum_empty_pos K Λ
  have hS : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) ⊆ Λ :=
    symmDiff_subset_union.trans (union_subset (symmDiff_subset_union.trans
      (union_subset (pair_subset hi hj) (singleton_subset_iff.mpr hk)))
      (singleton_subset_iff.mpr hl))
  have hmeet := dcSum_meet K Λ i j k l
  have hfour : four K Λ i j k l = corr K Λ ({i} ∆ {j} ∆ {k} ∆ {l}) := by
    simp [four, hi, hj, hk, hl]
  rw [J4, dcMean, hfour, pair_of_mem K hi hj, pair_of_mem K hk hl, pair_of_mem K hi hk,
    pair_of_mem K hj hl, pair_of_mem K hi hl, pair_of_mem K hj hk,
    corr_eq_htSum K (pair_subset hi hj), corr_eq_htSum K (pair_subset hk hl),
    corr_eq_htSum K (pair_subset hi hk), corr_eq_htSum K (pair_subset hj hl),
    corr_eq_htSum K (pair_subset hi hl), corr_eq_htSum K (pair_subset hj hk),
    corr_eq_htSum K hS]
  field_simp
  linear_combination hmeet

/-- **Lebowitz' inequality** for site arguments: `U₄ ≤ 0`. -/
theorem J4_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (i j k l : V) :
    0 ≤ J4 K Λ i j k l := by
  by_cases h : i ∈ Λ ∧ j ∈ Λ ∧ k ∈ Λ ∧ l ∈ Λ
  · obtain ⟨hi, hj, hk, hl⟩ := h
    rw [J4_eq_dcMean K hi hj hk hl]
    exact dcMean_nonneg hK Λ (fun H => meetInd_nonneg H i j k l) _ _
  · have h0 : J4 K Λ i j k l = 0 := by
      unfold J4 pair four
      by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> by_cases hk : k ∈ Λ <;>
        by_cases hl : l ∈ Λ <;> simp_all
    exact h0.ge

/-- The fourth cumulant is at least minus twice a product of pair
functions: `J(i,j,k,l) ≤ G(i,j) G(k,l)`. -/
theorem J4_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (i j k l : V) :
    J4 K Λ i j k l ≤ pair K Λ i j * pair K Λ k l := by
  by_cases h : i ∈ Λ ∧ j ∈ Λ ∧ k ∈ Λ ∧ l ∈ Λ
  · obtain ⟨hi, hj, hk, hl⟩ := h
    rw [J4_eq_dcMean K hi hj hk hl, pair_of_mem K hi hj, pair_of_mem K hk hl,
      ← dcMean_one K (pair_subset hi hj) (pair_subset hk hl)]
    exact dcMean_mono hK Λ (fun H => meetInd_le_one H i j k l) _ _
  · have h0 : J4 K Λ i j k l = 0 := by
      unfold J4 pair four
      by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> by_cases hk : k ∈ Λ <;>
        by_cases hl : l ∈ Λ <;> simp_all
    rw [h0]
    exact mul_nonneg (pair_nonneg hK _ _ _) (pair_nonneg hK _ _ _)

/-- `J(a,z,z,b) = G(a,z) G(z,b)`, with the convention that both sides vanish
when a site is outside the region. -/
theorem J4_repeat (K : Sym2 V → ℝ) (Λ : Finset V) (a z b : V) :
    J4 K Λ a z z b = pair K Λ a z * pair K Λ z b := by
  by_cases hz : z ∈ Λ
  · by_cases ha : a ∈ Λ
    · by_cases hb : b ∈ Λ
      · have hfour : four K Λ a z z b = corr K Λ ({a} ∆ {b}) := by
          simp [four, ha, hz, hb]
        rw [J4, hfour, pair_self K hz, ← pair_of_mem K ha hb]
        ring
      · simp [J4, pair, four, hb]
    · simp [J4, pair, four, ha]
  · simp [J4, pair, four, hz]

/-! ### Simon's inequality -/

/-- **Simon's inequality** before normalization. The set `B` separates `i`
from `j`: in every set of edges of nonzero coupling in the region, a chain
from `i` to `j` passes a site of `B`. -/
theorem htSum_simon {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) {i j : V}
    {B : Finset V}
    (hsep : ∀ H ∈ (edges Λ).powerset, (∀ e ∈ H, K e ≠ 0) → Conn H i j → ∃ b ∈ B, Conn H i b) :
    htSum K Λ ({i} ∆ {j}) * htSum K Λ ∅ ≤
      ∑ b ∈ B, htSum K Λ ({i} ∆ {b}) * htSum K Λ ({b} ∆ {j}) := by
  have hR : ∑ b ∈ B, htSum K Λ ({i} ∆ {b}) * htSum K Λ ({b} ∆ {j}) =
      ∑ H ∈ (edges Λ).powerset, (∑ b ∈ B, connInd H i b) * dcInner K H ({i} ∆ {j}) ∅ := by
    simp only [← dcSum_visit, dcSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_mul]
  rw [htSum_mul_htSum, hR]
  unfold dcSum
  refine Finset.sum_le_sum fun H hH => ?_
  rw [one_mul]
  have hdiag := not_isDiag_of_subset_edges (mem_powerset.mp hH)
  have hnn := dcInner_nonneg hK H ({i} ∆ {j}) ∅
  by_cases hsupp : ∀ e ∈ H, K e ≠ 0
  · by_cases hc : Conn H i j
    · obtain ⟨b, hb, hcb⟩ := hsep H hH hsupp hc
      have h1 : (1 : ℝ) ≤ ∑ b ∈ B, connInd H i b := by
        rw [← connInd_of_conn hcb]
        exact Finset.single_le_sum (fun b _ => connInd_nonneg H i b) hb
      nlinarith
    · have h0 : dcInner K H ({i} ∆ {j}) ∅ = 0 := by
        rw [dcInner_pair K hdiag, connInd_of_not_conn hc, zero_mul]
      rw [h0, mul_zero]
  · obtain ⟨e, he, hKe⟩ : ∃ e ∈ H, K e = 0 := by
      by_contra h
      exact hsupp fun e he hKe => h ⟨e, he, hKe⟩
    rw [dcInner_eq_zero_of_coupling he hKe, mul_zero]

/-- **Simon's inequality**: if `B` separates `i` from `j` inside the region,
along the edges of nonzero coupling, then `G(i,j) ≤ ∑_{b ∈ B} G(i,b) G(b,j)`. -/
theorem pair_simon {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V} {i j : V} {B : Finset V}
    (hi : i ∈ Λ) (hj : j ∈ Λ) (hB : B ⊆ Λ)
    (hsep : ∀ H ∈ (edges Λ).powerset, (∀ e ∈ H, K e ≠ 0) → Conn H i j → ∃ b ∈ B, Conn H i b) :
    pair K Λ i j ≤ ∑ b ∈ B, pair K Λ i b * pair K Λ b j := by
  have h0 := htSum_empty_pos K Λ
  have h := htSum_simon hK Λ hsep
  have hR : ∑ b ∈ B, pair K Λ i b * pair K Λ b j =
      (∑ b ∈ B, htSum K Λ ({i} ∆ {b}) * htSum K Λ ({b} ∆ {j})) * (htSum K Λ ∅ ^ 2)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [pair_of_mem K hi (hB hb), pair_of_mem K (hB hb) hj,
      corr_eq_htSum K (pair_subset hi (hB hb)), corr_eq_htSum K (pair_subset (hB hb) hj),
      div_mul_div_comm, sq, div_eq_mul_inv]
  rw [hR, pair_of_mem K hi hj, corr_eq_htSum K (pair_subset hi hj), ← div_eq_mul_inv,
    div_le_div_iff₀ h0 (by positivity)]
  nlinarith [h, htSum_nonneg hK Λ ({i} ∆ {j})]

end HigherVoa.Ising
