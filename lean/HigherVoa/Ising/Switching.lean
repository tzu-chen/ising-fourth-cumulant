module

public import HigherVoa.Ising.Basic
public import Mathlib.Data.Finset.Interval

/-!
# Two currents and the switching lemma

Section 2.1 for two colours, with each multiplicity summed at fixed parity.

For two currents on the same edges, let `H` be the set of edges that carry a
positive total and `F₁, F₂ ⊆ H` the sets of edges of odd multiplicity in each
current. Summing the multiplicities gives the edge `e ∈ H` the weight
`sinh K_e cosh K_e` when `e` lies in exactly one of `F₁, F₂` and
`(sinh K_e)^2` otherwise, because `(cosh K)^2 - 1 = (sinh K)^2`. So the
weight depends on `F₁, F₂` only through `F₁ ∆ F₂`. Adding a fixed
`F₀ ⊆ H` to both `F₁` and `F₂` then preserves the weight and adds the odd
sites of `F₀` to both sets of sources. This is the switching lemma.

## Main statements

* `Ising.bdry_symmDiff`: the odd sites of a symmetric difference.
* `Ising.htSum_mul_htSum`: the product of two spin sums as a sum over
  `(H, F₁, F₂)`.
* `Ising.dcInner_switch`: the switching lemma at a fixed occupied set `H`.
* `Ising.corr_mul_le`: Griffiths' second inequality at zero field,
  `⟨σ_A⟩⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Odd sites of a symmetric difference -/

theorem deg_union {F F' : Finset (Sym2 V)} (h : Disjoint F F') (x : V) :
    deg (F ∪ F') x = deg F x + deg F' x := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem deg_symmDiff_add (F F' : Finset (Sym2 V)) (x : V) :
    deg (F ∆ F') x + 2 * deg (F ∩ F') x = deg F x + deg F' x := by
  have h1 : deg F x = deg (F \ F') x + deg (F ∩ F') x := by
    rw [← deg_union (Finset.disjoint_sdiff_inter F F'), Finset.sdiff_union_inter]
  have h2 : deg F' x = deg (F' \ F) x + deg (F ∩ F') x := by
    rw [Finset.inter_comm, ← deg_union (Finset.disjoint_sdiff_inter F' F), Finset.sdiff_union_inter]
  have h3 : deg (F ∆ F') x = deg (F \ F') x + deg (F' \ F) x := by
    rw [Finset.symmDiff_def, deg_union disjoint_sdiff_sdiff]
  omega

/-- The odd sites of `F ∆ F'` are the symmetric difference of the odd sites
of `F` and of `F'`. -/
theorem bdry_symmDiff (F F' : Finset (Sym2 V)) : bdry (F ∆ F') = bdry F ∆ bdry F' := by
  ext x
  have h := deg_symmDiff_add F F' x
  simp only [mem_bdry, mem_symmDiff, Nat.odd_iff]
  omega

theorem symmDiff_symmDiff_symmDiff_right (X Y Z : Finset (Sym2 V)) :
    (X ∆ Z) ∆ (Y ∆ Z) = X ∆ Y := by
  ext e
  simp only [mem_symmDiff]
  tauto

/-! ### The weight of two currents -/

/-- The weight of the occupied set `H` when `Q ⊆ H` is the set of edges on
which the two currents have different parities. -/
def dcWeight (K : Sym2 V → ℝ) (H Q : Finset (Sym2 V)) : ℝ :=
  (∏ e ∈ Q, Real.sinh (K e) * Real.cosh (K e)) * ∏ e ∈ H \ Q, Real.sinh (K e) ^ 2

/-- The total weight of the pairs of currents with occupied set `H` and
sources `A` and `B`. -/
def dcInner (K : Sym2 V → ℝ) (H : Finset (Sym2 V)) (A B : Finset V) : ℝ :=
  ∑ F₁ ∈ H.powerset with bdry F₁ = A, ∑ F₂ ∈ H.powerset with bdry F₂ = B, dcWeight K H (F₁ ∆ F₂)

/-- The sum over pairs of currents on `Λ` with sources `A` and `B` of a
function `Φ` of the occupied set. -/
def dcSum (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (A B : Finset V) : ℝ :=
  ∑ H ∈ (edges Λ).powerset, Φ H * dcInner K H A B

theorem dcWeight_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (H Q : Finset (Sym2 V)) :
    0 ≤ dcWeight K H Q :=
  mul_nonneg
    (Finset.prod_nonneg fun e _ =>
      mul_nonneg (Real.sinh_nonneg_iff.mpr (hK e)) (Real.cosh_pos _).le)
    (Finset.prod_nonneg fun _ _ => sq_nonneg _)

theorem dcInner_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (H : Finset (Sym2 V))
    (A B : Finset V) : 0 ≤ dcInner K H A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dcWeight_nonneg hK _ _

/-- An occupied set with an edge of zero coupling has zero weight. -/
theorem dcWeight_eq_zero_of_coupling {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ H) (hKe : K e = 0) (Q : Finset (Sym2 V)) : dcWeight K H Q = 0 := by
  unfold dcWeight
  by_cases heQ : e ∈ Q
  · rw [Finset.prod_eq_zero heQ (by simp [hKe]), zero_mul]
  · rw [Finset.prod_eq_zero (i := e) (mem_sdiff.mpr ⟨he, heQ⟩) (by simp [hKe]), mul_zero]

/-- The pairs of currents whose occupied set has an edge of zero coupling
have zero total weight. Sums over occupied sets are therefore sums over the
sets of edges of nonzero coupling. -/
theorem dcInner_eq_zero_of_coupling {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ H) (hKe : K e = 0) (A B : Finset V) : dcInner K H A B = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    dcWeight_eq_zero_of_coupling he hKe _

/-- The product of the weights of two parity sets is the sum of the
two-current weights over the occupied sets that contain both. -/
theorem htWeight_mul_htWeight (K : Sym2 V → ℝ) {E F₁ F₂ : Finset (Sym2 V)} (h₁ : F₁ ⊆ E)
    (h₂ : F₂ ⊆ E) :
    htWeight K E F₁ * htWeight K E F₂ = ∑ H ∈ Icc (F₁ ∪ F₂) E, dcWeight K H (F₁ ∆ F₂) := by
  have hU : F₁ ∪ F₂ ⊆ E := union_subset h₁ h₂
  have hinj : ∀ T ∈ (E \ (F₁ ∪ F₂)).powerset, ∀ T' ∈ (E \ (F₁ ∪ F₂)).powerset,
      F₁ ∪ F₂ ∪ T = F₁ ∪ F₂ ∪ T' → T = T' := by
    intro T hT T' hT' h
    have hd : Disjoint (F₁ ∪ F₂) T :=
      (disjoint_sdiff_self_right (x := F₁ ∪ F₂) (y := E)).mono_right (mem_powerset.mp hT)
    have hd' : Disjoint (F₁ ∪ F₂) T' :=
      (disjoint_sdiff_self_right (x := F₁ ∪ F₂) (y := E)).mono_right (mem_powerset.mp hT')
    rw [← union_sdiff_cancel_left hd, ← union_sdiff_cancel_left hd', h]
  have hterm : ∀ T ∈ (E \ (F₁ ∪ F₂)).powerset, dcWeight K (F₁ ∪ F₂ ∪ T) (F₁ ∆ F₂) =
      (∏ e ∈ F₁ ∆ F₂, Real.sinh (K e) * Real.cosh (K e)) *
        (∏ e ∈ F₁ ∩ F₂, Real.sinh (K e) ^ 2) * ∏ e ∈ T, Real.sinh (K e) ^ 2 := by
    intro T hT
    have hTE := mem_powerset.mp hT
    have hsd : (F₁ ∪ F₂ ∪ T) \ (F₁ ∆ F₂) = F₁ ∩ F₂ ∪ T := by
      ext e
      have := @hTE e
      simp only [mem_sdiff, mem_union, mem_symmDiff, mem_inter] at this ⊢
      tauto
    have hdisj : Disjoint (F₁ ∩ F₂) T := by
      rw [Finset.disjoint_left]
      intro e he heT
      have := hTE heT
      simp only [mem_sdiff, mem_union, mem_inter] at this he
      tauto
    rw [dcWeight, hsd, Finset.prod_union hdisj, mul_assoc]
  rw [Icc_eq_image_powerset hU, Finset.sum_image hinj, Finset.sum_congr rfl hterm,
    ← Finset.mul_sum, ← Finset.prod_one_add]
  -- Both sides are now products over subsets of `E`; compare them edge by edge.
  have key : ∀ (T : Finset (Sym2 V)) (f : Sym2 V → ℝ), T ⊆ E →
      ∏ e ∈ T, f e = ∏ e ∈ E, if e ∈ T then f e else 1 := by
    intro T f hT
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]
  rw [htWeight, htWeight, key F₁ _ h₁, key F₂ _ h₂, key (E \ F₁) _ sdiff_subset,
    key (E \ F₂) _ sdiff_subset, key (F₁ ∆ F₂) _ (symmDiff_subset_union.trans hU),
    key (F₁ ∩ F₂) _ (inter_subset_left.trans h₁), key (E \ (F₁ ∪ F₂)) _ sdiff_subset,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  have hc := Real.cosh_sq (K e)
  by_cases he₁ : e ∈ F₁ <;> by_cases he₂ : e ∈ F₂ <;>
    simp only [mem_sdiff, mem_symmDiff, mem_inter, mem_union, he, he₁, he₂, and_true,
      not_true_eq_false, not_false_eq_true, and_false, or_false, false_or, or_self,
      ite_true, ite_false, mul_one, one_mul] <;> nlinarith [hc]

/-- **Two-current expansion.** The product of two spin sums as a sum over the
occupied set `H` and the two parity sets inside it. -/
theorem htSum_mul_htSum (K : Sym2 V → ℝ) (Λ A B : Finset V) :
    htSum K Λ A * htSum K Λ B = dcSum K Λ (fun _ => 1) A B := by
  unfold dcSum dcInner htSum
  simp only [one_mul]
  rw [Finset.sum_mul_sum]
  -- Move the sum over the occupied set inside.
  have hcomm₁ : ∀ g : Finset (Sym2 V) → Finset (Sym2 V) → ℝ,
      ∑ H ∈ (edges Λ).powerset, ∑ F₁ ∈ H.powerset with bdry F₁ = A, g H F₁ =
      ∑ F₁ ∈ (edges Λ).powerset with bdry F₁ = A, ∑ H ∈ Icc F₁ (edges Λ), g H F₁ := by
    intro g
    refine Finset.sum_comm' fun H F₁ => ?_
    simp only [mem_powerset, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hH, hF, hb⟩; exact ⟨⟨hF, hH⟩, hF.trans hH, hb⟩
    · rintro ⟨⟨hF, hH⟩, -, hb⟩; exact ⟨hH, hF, hb⟩
  have hcomm₂ : ∀ (F₁ : Finset (Sym2 V)) (g : Finset (Sym2 V) → Finset (Sym2 V) → ℝ),
      ∑ H ∈ Icc F₁ (edges Λ), ∑ F₂ ∈ H.powerset with bdry F₂ = B, g H F₂ =
      ∑ F₂ ∈ (edges Λ).powerset with bdry F₂ = B, ∑ H ∈ Icc (F₁ ∪ F₂) (edges Λ), g H F₂ := by
    intro F₁ g
    refine Finset.sum_comm' fun H F₂ => ?_
    simp only [mem_powerset, mem_filter, mem_Icc, union_subset_iff]
    constructor
    · rintro ⟨⟨hF₁, hH⟩, hF₂, hb⟩; exact ⟨⟨⟨hF₁, hF₂⟩, hH⟩, hF₂.trans hH, hb⟩
    · rintro ⟨⟨⟨hF₁, hF₂⟩, hH⟩, -, hb⟩; exact ⟨⟨hF₁, hH⟩, hF₂, hb⟩
  rw [hcomm₁]
  refine Finset.sum_congr rfl fun F₁ hF₁ => ?_
  rw [hcomm₂]
  refine Finset.sum_congr rfl fun F₂ hF₂ => ?_
  exact htWeight_mul_htWeight K (mem_powerset.mp (mem_filter.mp hF₁).1)
    (mem_powerset.mp (mem_filter.mp hF₂).1)

/-! ### Switching -/

theorem sum_filter_bdry_symmDiff {H F₀ : Finset (Sym2 V)} (h₀ : F₀ ⊆ H) (A : Finset V)
    (f : Finset (Sym2 V) → ℝ) :
    ∑ F ∈ H.powerset with bdry F = A ∆ bdry F₀, f (F ∆ F₀) =
      ∑ F ∈ H.powerset with bdry F = A, f F := by
  refine Finset.sum_nbij' (· ∆ F₀) (· ∆ F₀) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [mem_filter, mem_powerset] at hF ⊢
    refine ⟨symmDiff_subset_union.trans (union_subset hF.1 h₀), ?_⟩
    rw [bdry_symmDiff, hF.2, symmDiff_symmDiff_cancel_right]
  · intro F hF
    rw [mem_filter, mem_powerset] at hF ⊢
    refine ⟨symmDiff_subset_union.trans (union_subset hF.1 h₀), ?_⟩
    rw [bdry_symmDiff, hF.2]
  · intro F _; exact symmDiff_symmDiff_cancel_right _ _
  · intro F _; exact symmDiff_symmDiff_cancel_right _ _
  · intro F _; rfl

/-- **The switching lemma** at a fixed occupied set: adding an edge set
`F₀ ⊆ H` to both parity sets moves the odd sites of `F₀` from one set of
sources to the other without changing the weight. -/
theorem dcInner_switch (K : Sym2 V → ℝ) {H F₀ : Finset (Sym2 V)} (h₀ : F₀ ⊆ H) (A B : Finset V) :
    dcInner K H (A ∆ bdry F₀) (B ∆ bdry F₀) = dcInner K H A B := by
  unfold dcInner
  have h1 : ∀ F₁ : Finset (Sym2 V),
      ∑ F₂ ∈ H.powerset with bdry F₂ = B ∆ bdry F₀, dcWeight K H (F₁ ∆ F₂) =
      ∑ F₂ ∈ H.powerset with bdry F₂ = B, dcWeight K H ((F₁ ∆ F₀) ∆ F₂) := by
    intro F₁
    rw [← sum_filter_bdry_symmDiff h₀ B]
    refine Finset.sum_congr rfl fun F₂ _ => ?_
    rw [symmDiff_symmDiff_symmDiff_right]
  simp_rw [h1]
  exact sum_filter_bdry_symmDiff h₀ A
    (fun F₁ => ∑ F₂ ∈ H.powerset with bdry F₂ = B, dcWeight K H (F₁ ∆ F₂))

theorem dcInner_comm (K : Sym2 V → ℝ) (H : Finset (Sym2 V)) (A B : Finset V) :
    dcInner K H A B = dcInner K H B A := by
  unfold dcInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F₂ _ => Finset.sum_congr rfl fun F₁ _ => ?_
  rw [symmDiff_comm]

/-- The weight of the sources `A, B` at an occupied set `H` is at most that
of the sources `∅, A ∆ B`, with equality when some edge set in `H` has odd
sites `A`. -/
theorem dcInner_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (H : Finset (Sym2 V)) (A B : Finset V) :
    dcInner K H A B ≤ dcInner K H ∅ (A ∆ B) := by
  by_cases h : ∃ F₀ ∈ H.powerset, bdry F₀ = A
  · obtain ⟨F₀, hF₀, rfl⟩ := h
    have := dcInner_switch K (mem_powerset.mp hF₀) (bdry F₀) B
    rw [symmDiff_self, Finset.bot_eq_empty, symmDiff_comm B] at this
    exact this.ge
  · have hempty : {F₁ ∈ H.powerset | bdry F₁ = A} = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun F hF hb => h ⟨F, hF, hb⟩
    rw [dcInner, hempty, Finset.sum_empty]
    exact dcInner_nonneg hK _ _ _

theorem htSum_mul_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A B : Finset V) :
    htSum K Λ A * htSum K Λ B ≤ htSum K Λ ∅ * htSum K Λ (A ∆ B) := by
  rw [htSum_mul_htSum, htSum_mul_htSum]
  unfold dcSum
  exact Finset.sum_le_sum fun H _ => by simpa using dcInner_le hK H A B

/-- **Griffiths' second inequality** at zero field:
`⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`, where `σ_A σ_B = σ_{A ∆ B}`. -/
theorem corr_mul_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A B : Finset V) :
    corr K Λ A * corr K Λ B ≤ corr K Λ (A ∆ B) := by
  by_cases hA : A ⊆ Λ
  · by_cases hB : B ⊆ Λ
    · have hAB : A ∆ B ⊆ Λ := symmDiff_subset_union.trans (union_subset hA hB)
      have h0 := htSum_empty_pos K Λ
      rw [corr_eq_htSum K hA, corr_eq_htSum K hB, corr_eq_htSum K hAB, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos h0 h0) h0]
      nlinarith [htSum_mul_le hK Λ A B, htSum_nonneg hK Λ (A ∆ B)]
    · rw [corr_of_not_subset K hB, mul_zero]
      exact corr_nonneg hK _ _
  · rw [corr_of_not_subset K hA, zero_mul]
    exact corr_nonneg hK _ _

end HigherVoa.Ising
