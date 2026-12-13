module

public import HigherVoa.Ising.BondResponse

/-!
# Two marked components and their exchange

The exchange identity of Section 8.2 enters the proof of Theorem 10.1.

By (bond) the response of a pair to a bond `u v` weights two marked
components: the component `C` of `u` under the sources `u, a` and none, and
then the component `C'` of `v` under the sources `v, z` and none on the
region outside `C`. The manuscript observes that the joint weight of
`C = A` and `C' = A'` is

`T_{ua}(A) T_{vz}(A') Z(Λ \ (A ∪ A'))² / Z(Λ)²`,

where `T_{xy}(A)` is the weight of the pairs of currents on `A` with sources
`x, y` and none whose occupied set joins all of `A`. The expression is
symmetric, so exchanging the triples `(u, a, C)` and `(v, z, C')` preserves
the joint law. This file proves the formula (`Ising.markMean_two`) and the
exchange (`Ising.markMean_exchange`) for an arbitrary function of the two
components, at fixed couplings and labels and with no assumption on the
labels. A singleton component and coincident labels are included, with the
convention that a mean on a region vanishes when one of its two sources is
outside the region.

## Main definitions

* `Ising.markMean K Λ Φ x y`: `G(x, y) E^{xy,0}[Φ]` on `Λ`, zero when `x` or
  `y` is outside `Λ`.
* `Ising.compWeight K C x y`: the weight `T_{xy}(C)`.

## Main statements

* `Ising.markMean_cluster`: the exposure of one marked component.
* `Ising.markMean_two`: the joint weight of the two components.
* `Ising.markMean_exchange`: the exchange of the two components.
* `Ising.markMean_second`: a function of the second component alone has the
  mean of the same function of the first component of the exchanged pair.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### The weight of a component -/

/-- A component weight vanishes when a source lies outside the component. -/
theorem clusterSum_of_not_subset (K : Sym2 V → ℝ) {C : Finset V} (a : V) {A : Finset V}
    (hA : ¬ A ⊆ C) (B : Finset V) : clusterSum K C a A B = 0 := by
  unfold clusterSum
  refine Finset.sum_eq_zero fun H hH => ?_
  have hH' : H ⊆ edges C := mem_powerset.mp (mem_filter.mp hH).1
  refine dcInner_eq_zero (fun hex => hA ?_) B
  obtain ⟨F, hF, hb⟩ := hex
  rw [← hb]
  exact bdry_subset ((mem_powerset.mp hF).trans hH')

/-- The weight `T_{xy}(C)`: the pairs of currents on `C` with sources `x, y`
and none whose occupied set joins `x` to every site of `C`. -/
def compWeight (K : Sym2 V → ℝ) (C : Finset V) (x y : V) : ℝ :=
  clusterSum K C x ({x} ∆ {y}) ∅

theorem compWeight_eq_zero (K : Sym2 V → ℝ) {C : Finset V} {x y : V} (h : ¬ (x ∈ C ∧ y ∈ C)) :
    compWeight K C x y = 0 := by
  unfold compWeight
  by_cases hx : x ∈ C
  · have hy : y ∉ C := fun hy => h ⟨hx, hy⟩
    have hxy : y ≠ x := fun e => hy (e ▸ hx)
    refine clusterSum_of_not_subset K x (fun hsub => hy (hsub ?_)) ∅
    simp [mem_symmDiff, hxy]
  · exact clusterSum_of_notMem K hx _ _

/-- The weight of the event that the component of `x` is `C`, under the
sources `x, y` and none: the component weight times the square of the
partition sum of the region outside. -/
theorem exposed_pair (K : Sym2 V → ℝ) (Λ C : Finset V) (x y : V) :
    exposed K Λ C x ({x} ∆ {y}) ∅ = compWeight K C x y * htSum K (Λ \ C) ∅ ^ 2 := by
  by_cases h : x ∈ C ∧ y ∈ C
  · unfold exposed compWeight
    rw [Finset.inter_eq_left.mpr (pair_subset h.1 h.2),
      Finset.sdiff_eq_empty_iff_subset.mpr (pair_subset h.1 h.2), Finset.empty_inter,
      Finset.empty_sdiff, sq]
  · rw [compWeight_eq_zero K h, zero_mul]
    unfold exposed
    by_cases hx : x ∈ C
    · have hy : y ∉ C := fun hy => h ⟨hx, hy⟩
      rw [pair_inter_of_notMem hx hy, clusterSum_singleton, zero_mul]
    · rw [clusterSum_of_notMem K hx, zero_mul]

/-! ### The mean under a marked pair -/

/-- `G(x, y) E^{xy,0}[Φ]` on the region `Λ`: the mean of a function of the
occupied set under a current with sources `x, y` and a current without
sources, times the pair function. It is zero when `x` or `y` is outside
`Λ`, also for `x = y`. -/
def markMean (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (x y : V) : ℝ :=
  if x ∈ Λ ∧ y ∈ Λ then dcMean K Λ Φ ({x} ∆ {y}) ∅ else 0

theorem markMean_of_mem (K : Sym2 V → ℝ) {Λ : Finset V} (Φ : Finset (Sym2 V) → ℝ) {x y : V}
    (hx : x ∈ Λ) (hy : y ∈ Λ) : markMean K Λ Φ x y = dcMean K Λ Φ ({x} ∆ {y}) ∅ := by
  rw [markMean, ite_eq_left ⟨hx, hy⟩]

theorem markMean_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ : Finset (Sym2 V) → ℝ} (hΦ : ∀ H, 0 ≤ Φ H) (x y : V) : 0 ≤ markMean K Λ Φ x y := by
  unfold markMean
  split_ifs
  · exact dcMean_nonneg hK Λ hΦ _ _
  · exact le_rfl

theorem markMean_mono {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ Ψ : Finset (Sym2 V) → ℝ} (h : ∀ H, Φ H ≤ Ψ H) (x y : V) :
    markMean K Λ Φ x y ≤ markMean K Λ Ψ x y := by
  unfold markMean
  split_ifs
  · exact dcMean_mono hK Λ h _ _
  · exact le_rfl

/-- The mean of a constant is the constant times the pair function. -/
theorem markMean_const (K : Sym2 V → ℝ) (Λ : Finset V) (c : ℝ) (x y : V) :
    markMean K Λ (fun _ => c) x y = c * pair K Λ x y := by
  unfold markMean pair
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 := dcMean_const_mul K Λ ({x} ∆ {y}) ∅ c (fun _ => 1)
    rw [dcMean_one K (pair_subset h.1 h.2) (empty_subset Λ), corr_empty, mul_one] at h1
    simpa using h1
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **Exposure of a marked component.** The mean of a function of the
component of `x` is a sum over the possible components. -/
theorem markMean_cluster (K : Sym2 V → ℝ) (Λ : Finset V) (ψ : Finset V → ℝ) (x y : V) :
    markMean K Λ (fun H => ψ (cluster H x)) x y =
      (∑ C ∈ Λ.powerset, ψ C * (compWeight K C x y * htSum K (Λ \ C) ∅ ^ 2)) /
        htSum K Λ ∅ ^ 2 := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [markMean, ite_eq_left h, dcMean, dcSum_cluster K h.1 ψ]
    congr 1
    exact Finset.sum_congr rfl fun C _ => by rw [exposed_pair]
  · have h0 : ∑ C ∈ Λ.powerset, ψ C * (compWeight K C x y * htSum K (Λ \ C) ∅ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun C hC => ?_
      have hCΛ := mem_powerset.mp hC
      rw [compWeight_eq_zero K fun hc => h ⟨hCΛ hc.1, hCΛ hc.2⟩, zero_mul, mul_zero]
    rw [markMean, ite_eq_right h, h0, zero_div]

/-! ### Two components -/

/-- **The joint weight of two marked components.** Draw the component `C` of
`u` under the sources `u, a` and none, then the component `C'` of `v` under
the sources `v, z` and none on the region outside `C`. The mean of a
function of both is a sum over disjoint pairs with the symmetric weight
`T_{ua}(C) T_{vz}(C') Z(Λ \ C \ C')² / Z(Λ)²`. -/
theorem markMean_two (K : Sym2 V → ℝ) (Λ : Finset V) (F : Finset V → Finset V → ℝ)
    (u a v z : V) :
    markMean K Λ (fun H => markMean K (Λ \ cluster H u)
        (fun H' => F (cluster H u) (cluster H' v)) v z) u a =
      (∑ C ∈ Λ.powerset, ∑ C' ∈ (Λ \ C).powerset,
        F C C' * (compWeight K C u a * compWeight K C' v z * htSum K ((Λ \ C) \ C') ∅ ^ 2)) /
        htSum K Λ ∅ ^ 2 := by
  refine (markMean_cluster K Λ
    (fun C => markMean K (Λ \ C) (fun H' => F C (cluster H' v)) v z) u a).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun C _ => ?_
  have hz : htSum K (Λ \ C) ∅ ^ 2 ≠ 0 := pow_ne_zero 2 (htSum_empty_pos K (Λ \ C)).ne'
  rw [markMean_cluster K (Λ \ C) (fun C' => F C C') v z, div_mul_eq_mul_div,
    div_eq_iff hz, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun C' _ => by ring

/-- Summing over ordered pairs of disjoint subsets in either order. -/
theorem sum_disjoint_comm (Λ : Finset V) (g : Finset V → Finset V → ℝ) :
    ∑ C ∈ Λ.powerset, ∑ C' ∈ (Λ \ C).powerset, g C C' =
      ∑ C' ∈ Λ.powerset, ∑ C ∈ (Λ \ C').powerset, g C C' := by
  refine Finset.sum_comm' fun C C' => ?_
  simp only [mem_powerset, Finset.subset_sdiff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3.symm⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, h2, h3.symm⟩

/-- **Exchange of the two marked components.** The joint law of the
component of `u` under the sources `u, a` and of the component of `v` under
the sources `v, z` on the region outside it is the same as the joint law
obtained by drawing the component of `v` first. -/
theorem markMean_exchange (K : Sym2 V → ℝ) (Λ : Finset V) (F : Finset V → Finset V → ℝ)
    (u a v z : V) :
    markMean K Λ (fun H => markMean K (Λ \ cluster H u)
        (fun H' => F (cluster H u) (cluster H' v)) v z) u a =
      markMean K Λ (fun H => markMean K (Λ \ cluster H v)
        (fun H' => F (cluster H' u) (cluster H v)) u a) v z := by
  rw [markMean_two K Λ F u a v z, markMean_two K Λ (fun C' C => F C C') v z u a]
  congr 1
  refine (sum_disjoint_comm Λ fun C C' =>
    F C C' * (compWeight K C u a * compWeight K C' v z * htSum K ((Λ \ C) \ C') ∅ ^ 2)).trans ?_
  refine Finset.sum_congr rfl fun C' _ => Finset.sum_congr rfl fun C _ => ?_
  rw [sdiff_sdiff_comm]
  ring

/-- A function of the first component alone, with the second pair
inserted: the inner mean is the pair function of the region outside. -/
theorem markMean_first (K : Sym2 V → ℝ) (Λ : Finset V) (φ : Finset V → ℝ) (u a v z : V) :
    markMean K Λ (fun H => markMean K (Λ \ cluster H u) (fun _ => φ (cluster H u)) v z) u a =
      markMean K Λ (fun H => φ (cluster H u) * pair K (Λ \ cluster H u) v z) u a := by
  congr 1
  funext H
  rw [markMean_const]

/-- A function of the second component alone has the mean of the same
function of the first component of the exchanged pair. -/
theorem markMean_second (K : Sym2 V → ℝ) (Λ : Finset V) (ψ : Finset V → ℝ) (u a v z : V) :
    markMean K Λ (fun H => markMean K (Λ \ cluster H u) (fun H' => ψ (cluster H' v)) v z) u a =
      markMean K Λ (fun H => ψ (cluster H v) * pair K (Λ \ cluster H v) u a) v z := by
  rw [markMean_exchange K Λ (fun _ C' => ψ C') u a v z]
  congr 1
  funext H
  rw [markMean_const]

end HigherVoa.Ising
