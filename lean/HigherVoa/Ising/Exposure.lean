module

public import HigherVoa.Ising.Meeting
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Exposing the component of a source: the correction for two visits

Exposing the component of one source gives the two-visit identities (9) and
(10) in Section 2.2.

Under a current with sources `a, b` and a current without sources, let `C`
be the component of `a` in the occupied set `H`. The edges of `H` are those
inside `C` and those of the region outside `C`, and no edge joins the two.
The two-current weight is then a product of a weight on `C` and a weight on
the region outside, `Ising.dcInner_union`. Summing over the occupied sets
outside `C` gives two spin sums of the region `Λ \ C`. This is the exposure
of the component, `Ising.dcSum_cluster`.

The loss is `d = G(i, l) - G'(i, l)`, where `G'` is the pair function of
`Λ \ C`. It vanishes when `i` or `l` lies in `C`, by the convention of
`Ising.pair`. Two cases of the exposure give the two formulas.

* The mean of `G'` is the weight of the event that `a` is not joined to `i`
  under the sources `a, b` and `i, l`. With formula (8) this is (9).
* The mean of `G'²` is the weight of the event that `i` is joined to `l`
  outside `C`, under the sources `a, b`. The event that `i` is joined to `l`
  has the weight `G(i, l) ⟨σ_a σ_b σ_i σ_l⟩` by switching, and it is the
  disjoint union of that event and of the event that `i` and `l` lie in `C`.
  With (9) this is (10).

The formulas hold for all real couplings. The bound on two visits uses
nonnegative couplings only to drop the mean of `d²`.

## Main statements

* `Ising.sum_filter_cluster`: an occupied set with a given component of `a`
  is a connected set on the component and any set outside.
* `Ising.dcInner_union`: the two-current weight of two edge sets on disjoint
  sets of sites.
* `Ising.dcSum_cluster`: the exposure of the component of `a`.
* `Ising.dcMean_loss`: formula (9), `G(a,b) E^{ab,0} d = J(a,b,i,l)`.
* `Ising.twoVisit_eq`: formula (10).
* `Ising.twoVisit_le`: the bound on two visits,
  `G(a,b) P^{ab,0}(i, l ∈ C) ≤ G(i,l) (G(a,i) G(b,l) + G(a,l) G(b,i))`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

section Conn

variable {V : Type*}

/-- A site joined to `a` is `a` itself or an end of an edge of `H`. -/
theorem Conn.eq_or_exists_mem {H : Finset (Sym2 V)} {a x : V} (h : Conn H a x) :
    x = a ∨ ∃ e ∈ H, x ∈ e := by
  unfold Conn at h
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨c, -, hc⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s(c, x), hc, Sym2.mem_mk_right c x⟩

/-- A chain of edges of `H` from `a` stays in `H'` when `H'` contains every
edge of `H` at a site that `H'` joins to `a`. -/
theorem conn_of_closed {H H' : Finset (Sym2 V)} {a : V}
    (h : ∀ b c, Conn H' a b → s(b, c) ∈ H → s(b, c) ∈ H') {x : V} (hx : Conn H a x) :
    Conn H' a x := by
  unfold Conn at hx
  induction hx with
  | refl => exact Conn.refl _ _
  | tail _ hbc ih => exact ih.trans (Conn.of_mem (h _ _ ih hbc))

/-- A connection from `i` to `l` either lies in the component of `a` or
avoids it. -/
theorem connInd_outside_mul (H : Finset (Sym2 V)) (a i l : V) :
    (1 - connInd H a i) * (1 - connInd H a l) * connInd H i l =
      connInd H i l - connInd H a i * connInd H a l := by
  by_cases hi : Conn H a i <;> by_cases hl : Conn H a l
  · rw [connInd_of_conn hi, connInd_of_conn hl, connInd_of_conn (hi.symm.trans hl)]
    ring
  · rw [connInd_of_conn hi, connInd_of_not_conn hl,
      connInd_of_not_conn fun h : Conn H i l => hl (hi.trans h)]
    ring
  · rw [connInd_of_not_conn hi, connInd_of_conn hl,
      connInd_of_not_conn fun h : Conn H i l => hi (hl.trans h.symm)]
    ring
  · rw [connInd_of_not_conn hi, connInd_of_not_conn hl]
    ring

end Conn

variable {V : Type*} [DecidableEq V]

/-! ### The component of a site -/

open Classical in
/-- The component of `a` in the edge set `H`: the sites joined to `a`. -/
def cluster (H : Finset (Sym2 V)) (a : V) : Finset V :=
  {x ∈ insert a (H.biUnion Sym2.toFinset) | Conn H a x}

theorem mem_cluster {H : Finset (Sym2 V)} {a x : V} : x ∈ cluster H a ↔ Conn H a x := by
  classical
  unfold cluster
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  rcases h.eq_or_exists_mem with rfl | ⟨e, he, hxe⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hxe⟩)

theorem self_mem_cluster (H : Finset (Sym2 V)) (a : V) : a ∈ cluster H a :=
  mem_cluster.mpr (Conn.refl H a)

theorem cluster_subset {Λ : Finset V} {H : Finset (Sym2 V)} (hH : H ⊆ edges Λ) {a : V}
    (ha : a ∈ Λ) : cluster H a ⊆ Λ := by
  intro x hx
  rcases (mem_cluster.mp hx).eq_or_exists_mem with rfl | ⟨e, he, hxe⟩
  · exact ha
  · exact mem_of_mem_edges (hH he) hxe

theorem connInd_eq_ite (H : Finset (Sym2 V)) (a x : V) :
    connInd H a x = if x ∈ cluster H a then 1 else 0 := by
  by_cases h : Conn H a x
  · rw [connInd_of_conn h, ite_eq_left (mem_cluster.mpr h)]
  · rw [connInd_of_not_conn h, ite_eq_right fun h' => h (mem_cluster.mp h')]

/-! ### Splitting an occupied set at a component -/

theorem disjoint_edges {C D : Finset V} (h : Disjoint C D) : Disjoint (edges C) (edges D) := by
  rw [Finset.disjoint_left]
  intro e heC heD
  induction e using Sym2.ind with
  | _ x y => exact Finset.disjoint_left.mp h (mk_mem_edges.mp heC).1 (mk_mem_edges.mp heD).1

omit [DecidableEq V] in
theorem union_inter_left_of_disjoint {α : Type*} [DecidableEq α] {S T F G : Finset α}
    (hd : Disjoint S T) (hF : F ⊆ S) (hG : G ⊆ T) : (F ∪ G) ∩ S = F := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hF,
    Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hG), Finset.union_empty]

omit [DecidableEq V] in
theorem union_inter_right_of_disjoint {α : Type*} [DecidableEq α] {S T F G : Finset α}
    (hd : Disjoint S T) (hF : F ⊆ S) (hG : G ⊆ T) : (F ∪ G) ∩ T = G := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hG,
    Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hF), Finset.empty_union]

/-- Every edge of `H` lies inside the component of `a` or in the region
outside it. -/
theorem inter_edges_union_eq {Λ : Finset V} {H : Finset (Sym2 V)} (hH : H ⊆ edges Λ) (a : V) :
    H ∩ edges (cluster H a) ∪ H ∩ edges (Λ \ cluster H a) = H := by
  ext e
  simp only [mem_union, mem_inter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hx, hy, hxy⟩ := mk_mem_edges.mp (hH he)
      by_cases hxC : x ∈ cluster H a
      · have hyC : y ∈ cluster H a :=
          mem_cluster.mpr ((mem_cluster.mp hxC).trans (Conn.of_mem he))
        exact Or.inl ⟨he, mk_mem_edges.mpr ⟨hxC, hyC, hxy⟩⟩
      · have hyC : y ∉ cluster H a := fun hyC =>
          hxC (mem_cluster.mpr ((mem_cluster.mp hyC).trans (Conn.of_mem he).symm))
        exact Or.inr ⟨he, mk_mem_edges.mpr
          ⟨mem_sdiff.mpr ⟨hx, hxC⟩, mem_sdiff.mpr ⟨hy, hyC⟩, hxy⟩⟩

/-- The edges of `H` inside the component of `a` join `a` to the whole
component. -/
theorem cluster_inter_edges {Λ : Finset V} {H : Finset (Sym2 V)} (hH : H ⊆ edges Λ) (a : V) :
    cluster (H ∩ edges (cluster H a)) a = cluster H a := by
  ext x
  rw [mem_cluster, mem_cluster]
  refine ⟨Conn.mono inter_subset_left, conn_of_closed fun b c hb hbc => ?_⟩
  have hb' : Conn H a b := hb.mono inter_subset_left
  exact mem_inter.mpr ⟨hbc, mk_mem_edges.mpr ⟨mem_cluster.mpr hb',
    mem_cluster.mpr (hb'.trans (Conn.of_mem hbc)), (mk_mem_edges.mp (hH hbc)).2.2⟩⟩

/-- Edges outside the component of `a` do not change it. -/
theorem cluster_union_of_outside {Λ : Finset V} {H₁ H₂ : Finset (Sym2 V)} {a : V}
    (h₂ : H₂ ⊆ edges (Λ \ cluster H₁ a)) : cluster (H₁ ∪ H₂) a = cluster H₁ a := by
  ext x
  rw [mem_cluster, mem_cluster]
  refine ⟨conn_of_closed fun b c hb hbc => ?_, Conn.mono subset_union_left⟩
  rcases mem_union.mp hbc with h | h
  · exact h
  · exact absurd (mem_cluster.mpr hb) (mem_sdiff.mp (mk_mem_edges.mp (h₂ h)).1).2

/-- **The decomposition at a component.** An occupied set in which the
component of `a` is `C` is the union of a set of edges on `C` that joins `a`
to all of `C` and of any set of edges of the region outside `C`. -/
theorem sum_filter_cluster {Λ C : Finset V} (hC : C ⊆ Λ) (a : V) (Ψ : Finset (Sym2 V) → ℝ) :
    ∑ H ∈ (edges Λ).powerset with cluster H a = C, Ψ H =
      ∑ H₁ ∈ (edges C).powerset with cluster H₁ a = C,
        ∑ H₂ ∈ (edges (Λ \ C)).powerset, Ψ (H₁ ∪ H₂) := by
  have hd : Disjoint (edges C) (edges (Λ \ C)) := disjoint_edges disjoint_sdiff
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun H => (H ∩ edges C, H ∩ edges (Λ \ C))) (fun p => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hHΛ, rfl⟩ := mem_filter.mp hH
    rw [mem_powerset] at hHΛ
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      cluster_inter_edges hHΛ a⟩, mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    obtain ⟨hp₁, hc⟩ := mem_filter.mp hp₁
    rw [mem_powerset] at hp₁ hp₂
    have hp₂' : p.2 ⊆ edges (Λ \ cluster p.1 a) := by rwa [hc]
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hp₁.trans (edges_mono hC))
      (hp₂.trans (edges_mono sdiff_subset))), ?_⟩
    show cluster (p.1 ∪ p.2) a = C
    rw [cluster_union_of_outside hp₂', hc]
  · intro H hH
    obtain ⟨hHΛ, rfl⟩ := mem_filter.mp hH
    exact inter_edges_union_eq (mem_powerset.mp hHΛ) a
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    have hp₁' := mem_powerset.mp (mem_filter.mp hp₁).1
    have hp₂' := mem_powerset.mp hp₂
    exact Prod.ext (union_inter_left_of_disjoint hd hp₁' hp₂')
      (union_inter_right_of_disjoint hd hp₁' hp₂')
  · intro H hH
    obtain ⟨hHΛ, rfl⟩ := mem_filter.mp hH
    show Ψ H = Ψ (H ∩ edges (cluster H a) ∪ H ∩ edges (Λ \ cluster H a))
    rw [inter_edges_union_eq (mem_powerset.mp hHΛ) a]

/-! ### Two currents on two disjoint sets of sites -/

theorem dcWeight_union (K : Sym2 V → ℝ) {H₁ H₂ Q₁ Q₂ : Finset (Sym2 V)} (hd : Disjoint H₁ H₂)
    (h₁ : Q₁ ⊆ H₁) (h₂ : Q₂ ⊆ H₂) :
    dcWeight K (H₁ ∪ H₂) (Q₁ ∪ Q₂) = dcWeight K H₁ Q₁ * dcWeight K H₂ Q₂ := by
  have hQ : Disjoint Q₁ Q₂ := hd.mono h₁ h₂
  have hsd : (H₁ ∪ H₂) \ (Q₁ ∪ Q₂) = H₁ \ Q₁ ∪ H₂ \ Q₂ := by
    ext e
    have hd' : e ∈ H₁ → e ∉ H₂ := fun h => Finset.disjoint_left.mp hd h
    have h₁' := @h₁ e
    have h₂' := @h₂ e
    simp only [mem_sdiff, mem_union]
    tauto
  have hsd' : Disjoint (H₁ \ Q₁) (H₂ \ Q₂) := hd.mono sdiff_subset sdiff_subset
  unfold dcWeight
  rw [hsd, Finset.prod_union hQ, Finset.prod_union hsd']
  ring

omit [DecidableEq V] in
theorem union_symmDiff_union {α : Type*} [DecidableEq α] {S T F G F' G' : Finset α}
    (hd : Disjoint S T) (hF : F ⊆ S) (hG : G ⊆ T) (hF' : F' ⊆ S) (hG' : G' ⊆ T) :
    (F ∪ G) ∆ (F' ∪ G') = F ∆ F' ∪ G ∆ G' := by
  ext e
  have hd' : e ∈ S → e ∉ T := fun h => Finset.disjoint_left.mp hd h
  have a₁ := @hF e
  have a₂ := @hG e
  have a₃ := @hF' e
  have a₄ := @hG' e
  simp only [mem_symmDiff, mem_union]
  tauto

theorem bdry_union_of_disjoint {F F' : Finset (Sym2 V)} (h : Disjoint F F') :
    bdry (F ∪ F') = bdry F ∆ bdry F' := by
  have hsd : F ∆ F' = F ∪ F' := h.symmDiff_eq_sup
  rw [← hsd, bdry_symmDiff]

/-- The odd sites of the union of two edge sets on disjoint sets of sites. -/
theorem bdry_union_eq_iff {C D : Finset V} (hd : Disjoint C D) {F F' : Finset (Sym2 V)}
    (hF : F ⊆ edges C) (hF' : F' ⊆ edges D) (A : Finset V) :
    bdry (F ∪ F') = A ↔ bdry F = A ∩ C ∧ bdry F' = A \ C := by
  have h1 := bdry_subset hF
  have h2 := bdry_subset hF'
  rw [bdry_union_of_disjoint ((disjoint_edges hd).mono hF hF')]
  constructor
  · rintro rfl
    constructor
    · ext x
      have h1x := @h1 x
      have h2x := @h2 x
      have hdx : x ∈ C → x ∉ D := fun hx => Finset.disjoint_left.mp hd hx
      simp only [mem_inter, mem_symmDiff]
      tauto
    · ext x
      have h1x := @h1 x
      have h2x := @h2 x
      have hdx : x ∈ C → x ∉ D := fun hx => Finset.disjoint_left.mp hd hx
      simp only [mem_sdiff, mem_symmDiff]
      tauto
  · rintro ⟨h, h'⟩
    rw [h, h']
    ext x
    simp only [mem_symmDiff, mem_inter, mem_sdiff]
    tauto

theorem sum_filter_bdry_union {C D : Finset V} (hd : Disjoint C D) {H₁ H₂ : Finset (Sym2 V)}
    (h₁ : H₁ ⊆ edges C) (h₂ : H₂ ⊆ edges D) (A : Finset V) (g : Finset (Sym2 V) → ℝ) :
    ∑ F ∈ (H₁ ∪ H₂).powerset with bdry F = A, g F =
      ∑ F₁ ∈ H₁.powerset with bdry F₁ = A ∩ C, ∑ F₂ ∈ H₂.powerset with bdry F₂ = A \ C,
        g (F₁ ∪ F₂) := by
  have hdH : Disjoint H₁ H₂ := (disjoint_edges hd).mono h₁ h₂
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun F => (F ∩ H₁, F ∩ H₂)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    obtain ⟨hFH, hb⟩ := mem_filter.mp hF
    rw [mem_powerset] at hFH
    have hF' : F ∩ H₁ ∪ F ∩ H₂ = F := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hFH]
    have hb' := (bdry_union_eq_iff hd (F := F ∩ H₁) (F' := F ∩ H₂)
      (inter_subset_right.trans h₁) (inter_subset_right.trans h₂) A).mp (by rw [hF']; exact hb)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hb'.1⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hb'.2⟩⟩
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    obtain ⟨hp₁, hb₁⟩ := mem_filter.mp hp₁
    obtain ⟨hp₂, hb₂⟩ := mem_filter.mp hp₂
    rw [mem_powerset] at hp₁ hp₂
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union hp₁ hp₂),
      (bdry_union_eq_iff hd (hp₁.trans h₁) (hp₂.trans h₂) A).mpr ⟨hb₁, hb₂⟩⟩
  · intro F hF
    have hFH := mem_powerset.mp (mem_filter.mp hF).1
    show F ∩ H₁ ∪ F ∩ H₂ = F
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hFH]
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    have hp₁' := mem_powerset.mp (mem_filter.mp hp₁).1
    have hp₂' := mem_powerset.mp (mem_filter.mp hp₂).1
    exact Prod.ext (union_inter_left_of_disjoint hdH hp₁' hp₂')
      (union_inter_right_of_disjoint hdH hp₁' hp₂')
  · intro F hF
    have hFH := mem_powerset.mp (mem_filter.mp hF).1
    show g F = g (F ∩ H₁ ∪ F ∩ H₂)
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hFH]

/-- **Factorization.** For edge sets on two disjoint sets of sites the weight
of two currents is the product of the weights on the two sets, with the
sources divided between them. -/
theorem dcInner_union (K : Sym2 V → ℝ) {C D : Finset V} (hd : Disjoint C D)
    {H₁ H₂ : Finset (Sym2 V)} (h₁ : H₁ ⊆ edges C) (h₂ : H₂ ⊆ edges D) (A B : Finset V) :
    dcInner K (H₁ ∪ H₂) A B =
      dcInner K H₁ (A ∩ C) (B ∩ C) * dcInner K H₂ (A \ C) (B \ C) := by
  have hdH : Disjoint H₁ H₂ := (disjoint_edges hd).mono h₁ h₂
  unfold dcInner
  rw [sum_filter_bdry_union hd h₁ h₂ A, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun F₁ hF₁ => Finset.sum_congr rfl fun F₂ hF₂ => ?_
  have e₁ := mem_powerset.mp (mem_filter.mp hF₁).1
  have e₂ := mem_powerset.mp (mem_filter.mp hF₂).1
  rw [sum_filter_bdry_union hd h₁ h₂ B, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun F₁' hF₁' => Finset.sum_congr rfl fun F₂' hF₂' => ?_
  have e₁' := mem_powerset.mp (mem_filter.mp hF₁').1
  have e₂' := mem_powerset.mp (mem_filter.mp hF₂').1
  rw [union_symmDiff_union hdH e₁ e₂ e₁' e₂']
  exact dcWeight_union K hdH (symmDiff_subset_union.trans (union_subset e₁ e₁'))
    (symmDiff_subset_union.trans (union_subset e₂ e₂'))

/-! ### The exposure of the component -/

/-- The weight of the pairs of currents on `C` with sources `A` and `B` whose
occupied set joins `a` to every site of `C`. -/
def clusterSum (K : Sym2 V → ℝ) (C : Finset V) (a : V) (A B : Finset V) : ℝ :=
  ∑ H ∈ (edges C).powerset with cluster H a = C, dcInner K H A B

/-- The weight of the pairs of currents on `Λ` with sources `A` and `B` in
which the component of `a` is `C`: the weight on `C` times two spin sums of
the region outside `C`. -/
def exposed (K : Sym2 V → ℝ) (Λ C : Finset V) (a : V) (A B : Finset V) : ℝ :=
  clusterSum K C a (A ∩ C) (B ∩ C) * (htSum K (Λ \ C) (A \ C) * htSum K (Λ \ C) (B \ C))

theorem sum_filter_cluster_dcInner (K : Sym2 V → ℝ) {Λ C : Finset V} (hC : C ⊆ Λ) (a : V)
    (A B : Finset V) :
    ∑ H ∈ (edges Λ).powerset with cluster H a = C, dcInner K H A B = exposed K Λ C a A B := by
  rw [sum_filter_cluster hC a, exposed, htSum_mul_htSum, clusterSum, dcSum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun H₁ hH₁ => Finset.sum_congr rfl fun H₂ hH₂ => ?_
  rw [one_mul]
  exact dcInner_union K disjoint_sdiff (mem_powerset.mp (mem_filter.mp hH₁).1)
    (mem_powerset.mp hH₂) A B

/-- **Exposure of the component of `a`.** The two-current sum of a function
of the component of `a` is a sum over the possible components. -/
theorem dcSum_cluster (K : Sym2 V → ℝ) {Λ : Finset V} {a : V} (ha : a ∈ Λ) (ψ : Finset V → ℝ)
    (A B : Finset V) :
    dcSum K Λ (fun H => ψ (cluster H a)) A B =
      ∑ C ∈ Λ.powerset, ψ C * exposed K Λ C a A B := by
  have h1 : dcSum K Λ (fun H => ψ (cluster H a)) A B =
      ∑ C ∈ Λ.powerset, ∑ H ∈ (edges Λ).powerset with cluster H a = C,
        ψ (cluster H a) * dcInner K H A B :=
    Eq.symm (Finset.sum_fiberwise_of_maps_to (s := (edges Λ).powerset) (t := Λ.powerset)
      (g := fun H => cluster H a)
      (fun H hH => mem_powerset.mpr (cluster_subset (mem_powerset.mp hH) ha))
      (fun H => ψ (cluster H a) * dcInner K H A B))
  rw [h1]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [← sum_filter_cluster_dcInner K (mem_powerset.mp hC) a A B, Finset.mul_sum]
  exact Finset.sum_congr rfl fun H hH => by rw [(mem_filter.mp hH).2]

/-! ### Sources that no current has -/

theorem bdry_ne_singleton {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) (x : V) :
    bdry F ≠ {x} := by
  intro h
  have hx : x ∈ bdry F := by rw [h]; exact mem_singleton_self x
  obtain ⟨y, hy, hyx, -⟩ := exists_conn_of_mem_bdry hF (subset_refl F) hx
  rw [h, mem_singleton] at hy
  exact hyx hy

theorem htSum_singleton (K : Sym2 V → ℝ) (Λ : Finset V) (x : V) : htSum K Λ {x} = 0 := by
  have hempty : {F ∈ (edges Λ).powerset | bdry F = {x}} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun F hF hb =>
      bdry_ne_singleton (not_isDiag_of_subset_edges (mem_powerset.mp hF)) x hb
  rw [htSum, hempty, Finset.sum_empty]

theorem dcInner_singleton (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (x : V) (B : Finset V) : dcInner K H {x} B = 0 :=
  dcInner_eq_zero (fun ⟨_, hF, hb⟩ =>
    bdry_ne_singleton (fun e he => hH e (mem_powerset.mp hF he)) x hb) B

theorem clusterSum_singleton (K : Sym2 V → ℝ) (C : Finset V) (a x : V) (B : Finset V) :
    clusterSum K C a {x} B = 0 :=
  Finset.sum_eq_zero fun _ hH =>
    dcInner_singleton K (not_isDiag_of_subset_edges (mem_powerset.mp (mem_filter.mp hH).1)) x B

theorem clusterSum_of_notMem (K : Sym2 V → ℝ) {C : Finset V} {a : V} (ha : a ∉ C)
    (A B : Finset V) : clusterSum K C a A B = 0 := by
  have hempty : {H ∈ (edges C).powerset | cluster H a = C} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun H _ hc =>
      ha (by rw [← hc]; exact self_mem_cluster H a)
  rw [clusterSum, hempty, Finset.sum_empty]

/-! ### Pairs of sources and a component -/

theorem disjoint_pair {i l : V} {C : Finset V} (hi : i ∉ C) (hl : l ∉ C) :
    Disjoint ({i} ∆ {l} : Finset V) C :=
  Finset.disjoint_of_subset_left symmDiff_subset_union
    (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton_left.mpr hi, Finset.disjoint_singleton_left.mpr hl⟩)

theorem pair_sdiff_of_mem {i l : V} {C : Finset V} (hi : i ∉ C) (hl : l ∈ C) :
    ({i} ∆ {l} : Finset V) \ C = {i} := by
  ext x
  simp only [mem_sdiff, mem_symmDiff, mem_singleton]
  constructor
  · rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, hx⟩
    · rfl
    · exact absurd hl hx
  · rintro rfl
    exact ⟨Or.inl ⟨rfl, fun h => hi (by rw [h]; exact hl)⟩, hi⟩

theorem pair_inter_of_notMem {a b : V} {C : Finset V} (ha : a ∈ C) (hb : b ∉ C) :
    ({a} ∆ {b} : Finset V) ∩ C = {a} := by
  ext x
  simp only [mem_inter, mem_symmDiff, mem_singleton]
  constructor
  · rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, hx⟩
    · rfl
    · exact absurd hx hb
  · rintro rfl
    exact ⟨Or.inl ⟨rfl, fun h => hb (by rw [← h]; exact ha)⟩, ha⟩

theorem symmDiff_inter_of_disjoint {X C : Finset V} (h : Disjoint X C) (Y : Finset V) :
    (X ∆ Y) ∩ C = Y ∩ C := by
  ext x
  have hx : x ∈ X → x ∉ C := fun hx => Finset.disjoint_left.mp h hx
  simp only [mem_inter, mem_symmDiff]
  tauto

theorem symmDiff_sdiff_of_disjoint {X C : Finset V} (h : Disjoint X C) (Y : Finset V) :
    (X ∆ Y) \ C = X ∆ (Y \ C) := by
  ext x
  have hx : x ∈ X → x ∉ C := fun hx => Finset.disjoint_left.mp h hx
  simp only [mem_sdiff, mem_symmDiff]
  tauto

/-! ### The pair function outside the component -/

/-- At a fixed component `C` of `a`: inserting the pair function of the
region outside `C` is the same as giving the second current the sources
`i, l` and asking that `i` is outside `C`. -/
theorem pair_outside_mul_exposed (K : Sym2 V → ℝ) {Λ C : Finset V} {i l : V} (hi : i ∈ Λ)
    (hl : l ∈ Λ) (a : V) (A : Finset V) :
    pair K (Λ \ C) i l * exposed K Λ C a A ∅ =
      (1 - if i ∈ C then 1 else 0) * exposed K Λ C a A ({i} ∆ {l}) := by
  unfold exposed
  by_cases hiC : i ∈ C
  · have h0 : pair K (Λ \ C) i l = 0 := by simp [pair, hiC]
    rw [h0, ite_eq_left hiC]
    ring
  rw [ite_eq_right hiC]
  by_cases hlC : l ∈ C
  · have h0 : pair K (Λ \ C) i l = 0 := by simp [pair, hlC]
    rw [h0, pair_sdiff_of_mem hiC hlC, htSum_singleton]
    ring
  have hd := disjoint_pair hiC hlC
  have hiD : i ∈ Λ \ C := mem_sdiff.mpr ⟨hi, hiC⟩
  have hlD : l ∈ Λ \ C := mem_sdiff.mpr ⟨hl, hlC⟩
  have hz := (htSum_empty_pos K (Λ \ C)).ne'
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.sdiff_eq_self_of_disjoint hd,
    Finset.empty_inter, Finset.empty_sdiff, pair_of_mem K hiD hlD,
    corr_eq_htSum K (pair_subset hiD hlD), div_mul_eq_mul_div, div_eq_iff hz]
  ring

/-- At a fixed component `C` of `a`: inserting the square of the pair
function of the region outside `C` is the same as asking for a connection
from `i` to `l` outside `C`, written with the sources `i, l` switched into
both currents. -/
theorem pair_outside_sq_mul_exposed (K : Sym2 V → ℝ) {Λ C : Finset V} {i l : V} (hi : i ∈ Λ)
    (hl : l ∈ Λ) (a b : V) :
    pair K (Λ \ C) i l ^ 2 * exposed K Λ C a ({a} ∆ {b}) ∅ =
      ((1 - if i ∈ C then 1 else 0) * (1 - if l ∈ C then 1 else 0)) *
        exposed K Λ C a (({i} ∆ {l}) ∆ ({a} ∆ {b})) ({i} ∆ {l}) := by
  unfold exposed
  by_cases hiC : i ∈ C
  · have h0 : pair K (Λ \ C) i l = 0 := by simp [pair, hiC]
    rw [h0, ite_eq_left hiC]
    ring
  by_cases hlC : l ∈ C
  · have h0 : pair K (Λ \ C) i l = 0 := by simp [pair, hlC]
    rw [h0, ite_eq_left hlC]
    ring
  have hd := disjoint_pair hiC hlC
  rw [ite_eq_right hiC, ite_eq_right hlC, Finset.disjoint_iff_inter_eq_empty.mp hd,
    Finset.sdiff_eq_self_of_disjoint hd, symmDiff_inter_of_disjoint hd,
    symmDiff_sdiff_of_disjoint hd, Finset.empty_inter, Finset.empty_sdiff]
  by_cases haC : a ∈ C
  · by_cases hbC : b ∈ C
    · have hiD : i ∈ Λ \ C := mem_sdiff.mpr ⟨hi, hiC⟩
      have hlD : l ∈ Λ \ C := mem_sdiff.mpr ⟨hl, hlC⟩
      have hz := (htSum_empty_pos K (Λ \ C)).ne'
      have hbot : ({i} ∆ {l} : Finset V) ∆ ∅ = {i} ∆ {l} := by
        ext x
        simp [mem_symmDiff]
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (pair_subset haC hbC), hbot,
        pair_of_mem K hiD hlD, corr_eq_htSum K (pair_subset hiD hlD), div_pow,
        div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hz)]
      ring
    · rw [pair_inter_of_notMem haC hbC, clusterSum_singleton]
      ring
  · rw [clusterSum_of_notMem K haC]
    ring

/-- The mean of the pair function outside the component of `a` is the weight
of the event that `a` is not joined to `i` when the second current has the
sources `i, l`. -/
theorem dcSum_pair_outside (K : Sym2 V → ℝ) {Λ : Finset V} {a i l : V} (ha : a ∈ Λ)
    (hi : i ∈ Λ) (hl : l ∈ Λ) (A : Finset V) :
    dcSum K Λ (fun H => pair K (Λ \ cluster H a) i l) A ∅ =
      dcSum K Λ (fun H => 1 - connInd H a i) A ({i} ∆ {l}) := by
  have hR : (fun H : Finset (Sym2 V) => 1 - connInd H a i) =
      fun H => (fun C : Finset V => (1 : ℝ) - if i ∈ C then 1 else 0) (cluster H a) :=
    funext fun H => by rw [connInd_eq_ite]
  rw [hR]
  exact (dcSum_cluster K ha (fun C => pair K (Λ \ C) i l) A ∅).trans
    ((Finset.sum_congr rfl fun C _ => pair_outside_mul_exposed K hi hl a A).trans
      (dcSum_cluster K ha (fun C => (1 : ℝ) - if i ∈ C then 1 else 0) A ({i} ∆ {l})).symm)

/-- The mean of the square of the pair function outside the component of `a`
is the weight of the event that `i` is joined to `l` and neither lies in the
component of `a`, written with the sources `i, l` switched into both
currents. -/
theorem dcSum_pair_outside_sq (K : Sym2 V → ℝ) {Λ : Finset V} {a i l : V} (ha : a ∈ Λ)
    (hi : i ∈ Λ) (hl : l ∈ Λ) (b : V) :
    dcSum K Λ (fun H => pair K (Λ \ cluster H a) i l ^ 2) ({a} ∆ {b}) ∅ =
      dcSum K Λ (fun H => (1 - connInd H a i) * (1 - connInd H a l))
        (({i} ∆ {l}) ∆ ({a} ∆ {b})) ({i} ∆ {l}) := by
  have hR : (fun H : Finset (Sym2 V) => (1 - connInd H a i) * (1 - connInd H a l)) =
      fun H => (fun C : Finset V =>
        ((1 : ℝ) - if i ∈ C then 1 else 0) * (1 - if l ∈ C then 1 else 0)) (cluster H a) :=
    funext fun H => by rw [connInd_eq_ite, connInd_eq_ite]
  rw [hR]
  exact (dcSum_cluster K ha (fun C => pair K (Λ \ C) i l ^ 2) ({a} ∆ {b}) ∅).trans
    ((Finset.sum_congr rfl fun C _ => pair_outside_sq_mul_exposed K hi hl a b).trans
      (dcSum_cluster K ha (fun C => ((1 : ℝ) - if i ∈ C then 1 else 0) *
        (1 - if l ∈ C then 1 else 0)) (({i} ∆ {l}) ∆ ({a} ∆ {b})) ({i} ∆ {l})).symm)

/-! ### Switching the pair `i, l` -/

/-- With the sources `a, b` in one current and `i, l` in the other, the four
sites are together exactly when `a` is joined to `i`. -/
theorem meetInd_mul_dcInner (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (a b i l : V) :
    meetInd H a b i l * dcInner K H ({a} ∆ {b}) ({i} ∆ {l}) =
      connInd H a i * dcInner K H ({a} ∆ {b}) ({i} ∆ {l}) := by
  by_cases h₁ : Conn H a b
  · by_cases h₂ : Conn H i l
    · have hm : meetInd H a b i l = connInd H a i := by
        unfold meetInd
        rw [connInd_of_conn h₁, one_mul]
        by_cases h : Conn H a i
        · rw [connInd_of_conn h, connInd_of_conn (h.trans h₂), mul_one]
        · rw [connInd_of_not_conn h, zero_mul]
      rw [hm]
    · have h0 : dcInner K H ({a} ∆ {b}) ({i} ∆ {l}) = 0 := by
        rw [dcInner_comm, dcInner_pair K hH i l, connInd_of_not_conn h₂, zero_mul]
      rw [h0, mul_zero, mul_zero]
  · have h0 : dcInner K H ({a} ∆ {b}) ({i} ∆ {l}) = 0 := by
      rw [dcInner_pair K hH a b, connInd_of_not_conn h₁, zero_mul]
    rw [h0, mul_zero, mul_zero]

/-- The weight of the event that `a` is not joined to `i`, under the sources
`a, b` and `i, l`: the product of the two spin sums less the meeting weight
of formula (8). -/
theorem dcSum_not_connInd (K : Sym2 V → ℝ) (Λ : Finset V) (a b i l : V) :
    dcSum K Λ (fun H => 1 - connInd H a i) ({a} ∆ {b}) ({i} ∆ {l}) =
      htSum K Λ ({a} ∆ {b}) * htSum K Λ ({i} ∆ {l}) -
        dcSum K Λ (fun H => meetInd H a b i l) ({a} ∆ {b}) ({i} ∆ {l}) := by
  rw [htSum_mul_htSum]
  unfold dcSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [meetInd_mul_dcInner K (not_isDiag_of_subset_edges (mem_powerset.mp hH))]
  ring

/-- Switching the pair `i, l` into both currents on the event that `i` is
joined to `l`. -/
theorem dcInner_switch_pair (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (i l : V) (A : Finset V) :
    dcInner K H (({i} ∆ {l}) ∆ A) ({i} ∆ {l}) = connInd H i l * dcInner K H A ∅ := by
  rw [dcInner_comm, dcInner_pair K hH, symmDiff_symmDiff_cancel_left, dcInner_comm]

/-- The weight of the event that `i` is joined to `l` under the sources `A`
and none. For `A = {a, b}` it is `G(i, l) ⟨σ_a σ_b σ_i σ_l⟩` before
normalization. -/
theorem dcSum_connInd_pair (K : Sym2 V → ℝ) (Λ : Finset V) (i l : V) (A : Finset V) :
    dcSum K Λ (fun H => connInd H i l) A ∅ =
      htSum K Λ (({i} ∆ {l}) ∆ A) * htSum K Λ ({i} ∆ {l}) := by
  rw [htSum_mul_htSum]
  unfold dcSum
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [one_mul, dcInner_switch_pair K (not_isDiag_of_subset_edges (mem_powerset.mp hH))]

/-- The weight of the event that `i` is joined to `l` outside the component
of `a`: the weight of a connection less the weight of two visits. -/
theorem dcSum_outside_conn (K : Sym2 V → ℝ) (Λ : Finset V) (a i l : V) (A : Finset V) :
    dcSum K Λ (fun H => (1 - connInd H a i) * (1 - connInd H a l)) (({i} ∆ {l}) ∆ A)
        ({i} ∆ {l}) =
      htSum K Λ (({i} ∆ {l}) ∆ A) * htSum K Λ ({i} ∆ {l}) -
        dcSum K Λ (fun H => connInd H a i * connInd H a l) A ∅ := by
  rw [← dcSum_connInd_pair]
  unfold dcSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [dcInner_switch_pair K (not_isDiag_of_subset_edges (mem_powerset.mp hH))]
  linear_combination dcInner K H A ∅ * connInd_outside_mul H a i l

/-! ### Formulas (9) and (10) -/

/-- The loss `d = G(i, l) - G'(i, l)`: the pair function of the region less
the pair function of the region without the component of `a` in `H`. -/
def loss (K : Sym2 V → ℝ) (Λ : Finset V) (a i l : V) (H : Finset (Sym2 V)) : ℝ :=
  pair K Λ i l - pair K (Λ \ cluster H a) i l

/-- The weight of two visits: `G(a, b) P^{ab,0}(u, w ∈ C_ab)`, the weight of
the event that the component of `a` under a current with sources `a, b` and a
current without sources contains `u` and `w`. -/
def twoVisit (K : Sym2 V → ℝ) (Λ : Finset V) (a b u w : V) : ℝ :=
  dcMean K Λ (fun H => connInd H a u * connInd H a w) ({a} ∆ {b}) ∅

theorem twoVisit_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (a b u w : V) :
    0 ≤ twoVisit K Λ a b u w :=
  dcMean_nonneg hK Λ (fun H => mul_nonneg (connInd_nonneg H a u) (connInd_nonneg H a w)) _ _

theorem dcSum_loss (K : Sym2 V → ℝ) (Λ : Finset V) (a i l : V) (A : Finset V) :
    dcSum K Λ (loss K Λ a i l) A ∅ =
      pair K Λ i l * (htSum K Λ A * htSum K Λ ∅) -
        dcSum K Λ (fun H => pair K (Λ \ cluster H a) i l) A ∅ := by
  rw [htSum_mul_htSum]
  unfold dcSum loss
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun H _ => by ring

theorem dcSum_loss_sq (K : Sym2 V → ℝ) (Λ : Finset V) (a i l : V) (A : Finset V) :
    dcSum K Λ (fun H => loss K Λ a i l H ^ 2) A ∅ =
      pair K Λ i l ^ 2 * (htSum K Λ A * htSum K Λ ∅) -
        2 * pair K Λ i l * dcSum K Λ (fun H => pair K (Λ \ cluster H a) i l) A ∅ +
        dcSum K Λ (fun H => pair K (Λ \ cluster H a) i l ^ 2) A ∅ := by
  rw [htSum_mul_htSum]
  unfold dcSum loss
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun H _ => by ring

/-- **Formula (9).** `G(a, b) E^{ab,0} d = J(a, b, i, l)`: under a current
with sources `a, b` and a current without sources, the mean loss of the pair
function at `i, l` from removing the component of `a` is `J(a, b, i, l)`. -/
theorem dcMean_loss (K : Sym2 V → ℝ) {Λ : Finset V} {a b i l : V} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (hi : i ∈ Λ) (hl : l ∈ Λ) :
    dcMean K Λ (loss K Λ a i l) ({a} ∆ {b}) ∅ = J4 K Λ a b i l := by
  have hz := (htSum_empty_pos K Λ).ne'
  have e_il : htSum K Λ ({i} ∆ {l}) = pair K Λ i l * htSum K Λ ∅ :=
    (div_eq_iff hz).mp (by rw [pair_of_mem K hi hl, corr_eq_htSum K (pair_subset hi hl)])
  have hI := dcSum_pair_outside K ha hi hl ({a} ∆ {b})
  rw [dcSum_not_connInd] at hI
  rw [J4_eq_dcMean K ha hb hi hl, dcMean, dcMean, dcSum_loss, hI, e_il]
  congr 1
  ring

/-- **Formula (10).** The weight of two visits is
`G(i,l) (G(a,i) G(b,l) + G(a,l) G(b,i))` less the mean of the squared
loss. -/
theorem twoVisit_eq (K : Sym2 V → ℝ) {Λ : Finset V} {a b i l : V} (ha : a ∈ Λ) (hb : b ∈ Λ)
    (hi : i ∈ Λ) (hl : l ∈ Λ) :
    twoVisit K Λ a b i l =
      pair K Λ i l * (pair K Λ a i * pair K Λ b l + pair K Λ a l * pair K Λ b i) -
        dcMean K Λ (fun H => loss K Λ a i l H ^ 2) ({a} ∆ {b}) ∅ := by
  have hz := (htSum_empty_pos K Λ).ne'
  have hS : ({a} ∆ {b} ∆ {i} ∆ {l} : Finset V) ⊆ Λ :=
    symmDiff_subset_union.trans (union_subset (symmDiff_subset_union.trans
      (union_subset (pair_subset ha hb) (singleton_subset_iff.mpr hi)))
      (singleton_subset_iff.mpr hl))
  have hset : (({i} ∆ {l}) ∆ ({a} ∆ {b}) : Finset V) = {a} ∆ {b} ∆ {i} ∆ {l} := by
    rw [symmDiff_comm, symmDiff_assoc ({a} ∆ {b} : Finset V) {i} {l}]
  have e_ab : htSum K Λ ({a} ∆ {b}) = pair K Λ a b * htSum K Λ ∅ :=
    (div_eq_iff hz).mp (by rw [pair_of_mem K ha hb, corr_eq_htSum K (pair_subset ha hb)])
  have e_il : htSum K Λ ({i} ∆ {l}) = pair K Λ i l * htSum K Λ ∅ :=
    (div_eq_iff hz).mp (by rw [pair_of_mem K hi hl, corr_eq_htSum K (pair_subset hi hl)])
  have e_4 : htSum K Λ (({i} ∆ {l}) ∆ ({a} ∆ {b})) = four K Λ a b i l * htSum K Λ ∅ := by
    have h : four K Λ a b i l = corr K Λ ({a} ∆ {b} ∆ {i} ∆ {l}) := by
      simp [four, ha, hb, hi, hl]
    refine (div_eq_iff hz).mp ?_
    rw [h, corr_eq_htSum K hS, hset]
  have e_M : dcSum K Λ (fun H => meetInd H a b i l) ({a} ∆ {b}) ({i} ∆ {l}) =
      J4 K Λ a b i l * htSum K Λ ∅ ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 hz)).mp (by rw [J4_eq_dcMean K ha hb hi hl, dcMean])
  have hI := dcSum_pair_outside K ha hi hl ({a} ∆ {b})
  rw [dcSum_not_connInd] at hI
  have hII := dcSum_pair_outside_sq K ha hi hl b
  rw [dcSum_outside_conn] at hII
  rw [twoVisit, dcMean, dcMean, dcSum_loss_sq, hI, hII, eq_sub_iff_add_eq, ← add_div,
    div_eq_iff (pow_ne_zero 2 hz), e_M, e_ab, e_il, e_4, J4]
  ring

/-- **The bound on two visits.** For nonnegative couplings,
`G(a,b) P^{ab,0}(i, l ∈ C_ab) ≤ G(i,l) (G(a,i) G(b,l) + G(a,l) G(b,i))`. -/
theorem twoVisit_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V} {a b i l : V}
    (ha : a ∈ Λ) (hb : b ∈ Λ) (hi : i ∈ Λ) (hl : l ∈ Λ) :
    twoVisit K Λ a b i l ≤
      pair K Λ i l * (pair K Λ a i * pair K Λ b l + pair K Λ a l * pair K Λ b i) := by
  rw [twoVisit_eq K ha hb hi hl]
  exact sub_le_self _ (dcMean_nonneg hK Λ (fun H => sq_nonneg _) _ _)

end HigherVoa.Ising
