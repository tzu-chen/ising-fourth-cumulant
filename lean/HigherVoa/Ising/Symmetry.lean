module

public import HigherVoa.Ising.Statement
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Relabelling the sites, and the symmetries of the cubic lattice

The symmetries used in Sections 2.1 and 11 are translation invariance
of the free state and invariance under sign changes and permutations
of coordinates for the cubic lattice.

A bijection `e` of the sites that carries the couplings `K` to the couplings
`K'` carries every finite-volume state, and the free state, of `K` to those
of `K'`.

## Main statements

* `Ising.corr_map`: `⟨σ_{e A}⟩` on `e Λ` for `K'` equals `⟨σ_A⟩` on `Λ` for
  `K`.
* `Ising.corrInf_map`: the same for the free state.
* `Ising.G_map`, `Ising.J_map`: a bijection of `ℤ³` that preserves the `ℓ¹`
  distance preserves the pair function and `J` of the nearest-neighbour
  model.
* `Ising.G_add_right`, `Ising.G_eq_zero_sub`: translation invariance.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

section Maps

variable {V W : Type*}

theorem map_map_symm (e : V ≃ W) (Λ : Finset V) :
    (Λ.map e.toEmbedding).map e.symm.toEmbedding = Λ := by
  ext x
  simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]

theorem map_symm_map (e : V ≃ W) (T : Finset W) :
    (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
  ext x
  simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]

variable [DecidableEq V] [DecidableEq W]

theorem map_pair_sources (e : V ≃ W) (x y : V) :
    (({x} : Finset V) ∆ {y}).map e.toEmbedding = {e x} ∆ {e y} := by
  ext z
  simp only [Finset.mem_map_equiv, mem_symmDiff, mem_singleton, Equiv.symm_apply_eq]

theorem map_four_sources (e : V ≃ W) (x y z w : V) :
    (({x} : Finset V) ∆ {y} ∆ {z} ∆ {w}).map e.toEmbedding = {e x} ∆ {e y} ∆ {e z} ∆ {e w} := by
  ext u
  simp only [Finset.mem_map_equiv, mem_symmDiff, mem_singleton, Equiv.symm_apply_eq]

theorem spin_map (e : V ≃ W) (S : Finset V) (x : V) :
    spin (S.map e.toEmbedding) (e x) = spin S x := by
  unfold spin
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

theorem bond_map (e : V ≃ W) (S : Finset V) (z : Sym2 V) :
    bond (S.map e.toEmbedding) (Sym2.map e z) = bond S z := by
  induction z using Sym2.ind with
  | _ x y => rw [Sym2.map_mk, bond_mk, bond_mk, spin_map, spin_map]

theorem map_mem_edges (e : V ≃ W) {Λ : Finset V} {z : Sym2 V} (hz : z ∈ edges Λ) :
    Sym2.map e z ∈ edges (Λ.map e.toEmbedding) := by
  induction z using Sym2.ind with
  | _ x y =>
    rw [mk_mem_edges] at hz
    rw [Sym2.map_mk, mk_mem_edges]
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    exact ⟨hz.1, hz.2.1, e.injective.ne hz.2.2⟩

theorem energy_map (e : V ≃ W) {K : Sym2 V → ℝ} {K' : Sym2 W → ℝ}
    (hK : ∀ z, K' (Sym2.map e z) = K z) (Λ S : Finset V) :
    energy K' (Λ.map e.toEmbedding) (S.map e.toEmbedding) = energy K Λ S := by
  unfold energy
  symm
  refine Finset.sum_nbij' (Sym2.map e) (Sym2.map e.symm) (fun z hz => map_mem_edges e hz)
    (fun z hz => ?_) (fun z _ => ?_) (fun z _ => ?_) (fun z _ => ?_)
  · have h := map_mem_edges e.symm hz
    rwa [map_map_symm] at h
  · induction z using Sym2.ind with
    | _ x y => simp only [Sym2.map_mk, Equiv.symm_apply_apply]
  · induction z using Sym2.ind with
    | _ x y => simp only [Sym2.map_mk, Equiv.apply_symm_apply]
  · rw [hK, bond_map]

theorem spinSum_map (e : V ≃ W) {K : Sym2 V → ℝ} {K' : Sym2 W → ℝ}
    (hK : ∀ z, K' (Sym2.map e z) = K z) (Λ A : Finset V) :
    spinSum K' (Λ.map e.toEmbedding) (A.map e.toEmbedding) = spinSum K Λ A := by
  unfold spinSum
  symm
  refine Finset.sum_nbij' (fun S => S.map e.toEmbedding) (fun T => T.map e.symm.toEmbedding)
    (fun S hS => ?_) (fun T hT => ?_) (fun S _ => map_map_symm e S)
    (fun T _ => map_symm_map e T) (fun S _ => ?_)
  · rw [Finset.mem_powerset] at hS ⊢
    exact Finset.map_subset_map.mpr hS
  · rw [Finset.mem_powerset] at hT ⊢
    have h := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hT
    rwa [map_map_symm] at h
  · show (∏ x ∈ A, spin S x) * Real.exp (energy K Λ S) =
      (∏ x ∈ A.map e.toEmbedding, spin (S.map e.toEmbedding) x) *
        Real.exp (energy K' (Λ.map e.toEmbedding) (S.map e.toEmbedding))
    rw [energy_map e hK, Finset.prod_map]
    congr 1
    exact Finset.prod_congr rfl fun x _ => (spin_map e S x).symm

/-- A bijection of the sites that carries the couplings `K` to `K'` carries
the Gibbs state of `K` on `Λ` to that of `K'` on the image of `Λ`. -/
theorem corr_map (e : V ≃ W) {K : Sym2 V → ℝ} {K' : Sym2 W → ℝ}
    (hK : ∀ z, K' (Sym2.map e z) = K z) (Λ A : Finset V) :
    corr K' (Λ.map e.toEmbedding) (A.map e.toEmbedding) = corr K Λ A := by
  by_cases h : A ⊆ Λ
  · have h0 := spinSum_map e hK Λ ∅
    rw [Finset.map_empty] at h0
    rw [corr_of_subset K h, corr_of_subset K' (Finset.map_subset_map.mpr h), spinSum_map e hK, h0]
  · rw [corr_of_not_subset K h, corr_of_not_subset K' fun h' => h (Finset.map_subset_map.mp h')]

/-- The free state is carried along by a bijection of the sites that carries
the couplings. -/
theorem corrInf_map (e : V ≃ W) {K : Sym2 V → ℝ} {K' : Sym2 W → ℝ}
    (hK : ∀ z, K' (Sym2.map e z) = K z) (A : Finset V) :
    corrInf K' (A.map e.toEmbedding) = corrInf K A := by
  unfold corrInf
  have h := (Equiv.finsetCongr e).iSup_comp
    (g := fun Λ' : Finset W => corr K' Λ' (A.map e.toEmbedding))
  rw [← h]
  exact iSup_congr fun Λ => corr_map e hK Λ A

theorem pairInf_map (e : V ≃ W) {K : Sym2 V → ℝ} {K' : Sym2 W → ℝ}
    (hK : ∀ z, K' (Sym2.map e z) = K z) (x y : V) : pairInf K' (e x) (e y) = pairInf K x y := by
  unfold pairInf
  rw [← map_pair_sources e x y]
  exact corrInf_map e hK _

theorem fourInf_map (e : V ≃ W) {K : Sym2 V → ℝ} {K' : Sym2 W → ℝ}
    (hK : ∀ z, K' (Sym2.map e z) = K z) (x y z w : V) :
    fourInf K' (e x) (e y) (e z) (e w) = fourInf K x y z w := by
  unfold fourInf
  rw [← map_four_sources e x y z w]
  exact corrInf_map e hK _

theorem J4Inf_map (e : V ≃ W) {K : Sym2 V → ℝ} {K' : Sym2 W → ℝ}
    (hK : ∀ z, K' (Sym2.map e z) = K z) (x y z w : V) :
    J4Inf K' (e x) (e y) (e z) (e w) = J4Inf K x y z w := by
  unfold J4Inf
  simp only [pairInf_map e hK, fourInf_map e hK]

end Maps

/-! ### The cubic lattice -/

theorem nnCoupling_map (β : ℝ) (e : Site ≃ Site) (he : ∀ x y, dist1 (e x) (e y) = dist1 x y)
    (z : Sym2 Site) : nnCoupling β (Sym2.map e z) = nnCoupling β z := by
  induction z using Sym2.ind with
  | _ x y => rw [Sym2.map_mk, nnCoupling_mk, nnCoupling_mk, he]

/-- A bijection of `ℤ³` that preserves the `ℓ¹` distance preserves the pair
function of the free state. -/
theorem G_map (β : ℝ) (e : Site ≃ Site) (he : ∀ x y, dist1 (e x) (e y) = dist1 x y)
    (x y : Site) : G β (e x) (e y) = G β x y :=
  pairInf_map e (nnCoupling_map β e he) x y

/-- A bijection of `ℤ³` that preserves the `ℓ¹` distance preserves `J` in
the free state. -/
theorem J_map (β : ℝ) (e : Site ≃ Site) (he : ∀ x y, dist1 (e x) (e y) = dist1 x y)
    (x y z w : Site) : J β (e x) (e y) (e z) (e w) = J β x y z w :=
  J4Inf_map e (nnCoupling_map β e he) x y z w

theorem dist1_add_right (x y a : Site) : dist1 (x + a) (y + a) = dist1 x y := by
  unfold dist1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

theorem dist1_sub_right (x y a : Site) : dist1 (x - a) (y - a) = dist1 x y := by
  unfold dist1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right]

/-- Translation invariance of the pair function of the free state. -/
theorem G_add_right (β : ℝ) (x y a : Site) : G β (x + a) (y + a) = G β x y :=
  G_map β (Equiv.addRight a) (fun x y => dist1_add_right x y a) x y

/-- Translation invariance of `J` in the free state. -/
theorem J_add_right (β : ℝ) (x y z w a : Site) :
    J β (x + a) (y + a) (z + a) (w + a) = J β x y z w :=
  J_map β (Equiv.addRight a) (fun x y => dist1_add_right x y a) x y z w

/-- The pair function depends on the difference of its arguments. -/
theorem G_eq_zero_sub (β : ℝ) (x y : Site) : G β x y = G β 0 (y - x) := by
  have h := G_add_right β 0 (y - x) x
  rwa [zero_add, sub_add_cancel] at h

end HigherVoa.Ising
