module

public import HigherVoa.Ising.Switching

/-!
# Monotonicity in the couplings and in the region

Section 2.1. Each spin product increases with each coupling. To compare
a free subgraph with the larger graph, first add isolated spins and then
increase couplings.

The manuscript differentiates in the coupling. Here the increase of one
coupling by `δ` is computed exactly,
`⟨σ_A⟩' = (⟨σ_A⟩ + t ⟨σ_A σ_x σ_y⟩) / (1 + t ⟨σ_x σ_y⟩)` with `t = tanh δ`,
so Griffiths' second inequality gives the comparison without calculus.

## Main statements

* `Ising.spinSum_update`: the effect of increasing one coupling.
* `Ising.corr_mono_coupling`: spin products increase with the couplings.
* `Ising.corr_restrict`: the state on `Λ` is the state on `Λ' ⊇ Λ` with the
  couplings outside `Λ` set to zero.
* `Ising.corr_mono_region`: spin products increase with the region.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Products of spins -/

theorem spin_mul_self (S : Finset V) (x : V) : spin S x * spin S x = 1 := by
  rcases spin_eq_one_or S x with h | h <;> simp [h]

/-- `σ_A σ_B = σ_{A ∆ B}`. -/
theorem prod_spin_mul (S A B : Finset V) :
    (∏ x ∈ A, spin S x) * ∏ x ∈ B, spin S x = ∏ x ∈ A ∆ B, spin S x := by
  have hA : ∏ x ∈ A, spin S x = (∏ x ∈ A \ B, spin S x) * ∏ x ∈ A ∩ B, spin S x := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∏ x ∈ B, spin S x = (∏ x ∈ B \ A, spin S x) * ∏ x ∈ A ∩ B, spin S x := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hsq : (∏ x ∈ A ∩ B, spin S x) * ∏ x ∈ A ∩ B, spin S x = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ => spin_mul_self S x
  rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff, hA, hB]
  linear_combination (∏ x ∈ A \ B, spin S x) * (∏ x ∈ B \ A, spin S x) * hsq

/-! ### One coupling -/

theorem energy_update {Λ : Finset V} {e₀ : Sym2 V} (he : e₀ ∈ edges Λ) (K : Sym2 V → ℝ) (v : ℝ)
    (S : Finset V) :
    energy (Function.update K e₀ v) Λ S = energy K Λ S + (v - K e₀) * bond S e₀ := by
  have h1 := Finset.sum_erase_add (edges Λ) (fun e => Function.update K e₀ v e * bond S e) he
  have h2 := Finset.sum_erase_add (edges Λ) (fun e => K e * bond S e) he
  have h3 : ∑ e ∈ (edges Λ).erase e₀, Function.update K e₀ v e * bond S e =
      ∑ e ∈ (edges Λ).erase e₀, K e * bond S e :=
    Finset.sum_congr rfl fun e he' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  beta_reduce at h1 h2
  rw [Function.update_self] at h1
  unfold energy
  linarith

/-- The effect of increasing the coupling of one edge of the region by `δ`. -/
theorem spinSum_update {Λ : Finset V} {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) (hxy : x ≠ y)
    (K : Sym2 V → ℝ) (δ : ℝ) (A : Finset V) :
    spinSum (Function.update K s(x, y) (K s(x, y) + δ)) Λ A =
      Real.cosh δ * spinSum K Λ A + Real.sinh δ * spinSum K Λ (A ∆ {x, y}) := by
  have he : s(x, y) ∈ edges Λ := mk_mem_edges.mpr ⟨hx, hy, hxy⟩
  unfold spinSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hb : bond S s(x, y) = ∏ z ∈ ({x, y} : Finset V), spin S z := by
    rw [Finset.prod_pair hxy, bond_mk]
  rw [energy_update he, add_sub_cancel_left, Real.exp_add, exp_mul_bond, ← prod_spin_mul, hb]
  ring

theorem corr_congr {K K' : Sym2 V → ℝ} {Λ : Finset V} (h : ∀ e ∈ edges Λ, K e = K' e)
    (A : Finset V) : corr K Λ A = corr K' Λ A := by
  have hE : ∀ S, energy K Λ S = energy K' Λ S := fun S =>
    Finset.sum_congr rfl fun e he => by rw [h e he]
  have hS : ∀ B, spinSum K Λ B = spinSum K' Λ B := fun B =>
    Finset.sum_congr rfl fun S _ => by rw [hE S]
  unfold corr
  rw [hS A, hS ∅]

/-- A spin product does not decrease when one coupling is increased. -/
theorem corr_le_corr_update {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A : Finset V)
    (e₀ : Sym2 V) {δ : ℝ} (hδ : 0 ≤ δ) :
    corr K Λ A ≤ corr (Function.update K e₀ (K e₀ + δ)) Λ A := by
  by_cases he : e₀ ∈ edges Λ
  · by_cases hA : A ⊆ Λ
    · induction e₀ using Sym2.ind with
      | _ x y =>
        obtain ⟨hx, hy, hxy⟩ := mk_mem_edges.mp he
        have hxyΛ : ({x, y} : Finset V) ⊆ Λ := by
          intro z hz
          rw [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hAxy : A ∆ {x, y} ⊆ Λ := symmDiff_subset_union.trans (union_subset hA hxyΛ)
        have hempty : (∅ : Finset V) ∆ {x, y} = {x, y} := by
          ext z
          simp [mem_symmDiff]
        have hZ := spinSum_empty_pos K Λ
        have hc := Real.cosh_pos δ
        have hs : 0 ≤ Real.sinh δ := Real.sinh_nonneg_iff.mpr hδ
        have hg : 0 ≤ spinSum K Λ {x, y} := by
          have := corr_nonneg hK Λ {x, y}
          rw [corr_of_subset K hxyΛ] at this
          have h := mul_nonneg this hZ.le
          rwa [div_mul_cancel₀ _ hZ.ne'] at h
        have hG2 := corr_mul_le hK Λ A {x, y}
        rw [corr_of_subset K hA, corr_of_subset K hxyΛ, corr_of_subset K hAxy, div_mul_div_comm,
          div_le_div_iff₀ (mul_pos hZ hZ) hZ] at hG2
        have h' : spinSum K Λ A * spinSum K Λ {x, y} ≤ spinSum K Λ (A ∆ {x, y}) * spinSum K Λ ∅ :=
          le_of_mul_le_mul_right (by linarith) hZ
        have hden : 0 < Real.cosh δ * spinSum K Λ ∅ + Real.sinh δ * spinSum K Λ {x, y} :=
          add_pos_of_pos_of_nonneg (mul_pos hc hZ) (mul_nonneg hs hg)
        rw [corr_of_subset K hA, corr_of_subset _ hA, spinSum_update hx hy hxy,
          spinSum_update hx hy hxy, hempty, div_le_div_iff₀ hZ hden]
        have h'' := mul_le_mul_of_nonneg_left h' hs
        linarith
    · rw [corr_of_not_subset K hA, corr_of_not_subset _ hA]
  · refine le_of_eq (corr_congr (fun e he' => ?_) A)
    have hne : e ≠ e₀ := fun h => he (h ▸ he')
    rw [Function.update_of_ne hne]

/-! ### All couplings -/

/-- **Monotonicity in the couplings**: a spin product does not decrease when
ferromagnetic couplings are increased. -/
theorem corr_mono_coupling {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hKK' : ∀ e, K e ≤ K' e)
    (Λ A : Finset V) : corr K Λ A ≤ corr K' Λ A := by
  have key : ∀ T : Finset (Sym2 V),
      corr K Λ A ≤ corr (fun e => if e ∈ T then K' e else K e) Λ A := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert e₀ T he₀ ih =>
      have hK_T : ∀ e, 0 ≤ (fun e => if e ∈ T then K' e else K e) e := fun e => by
        dsimp only
        split_ifs
        · exact (hK e).trans (hKK' e)
        · exact hK e
      have hupd : (fun e => if e ∈ insert e₀ T then K' e else K e) =
          Function.update (fun e => if e ∈ T then K' e else K e) e₀
            ((fun e => if e ∈ T then K' e else K e) e₀ + (K' e₀ - K e₀)) := by
        funext e
        by_cases h : e = e₀
        · rw [h]
          simp only [mem_insert, true_or, ite_true, Function.update_self, he₀, ite_false]
          ring
        · simp [mem_insert, h]
      rw [hupd]
      exact ih.trans (corr_le_corr_update hK_T Λ A e₀ (sub_nonneg.mpr (hKK' e₀)))
  refine (key (edges Λ)).trans (le_of_eq (corr_congr (fun e he => ?_) A))
  simp [he]

/-! ### The region -/

/-- With zero couplings outside `Λ`, the parity expansion on `Λ' ⊇ Λ` is
that on `Λ`. -/
theorem htSum_restrict (K : Sym2 V → ℝ) {Λ Λ' : Finset V} (h : Λ ⊆ Λ') (A : Finset V) :
    htSum (fun e => if e ∈ edges Λ then K e else 0) Λ' A = htSum K Λ A := by
  unfold htSum
  symm
  have hsub : {F ∈ (edges Λ).powerset | bdry F = A} ⊆ {F ∈ (edges Λ').powerset | bdry F = A} := by
    intro F hF
    rw [mem_filter, mem_powerset] at hF ⊢
    exact ⟨hF.1.trans (edges_mono h), hF.2⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun F hF => ?_
    have hF' := mem_powerset.mp (mem_filter.mp hF).1
    unfold htWeight
    congr 1
    · exact Finset.prod_congr rfl fun e he => by simp [hF' he]
    · have hsub2 : edges Λ \ F ⊆ edges Λ' \ F :=
        Finset.sdiff_subset_sdiff (edges_mono h) (subset_refl F)
      rw [← Finset.prod_subset hsub2]
      · exact Finset.prod_congr rfl fun e he => by simp [(mem_sdiff.mp he).1]
      · intro e he he'
        have hnot : e ∉ edges Λ := fun hmem => he' (mem_sdiff.mpr ⟨hmem, (mem_sdiff.mp he).2⟩)
        simp [hnot]
  · intro F hF hF'
    rw [mem_filter, mem_powerset] at hF hF'
    have hnot : ¬ F ⊆ edges Λ := fun hsubF => hF' ⟨hsubF, hF.2⟩
    obtain ⟨e, heF, heΛ⟩ := Finset.not_subset.mp hnot
    unfold htWeight
    rw [Finset.prod_eq_zero heF (by simp [heΛ]), zero_mul]

/-- The state on `Λ` is the state on `Λ' ⊇ Λ` with the couplings outside `Λ`
set to zero. -/
theorem corr_restrict (K : Sym2 V → ℝ) {Λ Λ' A : Finset V} (h : Λ ⊆ Λ') (hA : A ⊆ Λ) :
    corr (fun e => if e ∈ edges Λ then K e else 0) Λ' A = corr K Λ A := by
  rw [corr_eq_htSum _ (hA.trans h), corr_eq_htSum K hA, htSum_restrict K h, htSum_restrict K h]

/-- **Monotonicity in the region**: a spin product does not decrease when
the region grows. -/
theorem corr_mono_region {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ Λ' : Finset V} (h : Λ ⊆ Λ')
    (A : Finset V) : corr K Λ A ≤ corr K Λ' A := by
  by_cases hA : A ⊆ Λ
  · rw [← corr_restrict K h hA]
    refine corr_mono_coupling (fun e => ?_) (fun e => ?_) Λ' A
    · split_ifs
      exacts [hK e, le_rfl]
    · split_ifs
      exacts [le_rfl, hK e]
  · rw [corr_of_not_subset K hA]
    exact corr_nonneg hK Λ' A

end HigherVoa.Ising
