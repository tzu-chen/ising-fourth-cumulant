module

public import HigherVoa.Ising.Field
public import HigherVoa.External.OAI.Ising.Influence

/-!
# The covariance bound in a field is a theorem

The proposition `Ising.FieldCovarianceBound` of `Field.lean` is the inequality
of Ding, Song and Sun, arXiv:2107.09243, Corollary 1.3, (1.4), for real fields:
on a finite set of sites with nonnegative couplings, the covariance of two
spins in any real field is at most their pair function at zero field.

This file derives `fieldCovarianceBound` from
`OAI.BufferedIsing.DSS.covariance_le_zero_field` of the repository
`openai/math`, whose four files are copied into
`lean/HigherVoa/External/OAI/Ising/` under the Apache License 2.0. The theorem
is stated for configurations `σ : V → Bool` on a finite type `V` and for an
array of couplings `J u v` in which both orders of a pair are summed. What is
proved here is the translation: on the sites of a finite set `Λ`, with
`J a b = K s(a, b) / 2` for `a ≠ b` and zero on the diagonal, the Gibbs weight
of that model at the configuration with down spins on `S ⊆ Λ` is the weight
`Ising.fieldWeight K Λ g S` of this library.

## Main definitions

* `Ising.dssCoupling K Λ`: the array of couplings on the sites of `Λ`.
* `Ising.dssConf Λ S`: the configuration with down spins on `S`.

## Main statements

* `Ising.sum_offDiag_eq_two_mul`: a sum over the ordered pairs of distinct
  sites of `Λ` is twice the sum over the edges on `Λ`.
* `Ising.mass_dssConf`: the two Gibbs weights agree.
* `Ising.average_dssConf`: the two expectations agree.
* `Ising.fieldCov_le_pair`: the covariance bound on any type of sites.
* `Ising.fieldCovarianceBound`: the proposition `Ising.FieldCovarianceBound`.
-/

@[expose] public section

noncomputable section

open Finset
open OAI.BufferedIsing

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Sums over ordered pairs and over edges -/

/-- A sum over the ordered pairs of distinct sites of `Λ` counts every edge
on `Λ` twice. -/
theorem sum_offDiag_eq_two_mul (Λ : Finset V) (h : Sym2 V → ℝ) :
    ∑ p ∈ Λ.offDiag, h s(p.1, p.2) = 2 * ∑ e ∈ edges Λ, h e := by
  have hmaps : ∀ p ∈ Λ.offDiag, s(p.1, p.2) ∈ edges Λ := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
    exact mk_mem_edges.mpr ⟨h1, h2, h3⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hx, hy, hxy⟩ := mk_mem_edges.mp he
    have hfib : {p ∈ Λ.offDiag | s(p.1, p.2) = s(x, y)} = {(x, y), (y, x)} := by
      ext ⟨c, d⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨hx, hy, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hy, hx, hxy.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    have hne : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
    have hswap : s(y, x) = s(x, y) := Sym2.eq_swap
    rw [hfib, Finset.sum_pair hne, hswap]
    ring

/-- A double sum over `Λ` that vanishes on the diagonal is a sum over the
ordered pairs of distinct sites. -/
theorem sum_sum_offDiag (Λ : Finset V) (F : V → V → ℝ) :
    ∑ x ∈ Λ, ∑ y ∈ Λ, (if x = y then 0 else F x y) = ∑ p ∈ Λ.offDiag, F p.1 p.2 := by
  have h1 : Λ.offDiag = {p ∈ Λ ×ˢ Λ | p.1 ≠ p.2} := by
    ext ⟨c, d⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, and_assoc]
  rw [h1, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y <;> simp [h]

/-- The exponent `∑_e K_e σ_x σ_y` as a sum over ordered pairs, with half of
the coupling on each order. -/
theorem sum_sum_half_eq_energy (K : Sym2 V → ℝ) (Λ S : Finset V) :
    ∑ x ∈ Λ, ∑ y ∈ Λ, (if x = y then 0 else K s(x, y) / 2 * spin S x * spin S y) =
      energy K Λ S := by
  rw [sum_sum_offDiag Λ fun x y => K s(x, y) / 2 * spin S x * spin S y]
  have h2 : ∀ p ∈ Λ.offDiag, K s(p.1, p.2) / 2 * spin S p.1 * spin S p.2 =
      K s(p.1, p.2) * bond S s(p.1, p.2) / 2 := fun p _ => by
    rw [bond_mk]
    ring
  rw [Finset.sum_congr rfl h2, sum_offDiag_eq_two_mul Λ fun e => K e * bond S e / 2, energy,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

omit [DecidableEq V] in
/-- A double sum over the subtype of `Λ` is a double sum over `Λ`. -/
theorem sum_coe_sum_coe (Λ : Finset V) (F : V → V → ℝ) :
    ∑ a : Λ, ∑ b : Λ, F a b = ∑ x ∈ Λ, ∑ y ∈ Λ, F x y := by
  rw [← Finset.sum_coe_sort Λ fun x => ∑ y ∈ Λ, F x y]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_coe_sort Λ fun y => F a y

/-! ### The model of the ported proof on the sites of a finite set -/

/-- The array of couplings of the model of `OAI.BufferedIsing.DSS` on the
sites of `Λ`: half of `K` on each ordered pair of distinct sites, and zero on
the diagonal. Both orders of a pair are summed in that model. -/
def dssCoupling (K : Sym2 V → ℝ) (Λ : Finset V) (a b : Λ) : ℝ :=
  if (a : V) = b then 0 else K s((a : V), (b : V)) / 2

/-- The configuration of the model of `OAI.BufferedIsing.DSS` on the sites of
`Λ` whose down spins are the sites of `S`. In that model `true` is the up
spin. -/
def dssConf (Λ S : Finset V) (a : Λ) : Bool := decide ((a : V) ∉ S)

theorem dssCoupling_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (a b : Λ) :
    0 ≤ dssCoupling K Λ a b := by
  unfold dssCoupling
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hK _) zero_le_two

/-- The sign of the ported model at `dssConf Λ S` is the spin of this
library. -/
theorem sgn_dssConf (Λ S : Finset V) (a : Λ) : DSS.sgn (dssConf Λ S a) = spin S a := by
  unfold DSS.sgn dssConf spin
  by_cases h : (a : V) ∈ S <;> simp [h]

theorem sgn_dssConf_mk (Λ S : Finset V) {x : V} (hx : x ∈ Λ) :
    DSS.sgn (dssConf Λ S ⟨x, hx⟩) = spin S x :=
  sgn_dssConf Λ S ⟨x, hx⟩

/-- The exponent of the Gibbs weight of the ported model at `dssConf Λ S` is
the exponent `∑_e K_e σ_x σ_y + ∑_x g_x σ_x` of this library. -/
theorem hamiltonian_dssConf (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (S : Finset V) :
    DSS.hamiltonian (dssCoupling K Λ) (fun a => g a) (dssConf Λ S) =
      energy K Λ S + ∑ x ∈ Λ, g x * spin S x := by
  have h1 : ∀ a b : Λ,
      dssCoupling K Λ a b * DSS.sgn (dssConf Λ S a) * DSS.sgn (dssConf Λ S b) =
        if (a : V) = b then 0 else K s((a : V), (b : V)) / 2 * spin S a * spin S b := by
    intro a b
    rw [sgn_dssConf, sgn_dssConf, dssCoupling]
    split_ifs
    · rw [zero_mul, zero_mul]
    · rfl
  unfold DSS.hamiltonian
  rw [← sum_sum_half_eq_energy K Λ S,
    ← sum_coe_sum_coe Λ fun x y => if x = y then 0 else K s(x, y) / 2 * spin S x * spin S y,
    ← Finset.sum_coe_sort Λ fun x => g x * spin S x]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 a b
  · exact Finset.sum_congr rfl fun a _ => by rw [sgn_dssConf]

/-- The Gibbs weights of the two models agree. -/
theorem mass_dssConf (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (S : Finset V) :
    DSS.mass (dssCoupling K Λ) (fun a => g a) (dssConf Λ S) = fieldWeight K Λ g S := by
  rw [DSS.mass, hamiltonian_dssConf, fieldWeight]

/-- The configurations of the ported model on the sites of `Λ` are the
subsets of `Λ`. The statement holds for every instance of finiteness of the
type of configurations; the ported definitions use a classical one. -/
theorem sum_conf_eq_sum_powerset (Λ : Finset V) {_ : Fintype (Λ → Bool)}
    (F : (Λ → Bool) → ℝ) : ∑ σ, F σ = ∑ S ∈ Λ.powerset, F (dssConf Λ S) := by
  symm
  refine Finset.sum_nbij' (dssConf Λ) (fun σ => {x ∈ Λ | ∃ h : x ∈ Λ, σ ⟨x, h⟩ = false})
    (fun S _ => Finset.mem_univ _) (fun σ _ => ?_) (fun S hS => ?_) (fun σ _ => ?_)
    (fun S _ => rfl)
  · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · ext x
    constructor
    · intro hx
      obtain ⟨-, h, hd⟩ := Finset.mem_filter.mp hx
      exact not_not.mp (of_decide_eq_false hd)
    · intro hx
      have hxΛ : x ∈ Λ := Finset.mem_powerset.mp hS hx
      exact Finset.mem_filter.mpr ⟨hxΛ, hxΛ, decide_eq_false (not_not.mpr hx)⟩
  · funext a
    cases hσ : σ a with
    | false => exact decide_eq_false (not_not.mpr (Finset.mem_filter.mpr ⟨a.2, a.2, hσ⟩))
    | true =>
      refine decide_eq_true fun hmem => ?_
      obtain ⟨-, h, hf⟩ := Finset.mem_filter.mp hmem
      exact Bool.false_ne_true (hf.symm.trans hσ)

/-- The expectations of the two models agree. -/
theorem average_dssConf (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (ψ : (Λ → Bool) → ℝ) :
    DSS.average (dssCoupling K Λ) (fun a => g a) ψ =
      fieldMean K Λ g fun S => ψ (dssConf Λ S) := by
  unfold DSS.average DSS.part fieldMean fieldSum
  rw [sum_conf_eq_sum_powerset Λ, sum_conf_eq_sum_powerset Λ]
  simp only [mass_dssConf, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun S _ => mul_comm _ _

/-! ### The covariance bound -/

/-- **The covariance bound in a field**, on any type of sites: for
nonnegative couplings on a finite set `Λ` and a real field `g`, the
covariance of the spins at two sites of `Λ` is at most their pair function at
zero field. This is (1.4) of Corollary 1.3 of Ding, Song and Sun,
arXiv:2107.09243, for real fields, from the ported theorem
`OAI.BufferedIsing.DSS.covariance_le_zero_field`. -/
theorem fieldCov_le_pair {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (g : V → ℝ)
    {u v : V} (hu : u ∈ Λ) (hv : v ∈ Λ) : fieldCov K Λ g u v ≤ pair K Λ u v := by
  have h := DSS.covariance_le_zero_field (dssCoupling K Λ) (dssCoupling_nonneg hK Λ)
    (fun a : Λ => g a) ⟨u, hu⟩ ⟨v, hv⟩
  have e1 := average_dssConf K Λ g fun σ => DSS.sgn (σ ⟨u, hu⟩) * DSS.sgn (σ ⟨v, hv⟩)
  have e2 := average_dssConf K Λ g fun σ => DSS.sgn (σ ⟨u, hu⟩)
  have e3 := average_dssConf K Λ g fun σ => DSS.sgn (σ ⟨v, hv⟩)
  have e4 : DSS.average (dssCoupling K Λ) 0
      (fun σ => DSS.sgn (σ ⟨u, hu⟩) * DSS.sgn (σ ⟨v, hv⟩)) =
        fieldMean K Λ (fun _ => 0) fun S =>
          DSS.sgn (dssConf Λ S ⟨u, hu⟩) * DSS.sgn (dssConf Λ S ⟨v, hv⟩) :=
    average_dssConf K Λ (fun _ => 0) fun σ => DSS.sgn (σ ⟨u, hu⟩) * DSS.sgn (σ ⟨v, hv⟩)
  simp only [sgn_dssConf_mk] at e1 e2 e3 e4
  have h' : fieldMean K Λ g (fun S => spin S u * spin S v) -
      fieldMean K Λ g (fun S => spin S u) * fieldMean K Λ g (fun S => spin S v) ≤
        fieldMean K Λ (fun _ => 0) fun S => spin S u * spin S v := by
    rw [← e1, ← e2, ← e3, ← e4]
    exact h
  rw [pair_eq_fieldSum K hu hv]
  exact h'

/-- **The input of Ding, Song and Sun is a theorem**: the proposition
`FieldCovarianceBound` of `Field.lean`, a hypothesis of the theorems of this
library that use it, holds. -/
theorem fieldCovarianceBound : FieldCovarianceBound :=
  fun _ hK Λ g _ _ hu hv => fieldCov_le_pair hK Λ g hu hv

end HigherVoa.Ising
