module

public import HigherVoa.Ising.Symmetry

/-!
# The Ising model in an external field, and one reflection step

Lemma 8.4 enlarges a free rectangle by adjoining a plane of sites and the
reflection of the rectangle across it. This file proves the reflection step on
a finite set of sites of any type.

A region `A ∪ P ∪ B` is given, with no coupling between `A` and `B`, and a
bijection `θ` of the sites that preserves the couplings, fixes `P` pointwise
and carries `A` onto `B`. Given the spins on `P`, the spins on `A` and on `B`
are independent, and each is an Ising model in the field that `P` induces.
The covariance of two spins of `A` given `P` is at most their pair function
on `A` at zero field: this is the input from Ding, Song and Sun,
arXiv:2107.09243, Corollary 1.3. It is a hypothesis in this file and a
theorem of `FieldBound.lean`. The product of the conditional means averages
to the pair function with the second site reflected.

## Main definitions

* `Ising.fieldWeight`, `Ising.fieldSum`, `Ising.fieldMean`, `Ising.fieldCov`:
  the Gibbs state on a finite set of sites in an external field `g`, with the
  weight `exp (∑_e K_e σ_x σ_y + ∑_x g_x σ_x)`.
* `Ising.bField K P T`: the field induced by the configuration `T` on `P`.
* `Ising.FieldCovarianceBound`: the input. On every finite set of sites of
  `ℤ³`, for nonnegative couplings and every real field, the covariance of two
  spins is at most their pair function at zero field. It is proved in
  `FieldBound.lean` (`Ising.fieldCovarianceBound`), not in this file.

## Main statements

* `Ising.fieldSum_three`: the sum over the configurations on `A ∪ P ∪ B` of a
  product of a function of the spins on `A` and a function of the spins on
  `B` is a sum over the configurations on `P` of a product of two sums in the
  induced field.
* `Ising.pair_reflect_le`: the reflection step,
  `⟨σ_z σ_w⟩_{A ∪ P ∪ B} ≤ ⟨σ_z σ_w⟩_A + ⟨σ_z σ_{θ w}⟩_{A ∪ P ∪ B}` for `z`
  and `w` in `A`, when the covariance bound holds on `A`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

/-- A mixture of covariance bounds, before division by the total weight. -/
theorem cov_mix_aux {e N Z a b p : ℝ} (he : 0 < e) (hZ : 0 < Z)
    (hc : N / Z - a / Z * (b / Z) ≤ p) : e * N * Z ≤ p * (e * Z * Z) + e * a * b := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n * Z := ⟨N / Z, (div_mul_cancel₀ N hZ.ne').symm⟩
  obtain ⟨α, rfl⟩ : ∃ α, a = α * Z := ⟨a / Z, (div_mul_cancel₀ a hZ.ne').symm⟩
  obtain ⟨γ, rfl⟩ : ∃ γ, b = γ * Z := ⟨b / Z, (div_mul_cancel₀ b hZ.ne').symm⟩
  rw [mul_div_cancel_right₀ _ hZ.ne', mul_div_cancel_right₀ _ hZ.ne',
    mul_div_cancel_right₀ _ hZ.ne'] at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg he.le (mul_nonneg hZ.le hZ.le))]

variable {V : Type*} [DecidableEq V]

/-! ### The Gibbs state in a field -/

/-- The Gibbs weight of the configuration `S` on `Λ` in the external field
`g`: the exponential of `∑_e K_e σ_x σ_y + ∑_x g_x σ_x`. -/
def fieldWeight (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (S : Finset V) : ℝ :=
  Real.exp (energy K Λ S + ∑ x ∈ Λ, g x * spin S x)

/-- The unnormalized sum of `f` over the spin configurations on `Λ` in the
field `g`. -/
def fieldSum (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ S ∈ Λ.powerset, f S * fieldWeight K Λ g S

/-- The expectation of `f` in the Gibbs state on `Λ` in the field `g`. -/
def fieldMean (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (f : Finset V → ℝ) : ℝ :=
  fieldSum K Λ g f / fieldSum K Λ g fun _ => 1

/-- The covariance of the spins at `u` and `v` on `Λ` in the field `g`. -/
def fieldCov (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (u v : V) : ℝ :=
  fieldMean K Λ g (fun S => spin S u * spin S v) -
    fieldMean K Λ g (fun S => spin S u) * fieldMean K Λ g fun S => spin S v

theorem fieldWeight_pos (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) (S : Finset V) :
    0 < fieldWeight K Λ g S := Real.exp_pos _

theorem fieldSum_one_pos (K : Sym2 V → ℝ) (Λ : Finset V) (g : V → ℝ) :
    0 < fieldSum K Λ g fun _ => 1 :=
  Finset.sum_pos (fun S _ => mul_pos one_pos (fieldWeight_pos K Λ g S))
    ⟨∅, Finset.empty_mem_powerset Λ⟩

theorem fieldSum_congr (K : Sym2 V → ℝ) {Λ : Finset V} (g : V → ℝ) {f f' : Finset V → ℝ}
    (h : ∀ S ∈ Λ.powerset, f S = f' S) : fieldSum K Λ g f = fieldSum K Λ g f' :=
  Finset.sum_congr rfl fun S hS => by rw [h S hS]

theorem fieldWeight_zero (K : Sym2 V → ℝ) (Λ S : Finset V) :
    fieldWeight K Λ (fun _ => 0) S = Real.exp (energy K Λ S) := by
  unfold fieldWeight
  simp only [zero_mul, Finset.sum_const_zero, add_zero]

/-- At zero field the sum is the spin sum of `Ising.spinSum`. -/
theorem spinSum_eq_fieldSum (K : Sym2 V → ℝ) (Λ A : Finset V) :
    spinSum K Λ A = fieldSum K Λ (fun _ => 0) fun S => ∏ x ∈ A, spin S x :=
  Finset.sum_congr rfl fun S _ => by rw [fieldWeight_zero]

/-- The pair function of a region as a ratio of two sums at zero field. -/
theorem pair_eq_fieldSum (K : Sym2 V → ℝ) {Λ : Finset V} {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pair K Λ x y = fieldSum K Λ (fun _ => 0) (fun S => spin S x * spin S y) /
      fieldSum K Λ (fun _ => 0) fun _ => 1 := by
  have hsub : ({x} : Finset V) ∆ {y} ⊆ Λ := by
    intro u hu
    rcases Finset.mem_symmDiff.mp hu with ⟨h, _⟩ | ⟨h, _⟩
    · rw [Finset.mem_singleton.mp h]; exact hx
    · rw [Finset.mem_singleton.mp h]; exact hy
  have h1 : (fun S : Finset V => ∏ u ∈ ({x} : Finset V) ∆ {y}, spin S u) =
      fun S => spin S x * spin S y := by
    funext S
    rw [← prod_spin_mul, Finset.prod_singleton, Finset.prod_singleton]
  have h2 : (fun S : Finset V => ∏ u ∈ (∅ : Finset V), spin S u) = fun _ => 1 := by
    funext S
    rw [Finset.prod_empty]
  rw [pair_of_mem K hx hy, corr_of_subset K hsub, spinSum_eq_fieldSum, spinSum_eq_fieldSum, h1, h2]

/-! ### Configurations and edges on a disjoint union -/

/-- A configuration on a disjoint union is a pair of configurations. -/
theorem sum_powerset_union {A Q : Finset V} (h : Disjoint A Q) (F : Finset V → ℝ) :
    ∑ S ∈ (A ∪ Q).powerset, F S = ∑ T ∈ Q.powerset, ∑ S₁ ∈ A.powerset, F (S₁ ∪ T) := by
  have h1 : ∑ T ∈ Q.powerset, ∑ S₁ ∈ A.powerset, F (S₁ ∪ T) =
      ∑ p ∈ Q.powerset ×ˢ A.powerset, F (p.2 ∪ p.1) :=
    (Finset.sum_product' Q.powerset A.powerset fun T S₁ => F (S₁ ∪ T)).symm
  rw [h1]
  refine Finset.sum_nbij' (fun S => (S ∩ Q, S ∩ A)) (fun p => p.2 ∪ p.1) (fun S _ => ?_)
    (fun p hp => ?_) (fun S hS => ?_) (fun p hp => ?_) (fun S hS => ?_)
  · exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · obtain ⟨hT, hS₁⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hT))
  · show S ∩ A ∪ S ∩ Q = S
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)
  · obtain ⟨hT, hS₁⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_powerset] at hT hS₁
    refine Prod.ext ?_ ?_
    · show (p.2 ∪ p.1) ∩ Q = p.1
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left hS₁), Finset.empty_union]
      exact Finset.inter_eq_left.mpr hT
    · show (p.2 ∪ p.1) ∩ A = p.2
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hT), Finset.union_empty]
      exact Finset.inter_eq_left.mpr hS₁
  · show F S = F (S ∩ A ∪ S ∩ Q)
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]

/-- The edges on a disjoint union: those on each part and those across. -/
theorem edges_union {A Q : Finset V} (h : Disjoint A Q) :
    edges (A ∪ Q) = edges A ∪ edges Q ∪ (A ×ˢ Q).image fun p => s(p.1, p.2) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rw [Finset.mem_union, Finset.mem_union, mk_mem_edges, mk_mem_edges, mk_mem_edges,
      Finset.mem_image]
    constructor
    · rintro ⟨hx, hy, hne⟩
      rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
      · exact Or.inl (Or.inl ⟨hx, hy, hne⟩)
      · exact Or.inr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
      · exact Or.inr ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, Sym2.eq_swap⟩
      · exact Or.inl (Or.inr ⟨hx, hy, hne⟩)
    · rintro ((⟨hx, hy, hne⟩ | ⟨hx, hy, hne⟩) | ⟨p, hp, hpe⟩)
      · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy, hne⟩
      · exact ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hy, hne⟩
      · obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
        have hab : p.1 ≠ p.2 := fun hab =>
          Finset.disjoint_left.mp h ha (by rw [hab]; exact hb)
        rcases Sym2.eq_iff.mp hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          exact ⟨Finset.mem_union_left _ ha, Finset.mem_union_right _ hb, hab⟩
        · rw [← h1, ← h2]
          exact ⟨Finset.mem_union_right _ hb, Finset.mem_union_left _ ha, hab.symm⟩

/-- A sum over the edges on a disjoint union. -/
theorem sum_edges_union {A Q : Finset V} (h : Disjoint A Q) (f : Sym2 V → ℝ) :
    ∑ e ∈ edges (A ∪ Q), f e =
      ∑ e ∈ edges A, f e + ∑ e ∈ edges Q, f e + ∑ x ∈ A, ∑ y ∈ Q, f s(x, y) := by
  have hd1 : Disjoint (edges A) (edges Q) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    induction e using Sym2.ind with
    | _ x y => exact Finset.disjoint_left.mp h (mk_mem_edges.mp he).1 (mk_mem_edges.mp he').1
  have hd2 : Disjoint (edges A ∪ edges Q) ((A ×ˢ Q).image fun p => s(p.1, p.2)) := by
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    rcases Finset.mem_union.mp he with he | he
    · exact Finset.disjoint_left.mp h (mk_mem_edges.mp he).2.1 hb
    · exact Finset.disjoint_left.mp h ha (mk_mem_edges.mp he).1
  have hinj : Set.InjOn (fun p : V × V => s(p.1, p.2)) (A ×ˢ Q : Finset (V × V)) := by
    intro p hp q hq hpq
    have hp' : p ∈ A ×ˢ Q := hp
    have hq' : q ∈ A ×ˢ Q := hq
    obtain ⟨ha, -⟩ := Finset.mem_product.mp hp'
    obtain ⟨-, hb'⟩ := Finset.mem_product.mp hq'
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext h1 h2
    · exact absurd hb' fun hb' => Finset.disjoint_left.mp h ha (by rw [h1]; exact hb')
  rw [edges_union h, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_image hinj]
  congr 1
  exact Finset.sum_product _ _ _

/-! ### Spins and energy of a configuration on a disjoint union -/

theorem spin_union_left (S₁ : Finset V) {T : Finset V} {x : V} (hx : x ∉ T) :
    spin (S₁ ∪ T) x = spin S₁ x := by
  unfold spin
  simp only [Finset.mem_union, hx, or_false]

theorem spin_union_right {S₁ : Finset V} (T : Finset V) {x : V} (hx : x ∉ S₁) :
    spin (S₁ ∪ T) x = spin T x := by
  unfold spin
  simp only [Finset.mem_union, hx, false_or]

theorem energy_congr (K : Sym2 V → ℝ) {Λ S S' : Finset V}
    (h : ∀ x ∈ Λ, spin S x = spin S' x) : energy K Λ S = energy K Λ S' := by
  unfold energy
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hx, hy, -⟩ := mk_mem_edges.mp he
    rw [bond_mk, bond_mk, h x hx, h y hy]

/-- The field at `x` induced by the spins of the configuration `T` on the
sites of `P`. -/
def bField (K : Sym2 V → ℝ) (P T : Finset V) (x : V) : ℝ := ∑ y ∈ P, K s(x, y) * spin T y

/-- The energy of a configuration on a disjoint union: the energies of the
two parts and the field of one part acting on the other. -/
theorem energy_union (K : Sym2 V → ℝ) {A Q S₁ T : Finset V} (h : Disjoint A Q) (hS : S₁ ⊆ A)
    (hT : T ⊆ Q) :
    energy K (A ∪ Q) (S₁ ∪ T) =
      energy K A S₁ + energy K Q T + ∑ x ∈ A, bField K Q T x * spin S₁ x := by
  have hA : ∀ x ∈ A, spin (S₁ ∪ T) x = spin S₁ x := fun x hx =>
    spin_union_left S₁ fun hxT => Finset.disjoint_left.mp h hx (hT hxT)
  have hQ : ∀ y ∈ Q, spin (S₁ ∪ T) y = spin T y := fun y hy =>
    spin_union_right T fun hyS => Finset.disjoint_left.mp h (hS hyS) hy
  have h1 := sum_edges_union h fun e => K e * bond (S₁ ∪ T) e
  have h2 : energy K A (S₁ ∪ T) = energy K A S₁ := energy_congr K hA
  have h3 : energy K Q (S₁ ∪ T) = energy K Q T := energy_congr K hQ
  have h4 : ∑ x ∈ A, ∑ y ∈ Q, K s(x, y) * bond (S₁ ∪ T) s(x, y) =
      ∑ x ∈ A, bField K Q T x * spin S₁ x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold bField
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [bond_mk, hA x hx, hQ y hy]
    ring
  calc energy K (A ∪ Q) (S₁ ∪ T)
      = energy K A (S₁ ∪ T) + energy K Q (S₁ ∪ T) +
          ∑ x ∈ A, ∑ y ∈ Q, K s(x, y) * bond (S₁ ∪ T) s(x, y) := h1
    _ = energy K A S₁ + energy K Q T + ∑ x ∈ A, bField K Q T x * spin S₁ x := by
        rw [h2, h3, h4]

/-- The Gibbs weight on `A ∪ P ∪ B` with no coupling between `A` and `B`:
the weight on `P` times the weights on `A` and on `B` in the field of `P`. -/
theorem exp_energy_three (K : Sym2 V → ℝ) {A P B S₁ T S₂ : Finset V} (hAP : Disjoint A P)
    (hAB : Disjoint A B) (hPB : Disjoint P B) (hK : ∀ x ∈ A, ∀ y ∈ B, K s(x, y) = 0)
    (hS₁ : S₁ ⊆ A) (hT : T ⊆ P) (hS₂ : S₂ ⊆ B) :
    Real.exp (energy K (A ∪ P ∪ B) (S₁ ∪ T ∪ S₂)) =
      Real.exp (energy K P T) * fieldWeight K A (bField K P T) S₁ *
        fieldWeight K B (bField K P T) S₂ := by
  have hd : Disjoint B (A ∪ P) := Finset.disjoint_union_right.mpr ⟨hAB.symm, hPB.symm⟩
  have e1 := energy_union K hd hS₂ (Finset.union_subset_union hS₁ hT)
  have e2 := energy_union K hAP hS₁ hT
  have e3 : ∑ x ∈ B, bField K (A ∪ P) (S₁ ∪ T) x * spin S₂ x =
      ∑ x ∈ B, bField K P T x * spin S₂ x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1
    unfold bField
    have hz : ∑ y ∈ A, K s(x, y) * spin (S₁ ∪ T) y = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [Sym2.eq_swap, hK y hy x hx, zero_mul]
    rw [Finset.sum_union hAP, hz, zero_add]
    exact Finset.sum_congr rfl fun y hy => by
      rw [spin_union_right T fun hyS => Finset.disjoint_left.mp hAP (hS₁ hyS) hy]
  rw [Finset.union_comm (A ∪ P) B, Finset.union_comm (S₁ ∪ T) S₂, e1, e2, e3]
  unfold fieldWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **The factorization over a separating set.** On `A ∪ P ∪ B` with no
coupling between `A` and `B`, at zero field, the sum of a product of a
function `a` of the spins on `A` and a function `b` of the spins on `B` is a
sum over the configurations on `P` of the weight on `P` times the sums of `a`
on `A` and of `b` on `B` in the field induced by `P`. -/
theorem fieldSum_three (K : Sym2 V → ℝ) {A P B : Finset V} (hAP : Disjoint A P)
    (hAB : Disjoint A B) (hPB : Disjoint P B) (hK : ∀ x ∈ A, ∀ y ∈ B, K s(x, y) = 0)
    (a b : Finset V → ℝ)
    (ha : ∀ S₁, S₁ ⊆ A → ∀ T, T ⊆ P → ∀ S₂, S₂ ⊆ B → a (S₁ ∪ T ∪ S₂) = a S₁)
    (hb : ∀ S₁, S₁ ⊆ A → ∀ T, T ⊆ P → ∀ S₂, S₂ ⊆ B → b (S₁ ∪ T ∪ S₂) = b S₂) :
    fieldSum K (A ∪ P ∪ B) (fun _ => 0) (fun S => a S * b S) =
      ∑ T ∈ P.powerset, Real.exp (energy K P T) * fieldSum K A (bField K P T) a *
        fieldSum K B (bField K P T) b := by
  have hd : Disjoint (A ∪ P) B := Finset.disjoint_union_left.mpr ⟨hAB, hPB⟩
  calc fieldSum K (A ∪ P ∪ B) (fun _ => 0) (fun S => a S * b S)
      = ∑ S ∈ (A ∪ P ∪ B).powerset, a S * b S * Real.exp (energy K (A ∪ P ∪ B) S) :=
        Finset.sum_congr rfl fun S _ => by rw [fieldWeight_zero]
    _ = ∑ S₂ ∈ B.powerset, ∑ S' ∈ (A ∪ P).powerset,
          a (S' ∪ S₂) * b (S' ∪ S₂) * Real.exp (energy K (A ∪ P ∪ B) (S' ∪ S₂)) :=
        sum_powerset_union hd _
    _ = ∑ S₂ ∈ B.powerset, ∑ T ∈ P.powerset, ∑ S₁ ∈ A.powerset,
          a (S₁ ∪ T ∪ S₂) * b (S₁ ∪ T ∪ S₂) *
            Real.exp (energy K (A ∪ P ∪ B) (S₁ ∪ T ∪ S₂)) :=
        Finset.sum_congr rfl fun S₂ _ => sum_powerset_union hAP _
    _ = ∑ S₂ ∈ B.powerset, ∑ T ∈ P.powerset, ∑ S₁ ∈ A.powerset,
          a S₁ * b S₂ * (Real.exp (energy K P T) * fieldWeight K A (bField K P T) S₁ *
            fieldWeight K B (bField K P T) S₂) := by
        refine Finset.sum_congr rfl fun S₂ hS₂ => Finset.sum_congr rfl fun T hT =>
          Finset.sum_congr rfl fun S₁ hS₁ => ?_
        rw [Finset.mem_powerset] at hS₂ hT hS₁
        rw [ha S₁ hS₁ T hT S₂ hS₂, hb S₁ hS₁ T hT S₂ hS₂,
          exp_energy_three K hAP hAB hPB hK hS₁ hT hS₂]
    _ = ∑ T ∈ P.powerset, ∑ S₂ ∈ B.powerset, ∑ S₁ ∈ A.powerset,
          a S₁ * b S₂ * (Real.exp (energy K P T) * fieldWeight K A (bField K P T) S₁ *
            fieldWeight K B (bField K P T) S₂) := Finset.sum_comm
    _ = ∑ T ∈ P.powerset, Real.exp (energy K P T) * fieldSum K A (bField K P T) a *
          fieldSum K B (bField K P T) b := by
        refine Finset.sum_congr rfl fun T _ => ?_
        unfold fieldSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun S₁ _ => by ring

/-! ### Relabelling the sites -/

/-- A bijection of the sites that carries the couplings `K` to `K'` carries
the sums in a field on `Λ` to those on its image. -/
theorem fieldSum_map {W : Type*} [DecidableEq W] (e : V ≃ W) {K : Sym2 V → ℝ}
    {K' : Sym2 W → ℝ} (hK : ∀ z, K' (Sym2.map e z) = K z) (Λ : Finset V) (g : W → ℝ)
    (f : Finset W → ℝ) :
    fieldSum K' (Λ.map e.toEmbedding) g f =
      fieldSum K Λ (fun x => g (e x)) fun S => f (S.map e.toEmbedding) := by
  unfold fieldSum
  symm
  refine Finset.sum_nbij' (fun S => S.map e.toEmbedding) (fun T => T.map e.symm.toEmbedding)
    (fun S hS => ?_) (fun T hT => ?_) (fun S _ => map_map_symm e S)
    (fun T _ => map_symm_map e T) (fun S _ => ?_)
  · rw [Finset.mem_powerset] at hS ⊢
    exact Finset.map_subset_map.mpr hS
  · rw [Finset.mem_powerset] at hT ⊢
    have h := (Finset.map_subset_map (f := e.symm.toEmbedding)).mpr hT
    rwa [map_map_symm] at h
  · show f (S.map e.toEmbedding) * fieldWeight K Λ (fun x => g (e x)) S =
      f (S.map e.toEmbedding) * fieldWeight K' (Λ.map e.toEmbedding) g (S.map e.toEmbedding)
    have hw : fieldWeight K' (Λ.map e.toEmbedding) g (S.map e.toEmbedding) =
        fieldWeight K Λ (fun x => g (e x)) S := by
      unfold fieldWeight
      rw [energy_map e hK, Finset.sum_map]
      exact congrArg (fun t => Real.exp (energy K Λ S + t))
        (Finset.sum_congr rfl fun x _ => congrArg (fun t => g (e x) * t) (spin_map e S x))
    rw [hw]

/-! ### The reflection step -/

/-- **The reflection step** (the step in the proof of Lemma 8.4). Let
`A ∪ P ∪ B` be a region with no coupling between `A` and `B`, and `θ` a
bijection of the sites that preserves the couplings, fixes `P` pointwise and
carries `A` onto `B`. If the covariance of the spins at `z` and `w` on `A` in
every real field is at most their pair function on `A`, then
`⟨σ_z σ_w⟩_{A ∪ P ∪ B} ≤ ⟨σ_z σ_w⟩_A + ⟨σ_z σ_{θ w}⟩_{A ∪ P ∪ B}`. -/
theorem pair_reflect_le {K : Sym2 V → ℝ} (θ : V ≃ V) (hθ : ∀ e, K (Sym2.map θ e) = K e)
    {A P B : Finset V} (hB : B = A.map θ.toEmbedding) (hAP : Disjoint A P)
    (hAB : Disjoint A B) (hPB : Disjoint P B) (hP : ∀ y ∈ P, θ y = y)
    (hK : ∀ x ∈ A, ∀ y ∈ A, K s(x, θ y) = 0) {z w : V} (hz : z ∈ A) (hw : w ∈ A)
    (hcov : ∀ g : V → ℝ, fieldCov K A g z w ≤ pair K A z w) :
    pair K (A ∪ P ∪ B) z w ≤ pair K A z w + pair K (A ∪ P ∪ B) z (θ w) := by
  have hθw : θ w ∈ B := by
    rw [hB]
    exact Finset.mem_map_of_mem _ hw
  have hK' : ∀ x ∈ A, ∀ y ∈ B, K s(x, y) = 0 := by
    intro x hx y hy
    rw [hB] at hy
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact hK x hx y' hy'
  have hzΛ : z ∈ A ∪ P ∪ B := Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  have hwΛ : w ∈ A ∪ P ∪ B := Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have hθwΛ : θ w ∈ A ∪ P ∪ B := Finset.mem_union_right _ hθw
  -- the spins of the parts
  have spA : ∀ x ∈ A, ∀ S₁, S₁ ⊆ A → ∀ T, T ⊆ P → ∀ S₂, S₂ ⊆ B →
      spin (S₁ ∪ T ∪ S₂) x = spin S₁ x := by
    intro x hx S₁ _ T hT S₂ hS₂
    rw [spin_union_left (S₁ ∪ T) fun h => Finset.disjoint_left.mp hAB hx (hS₂ h),
      spin_union_left S₁ fun h => Finset.disjoint_left.mp hAP hx (hT h)]
  have spB : ∀ x ∈ B, ∀ S₁, S₁ ⊆ A → ∀ T, T ⊆ P → ∀ S₂, S₂ ⊆ B →
      spin (S₁ ∪ T ∪ S₂) x = spin S₂ x := by
    intro x hx S₁ hS₁ T hT S₂ _
    refine spin_union_right S₂ fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.disjoint_left.mp hAB (hS₁ h) hx
    · exact Finset.disjoint_left.mp hPB (hT h) hx
  -- the three sums as mixtures over the configurations on `P`
  have hD := fieldSum_three K hAP hAB hPB hK' (fun _ => 1) (fun _ => 1)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  have hN1 := fieldSum_three K hAP hAB hPB hK' (fun S => spin S z * spin S w) (fun _ => 1)
    (fun S₁ h₁ T hT S₂ h₂ => by rw [spA z hz S₁ h₁ T hT S₂ h₂, spA w hw S₁ h₁ T hT S₂ h₂])
    (fun _ _ _ _ _ _ => rfl)
  have hN2 := fieldSum_three K hAP hAB hPB hK' (fun S => spin S z) (fun S => spin S (θ w))
    (fun S₁ h₁ T hT S₂ h₂ => spA z hz S₁ h₁ T hT S₂ h₂)
    (fun S₁ h₁ T hT S₂ h₂ => spB (θ w) hθw S₁ h₁ T hT S₂ h₂)
  simp only [mul_one] at hD hN1
  -- the mirror symmetry: the sums on `B` are sums on `A` in the same field
  have hg : ∀ T x, bField K P T (θ x) = bField K P T x := by
    intro T x
    unfold bField
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [← hθ s(x, y), Sym2.map_mk, hP y hy]
  have hsym : ∀ (T : Finset V) (b : Finset V → ℝ), fieldSum K B (bField K P T) b =
      fieldSum K A (bField K P T) fun S => b (S.map θ.toEmbedding) := by
    intro T b
    have h := fieldSum_map θ hθ A (bField K P T) b
    rw [← hB, show (fun x => bField K P T (θ x)) = bField K P T from funext (hg T)] at h
    exact h
  have hZ : ∀ T, fieldSum K B (bField K P T) (fun _ => 1) =
      fieldSum K A (bField K P T) fun _ => 1 := fun T => hsym T _
  have hb : ∀ T, fieldSum K B (bField K P T) (fun S => spin S (θ w)) =
      fieldSum K A (bField K P T) fun S => spin S w := by
    intro T
    rw [hsym T]
    exact fieldSum_congr K _ fun S _ => spin_map θ S w
  simp only [hZ] at hD hN1
  simp only [hb] at hN2
  -- the covariance bound on `A` in each induced field
  have hT : ∀ T ∈ P.powerset,
      Real.exp (energy K P T) * fieldSum K A (bField K P T) (fun S => spin S z * spin S w) *
          fieldSum K A (bField K P T) (fun _ => 1) ≤
        pair K A z w * (Real.exp (energy K P T) * fieldSum K A (bField K P T) (fun _ => 1) *
          fieldSum K A (bField K P T) (fun _ => 1)) +
          Real.exp (energy K P T) * fieldSum K A (bField K P T) (fun S => spin S z) *
            fieldSum K A (bField K P T) (fun S => spin S w) := by
    intro T _
    have hc := hcov (bField K P T)
    unfold fieldCov fieldMean at hc
    exact cov_mix_aux (Real.exp_pos _) (fieldSum_one_pos K A (bField K P T)) hc
  have hsum : fieldSum K (A ∪ P ∪ B) (fun _ => 0) (fun S => spin S z * spin S w) ≤
      pair K A z w * fieldSum K (A ∪ P ∪ B) (fun _ => 0) (fun _ => 1) +
        fieldSum K (A ∪ P ∪ B) (fun _ => 0) (fun S => spin S z * spin S (θ w)) := by
    rw [hN1, hD, hN2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hT
  have hDpos := fieldSum_one_pos K (A ∪ P ∪ B) fun _ => 0
  rw [pair_eq_fieldSum K hzΛ hwΛ, pair_eq_fieldSum K hzΛ hθwΛ, div_le_iff₀ hDpos, add_mul,
    div_mul_cancel₀ _ hDpos.ne']
  exact hsum

/-! ### The input of Ding, Song and Sun -/

/-- **Covariance in a field** (input from arXiv:2107.09243v3, Corollary 1.3,
(1.4)): on a finite set of sites of `ℤ³` with nonnegative couplings, the
covariance of two spins in any real external field is at most their pair
function at zero field. The source states it on every finite graph and for
fields with values in `[-∞, ∞]`; a finite graph with its couplings embeds in
`ℤ³` with the couplings of the missing pairs equal to zero. The theorems of
this library that use it take it as a hypothesis. It holds:
`Ising.fieldCovarianceBound` of `FieldBound.lean` proves it from a Lean proof
of the inequality copied from the repository `openai/math`
(`lean/HigherVoa/External/OAI/`). -/
def FieldCovarianceBound : Prop :=
  ∀ (K : Sym2 Site → ℝ), (∀ e, 0 ≤ K e) → ∀ (Λ : Finset Site) (g : Site → ℝ) (u v : Site),
    u ∈ Λ → v ∈ Λ → fieldCov K Λ g u v ≤ pair K Λ u v

end HigherVoa.Ising
