module

public import HigherVoa.Ising.Colourings
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The sum over totals

This is the sum over totals of Sections 2.1 and 3.2 of the manuscript: a count
of colourings of the copies of a total, multiplied by the weight (6) and summed
over the totals, is a product of spin sums.

A total on the edges `E` is a multiplicity function `m : E → ℕ`. Its copies
are the pairs of an edge `e` and an index below `m e`. The weight of `m` is
`∏_e K_e ^ m_e / m_e !`, which is (6) without the normalization. The sum
over totals is taken as the limit of the sums over the boxes `m_e < N`. A box
sum is a finite sum over spins in which the exponential series is cut off at
`N`, so no infinite sum occurs.

## Main statements

* `Ising.sum_confs_prod_copies`: at a fixed total, the colourings with given
  odd sites, weighted by a product over the copies, as a sum over the spins
  of the colours.
* `Ising.tendsto_boxSum_weighted`: the sum over totals of that weighted
  count is a product of spin sums, one for each colour.
* `Ising.htSum_restrict_mul`: two spin sums with the couplings cut down to
  a set of edges, as a sum of two-current weights.
* `Ising.tendsto_occSum`: for two pairs of colours, the sum over totals of a
  function of the two occupied sets is its sum against the product of the
  two-current weights of `Switching.lean`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### One colour on a set of copies -/

section Copies

variable {ι : Type*}

theorem cdeg_eq_zero_of_notMem {Λ : Finset V} {ends : ι → Sym2 V} (hE : ∀ i, ends i ∈ edges Λ)
    (I : Finset ι) {x : V} (hx : x ∉ Λ) : cdeg ends I x = 0 := by
  rw [cdeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ hxe => hx (mem_of_mem_edges (hE i) hxe)

theorem prod_bond_copies {Λ : Finset V} (S : Finset V) {ends : ι → Sym2 V}
    (hE : ∀ i, ends i ∈ edges Λ) (I : Finset ι) :
    ∏ i ∈ I, bond S (ends i) = ∏ x ∈ Λ, spin S x ^ cdeg ends I x := by
  calc ∏ i ∈ I, bond S (ends i)
      = ∏ i ∈ I, ∏ x ∈ Λ, if x ∈ ends i then spin S x else 1 :=
        Finset.prod_congr rfl fun i _ => bond_eq_prod S (hE i)
    _ = ∏ x ∈ Λ, ∏ i ∈ I, if x ∈ ends i then spin S x else 1 := Finset.prod_comm
    _ = ∏ x ∈ Λ, spin S x ^ cdeg ends I x := by
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, cdeg]

theorem forall_even_iff_src_eq {Λ A : Finset V} {ends : ι → Sym2 V} (hA : A ⊆ Λ)
    (hE : ∀ i, ends i ∈ edges Λ) (I : Finset ι) :
    (∀ x ∈ Λ, Even (cdeg ends I x + if x ∈ A then 1 else 0)) ↔ src ends I = A := by
  constructor
  · intro h
    ext x
    rw [mem_src]
    by_cases hx : x ∈ Λ
    · have hx' := h x hx
      by_cases hxA : x ∈ A
      · simp only [hxA, ite_true, Nat.even_add_one, Nat.not_even_iff_odd] at hx'
        exact iff_of_true hx' hxA
      · simp only [hxA, ite_false, add_zero] at hx'
        exact iff_of_false (Nat.not_odd_iff_even.mpr hx') hxA
    · rw [cdeg_eq_zero_of_notMem hE I hx]
      exact iff_of_false Nat.not_odd_zero fun hxA => hx (hA hxA)
  · rintro rfl x _
    by_cases hxA : x ∈ src ends I
    · simp only [hxA, ite_true, Nat.even_add_one, Nat.not_even_iff_odd]
      exact mem_src.mp hxA
    · simp only [hxA, ite_false, add_zero, ← Nat.not_odd_iff_even]
      exact fun h => hxA (mem_src.mpr h)

/-- The sum over spin configurations of `σ_A` times the edge products of a
set of copies is `2 ^ #Λ` when `A` is the set of odd sites of the copies, and
zero otherwise. -/
theorem sum_spin_mul_bond_copies {Λ A : Finset V} {ends : ι → Sym2 V} (hA : A ⊆ Λ)
    (hE : ∀ i, ends i ∈ edges Λ) (I : Finset ι) :
    ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * ∏ i ∈ I, bond S (ends i) =
      if src ends I = A then 2 ^ #Λ else 0 := by
  have h : ∀ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * ∏ i ∈ I, bond S (ends i) =
      ∏ x ∈ Λ, spin S x ^ (cdeg ends I x + if x ∈ A then 1 else 0) := by
    intro S _
    rw [prod_spin_eq S hA, prod_bond_copies S hE, mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
  rw [Finset.sum_congr rfl h, sum_prod_spin_pow, prod_neg_one_pow_add_one]
  simp only [forall_even_iff_src_eq hA hE]

end Copies

/-! ### The colourings of a fixed total as a sum over spins -/

section Fixed

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- **Colourings as a sum over spins.** Give each colour its own spins on
`Λ`. The colourings of the copies in which colour `k` has the odd sites
`A k`, each weighted by the product over the copies of `t (c i) (ends i)`,
are counted by the sum over the spins of `∏_k σ^k_{A k}` times the product
over the copies of `∑_k t_k σ^k_x σ^k_y`. -/
theorem sum_confs_prod_copies {Λ : Finset V} {ends : ι → Sym2 V} (hE : ∀ i, ends i ∈ edges Λ)
    {A : κ → Finset V} (hA : ∀ k, A k ⊆ Λ) (t : κ → Sym2 V → ℝ) :
    ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
        (∏ k, ∏ x ∈ A k, spin (σ k) x) * ∏ i, ∑ k, t k (ends i) * bond (σ k) (ends i) =
      (2 ^ #Λ) ^ Fintype.card κ * ∑ c ∈ colourings ends A, ∏ i, t (c i) (ends i) := by
  have hexp : ∀ σ : κ → Finset V, ∏ i, ∑ k, t k (ends i) * bond (σ k) (ends i) =
      ∑ c : ι → κ, (∏ i, t (c i) (ends i)) * ∏ k, ∏ i ∈ cls c k, bond (σ k) (ends i) := by
    intro σ
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise univ c fun i => bond (σ (c i)) (ends i)]
    congr 1
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hσ : ∀ c : ι → κ, ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
      ∏ k, ((∏ x ∈ A k, spin (σ k) x) * ∏ i ∈ cls c k, bond (σ k) (ends i)) =
      if ∀ k, src ends (cls c k) = A k then (2 ^ #Λ) ^ Fintype.card κ else 0 := by
    intro c
    have h1 := Finset.prod_univ_sum (fun _ : κ => Λ.powerset)
      fun k S => (∏ x ∈ A k, spin S x) * ∏ i ∈ cls c k, bond S (ends i)
    have h2 : ∀ k : κ,
        ∑ S ∈ Λ.powerset, (∏ x ∈ A k, spin S x) * ∏ i ∈ cls c k, bond S (ends i) =
        if src ends (cls c k) = A k then (2 : ℝ) ^ #Λ else 0 :=
      fun k => sum_spin_mul_bond_copies (hA k) hE (cls c k)
    rw [← h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.prod_ite_zero, Finset.prod_const,
      Finset.card_univ]
  calc ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
        (∏ k, ∏ x ∈ A k, spin (σ k) x) * ∏ i, ∑ k, t k (ends i) * bond (σ k) (ends i)
      = ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset, ∑ c : ι → κ,
          (∏ k, ∏ x ∈ A k, spin (σ k) x) *
            ((∏ i, t (c i) (ends i)) * ∏ k, ∏ i ∈ cls c k, bond (σ k) (ends i)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hexp σ, Finset.mul_sum]
    _ = ∑ c : ι → κ, (∏ i, t (c i) (ends i)) *
          ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
            ∏ k, ((∏ x ∈ A k, spin (σ k) x) * ∏ i ∈ cls c k, bond (σ k) (ends i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = (2 ^ #Λ) ^ Fintype.card κ * ∑ c ∈ colourings ends A, ∏ i, t (c i) (ends i) := by
        rw [Finset.mul_sum, colourings, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hσ c]
        split_ifs <;> ring

end Fixed

/-! ### Totals -/

section Totals

/-- The copies of the total with the multiplicities `m` on the edges `E`: an
edge `e` and an index below `m e`. -/
abbrev Copies (E : Finset (Sym2 V)) (m : E → ℕ) : Type _ := Σ e : E, Fin (m e)

/-- The edge of a copy. -/
def tends (E : Finset (Sym2 V)) (m : E → ℕ) (i : Copies E m) : Sym2 V := i.1.1

omit [DecidableEq V] in
theorem tends_mem (E : Finset (Sym2 V)) (m : E → ℕ) (i : Copies E m) : tends E m i ∈ E :=
  i.1.2

theorem tends_not_isDiag (Λ : Finset V) (m : edges Λ → ℕ) (i : Copies (edges Λ) m) :
    ¬ (tends (edges Λ) m i).IsDiag :=
  (mem_filter.mp (tends_mem (edges Λ) m i)).2

omit [DecidableEq V] in
theorem prod_copies (E : Finset (Sym2 V)) (m : E → ℕ) (g : Sym2 V → ℝ) :
    ∏ i : Copies E m, g (tends E m i) = ∏ e : E, g e ^ m e := by
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun e _ => ?_
  change ∏ _j : Fin (m e), g e = g e ^ m e
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The weight (6) of the total `m`, without the normalization. -/
def totalWeight (K : Sym2 V → ℝ) (E : Finset (Sym2 V)) (m : E → ℕ) : ℝ :=
  ∏ e : E, K e ^ m e / (m e).factorial

omit [DecidableEq V] in
theorem totalWeight_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (E : Finset (Sym2 V))
    (m : E → ℕ) : 0 ≤ totalWeight K E m :=
  Finset.prod_nonneg fun e _ => div_nonneg (pow_nonneg (hK e) _) (Nat.cast_nonneg _)

/-- The totals with every multiplicity below `N`. -/
def totalBox (E : Finset (Sym2 V)) (N : ℕ) : Finset (E → ℕ) :=
  Fintype.piFinset fun _ => Finset.range N

/-- Summed over a box, the weight of a total times a product over its copies
is a product over the edges of exponential series cut off at `N`. -/
theorem sum_box_totalWeight_mul (K : Sym2 V → ℝ) (E : Finset (Sym2 V)) (N : ℕ)
    (g : Sym2 V → ℝ) :
    ∑ m ∈ totalBox E N, totalWeight K E m * ∏ i : Copies E m, g (tends E m i) =
      ∏ e ∈ E, ∑ n ∈ Finset.range N, (K e * g e) ^ n / n.factorial := by
  rw [← Finset.prod_coe_sort,
    Finset.prod_univ_sum (fun _ : E => Finset.range N) fun e n => (K e * g e) ^ n / n.factorial]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [prod_copies, totalWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [mul_pow]
  ring

theorem tendsto_sum_range_pow_div_factorial (x : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, x ^ n / n.factorial) atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

theorem sum_mul_const_mul_sum {α β : Type*} (s : Finset α) (s' : Finset β) (c : ℝ) (w : α → ℝ)
    (a : β → ℝ) (P : α → β → ℝ) :
    ∑ m ∈ s, w m * (c * ∑ σ ∈ s', a σ * P m σ) =
      c * ∑ σ ∈ s', a σ * ∑ m ∈ s, w m * P m σ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun m _ => ?_
  ring

end Totals

/-! ### The sum over totals of a weighted count of colourings -/

section Limit

variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- The sum over the totals in the box `N` on the edges of `Λ` of the weight
of the total times the sum of `ψ` over its colourings with the odd sites
`A`. -/
def boxSum (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (N : ℕ)
    (ψ : (m : edges Λ → ℕ) → (Copies (edges Λ) m → κ) → ℝ) : ℝ :=
  ∑ m ∈ totalBox (edges Λ) N, totalWeight K (edges Λ) m *
    ∑ c ∈ colourings (tends (edges Λ) m) A, ψ m c

theorem boxSum_congr (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (N : ℕ)
    {ψ ψ' : (m : edges Λ → ℕ) → (Copies (edges Λ) m → κ) → ℝ}
    (h : ∀ m c, ψ m c = ψ' m c) : boxSum K Λ A N ψ = boxSum K Λ A N ψ' := by
  have : ψ = ψ' := funext fun m => funext fun c => h m c
  rw [this]

theorem boxSum_sum (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (N : ℕ) {β : Type*}
    (s : Finset β) (ψ : β → (m : edges Λ → ℕ) → (Copies (edges Λ) m → κ) → ℝ) :
    boxSum K Λ A N (fun m c => ∑ j ∈ s, ψ j m c) = ∑ j ∈ s, boxSum K Λ A N (ψ j) := by
  unfold boxSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]

theorem boxSum_const_mul (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (N : ℕ) (a : ℝ)
    (ψ : (m : edges Λ → ℕ) → (Copies (edges Λ) m → κ) → ℝ) :
    boxSum K Λ A N (fun m c => a * ψ m c) = a * boxSum K Λ A N ψ := by
  unfold boxSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  ring

/-- The sum over the spins of the colours of `∏_k σ^k_{A k}` times the
Gibbs weights with the couplings `K_e t_k(e)` of colour `k`. -/
theorem sum_confs_exp (K : Sym2 V → ℝ) (Λ : Finset V) {A : κ → Finset V} (hA : ∀ k, A k ⊆ Λ)
    (t : κ → Sym2 V → ℝ) :
    ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset, (∏ k, ∏ x ∈ A k, spin (σ k) x) *
        ∏ e ∈ edges Λ, Real.exp (K e * ∑ k, t k e * bond (σ k) e) =
      (2 ^ #Λ) ^ Fintype.card κ * ∏ k, htSum (fun e => K e * t k e) Λ (A k) := by
  have h : ∀ σ : κ → Finset V, (∏ k, ∏ x ∈ A k, spin (σ k) x) *
      ∏ e ∈ edges Λ, Real.exp (K e * ∑ k, t k e * bond (σ k) e) =
      ∏ k, ((∏ x ∈ A k, spin (σ k) x) * Real.exp (energy (fun e => K e * t k e) Λ (σ k))) := by
    intro σ
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum]
    congr 2
    change ∑ e ∈ edges Λ, K e * ∑ k, t k e * bond (σ k) e =
      ∑ k, ∑ e ∈ edges Λ, K e * t k e * bond (σ k) e
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  have h2 : ∀ k : κ, ∑ S ∈ Λ.powerset, (∏ x ∈ A k, spin S x) *
      Real.exp (energy (fun e => K e * t k e) Λ S) =
      2 ^ #Λ * htSum (fun e => K e * t k e) Λ (A k) :=
    fun k => spinSum_eq_htSum _ (hA k)
  have h1 := Finset.prod_univ_sum (fun _ : κ => Λ.powerset)
    fun k S => (∏ x ∈ A k, spin S x) * Real.exp (energy (fun e => K e * t k e) Λ S)
  rw [Finset.sum_congr rfl fun σ _ => h σ, ← h1, Finset.prod_congr rfl fun k _ => h2 k,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- **The sum over totals.** The colourings of a total in which colour `k`
has the odd sites `A k`, weighted by the product over the copies of
`t (c i) (ends i)`, multiplied by the weight (6) of the total and summed over
the totals, give the product over the colours of the spin sums with the
couplings `K_e t_k(e)`. -/
theorem tendsto_boxSum_weighted (K : Sym2 V → ℝ) (Λ : Finset V) {A : κ → Finset V}
    (hA : ∀ k, A k ⊆ Λ) (t : κ → Sym2 V → ℝ) :
    Tendsto (fun N => boxSum K Λ A N fun m c => ∏ i, t (c i) (tends (edges Λ) m i)) atTop
      (𝓝 (∏ k, htSum (fun e => K e * t k e) Λ (A k))) := by
  have h2 : ((2 : ℝ) ^ #Λ) ^ Fintype.card κ ≠ 0 := by positivity
  have hbox : ∀ N : ℕ, (boxSum K Λ A N fun m c => ∏ i, t (c i) (tends (edges Λ) m i)) =
      ((2 ^ #Λ) ^ Fintype.card κ)⁻¹ * ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
        (∏ k, ∏ x ∈ A k, spin (σ k) x) * ∏ e ∈ edges Λ, ∑ n ∈ Finset.range N,
          (K e * ∑ k, t k e * bond (σ k) e) ^ n / n.factorial := by
    intro N
    have h1 : ∀ m : edges Λ → ℕ,
        ∑ c ∈ colourings (tends (edges Λ) m) A, ∏ i, t (c i) (tends (edges Λ) m i) =
        ((2 ^ #Λ) ^ Fintype.card κ)⁻¹ * ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
          (∏ k, ∏ x ∈ A k, spin (σ k) x) *
            ∏ i, ∑ k, t k (tends (edges Λ) m i) * bond (σ k) (tends (edges Λ) m i) := by
      intro m
      rw [sum_confs_prod_copies (tends_mem (edges Λ) m) hA t, inv_mul_cancel_left₀ h2]
    calc (boxSum K Λ A N fun m c => ∏ i, t (c i) (tends (edges Λ) m i))
        = ∑ m ∈ totalBox (edges Λ) N, totalWeight K (edges Λ) m *
            (((2 ^ #Λ) ^ Fintype.card κ)⁻¹ * ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
              (∏ k, ∏ x ∈ A k, spin (σ k) x) *
                ∏ i, ∑ k, t k (tends (edges Λ) m i) * bond (σ k) (tends (edges Λ) m i)) :=
          Finset.sum_congr rfl fun m _ => by rw [h1 m]
      _ = ((2 ^ #Λ) ^ Fintype.card κ)⁻¹ * ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
            (∏ k, ∏ x ∈ A k, spin (σ k) x) * ∑ m ∈ totalBox (edges Λ) N,
              totalWeight K (edges Λ) m * ∏ i : Copies (edges Λ) m,
                ∑ k, t k (tends (edges Λ) m i) * bond (σ k) (tends (edges Λ) m i) :=
          sum_mul_const_mul_sum _ _ _ _ _ _
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [sum_box_totalWeight_mul K (edges Λ) N fun e => ∑ k, t k e * bond (σ k) e]
  have hlim : (∏ k, htSum (fun e => K e * t k e) Λ (A k)) =
      ((2 ^ #Λ) ^ Fintype.card κ)⁻¹ * ∑ σ ∈ Fintype.piFinset fun _ : κ => Λ.powerset,
        (∏ k, ∏ x ∈ A k, spin (σ k) x) *
          ∏ e ∈ edges Λ, Real.exp (K e * ∑ k, t k e * bond (σ k) e) := by
    rw [sum_confs_exp K Λ hA t, inv_mul_cancel_left₀ h2]
  rw [hlim]
  refine Tendsto.congr (fun N => (hbox N).symm) ?_
  exact Tendsto.const_mul _ (tendsto_finsetSum _ fun σ _ => Tendsto.const_mul _
    (tendsto_finsetProd _ fun e _ => tendsto_sum_range_pow_div_factorial _))

end Limit

/-! ### Two spin sums with the couplings cut down to a set of edges -/

/-- The two-current weight of an occupied set depends only on the couplings
of its edges. -/
theorem dcInner_congr {K K' : Sym2 V → ℝ} {H : Finset (Sym2 V)} (h : ∀ e ∈ H, K e = K' e)
    (A B : Finset V) : dcInner K H A B = dcInner K' H A B := by
  unfold dcInner
  refine Finset.sum_congr rfl fun F₁ h₁ => Finset.sum_congr rfl fun F₂ h₂ => ?_
  have hQ : F₁ ∆ F₂ ⊆ H := symmDiff_subset_union.trans
    (union_subset (mem_powerset.mp (mem_filter.mp h₁).1) (mem_powerset.mp (mem_filter.mp h₂).1))
  unfold dcWeight
  congr 1
  · exact Finset.prod_congr rfl fun e he => by rw [h e (hQ he)]
  · exact Finset.prod_congr rfl fun e he => by rw [h e (mem_sdiff.mp he).1]

/-- The product of two spin sums with the couplings set to zero outside `H`
is the sum of the two-current weights of the occupied sets inside `H`. -/
theorem htSum_restrict_mul (K : Sym2 V → ℝ) (Λ : Finset V) {H : Finset (Sym2 V)}
    (hH : H ⊆ edges Λ) (A B : Finset V) :
    htSum (fun e => if e ∈ H then K e else 0) Λ A *
        htSum (fun e => if e ∈ H then K e else 0) Λ B =
      ∑ H' ∈ H.powerset, dcInner K H' A B := by
  have hzero : ∀ H' ∈ (edges Λ).powerset, H' ∉ H.powerset →
      dcInner (fun e => if e ∈ H then K e else 0) H' A B = 0 := by
    intro H' _ hnot
    obtain ⟨e, he, heH⟩ := Finset.not_subset.mp fun h => hnot (mem_powerset.mpr h)
    exact dcInner_eq_zero_of_coupling he (by simp [heH]) A B
  rw [htSum_mul_htSum]
  unfold dcSum
  simp only [one_mul]
  rw [← Finset.sum_subset (Finset.powerset_mono.mpr hH) hzero]
  exact Finset.sum_congr rfl fun H' hH' =>
    dcInner_congr (fun e he => by simp [mem_powerset.mp hH' he]) A B

/-! ### From sums over subsets to single terms -/

/-- If, for every subset `H` of `E`, the sums of `f N` over the subsets of
`H` converge to the sum of `g` over the subsets of `H`, then `f N H`
converges to `g H`. -/
theorem tendsto_of_tendsto_sum_powerset {α : Type*} [DecidableEq α] (E : Finset α)
    {f : ℕ → Finset α → ℝ} {g : Finset α → ℝ}
    (h : ∀ H ⊆ E, Tendsto (fun N => ∑ H' ∈ H.powerset, f N H') atTop
      (𝓝 (∑ H' ∈ H.powerset, g H'))) :
    ∀ H ⊆ E, Tendsto (fun N => f N H) atTop (𝓝 (g H)) := by
  intro H
  induction H using Finset.strongInduction with
  | H T ih =>
    intro hT
    have hsplit : ∀ φ : Finset α → ℝ,
        φ T = ∑ H' ∈ T.powerset, φ H' - ∑ H' ∈ T.ssubsets, φ H' := by
      intro φ
      rw [Finset.ssubsets,
        ← Finset.add_sum_erase T.powerset φ (mem_powerset.mpr (Finset.Subset.refl T))]
      ring
    have hf : (fun N => f N T) =
        fun N => ∑ H' ∈ T.powerset, f N H' - ∑ H' ∈ T.ssubsets, f N H' :=
      funext fun N => hsplit (f N)
    rw [hf, hsplit g]
    exact (h T hT).sub (tendsto_finsetSum _ fun H' hH' =>
      ih H' (Finset.mem_ssubsets.mp hH') ((Finset.mem_ssubsets.mp hH').subset.trans hT))

theorem sum_sum_ite_and {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (s' : Finset β) (a : α) (b : β) (Φ : α → β → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s', (if a = x ∧ b = y then Φ x y else 0) =
      if a ∈ s ∧ b ∈ s' then Φ a b else 0 := by
  have h : ∀ x ∈ s, ∑ y ∈ s', (if a = x ∧ b = y then Φ x y else 0) =
      if a = x then (if b ∈ s' then Φ x b else 0) else 0 := by
    intro x _
    by_cases hx : a = x
    · subst hx
      simp
    · simp [hx]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s' <;> simp [ha, hb]

/-! ### The sets occupied by two groups of colours -/

section Occupied

variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- The weight of a copy of colour `k` on the edge `e` that keeps the colours
of `P` inside `H₁` and the other colours inside `H₂`. -/
def inWeight (P : Finset κ) (H₁ H₂ : Finset (Sym2 V)) (k : κ) (e : Sym2 V) : ℝ :=
  if e ∈ (if k ∈ P then H₁ else H₂) then 1 else 0

theorem prod_inWeight {ι : Type*} [DecidableEq ι] [Fintype ι] (P : Finset κ)
    (H₁ H₂ : Finset (Sym2 V)) (ends : ι → Sym2 V) (c : ι → κ) :
    ∏ i, inWeight P H₁ H₂ (c i) (ends i) =
      if occ ends c P ⊆ H₁ ∧ occ ends c Pᶜ ⊆ H₂ then 1 else 0 := by
  unfold inWeight
  rw [Fintype.prod_boole]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_occ.mp he
      simpa [hi] using h i
    · obtain ⟨i, hi, rfl⟩ := mem_occ.mp he
      simpa [Finset.mem_compl.mp hi] using h i
  · rintro ⟨h₁, h₂⟩ i
    by_cases hi : c i ∈ P
    · simpa [hi] using h₁ (mem_occ.mpr ⟨i, hi, rfl⟩)
    · simpa [hi] using h₂ (mem_occ.mpr ⟨i, Finset.mem_compl.mpr hi, rfl⟩)

omit [Fintype κ] in
theorem mul_inWeight (K : Sym2 V → ℝ) (P : Finset κ) (H₁ H₂ : Finset (Sym2 V)) (k : κ) :
    (fun e => K e * inWeight P H₁ H₂ k e) =
      fun e => if e ∈ (if k ∈ P then H₁ else H₂) then K e else 0 := by
  funext e
  unfold inWeight
  split_ifs <;> simp

omit [Fintype κ] in
theorem occ_tends_subset (E : Finset (Sym2 V)) (m : E → ℕ) (c : Copies E m → κ)
    (P : Finset κ) : occ (tends E m) c P ⊆ E := by
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_occ.mp he
  exact tends_mem E m i

/-- The sum over the totals in a box of a function of the sets of edges
occupied by the colours of `P` and by the other colours. -/
def occSum (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (P : Finset κ) (N : ℕ)
    (Φ : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) : ℝ :=
  boxSum K Λ A N fun m c => Φ (occ (tends (edges Λ) m) c P) (occ (tends (edges Λ) m) c Pᶜ)

/-- The same sum for the event that the two groups occupy exactly `H₁` and
`H₂`. -/
def exactSum (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (P : Finset κ) (N : ℕ)
    (H₁ H₂ : Finset (Sym2 V)) : ℝ :=
  occSum K Λ A P N fun H₁' H₂' => if H₁' = H₁ ∧ H₂' = H₂ then 1 else 0

theorem occSum_sum (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (P : Finset κ) (N : ℕ)
    {β : Type*} (s : Finset β) (Φ : β → Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    occSum K Λ A P N (fun H₁ H₂ => ∑ j ∈ s, Φ j H₁ H₂) = ∑ j ∈ s, occSum K Λ A P N (Φ j) :=
  boxSum_sum K Λ A N s fun j m c =>
    Φ j (occ (tends (edges Λ) m) c P) (occ (tends (edges Λ) m) c Pᶜ)

theorem occSum_const_mul (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) (P : Finset κ)
    (N : ℕ) (a : ℝ) (Φ : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    occSum K Λ A P N (fun H₁ H₂ => a * Φ H₁ H₂) = a * occSum K Λ A P N Φ :=
  boxSum_const_mul K Λ A N a fun m c =>
    Φ (occ (tends (edges Λ) m) c P) (occ (tends (edges Λ) m) c Pᶜ)

theorem occSum_eq_sum_exactSum (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V)
    (P : Finset κ) (N : ℕ) (Φ : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    occSum K Λ A P N Φ = ∑ H₁ ∈ (edges Λ).powerset, ∑ H₂ ∈ (edges Λ).powerset,
      Φ H₁ H₂ * exactSum K Λ A P N H₁ H₂ := by
  unfold exactSum occSum
  have h : ∀ (m : edges Λ → ℕ) (c : Copies (edges Λ) m → κ),
      Φ (occ (tends (edges Λ) m) c P) (occ (tends (edges Λ) m) c Pᶜ) =
      ∑ H₁ ∈ (edges Λ).powerset, ∑ H₂ ∈ (edges Λ).powerset, Φ H₁ H₂ *
        (if occ (tends (edges Λ) m) c P = H₁ ∧ occ (tends (edges Λ) m) c Pᶜ = H₂
          then 1 else 0) := by
    intro m c
    have hs := sum_sum_ite_and (edges Λ).powerset (edges Λ).powerset
      (occ (tends (edges Λ) m) c P) (occ (tends (edges Λ) m) c Pᶜ) Φ
    have hmem : occ (tends (edges Λ) m) c P ∈ (edges Λ).powerset ∧
        occ (tends (edges Λ) m) c Pᶜ ∈ (edges Λ).powerset :=
      ⟨mem_powerset.mpr (occ_tends_subset _ m c P), mem_powerset.mpr (occ_tends_subset _ m c Pᶜ)⟩
    simp only [hmem, and_self, ↓reduceIte] at hs
    rw [← hs]
    refine Finset.sum_congr rfl fun H₁ _ => Finset.sum_congr rfl fun H₂ _ => ?_
    rw [mul_ite, mul_one, mul_zero]
  rw [boxSum_congr K Λ A N h, boxSum_sum]
  refine Finset.sum_congr rfl fun H₁ _ => ?_
  rw [boxSum_sum]
  refine Finset.sum_congr rfl fun H₂ _ => ?_
  rw [boxSum_const_mul]

theorem occSum_subset_eq_sum (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V)
    (P : Finset κ) (N : ℕ) (H₁ H₂ : Finset (Sym2 V)) :
    (occSum K Λ A P N fun H₁' H₂' => if H₁' ⊆ H₁ ∧ H₂' ⊆ H₂ then 1 else 0) =
      ∑ H₁' ∈ H₁.powerset, ∑ H₂' ∈ H₂.powerset, exactSum K Λ A P N H₁' H₂' := by
  unfold exactSum occSum
  have h : ∀ (m : edges Λ → ℕ) (c : Copies (edges Λ) m → κ),
      (if occ (tends (edges Λ) m) c P ⊆ H₁ ∧ occ (tends (edges Λ) m) c Pᶜ ⊆ H₂
        then (1 : ℝ) else 0) =
      ∑ H₁' ∈ H₁.powerset, ∑ H₂' ∈ H₂.powerset,
        (if occ (tends (edges Λ) m) c P = H₁' ∧ occ (tends (edges Λ) m) c Pᶜ = H₂'
          then 1 else 0) := by
    intro m c
    rw [sum_sum_ite_and H₁.powerset H₂.powerset _ _ fun _ _ => (1 : ℝ)]
    simp only [mem_powerset]
  rw [boxSum_congr K Λ A N h, boxSum_sum]
  refine Finset.sum_congr rfl fun H₁' _ => ?_
  rw [boxSum_sum]

/-- The sums of the exact weights over the subsets of `H₁` and of `H₂`
converge to the product of the spin sums with the couplings cut down. -/
theorem tendsto_sum_exactSum (K : Sym2 V → ℝ) (Λ : Finset V) {A : κ → Finset V}
    (hA : ∀ k, A k ⊆ Λ) (P : Finset κ) (H₁ H₂ : Finset (Sym2 V)) :
    Tendsto (fun N => ∑ H₁' ∈ H₁.powerset, ∑ H₂' ∈ H₂.powerset, exactSum K Λ A P N H₁' H₂')
      atTop (𝓝 (∏ k, htSum (fun e => K e * inWeight P H₁ H₂ k e) Λ (A k))) := by
  refine Tendsto.congr (fun N => ?_) (tendsto_boxSum_weighted K Λ hA (inWeight P H₁ H₂))
  rw [← occSum_subset_eq_sum]
  unfold occSum
  exact boxSum_congr K Λ A N fun m c => prod_inWeight P H₁ H₂ _ c

/-- For two pairs of colours the product of the four spin sums with the
couplings cut down is a product of two sums of two-current weights. -/
theorem prod_htSum_inWeight (K : Sym2 V → ℝ) (Λ : Finset V) (A : κ → Finset V) {p p' q q' : κ}
    (hpp : p ≠ p') (hqq : q ≠ q') (hc : ({p, p'} : Finset κ)ᶜ = {q, q'})
    {H₁ H₂ : Finset (Sym2 V)} (h₁ : H₁ ⊆ edges Λ) (h₂ : H₂ ⊆ edges Λ) :
    ∏ k, htSum (fun e => K e * inWeight {p, p'} H₁ H₂ k e) Λ (A k) =
      (∑ H ∈ H₁.powerset, dcInner K H (A p) (A p')) *
        ∑ H ∈ H₂.powerset, dcInner K H (A q) (A q') := by
  have hq : q ∉ ({p, p'} : Finset κ) := by
    rw [← Finset.mem_compl, hc]
    exact Finset.mem_insert_self q {q'}
  have hq' : q' ∉ ({p, p'} : Finset κ) := by
    rw [← Finset.mem_compl, hc]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q')
  have e1 : (fun e => K e * inWeight {p, p'} H₁ H₂ p e) = fun e => if e ∈ H₁ then K e else 0 := by
    rw [mul_inWeight]
    simp
  have e2 : (fun e => K e * inWeight {p, p'} H₁ H₂ p' e) =
      fun e => if e ∈ H₁ then K e else 0 := by
    rw [mul_inWeight]
    simp
  have e3 : (fun e => K e * inWeight {p, p'} H₁ H₂ q e) = fun e => if e ∈ H₂ then K e else 0 := by
    rw [mul_inWeight]
    simp [hq]
  have e4 : (fun e => K e * inWeight {p, p'} H₁ H₂ q' e) =
      fun e => if e ∈ H₂ then K e else 0 := by
    rw [mul_inWeight]
    simp [hq']
  rw [← Finset.prod_mul_prod_compl ({p, p'} : Finset κ), hc, Finset.prod_pair hpp,
    Finset.prod_pair hqq, e1, e2, e3, e4, htSum_restrict_mul K Λ h₁, htSum_restrict_mul K Λ h₂]

/-- The weight of the totals and colourings in which two pairs of colours
occupy exactly `H₁` and `H₂` is the product of the two-current weights of
`H₁` and `H₂`. -/
theorem tendsto_exactSum (K : Sym2 V → ℝ) (Λ : Finset V) {A : κ → Finset V}
    (hA : ∀ k, A k ⊆ Λ) {p p' q q' : κ} (hpp : p ≠ p') (hqq : q ≠ q')
    (hc : ({p, p'} : Finset κ)ᶜ = {q, q'}) {H₁ H₂ : Finset (Sym2 V)} (h₁ : H₁ ⊆ edges Λ)
    (h₂ : H₂ ⊆ edges Λ) :
    Tendsto (fun N => exactSum K Λ A {p, p'} N H₁ H₂) atTop
      (𝓝 (dcInner K H₁ (A p) (A p') * dcInner K H₂ (A q) (A q'))) := by
  have s1 : ∀ T₂ ⊆ edges Λ, ∀ T₁ ⊆ edges Λ,
      Tendsto (fun N => ∑ H₂' ∈ T₂.powerset, exactSum K Λ A {p, p'} N T₁ H₂') atTop
        (𝓝 (dcInner K T₁ (A p) (A p') * ∑ H₂' ∈ T₂.powerset, dcInner K H₂' (A q) (A q'))) := by
    intro T₂ hT₂
    refine tendsto_of_tendsto_sum_powerset (edges Λ)
      (f := fun N H₁' => ∑ H₂' ∈ T₂.powerset, exactSum K Λ A {p, p'} N H₁' H₂')
      (g := fun H₁' => dcInner K H₁' (A p) (A p') *
        ∑ H₂' ∈ T₂.powerset, dcInner K H₂' (A q) (A q'))
      fun T₁ hT₁ => ?_
    have h := tendsto_sum_exactSum K Λ hA {p, p'} T₁ T₂
    rw [prod_htSum_inWeight K Λ A hpp hqq hc hT₁ hT₂] at h
    show Tendsto (fun N => ∑ H₁' ∈ T₁.powerset, ∑ H₂' ∈ T₂.powerset,
      exactSum K Λ A {p, p'} N H₁' H₂') atTop (𝓝 (∑ H₁' ∈ T₁.powerset,
        dcInner K H₁' (A p) (A p') * ∑ H₂' ∈ T₂.powerset, dcInner K H₂' (A q) (A q')))
    rw [← Finset.sum_mul]
    exact h
  refine tendsto_of_tendsto_sum_powerset (edges Λ)
    (f := fun N H₂' => exactSum K Λ A {p, p'} N H₁ H₂')
    (g := fun H₂' => dcInner K H₁ (A p) (A p') * dcInner K H₂' (A q) (A q'))
    (fun T₂ hT₂ => ?_) H₂ h₂
  show Tendsto (fun N => ∑ H₂' ∈ T₂.powerset, exactSum K Λ A {p, p'} N H₁ H₂') atTop
    (𝓝 (∑ H₂' ∈ T₂.powerset, dcInner K H₁ (A p) (A p') * dcInner K H₂' (A q) (A q')))
  rw [← Finset.mul_sum]
  exact s1 T₂ hT₂ H₁ h₁

/-- **Two groups of colours.** Let the colours be two pairs `p, p'` and
`q, q'`. The sum over totals of the weight (6) times the sum over the
colourings with the odd sites `A` of a function `Φ` of the set occupied by
the first pair and the set occupied by the second pair is the sum of `Φ`
against the product of the two-current weights of the two occupied sets. -/
theorem tendsto_occSum (K : Sym2 V → ℝ) (Λ : Finset V) {A : κ → Finset V}
    (hA : ∀ k, A k ⊆ Λ) {p p' q q' : κ} (hpp : p ≠ p') (hqq : q ≠ q')
    (hc : ({p, p'} : Finset κ)ᶜ = {q, q'}) (Φ : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    Tendsto (fun N => occSum K Λ A {p, p'} N Φ) atTop
      (𝓝 (∑ H₁ ∈ (edges Λ).powerset, ∑ H₂ ∈ (edges Λ).powerset,
        Φ H₁ H₂ * (dcInner K H₁ (A p) (A p') * dcInner K H₂ (A q) (A q')))) := by
  refine Tendsto.congr (fun N => (occSum_eq_sum_exactSum K Λ A {p, p'} N Φ).symm) ?_
  exact tendsto_finsetSum _ fun H₁ hH₁ => tendsto_finsetSum _ fun H₂ hH₂ =>
    Tendsto.const_mul _ (tendsto_exactSum K Λ hA hpp hqq hc (mem_powerset.mp hH₁)
      (mem_powerset.mp hH₂))

/-- The case of a product of a function of each occupied set: the limit is
the product of the two sums `dcSum` over pairs of currents. -/
theorem tendsto_occSum_mul (K : Sym2 V → ℝ) (Λ : Finset V) {A : κ → Finset V}
    (hA : ∀ k, A k ⊆ Λ) {p p' q q' : κ} (hpp : p ≠ p') (hqq : q ≠ q')
    (hc : ({p, p'} : Finset κ)ᶜ = {q, q'}) (Φ₁ Φ₂ : Finset (Sym2 V) → ℝ) :
    Tendsto (fun N => occSum K Λ A {p, p'} N fun H₁ H₂ => Φ₁ H₁ * Φ₂ H₂) atTop
      (𝓝 (dcSum K Λ Φ₁ (A p) (A p') * dcSum K Λ Φ₂ (A q) (A q'))) := by
  have e : (∑ H₁ ∈ (edges Λ).powerset, ∑ H₂ ∈ (edges Λ).powerset,
      Φ₁ H₁ * Φ₂ H₂ * (dcInner K H₁ (A p) (A p') * dcInner K H₂ (A q) (A q'))) =
      dcSum K Λ Φ₁ (A p) (A p') * dcSum K Λ Φ₂ (A q) (A q') := by
    unfold dcSum
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun H₁ _ => Finset.sum_congr rfl fun H₂ _ => ?_
    ring
  rw [← e]
  exact tendsto_occSum K Λ hA hpp hqq hc fun H₁ H₂ => Φ₁ H₁ * Φ₂ H₂

/-- The case of the square of a sum over pairs of sites of products of a
function of each occupied set. -/
theorem tendsto_occSum_sq (K : Sym2 V → ℝ) (Λ : Finset V) {A : κ → Finset V}
    (hA : ∀ k, A k ⊆ Λ) {p p' q q' : κ} (hpp : p ≠ p') (hqq : q ≠ q')
    (hc : ({p, p'} : Finset κ)ᶜ = {q, q'}) (U : Finset V) (b : V → V → ℝ)
    (f g : V → Finset (Sym2 V) → ℝ) :
    Tendsto (fun N => occSum K Λ A {p, p'} N fun H₁ H₂ =>
        (∑ u ∈ U, ∑ v ∈ U, b u v * (f u H₁ * g v H₂)) ^ 2) atTop
      (𝓝 (∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (dcSum K Λ (fun H => f u H * f w H) (A p) (A p') *
          dcSum K Λ (fun H => g v H * g z H) (A q) (A q')))) := by
  have hsq : (fun H₁ H₂ : Finset (Sym2 V) => (∑ u ∈ U, ∑ v ∈ U, b u v * (f u H₁ * g v H₂)) ^ 2) =
      fun H₁ H₂ => ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U,
        b u v * b w z * (f u H₁ * f w H₁ * (g v H₂ * g z H₂)) := by
    funext H₁ H₂
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  have hN : ∀ N : ℕ, (occSum K Λ A {p, p'} N fun H₁ H₂ =>
      (∑ u ∈ U, ∑ v ∈ U, b u v * (f u H₁ * g v H₂)) ^ 2) =
      ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        occSum K Λ A {p, p'} N fun H₁ H₂ => f u H₁ * f w H₁ * (g v H₂ * g z H₂) := by
    intro N
    rw [hsq, occSum_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [occSum_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [occSum_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [occSum_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [occSum_const_mul]
  refine Tendsto.congr (fun N => (hN N).symm) ?_
  exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun w _ =>
    tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun z _ => Tendsto.const_mul _
      (tendsto_occSum_mul K Λ hA hpp hqq hc (fun H => f u H * f w H) fun H => g v H * g z H)

end Occupied

end HigherVoa.Ising
