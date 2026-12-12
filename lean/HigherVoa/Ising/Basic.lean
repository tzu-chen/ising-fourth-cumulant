module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Sym

/-!
# The zero-field Ising model on a finite set of sites

Section 1.1 sets the conventions for spins and couplings. This file proves
the parity expansion (5) and the nonnegativity of spin moments.

The sites form a type `V`, which may be infinite. A model lives on a finite
set `Λ` of sites with a coupling `K e` for each unordered pair `e`. The pairs
of distinct sites of `Λ` are the edges, so a missing edge is a zero coupling.
A spin configuration on `Λ` is given by its set `S ⊆ Λ` of down spins.

## Main definitions

* `Ising.spin`, `Ising.bond`, `Ising.energy`: spins, edge products and
  `∑_e K_e σ_x σ_y`.
* `Ising.spinSum K Λ A`: the unnormalized sum `∑_σ σ_A exp (∑_e K_e σ_x σ_y)`.
* `Ising.corr K Λ A`: the Gibbs expectation of `σ_A = ∏_{x ∈ A} σ_x` on `Λ`
  with free boundary. It is zero when `A` is not contained in `Λ`.
* `Ising.bdry F`: the sites of odd degree in a set `F` of edges.
* `Ising.htSum K Λ A`: the sum over edge sets `F` with `bdry F = A` of
  `∏_{e ∈ F} sinh K_e ∏_{e ∉ F} cosh K_e`.

## Main statements

* `Ising.spinSum_eq_htSum`: `spinSum K Λ A = 2 ^ #Λ * htSum K Λ A`. Summing
  a current over its multiplicities at fixed parities turns (5) of the
  manuscript into this finite identity.
* `Ising.corr_nonneg`: Griffiths' first inequality at zero field.
-/

@[expose] public section

noncomputable section

open Finset

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Spins and the Gibbs state -/

/-- The spin at `x` in the configuration whose set of down spins is `S`. -/
def spin (S : Finset V) (x : V) : ℝ := if x ∈ S then -1 else 1

/-- The product of the two spins at the ends of an unordered pair. -/
def bond (S : Finset V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y => spin S x * spin S y, fun _ _ => mul_comm _ _⟩ e

/-- The edges on `Λ`: the unordered pairs of distinct sites of `Λ`. -/
def edges (Λ : Finset V) : Finset (Sym2 V) := {e ∈ Λ.sym2 | ¬ e.IsDiag}

/-- The exponent `∑_e K_e σ_x σ_y` of the Gibbs weight of the configuration
`S` on `Λ`. The inverse temperature is part of `K`. -/
def energy (K : Sym2 V → ℝ) (Λ S : Finset V) : ℝ := ∑ e ∈ edges Λ, K e * bond S e

/-- The unnormalized sum `∑_σ σ_A exp (∑_e K_e σ_x σ_y)` over the spin
configurations on `Λ`. -/
def spinSum (K : Sym2 V → ℝ) (Λ A : Finset V) : ℝ :=
  ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * Real.exp (energy K Λ S)

/-- The expectation of `∏_{x ∈ A} σ_x` in the zero-field Gibbs state on `Λ`
with free boundary. A moment with an argument outside `Λ` is zero. -/
def corr (K : Sym2 V → ℝ) (Λ A : Finset V) : ℝ :=
  if A ⊆ Λ then spinSum K Λ A / spinSum K Λ ∅ else 0

theorem spin_eq_one_or (S : Finset V) (x : V) : spin S x = 1 ∨ spin S x = -1 := by
  unfold spin; split_ifs <;> simp

theorem spin_of_mem {S : Finset V} {x : V} (h : x ∈ S) : spin S x = -1 := by
  simp [spin, h]

theorem spin_of_notMem {S : Finset V} {x : V} (h : x ∉ S) : spin S x = 1 := by
  simp [spin, h]

@[simp] theorem bond_mk (S : Finset V) (x y : V) : bond S s(x, y) = spin S x * spin S y := rfl

theorem bond_eq_one_or (S : Finset V) (e : Sym2 V) : bond S e = 1 ∨ bond S e = -1 := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases spin_eq_one_or S x with hx | hx <;> rcases spin_eq_one_or S y with hy | hy <;>
      simp [hx, hy]

theorem abs_prod_spin (S A : Finset V) : |∏ x ∈ A, spin S x| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun x _ => by rcases spin_eq_one_or S x with h | h <;> simp [h]

theorem mk_mem_edges {Λ : Finset V} {x y : V} : s(x, y) ∈ edges Λ ↔ x ∈ Λ ∧ y ∈ Λ ∧ x ≠ y := by
  simp [edges, and_assoc]

theorem mem_of_mem_edges {Λ : Finset V} {e : Sym2 V} (he : e ∈ edges Λ) {x : V} (hx : x ∈ e) :
    x ∈ Λ :=
  mem_sym2_iff.mp (mem_filter.mp he).1 x hx

theorem edges_mono {Λ Λ' : Finset V} (h : Λ ⊆ Λ') : edges Λ ⊆ edges Λ' := by
  intro e he
  rw [edges, mem_filter] at he ⊢
  exact ⟨sym2_mono h he.1, he.2⟩

theorem spinSum_empty_pos (K : Sym2 V → ℝ) (Λ : Finset V) : 0 < spinSum K Λ ∅ := by
  unfold spinSum
  refine Finset.sum_pos (fun S _ => ?_) ⟨∅, empty_mem_powerset Λ⟩
  simpa using Real.exp_pos _

theorem corr_empty (K : Sym2 V → ℝ) (Λ : Finset V) : corr K Λ ∅ = 1 := by
  simp [corr, (spinSum_empty_pos K Λ).ne']

theorem corr_of_subset (K : Sym2 V → ℝ) {Λ A : Finset V} (h : A ⊆ Λ) :
    corr K Λ A = spinSum K Λ A / spinSum K Λ ∅ := by
  simp [corr, h]

/-- The convention outside the region: a correlation of spins that are not
all in `Λ` is zero. -/
theorem corr_of_not_subset (K : Sym2 V → ℝ) {Λ A : Finset V} (h : ¬ A ⊆ Λ) : corr K Λ A = 0 := by
  simp [corr, h]

theorem abs_corr_le_one (K : Sym2 V → ℝ) (Λ A : Finset V) : |corr K Λ A| ≤ 1 := by
  unfold corr
  split_ifs
  · rw [abs_div, abs_of_pos (spinSum_empty_pos K Λ), div_le_one (spinSum_empty_pos K Λ)]
    unfold spinSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    simp only [abs_mul, abs_prod_spin, Finset.prod_empty, one_mul, abs_of_pos (Real.exp_pos _),
      le_refl]
  · simp

/-! ### Edge sets and their odd sites -/

/-- The number of edges of `F` at the site `x`. -/
def deg (F : Finset (Sym2 V)) (x : V) : ℕ := #{e ∈ F | x ∈ e}

/-- The sites of odd degree in the edge set `F`. -/
def bdry (F : Finset (Sym2 V)) : Finset V := {x ∈ F.biUnion Sym2.toFinset | Odd (deg F x)}

theorem mem_bdry {F : Finset (Sym2 V)} {x : V} : x ∈ bdry F ↔ Odd (deg F x) := by
  rw [bdry, mem_filter, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < deg F x := h.pos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at he
  exact mem_biUnion.mpr ⟨e, he.1, Sym2.mem_toFinset.mpr he.2⟩

theorem deg_eq_zero {Λ : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ edges Λ) {x : V}
    (hx : x ∉ Λ) : deg F x = 0 := by
  rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e he hxe => hx (mem_of_mem_edges (hF he) hxe)

theorem bdry_subset {Λ : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ edges Λ) : bdry F ⊆ Λ := by
  intro x hx
  by_contra hxΛ
  rw [mem_bdry, deg_eq_zero hF hxΛ] at hx
  exact Nat.not_odd_zero hx

@[simp] theorem bdry_empty : bdry (∅ : Finset (Sym2 V)) = ∅ := by
  ext x; simp [mem_bdry, deg]

/-! ### The sum over spins of a product of spins and edge products -/

theorem bond_eq_prod {Λ : Finset V} (S : Finset V) {e : Sym2 V} (he : e ∈ edges Λ) :
    bond S e = ∏ x ∈ Λ, if x ∈ e then spin S x else 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := mk_mem_edges.mp he
    have hfilter : {x ∈ Λ | x ∈ s(a, b)} = {a, b} := by
      ext x
      simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hb, Or.inr rfl⟩
    rw [← Finset.prod_filter, hfilter, Finset.prod_pair hab, bond_mk]

theorem prod_bond {Λ : Finset V} (S : Finset V) {F : Finset (Sym2 V)} (hF : F ⊆ edges Λ) :
    ∏ e ∈ F, bond S e = ∏ x ∈ Λ, spin S x ^ deg F x := by
  calc ∏ e ∈ F, bond S e
      = ∏ e ∈ F, ∏ x ∈ Λ, if x ∈ e then spin S x else 1 :=
        Finset.prod_congr rfl fun e he => bond_eq_prod S (hF he)
    _ = ∏ x ∈ Λ, ∏ e ∈ F, if x ∈ e then spin S x else 1 := Finset.prod_comm
    _ = ∏ x ∈ Λ, spin S x ^ deg F x := by
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, deg]

theorem prod_spin_eq {Λ A : Finset V} (S : Finset V) (hA : A ⊆ Λ) :
    ∏ x ∈ A, spin S x = ∏ x ∈ Λ, spin S x ^ (if x ∈ A then 1 else 0) := by
  have h : ∀ x ∈ Λ, spin S x ^ (if x ∈ A then 1 else 0) = if x ∈ A then spin S x else 1 := by
    intro x _; split_ifs <;> simp
  rw [Finset.prod_congr rfl h, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hA]

/-- Summing a monomial in the spins over all configurations on `Λ`. -/
theorem sum_prod_spin_pow (Λ : Finset V) (n : V → ℕ) :
    ∑ S ∈ Λ.powerset, ∏ x ∈ Λ, spin S x ^ n x = ∏ x ∈ Λ, ((-1 : ℝ) ^ n x + 1) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  have h1 : ∏ x ∈ Λ \ S, spin S x ^ n x = 1 :=
    Finset.prod_eq_one fun x hx => by rw [spin_of_notMem (mem_sdiff.mp hx).2, one_pow]
  have h2 : ∏ x ∈ S, spin S x ^ n x = ∏ x ∈ S, (-1 : ℝ) ^ n x :=
    Finset.prod_congr rfl fun x hx => by rw [spin_of_mem hx]
  rw [Finset.prod_const_one, mul_one, ← Finset.prod_sdiff hS, h1, h2, one_mul]

omit [DecidableEq V] in
theorem prod_neg_one_pow_add_one (Λ : Finset V) (n : V → ℕ) :
    ∏ x ∈ Λ, ((-1 : ℝ) ^ n x + 1) = if ∀ x ∈ Λ, Even (n x) then 2 ^ #Λ else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl fun x hx => by rw [(h x hx).neg_one_pow], Finset.prod_const]
    norm_num
  · push Not at h
    obtain ⟨x, hx, hodd⟩ := h
    refine Finset.prod_eq_zero hx ?_
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow]
    norm_num

theorem forall_even_iff_bdry_eq {Λ A : Finset V} {F : Finset (Sym2 V)} (hA : A ⊆ Λ)
    (hF : F ⊆ edges Λ) :
    (∀ x ∈ Λ, Even (deg F x + if x ∈ A then 1 else 0)) ↔ bdry F = A := by
  constructor
  · intro h
    ext x
    rw [mem_bdry]
    by_cases hx : x ∈ Λ
    · have hx' := h x hx
      by_cases hxA : x ∈ A
      · simp only [hxA, ite_true, Nat.even_add_one, Nat.not_even_iff_odd] at hx'
        exact iff_of_true hx' hxA
      · simp only [hxA, ite_false, add_zero] at hx'
        exact iff_of_false (Nat.not_odd_iff_even.mpr hx') hxA
    · rw [deg_eq_zero hF hx]
      exact iff_of_false Nat.not_odd_zero fun hxA => hx (hA hxA)
  · rintro rfl x _
    by_cases hxA : x ∈ bdry F
    · simp only [hxA, ite_true, Nat.even_add_one, Nat.not_even_iff_odd]
      exact mem_bdry.mp hxA
    · simp only [hxA, ite_false, add_zero, ← Nat.not_odd_iff_even]
      exact fun h => hxA (mem_bdry.mpr h)

/-- The sum over spin configurations of `σ_A ∏_{e ∈ F} σ_x σ_y` is `2 ^ #Λ`
when `A` is the set of odd sites of `F`, and zero otherwise. -/
theorem sum_spin_mul_bond {Λ A : Finset V} {F : Finset (Sym2 V)} (hA : A ⊆ Λ)
    (hF : F ⊆ edges Λ) :
    ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * ∏ e ∈ F, bond S e =
      if bdry F = A then 2 ^ #Λ else 0 := by
  have h : ∀ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * ∏ e ∈ F, bond S e =
      ∏ x ∈ Λ, spin S x ^ (deg F x + if x ∈ A then 1 else 0) := by
    intro S _
    rw [prod_spin_eq S hA, prod_bond S hF, mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
  rw [Finset.sum_congr rfl h, sum_prod_spin_pow, prod_neg_one_pow_add_one]
  simp only [forall_even_iff_bdry_eq hA hF]

/-! ### The expansion in edge parities -/

/-- The weight `∏_{e ∈ F} sinh K_e ∏_{e ∈ E \ F} cosh K_e` of the set `F` of
edges of odd multiplicity. -/
def htWeight (K : Sym2 V → ℝ) (E F : Finset (Sym2 V)) : ℝ :=
  (∏ e ∈ F, Real.sinh (K e)) * ∏ e ∈ E \ F, Real.cosh (K e)

/-- The sum of `htWeight` over the edge sets on `Λ` whose odd sites are `A`. -/
def htSum (K : Sym2 V → ℝ) (Λ A : Finset V) : ℝ :=
  ∑ F ∈ (edges Λ).powerset with bdry F = A, htWeight K (edges Λ) F

theorem exp_mul_bond (k : ℝ) (S : Finset V) (e : Sym2 V) :
    Real.exp (k * bond S e) = bond S e * Real.sinh k + Real.cosh k := by
  rcases bond_eq_one_or S e with h | h
  · rw [h, mul_one, one_mul, add_comm, Real.cosh_add_sinh]
  · rw [h, mul_neg_one, neg_one_mul, add_comm, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Equation (5) of the manuscript after summing each multiplicity at fixed
parity: `∑_σ σ_A exp (∑_e K_e σ_x σ_y) = 2 ^ #Λ ∑_{∂F = A} ∏_F sinh K_e ∏_{F^c} cosh K_e`. -/
theorem spinSum_eq_htSum (K : Sym2 V → ℝ) {Λ A : Finset V} (hA : A ⊆ Λ) :
    spinSum K Λ A = 2 ^ #Λ * htSum K Λ A := by
  have hexp : ∀ S, Real.exp (energy K Λ S) = ∑ F ∈ (edges Λ).powerset,
      (∏ e ∈ F, bond S e * Real.sinh (K e)) * ∏ e ∈ edges Λ \ F, Real.cosh (K e) := by
    intro S
    rw [energy, Real.exp_sum, ← Finset.prod_add]
    exact Finset.prod_congr rfl fun e _ => exp_mul_bond _ _ _
  have hterm : ∀ S F, (∏ x ∈ A, spin S x) *
      ((∏ e ∈ F, bond S e * Real.sinh (K e)) * ∏ e ∈ edges Λ \ F, Real.cosh (K e)) =
      ((∏ x ∈ A, spin S x) * ∏ e ∈ F, bond S e) * htWeight K (edges Λ) F := by
    intro S F
    rw [Finset.prod_mul_distrib, htWeight]
    ring
  unfold spinSum htSum
  simp_rw [hexp, Finset.mul_sum, hterm]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [← Finset.sum_mul, sum_spin_mul_bond hA (mem_powerset.mp hF)]
  split_ifs <;> ring

theorem htWeight_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (E F : Finset (Sym2 V)) :
    0 ≤ htWeight K E F :=
  mul_nonneg (Finset.prod_nonneg fun e _ => Real.sinh_nonneg_iff.mpr (hK e))
    (Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le)

theorem htSum_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A : Finset V) :
    0 ≤ htSum K Λ A :=
  Finset.sum_nonneg fun _ _ => htWeight_nonneg hK _ _

theorem htSum_empty_pos (K : Sym2 V → ℝ) (Λ : Finset V) : 0 < htSum K Λ ∅ := by
  have h := spinSum_empty_pos K Λ
  rw [spinSum_eq_htSum K (empty_subset Λ)] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h

/-- The Gibbs expectation of a product of spins as a ratio of sums over edge
sets with prescribed odd sites. -/
theorem corr_eq_htSum (K : Sym2 V → ℝ) {Λ A : Finset V} (hA : A ⊆ Λ) :
    corr K Λ A = htSum K Λ A / htSum K Λ ∅ := by
  have h2 : (2 : ℝ) ^ #Λ ≠ 0 := by positivity
  simp only [corr, hA, ite_true]
  rw [spinSum_eq_htSum K hA, spinSum_eq_htSum K (empty_subset Λ), mul_div_mul_left _ _ h2]

/-- **Griffiths' first inequality** at zero field: with nonnegative couplings
every product of spins has a nonnegative expectation. -/
theorem corr_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A : Finset V) : 0 ≤ corr K Λ A := by
  by_cases hA : A ⊆ Λ
  · rw [corr_eq_htSum K hA]
    exact div_nonneg (htSum_nonneg hK Λ A) (htSum_empty_pos K Λ).le
  · simp [corr, hA]

theorem corr_le_one (K : Sym2 V → ℝ) (Λ A : Finset V) : corr K Λ A ≤ 1 :=
  (le_abs_self _).trans (abs_corr_le_one K Λ A)

end HigherVoa.Ising
