module

public import HigherVoa.Ising.Meeting
public import HigherVoa.Ising.Monotone
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The free state

Sections 1.1 and 2.1. Each spin product has a limit over the finite
regions, equal to the supremum over those regions.

The set of sites `V` can be infinite. The couplings `K` are nonnegative
and otherwise arbitrary: translation invariance is not used here.

## Main statements

* `Ising.corrInf`: the expectation of a spin product in the free state.
* `Ising.tendsto_corr`: convergence along the finite regions.
* `Ising.corrInf_mul_le`: Griffiths' second inequality in the free state.
* `Ising.J4Inf_nonneg`: Lebowitz' inequality in the free state.
* `Ising.J4Inf_repeat`: `J(a,z,z,b) = G(a,z) G(z,b)` in the free state.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-- The expectation of `∏_{x ∈ A} σ_x` in the free state: the supremum over
the finite regions of the expectations at zero field. -/
def corrInf (K : Sym2 V → ℝ) (A : Finset V) : ℝ := ⨆ Λ : Finset V, corr K Λ A

theorem bddAbove_range_corr (K : Sym2 V → ℝ) (A : Finset V) :
    BddAbove (Set.range fun Λ : Finset V => corr K Λ A) :=
  ⟨1, by rintro _ ⟨Λ, rfl⟩; exact corr_le_one K Λ A⟩

theorem corr_le_corrInf (K : Sym2 V → ℝ) (Λ A : Finset V) : corr K Λ A ≤ corrInf K A :=
  le_ciSup (bddAbove_range_corr K A) Λ

theorem corrInf_le_one (K : Sym2 V → ℝ) (A : Finset V) : corrInf K A ≤ 1 :=
  ciSup_le fun Λ => corr_le_one K Λ A

theorem corrInf_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (A : Finset V) : 0 ≤ corrInf K A :=
  (corr_nonneg hK ∅ A).trans (corr_le_corrInf K ∅ A)

/-- Every spin product converges along the finite regions to its value in
the free state. -/
theorem tendsto_corr {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (A : Finset V) :
    Tendsto (fun Λ : Finset V => corr K Λ A) atTop (𝓝 (corrInf K A)) :=
  tendsto_atTop_ciSup (fun _ _ h => corr_mono_region hK h A) (bddAbove_range_corr K A)

theorem corrInf_empty (K : Sym2 V → ℝ) : corrInf K (∅ : Finset V) = 1 := by
  unfold corrInf
  simp only [corr_empty]
  exact ciSup_const

/-- **Griffiths' second inequality** in the free state. -/
theorem corrInf_mul_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (A B : Finset V) :
    corrInf K A * corrInf K B ≤ corrInf K (A ∆ B) :=
  le_of_tendsto_of_tendsto' ((tendsto_corr hK A).mul (tendsto_corr hK B))
    (tendsto_corr hK (A ∆ B)) fun Λ => corr_mul_le hK Λ A B

/-- Spin products in the free state increase with the couplings. -/
theorem corrInf_mono_coupling {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKK' : ∀ e, K e ≤ K' e) (A : Finset V) : corrInf K A ≤ corrInf K' A :=
  le_of_tendsto_of_tendsto' (tendsto_corr hK A)
    (tendsto_corr (fun e => (hK e).trans (hKK' e)) A) fun Λ => corr_mono_coupling hK hKK' Λ A

/-! ### The pair function and the fourth cumulant -/

/-- The pair function `G(x,y) = ⟨σ_x σ_y⟩` of the free state. -/
def pairInf (K : Sym2 V → ℝ) (x y : V) : ℝ := corrInf K ({x} ∆ {y})

/-- The four-point function of the free state. -/
def fourInf (K : Sym2 V → ℝ) (x y z w : V) : ℝ := corrInf K ({x} ∆ {y} ∆ {z} ∆ {w})

/-- `J = -U₄/2` in the free state, for four sites. -/
def J4Inf (K : Sym2 V → ℝ) (x y z w : V) : ℝ :=
  (pairInf K x y * pairInf K z w + pairInf K x z * pairInf K y w +
    pairInf K x w * pairInf K y z - fourInf K x y z w) / 2

theorem tendsto_pair {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (x y : V) :
    Tendsto (fun Λ : Finset V => pair K Λ x y) atTop (𝓝 (pairInf K x y)) := by
  refine (tendsto_corr hK ({x} ∆ {y})).congr' ?_
  filter_upwards [eventually_ge_atTop ({x, y} : Finset V)] with Λ hΛ
  exact (pair_of_mem K (hΛ (mem_insert_self x {y}))
    (hΛ (mem_insert_of_mem (mem_singleton_self y)))).symm

theorem tendsto_four {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (x y z w : V) :
    Tendsto (fun Λ : Finset V => four K Λ x y z w) atTop (𝓝 (fourInf K x y z w)) := by
  refine (tendsto_corr hK ({x} ∆ {y} ∆ {z} ∆ {w})).congr' ?_
  filter_upwards [eventually_ge_atTop ({x, y, z, w} : Finset V)] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  have hz : z ∈ Λ := hΛ (by simp)
  have hw : w ∈ Λ := hΛ (by simp)
  simp [four, hx, hy, hz, hw]

theorem tendsto_J4 {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (x y z w : V) :
    Tendsto (fun Λ : Finset V => J4 K Λ x y z w) atTop (𝓝 (J4Inf K x y z w)) :=
  (((((tendsto_pair hK x y).mul (tendsto_pair hK z w)).add
    ((tendsto_pair hK x z).mul (tendsto_pair hK y w))).add
    ((tendsto_pair hK x w).mul (tendsto_pair hK y z))).sub (tendsto_four hK x y z w)).div_const 2

theorem pairInf_self (K : Sym2 V → ℝ) (x : V) : pairInf K x x = 1 := by
  rw [pairInf, symmDiff_self, Finset.bot_eq_empty, corrInf_empty]

theorem pairInf_comm (K : Sym2 V → ℝ) (x y : V) : pairInf K x y = pairInf K y x := by
  rw [pairInf, pairInf, symmDiff_comm]

theorem pairInf_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (x y : V) : 0 ≤ pairInf K x y :=
  corrInf_nonneg hK _

theorem pairInf_le_one (K : Sym2 V → ℝ) (x y : V) : pairInf K x y ≤ 1 :=
  corrInf_le_one K _

/-- **Lebowitz' inequality** in the free state: `U₄ ≤ 0` for site
arguments. -/
theorem J4Inf_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (x y z w : V) : 0 ≤ J4Inf K x y z w :=
  ge_of_tendsto' (tendsto_J4 hK x y z w) fun Λ => J4_nonneg hK Λ x y z w

theorem J4Inf_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (x y z w : V) :
    J4Inf K x y z w ≤ pairInf K x y * pairInf K z w :=
  le_of_tendsto_of_tendsto' (tendsto_J4 hK x y z w)
    ((tendsto_pair hK x y).mul (tendsto_pair hK z w)) fun Λ => J4_le hK Λ x y z w

/-- `J(a,z,z,b) = G(a,z) G(z,b)` in the free state. -/
theorem J4Inf_repeat {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (a z b : V) :
    J4Inf K a z z b = pairInf K a z * pairInf K z b :=
  tendsto_nhds_unique (tendsto_J4 hK a z z b)
    (((tendsto_pair hK a z).mul (tendsto_pair hK z b)).congr fun Λ => (J4_repeat K Λ a z b).symm)

end HigherVoa.Ising
