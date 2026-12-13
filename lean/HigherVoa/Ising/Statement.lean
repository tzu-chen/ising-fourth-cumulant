module

public import HigherVoa.Ising.FreeState
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The statement of the fourth-cumulant theorem

This file defines `Ising.FourthCumulantStatement` for Theorem 1.2. The
proofs here concern basic properties of the quantities in the statement.
`Conclusion.lean` derives both estimates from the three two-point inputs.

The model is the nearest-neighbour ferromagnet on `ℤ³` at zero field in the
free state. The coupling `β` is critical when the susceptibility is finite
below `β` and infinite at `β`. The manuscript fixes `β = β_c` and cites the
identification of the free state with the unique critical Gibbs state. The
statement here concerns the free state, so that identification is not part
of it.

## Main definitions

* `Ising.G β x y`, `Ising.J β x y z w`: the pair function and `J = -U₄/2`.
* `Ising.X β s`: the sum of the pair function from the origin over the cube
  of radius `s`.
* `Ising.IsCritical β`.
* `Ising.IsRadius β j`: the radius `2^j` satisfies (19) or (20).
* `Ising.PointwiseBound β`, `Ising.IntegratedBound β`: the second and third
  parts of Theorem 1.2.
* `Ising.FourthCumulantStatement`: Theorem 1.2.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff ContDiff

namespace HigherVoa.Ising

/-- The sites of the cubic lattice. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The `ℓ¹` distance between two sites. -/
def dist1 (x y : Site) : ℤ := ∑ i, |x i - y i|

theorem dist1_comm (x y : Site) : dist1 x y = dist1 y x :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- The nearest-neighbour coupling of strength `β`: it is `β` on the pairs
of sites at `ℓ¹` distance one and zero on the other pairs. -/
def nnCoupling (β : ℝ) : Sym2 Site → ℝ :=
  Sym2.lift ⟨fun x y => if dist1 x y = 1 then β else 0, fun x y => by
    simp only [dist1_comm x y]⟩

@[simp] theorem nnCoupling_mk (β : ℝ) (x y : Site) :
    nnCoupling β s(x, y) = if dist1 x y = 1 then β else 0 := rfl

theorem nnCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (e : Sym2 Site) : 0 ≤ nnCoupling β e := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [nnCoupling_mk]
    split_ifs
    exacts [hβ, le_rfl]

/-- The pair function of the free state at coupling `β`. -/
def G (β : ℝ) (x y : Site) : ℝ := pairInf (nnCoupling β) x y

/-- `J = -U₄/2` in the free state at coupling `β`, for four sites. This is
(1) of the manuscript. -/
def J (β : ℝ) (x y z w : Site) : ℝ := J4Inf (nnCoupling β) x y z w

/-- The cube `Λ_s` of the sites of maximum norm at most `s`. -/
def box (s : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(s : ℤ)) s

/-- `X_s`: the sum of the pair function from the origin over the cube of
radius `s`. -/
def X (β : ℝ) (s : ℕ) : ℝ := ∑ x ∈ box s, G β 0 x

/-- The susceptibility `χ = ∑_x G(0,x)`, with values in `[0, ∞]`. -/
def chi (β : ℝ) : ENNReal := ∑' x : Site, ENNReal.ofReal (G β 0 x)

/-- The coupling `β` is critical: the susceptibility is finite below `β` and
infinite at `β`. -/
def IsCritical (β : ℝ) : Prop :=
  0 < β ∧ (∀ β', 0 ≤ β' → β' < β → chi β' < ⊤) ∧ chi β = ⊤

/-- The first condition on a radius `R = 2^j`, (19) of the manuscript:
`X_{2^i} / 2^{13i/8} ≤ X_R / R^{13/8}` for `0 ≤ i ≤ j`. -/
def IsRecord (β : ℝ) (j : ℕ) : Prop :=
  ∀ i ≤ j, X β (2 ^ i) / (2 : ℝ) ^ ((13 / 8 : ℝ) * (i : ℝ)) ≤
    X β (2 ^ j) / (2 : ℝ) ^ ((13 / 8 : ℝ) * (j : ℝ))

/-- The second condition on a radius `R = 2^j`, (20) of the manuscript:
`X_{sR} / X_R ≥ s^{7/4}` for dyadic `1/R ≤ s ≤ 1` and `X_{sR} / X_R ≥ s^{1/2}`
for dyadic `s ≥ 1`. -/
def IsScale (β : ℝ) (j : ℕ) : Prop :=
  (∀ i ≤ j, (2 : ℝ) ^ (-(7 / 4 : ℝ) * ((j : ℝ) - (i : ℝ))) * X β (2 ^ j) ≤ X β (2 ^ i)) ∧
    ∀ l : ℕ, (2 : ℝ) ^ ((1 / 2 : ℝ) * (l : ℝ)) * X β (2 ^ j) ≤ X β (2 ^ (j + l))

/-- The set `𝓡` of the manuscript: `2^j` is in it when `j` satisfies (19)
or (20). It is defined by the pair function alone. -/
def IsRadius (β : ℝ) (j : ℕ) : Prop := IsRecord β j ∨ IsScale β j

/-- The lattice test `f_R(x) = f(x/R)` of a function `f` on `ℝ³`. -/
def scaled (f : (Fin 3 → ℝ) → ℝ) (R : ℝ) (x : Site) : ℝ := f fun i => (x i : ℝ) / R

/-- `J(F₁,F₂,F₃,F₄)` for four spin sums `∑_x F_a(x) σ_x`. The sum is finite
when the coefficients have finite support. -/
def Jsum (β : ℝ) (F : Fin 4 → Site → ℝ) : ℝ :=
  ∑' x : Fin 4 → Site, (∏ a, F a (x a)) * J β (x 0) (x 1) (x 2) (x 3)

/-- `D_R = 2 J(F₁,F₂,F₃,F₄) / (N X)²` at `R = 2^j`, with `F_a = (f_a)_R`,
`N = R³` and `X = X_R`. This is (4) of the manuscript. -/
def D (β : ℝ) (f : Fin 4 → (Fin 3 → ℝ) → ℝ) (j : ℕ) : ℝ :=
  2 * Jsum β (fun a => scaled (f a) ((2 : ℝ) ^ j)) / (((2 : ℝ) ^ j) ^ 3 * X β (2 ^ j)) ^ 2

/-- The second part of Theorem 1.2 at the coupling `β`, (3) of the
manuscript: for every `κ > 0` there is `c > 0` such that at all large radii
`R = 2^j` of the set, `J(x₁,x₂,x₃,x₄) ≥ c (X_R / R³)²` for all four sites of
diameter at most `κ R` in the maximum norm. -/
def PointwiseBound (β : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ c : ℝ, 0 < c ∧ ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → IsRadius β j →
    ∀ x : Fin 4 → Site, (∀ a b i, |((x a i - x b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j) →
      c * (X β (2 ^ j) / ((2 : ℝ) ^ j) ^ 3) ^ 2 ≤ J β (x 0) (x 1) (x 2) (x 3)

/-- The third part of Theorem 1.2 at the coupling `β`, (4) of the
manuscript: for four nonzero, nonnegative smooth functions with pairwise
disjoint compact supports, `D_R` is bounded below by a positive constant at
all large radii of the set. -/
def IntegratedBound (β : ℝ) : Prop :=
  ∀ f : Fin 4 → (Fin 3 → ℝ) → ℝ,
    (∀ a, ContDiff ℝ ∞ (f a)) → (∀ a, HasCompactSupport (f a)) → (∀ a x, 0 ≤ f a x) →
    (∀ a, f a ≠ 0) → (∀ a b, a ≠ b → Disjoint (tsupport (f a)) (tsupport (f b))) →
    ∃ c : ℝ, 0 < c ∧ ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → IsRadius β j → c ≤ D β f j

/-- **Theorem 1.2 of the manuscript** (critical fourth cumulant), as a
proposition. At a critical coupling:

1. the set of radii is unbounded;
2. the pointwise bound `PointwiseBound` holds;
3. the bound `IntegratedBound` on `D_R` holds.

The first part is proved in `HigherVoa.Ising.Radii`. -/
def FourthCumulantStatement : Prop :=
  ∀ β : ℝ, IsCritical β →
    (∀ n : ℕ, ∃ j, n ≤ j ∧ IsRadius β j) ∧ PointwiseBound β ∧ IntegratedBound β

/-! ### The objects in the statement are well formed -/

theorem G_self (β : ℝ) (x : Site) : G β x x = 1 := pairInf_self _ x

theorem G_comm (β : ℝ) (x y : Site) : G β x y = G β y x := pairInf_comm _ x y

theorem G_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y : Site) : 0 ≤ G β x y :=
  pairInf_nonneg (nnCoupling_nonneg hβ) x y

theorem G_le_one (β : ℝ) (x y : Site) : G β x y ≤ 1 := pairInf_le_one _ x y

/-- The pair function of the free state increases with the coupling. -/
theorem G_mono {β β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (x y : Site) : G β x y ≤ G β' x y := by
  refine corrInf_mono_coupling (nnCoupling_nonneg hβ) (fun e => ?_) _
  induction e using Sym2.ind with
  | _ a b =>
    rw [nnCoupling_mk, nnCoupling_mk]
    split_ifs
    exacts [h, le_rfl]

/-- Lebowitz' inequality for the free state on `ℤ³`. -/
theorem J_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y z w : Site) : 0 ≤ J β x y z w :=
  J4Inf_nonneg (nnCoupling_nonneg hβ) x y z w

theorem J_le {β : ℝ} (hβ : 0 ≤ β) (x y z w : Site) : J β x y z w ≤ G β x y * G β z w :=
  J4Inf_le (nnCoupling_nonneg hβ) x y z w

theorem J_repeat {β : ℝ} (hβ : 0 ≤ β) (a z b : Site) : J β a z z b = G β a z * G β z b :=
  J4Inf_repeat (nnCoupling_nonneg hβ) a z b

theorem mem_box {s : ℕ} {x : Site} : x ∈ box s ↔ ∀ i, |x i| ≤ (s : ℤ) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem zero_mem_box (s : ℕ) : (0 : Site) ∈ box s := by
  rw [mem_box]
  intro i
  simp

/-- `X_s ≥ 1`: the term at the origin. -/
theorem one_le_X {β : ℝ} (hβ : 0 ≤ β) (s : ℕ) : 1 ≤ X β s := by
  have h := Finset.single_le_sum (f := fun x => G β 0 x) (fun x _ => G_nonneg hβ 0 x)
    (zero_mem_box s)
  rw [G_self] at h
  exact h

/-- `X_s` increases with `s`. -/
theorem X_mono {β : ℝ} (hβ : 0 ≤ β) {s t : ℕ} (h : s ≤ t) : X β s ≤ X β t := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => G_nonneg hβ 0 x
  rw [mem_box] at hx ⊢
  exact fun i => (hx i).trans (by exact_mod_cast h)

end HigherVoa.Ising
