module

public import HigherVoa.Ising.Susceptibility
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The published two-point inputs, as propositions

Section 5 of the manuscript takes three statements about the pair function from
Section 5 of Aizenman and Duminil-Copin, arXiv:1912.07973 (Propositions 5.1 and
5.3 and Theorem 5.6). This file states them as propositions about the pair
function `Ising.G` of this library. None of them is proved here. A theorem of
this library that uses one of them has it as a hypothesis, at the couplings
named there.

## Main definitions

* `Ising.axis n`: the site `n e₁`.
* `Ising.norm1`: the `ℓ¹` norm of a site. The maximum norm is `Ising.nrm`.
* `Ising.SpatialComparison β`: `G(‖x‖₁ e₁) ≤ G(x) ≤ G(‖x‖∞ e₁)`
  (Proposition 5.1, (5.3) of the source).
* `Ising.TransferMoments β`: for a finitely supported real test `b` on the
  transverse plane, `∑ b_x b_y G((n, x - y))` is the `n`-th moment of a
  finite measure on `[0, 1]` (Proposition 5.3, (5.16)–(5.17) of the source,
  in the variable `r = e^{-a}`; the source states it below the critical
  coupling).
* `Ising.SlidingBound β`: `X_t / X_s ≤ C (t/s)²` for `t ≥ s ≥ 1`
  (Theorem 5.6, (5.24) of the source).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory

namespace HigherVoa.Ising

/-- The site `n e₁` on the first coordinate axis. -/
def axis (n : ℕ) : Site := ![(n : ℤ), 0, 0]

@[simp] theorem axis_apply_zero (n : ℕ) : axis n 0 = n := rfl

@[simp] theorem axis_apply_one (n : ℕ) : axis n 1 = 0 := rfl

@[simp] theorem axis_apply_two (n : ℕ) : axis n 2 = 0 := rfl

theorem axis_zero : axis 0 = 0 := by
  funext i
  fin_cases i <;> rfl

/-- The `ℓ¹` norm of a site, as a natural number. -/
def norm1 (x : Site) : ℕ := ∑ i, (x i).natAbs

theorem norm1_axis (n : ℕ) : norm1 (axis n) = n := by
  simp [norm1, Fin.sum_univ_three]

theorem le_nrm (x : Site) (i : Fin 3) : (x i).natAbs ≤ nrm x := nrm_le.mp le_rfl i

theorem nrm_axis (n : ℕ) : nrm (axis n) = n := by
  refine le_antisymm (nrm_le.mpr fun i => ?_) ?_
  · fin_cases i <;> simp
  · simpa using le_nrm (axis n) 0

/-- **Spatial comparison** (input from arXiv:1912.07973, Proposition 5.1,
(5.3)): the pair function at `x` lies between its values on the axis at the
`ℓ¹` norm and at the maximum norm of `x`. -/
def SpatialComparison (β : ℝ) : Prop :=
  ∀ x : Site, G β 0 (axis (norm1 x)) ≤ G β 0 x ∧ G β 0 x ≤ G β 0 (axis (nrm x))

/-- **Positive transfer moments** (input from arXiv:1912.07973,
Proposition 5.3, (5.16)–(5.17), in the variable `r = e^{-a}`): for every
real test `b` on a finite set `S` of the transverse plane there is a finite
measure on `[0, 1]` whose `n`-th moment is `∑ b_x b_y G(0, (n, x - y))`, for
every `n ≥ 0`. -/
def TransferMoments (β : ℝ) : Prop :=
  ∀ (S : Finset (Fin 2 → ℤ)) (b : (Fin 2 → ℤ) → ℝ), ∃ μ : Measure ℝ,
    IsFiniteMeasure μ ∧ μ (Set.Icc 0 1)ᶜ = 0 ∧
      ∀ n : ℕ, ∑ x ∈ S, ∑ y ∈ S, b x * b y * G β 0 ![(n : ℤ), (x - y) 0, (x - y) 1] =
        ∫ r, r ^ n ∂μ

/-- **Sliding-scale bound** (input from arXiv:1912.07973, Theorem 5.6,
(5.24)): `X_t / X_s ≤ C (t / s)²` for `t ≥ s ≥ 1`, with a constant that may
depend on the coupling. -/
def SlidingBound (β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ C * X β s * (t : ℝ) ^ 2

end HigherVoa.Ising
