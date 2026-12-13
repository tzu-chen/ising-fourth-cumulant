module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Log-convex sequences

Elementary facts about a real sequence with `a_{n+1}² ≤ a_n a_{n+2}`, used for
the pair function along a coordinate axis in Section 5 of the manuscript ("the
secant through these two values of the logarithm gives a lower bound by
convexity"). No logarithm is taken: the statements are inequalities between
products.

## Main statements

* `Ising.pos_of_logConvex`: a log-convex sequence with `a_0, a_1 > 0` is
  positive.
* `Ising.logConvex_ratio_mono`: `a_{m+d} a_n ≤ a_m a_{n+d}` for `m ≤ n`: the
  ratio `a_{n+d} / a_n` is nondecreasing in `n`.
* `Ising.logConvex_extrapolate`: `a_{2d}^{k+1} ≤ a_{(k+2)d} a_d^k`.
* `Ising.logConvex_lower`: from `L ≤ a_{2d}` and `a_d ≤ U`,
  `L^{k+1} ≤ a_{(k+2)d} U^k`.
-/

@[expose] public section

namespace HigherVoa.Ising

/-- A log-convex sequence whose first two terms are positive is positive. -/
theorem pos_of_logConvex {a : ℕ → ℝ} (h0 : 0 < a 0) (h1 : 0 < a 1)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) : ∀ n, 0 < a n := by
  have h : ∀ n, 0 < a n ∧ 0 < a (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      by_contra hneg
      have h2 : a n * a (n + 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ih.1.le (not_lt.mp hneg)
      have h3 : 0 < a (n + 1) ^ 2 := pow_pos ih.2 2
      linarith [hc n]
  exact fun n => (h n).1

/-- One step: the ratio `a_{m+d} / a_m` does not decrease when `m` increases
by one. -/
theorem logConvex_shift {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (d m : ℕ) :
    a (m + d) * a (m + 1) ≤ a m * a (m + 1 + d) := by
  induction d with
  | zero => exact le_refl _
  | succ d ih =>
    have h1 := hc (m + d)
    have e2 : m + 1 + (d + 1) = m + d + 2 := by omega
    have e3 : m + 1 + d = m + d + 1 := by omega
    rw [e3] at ih
    rw [e2]
    show a (m + d + 1) * a (m + 1) ≤ a m * a (m + d + 2)
    refine le_of_mul_le_mul_right ?_ (mul_pos (hpos (m + d)) (hpos (m + d + 1)))
    calc a (m + d + 1) * a (m + 1) * (a (m + d) * a (m + d + 1))
        = a (m + d) * a (m + 1) * a (m + d + 1) ^ 2 := by ring
      _ ≤ a m * a (m + d + 1) * (a (m + d) * a (m + d + 2)) :=
          mul_le_mul ih h1 (sq_nonneg _) (mul_nonneg (hpos m).le (hpos _).le)
      _ = a m * a (m + d + 2) * (a (m + d) * a (m + d + 1)) := by ring

/-- The ratio `a_{n+d} / a_n` of a positive log-convex sequence is
nondecreasing in `n`. -/
theorem logConvex_ratio_mono {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (d : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    a (m + d) * a n ≤ a m * a (n + d) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ n _ ih =>
    have h1 := logConvex_shift hpos hc d n
    refine le_of_mul_le_mul_right ?_ (mul_pos (hpos n) (hpos (n + d)))
    calc a (m + d) * a (n + 1) * (a n * a (n + d))
        = a (m + d) * a n * (a (n + d) * a (n + 1)) := by ring
      _ ≤ a m * a (n + d) * (a n * a (n + 1 + d)) :=
          mul_le_mul ih h1 (mul_nonneg (hpos _).le (hpos _).le)
            (mul_nonneg (hpos m).le (hpos _).le)
      _ = a m * a (n + 1 + d) * (a n * a (n + d)) := by ring

/-- Extrapolation along multiples of `d`: `a_{2d}^{k+1} ≤ a_{(k+2)d} a_d^k`.
In logarithms this is the secant bound through the values at `d` and
`2d`. -/
theorem logConvex_extrapolate {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (d k : ℕ) :
    a (2 * d) ^ (k + 1) ≤ a ((k + 2) * d) * a d ^ k := by
  induction k with
  | zero =>
    have e : (0 + 2) * d = 2 * d := by ring
    rw [e, pow_zero, mul_one, zero_add, pow_one]
  | succ k ih =>
    have hle : d ≤ (k + 2) * d := Nat.le_mul_of_pos_left d (by omega)
    have h1 := logConvex_ratio_mono hpos hc d hle
    have e1 : d + d = 2 * d := by ring
    have e2 : (k + 2) * d + d = (k + 1 + 2) * d := by ring
    rw [e1, e2] at h1
    calc a (2 * d) ^ (k + 1 + 1) = a (2 * d) * a (2 * d) ^ (k + 1) := pow_succ' _ _
      _ ≤ a (2 * d) * (a ((k + 2) * d) * a d ^ k) :=
          mul_le_mul_of_nonneg_left ih (hpos _).le
      _ = a (2 * d) * a ((k + 2) * d) * a d ^ k := by ring
      _ ≤ a d * a ((k + 1 + 2) * d) * a d ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (hpos d).le k)
      _ = a ((k + 1 + 2) * d) * a d ^ (k + 1) := by ring

/-- The lower bound used for the floor: if `L ≤ a_{2d}` and `a_d ≤ U`, then
`L^{k+1} ≤ a_{(k+2)d} U^k`. -/
theorem logConvex_lower {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (hc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (d k : ℕ) {L U : ℝ} (hL0 : 0 ≤ L)
    (hL : L ≤ a (2 * d)) (hU : a d ≤ U) : L ^ (k + 1) ≤ a ((k + 2) * d) * U ^ k :=
  calc L ^ (k + 1) ≤ a (2 * d) ^ (k + 1) := pow_le_pow_left₀ hL0 hL _
    _ ≤ a ((k + 2) * d) * a d ^ k := logConvex_extrapolate hpos hc d k
    _ ≤ a ((k + 2) * d) * U ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos d).le hU k) (hpos _).le

end HigherVoa.Ising
