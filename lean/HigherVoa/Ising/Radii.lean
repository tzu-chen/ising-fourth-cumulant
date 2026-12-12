module

public import HigherVoa.Ising.Susceptibility
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The set of radii is unbounded

Section 5, choice of radii. This gives the unboundedness assertion
in `Ising.FourthCumulantStatement`.

Put `u_j = log₂ X_{2^j}`. The only property of the model used is
`u_j ≥ j`, which holds at a coupling of infinite susceptibility. If
`u_j - 13j/8` is unbounded, there are arbitrarily large records (19).
Otherwise a minimizer `j` of `u_j - 9j/8 + 5|j - n|/8` exists, satisfies
the two-sided lower estimate (20), and exceeds any given bound when `n` is
large.

## Main statements

* `Ising.exists_record_or_scale`: the statement about a real sequence.
* `Ising.radii_unbounded`: at a critical coupling the set of radii is
  unbounded.
* `Ising.fourthCumulantStatement_iff`: Theorem 1.2 is reduced to its second
  and third parts.
-/

@[expose] public section

noncomputable section

open Finset

namespace HigherVoa.Ising

/-- The choice of radii as a statement about a real sequence `u` with
`u j ≥ j`. Beyond every `n₀` there is an index `j` that is a record of
`u j - 13 j / 8`, or at which `u` loses at most `7/4` per step to the left
and gains at least `1/2` per step to the right. -/
theorem exists_record_or_scale (u : ℕ → ℝ) (hu : ∀ j : ℕ, (j : ℝ) ≤ u j) (n₀ : ℕ) :
    ∃ j, n₀ ≤ j ∧
      ((∀ i ≤ j, u i - 13 / 8 * (i : ℝ) ≤ u j - 13 / 8 * (j : ℝ)) ∨
        ((∀ i ≤ j, u j - 7 / 4 * ((j : ℝ) - (i : ℝ)) ≤ u i) ∧
          ∀ l : ℕ, u j + 1 / 2 * (l : ℝ) ≤ u (j + l))) := by
  classical
  by_cases hb : ∃ M : ℝ, ∀ j : ℕ, u j - 13 / 8 * (j : ℝ) ≤ M
  · -- bounded: a minimizer of `u j - 9 j / 8 + 5 |j - n| / 8` for a large `n`
    obtain ⟨M, hM⟩ := hb
    obtain ⟨n', hn'⟩ := exists_nat_gt (8 * M + 6 * (n₀ : ℝ))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 8 * M + 6 * (n₀ : ℝ) < (n : ℝ) := ⟨n', hn'⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ j : ℕ,
        Φ j = u j - 9 / 8 * (j : ℝ) + 5 / 8 * |(j : ℝ) - (n : ℝ)| := ⟨_, fun _ => rfl⟩
    have hΦn : Φ n = u n - 9 / 8 * (n : ℝ) := by rw [hΦ, sub_self, abs_zero, mul_zero, add_zero]
    obtain ⟨J', hJ'⟩ := exists_nat_gt (2 * (u n - 9 / 8 * (n : ℝ)) + 5 / 4 * (n : ℝ))
    -- beyond `max J' n` the function is larger than at `n`
    have hfar : ∀ i : ℕ, max J' n < i → Φ n < Φ i := by
      intro i hi
      have hi1 : (J' : ℝ) < (i : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_left _ _) hi)
      have hi2 : (n : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hi))
      rw [hΦn, hΦ i, abs_of_nonneg (sub_nonneg.mpr hi2)]
      linarith [hu i]
    obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.range (max J' n + 1)) Φ
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))⟩
    have hglob : ∀ i : ℕ, Φ j ≤ Φ i := by
      intro i
      by_cases hi : i ≤ max J' n
      · exact hjmin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      · exact (hjmin n (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)))).trans
          (hfar i (not_le.mp hi)).le
    have hn₀ : (n₀ : ℝ) ≤ (n : ℝ) := by
      have := hM 0
      have h0 := hu 0
      have hn₀' : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg n₀
      simp only [Nat.cast_zero, mul_zero, sub_zero] at this h0
      linarith
    refine ⟨j, ?_, Or.inr ⟨?_, ?_⟩⟩
    · -- the minimizer is beyond `n₀`
      by_contra hlt
      have hj : (j : ℝ) ≤ (n₀ : ℝ) := Nat.cast_le.mpr (le_of_lt (not_le.mp hlt))
      have h1 := hglob n
      rw [hΦn, hΦ j, abs_of_nonpos (by linarith), neg_sub] at h1
      linarith [hu j, hM n]
    · -- to the left
      intro i hi
      have hij : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hi
      have h1 : |(i : ℝ) - (n : ℝ)| - |(j : ℝ) - (n : ℝ)| ≤ (j : ℝ) - (i : ℝ) := by
        have h := abs_sub_abs_le_abs_sub ((i : ℝ) - (n : ℝ)) ((j : ℝ) - (n : ℝ))
        have h' : |(i : ℝ) - (n : ℝ) - ((j : ℝ) - (n : ℝ))| = (j : ℝ) - (i : ℝ) := by
          rw [show (i : ℝ) - (n : ℝ) - ((j : ℝ) - (n : ℝ)) = -((j : ℝ) - (i : ℝ)) by ring,
            abs_neg, abs_of_nonneg (sub_nonneg.mpr hij)]
        linarith
      have h2 := hglob i
      rw [hΦ j, hΦ i] at h2
      linarith
    · -- to the right
      intro l
      have hl : |(l : ℝ)| = (l : ℝ) := abs_of_nonneg (Nat.cast_nonneg l)
      have h1 : |(j : ℝ) + (l : ℝ) - (n : ℝ)| ≤ |(j : ℝ) - (n : ℝ)| + (l : ℝ) := by
        have h := abs_add_le ((j : ℝ) - (n : ℝ)) (l : ℝ)
        rw [hl] at h
        rwa [show (j : ℝ) + (l : ℝ) - (n : ℝ) = (j : ℝ) - (n : ℝ) + (l : ℝ) by ring]
      have h2 := hglob (j + l)
      rw [hΦ j, hΦ (j + l), Nat.cast_add] at h2
      linarith
  · -- unbounded: the first index above the values up to `n₀` is a record
    obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = ∑ i ∈ Finset.range (n₀ + 1), |u i - 13 / 8 * (i : ℝ)| :=
      ⟨_, rfl⟩
    have hsmall : ∀ i ≤ n₀, u i - 13 / 8 * (i : ℝ) ≤ M₀ := by
      intro i hi
      rw [hM₀]
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |u i - 13 / 8 * (i : ℝ)|)
          (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have hex : ∃ j : ℕ, M₀ < u j - 13 / 8 * (j : ℝ) := by
      by_contra hno
      exact hb ⟨M₀, fun j => not_lt.mp fun hj => hno ⟨j, hj⟩⟩
    refine ⟨Nat.find hex, ?_, Or.inl ?_⟩
    · by_contra hlt
      exact absurd (hsmall _ (le_of_lt (not_le.mp hlt))) (not_le.mpr (Nat.find_spec hex))
    · intro i hi
      rcases Nat.lt_or_eq_of_le hi with hlt | heq
      · exact (not_lt.mp (Nat.find_min hex hlt)).trans (Nat.find_spec hex).le
      · rw [heq]

/-- At a coupling of infinite susceptibility there are radii of the set `𝓡`
beyond every bound. -/
theorem exists_radius {β : ℝ} (hβ : 0 ≤ β) (hχ : chi β = ⊤) (n₀ : ℕ) :
    ∃ j, n₀ ≤ j ∧ IsRadius β j := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h2' : (1 : ℝ) < 2 := by norm_num
  have h2'' : (2 : ℝ) ≠ 1 := by norm_num
  have hpos : ∀ j : ℕ, 0 < X β (2 ^ j) := fun j => lt_of_lt_of_le one_pos (one_le_X hβ _)
  have hu : ∀ j : ℕ, (j : ℝ) ≤ Real.logb 2 (X β (2 ^ j)) := by
    intro j
    have h1 : (2 : ℝ) ^ (j : ℝ) ≤ X β (2 ^ j) := by
      have h := X_ge_of_chi_eq_top hβ hχ (2 ^ j)
      rw [Real.rpow_natCast]
      push_cast at h
      linarith
    calc (j : ℝ) = Real.logb 2 ((2 : ℝ) ^ (j : ℝ)) := (Real.logb_rpow h2 h2'').symm
      _ ≤ Real.logb 2 (X β (2 ^ j)) :=
          (Real.logb_le_logb h2' (Real.rpow_pos_of_pos h2 _) (hpos j)).mpr h1
  obtain ⟨j, hj, h⟩ := exists_record_or_scale (fun j => Real.logb 2 (X β (2 ^ j))) hu n₀
  refine ⟨j, hj, ?_⟩
  have hX : ∀ i : ℕ, X β (2 ^ i) = (2 : ℝ) ^ Real.logb 2 (X β (2 ^ i)) := fun i =>
    (Real.rpow_logb h2 h2'' (hpos i)).symm
  rcases h with hrec | ⟨hs1, hs2⟩
  · refine Or.inl fun i hi => ?_
    rw [hX i, hX j, ← Real.rpow_sub h2, ← Real.rpow_sub h2]
    exact (Real.rpow_le_rpow_left_iff h2').mpr (hrec i hi)
  · refine Or.inr ⟨fun i hi => ?_, fun l => ?_⟩
    · rw [hX i, hX j, ← Real.rpow_add h2]
      exact (Real.rpow_le_rpow_left_iff h2').mpr (by linarith [hs1 i hi])
    · rw [hX (j + l), hX j, ← Real.rpow_add h2]
      exact (Real.rpow_le_rpow_left_iff h2').mpr (by linarith [hs2 l])

/-- **The set of radii is unbounded** at a critical coupling: the first part
of Theorem 1.2 of the manuscript. No published input is used. -/
theorem radii_unbounded {β : ℝ} (h : IsCritical β) : ∀ n : ℕ, ∃ j, n ≤ j ∧ IsRadius β j :=
  fun n => exists_radius h.nonneg h.2.2 n

/-- Theorem 1.2 of the manuscript is reduced to its second and third
parts. -/
theorem fourthCumulantStatement_iff :
    FourthCumulantStatement ↔ ∀ β : ℝ, IsCritical β → PointwiseBound β ∧ IntegratedBound β :=
  ⟨fun h β hβ => (h β hβ).2, fun h β hβ => ⟨radii_unbounded hβ, h β hβ⟩⟩

end HigherVoa.Ising
