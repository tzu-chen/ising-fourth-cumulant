module

public import HigherVoa.Ising.PairMeasure
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Sequences

/-!
# Vague compactness of positive functionals with bounded masses

This file proves the compactness step of Lemma 5.1 for positive functionals on
compactly supported continuous functions on `ℝ³`.

A sequence `I n` of functionals on the continuous functions of compact
support on `ℝ³` that are additive, homogeneous and positive, and bounded on
each cube by a constant times the supremum of the function
(`IsVagueBounded`), has a subsequence that converges on every continuous
function of compact support, and the limit is the integral against a regular
measure.

The subsequence is extracted on a countable family of tests by Tychonoff's
theorem. The family is a countable dense set of `C(ℝ³, ℝ)` for the topology
of uniform convergence on compact sets, cut off by the functions `tent`; the
bound on the masses carries the convergence to every test. The limit is a
positive linear functional, and the Riesz–Markov–Kakutani theorem of Mathlib
gives the measure.

## Main statements

* `exists_subseq_forall_tendsto`: a countable family of bounded real
  sequences has a common convergent subsequence.
* `exists_countable_dense_continuousMap`: a countable set of continuous
  functions that approximates every continuous function uniformly on every
  compact set.
* `IsVagueBounded.exists_subseq_tendsto`: the subsequence.
* `IsVagueBounded.exists_measure_tendsto`: **vague compactness**, with the
  limiting measure.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology CompactlySupported

namespace HigherVoa.Ising

/-- A countable family of bounded real sequences has a common convergent
subsequence. -/
theorem exists_subseq_forall_tendsto {ι : Type*} [Countable ι] (u : ℕ → ι → ℝ) (B : ι → ℝ)
    (hB : ∀ n i, |u n i| ≤ B i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ l : ι → ℝ, ∀ i, Tendsto (fun n => u (φ n) i) atTop (𝓝 (l i)) := by
  have hc : IsCompact (Set.pi Set.univ fun i => Set.Icc (-B i) (B i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  obtain ⟨l, -, φ, hφ, hl⟩ := hc.tendsto_subseq (x := u) fun n i _ => abs_le.mp (hB n i)
  exact ⟨φ, hφ, l, fun i => tendsto_pi_nhds.mp hl i⟩

/-- A countable set of continuous functions on `ℝ³` that approximates every
continuous function uniformly on every compact set. -/
theorem exists_countable_dense_continuousMap :
    ∃ s : Set C(Space, ℝ), s.Countable ∧ ∀ (f : C(Space, ℝ)) (K : Set Space), IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∃ g ∈ s, ∀ x ∈ K, |g x - f x| < ε := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense C(Space, ℝ)
  refine ⟨s, hsc, fun f K hK ε hε => ?_⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hU : IsOpen ((fun F : C(Space, ℝ) => F.restrict K) ⁻¹' Metric.ball (f.restrict K) ε) :=
    Metric.isOpen_ball.preimage (ContinuousMap.continuous_restrict K)
  obtain ⟨g, hgs, hgU⟩ := hsd.exists_mem_open hU ⟨f, Metric.mem_ball_self hε⟩
  refine ⟨g, hgs, fun x hx => ?_⟩
  have h1 : dist (g.restrict K ⟨x, hx⟩) (f.restrict K ⟨x, hx⟩) ≤
      dist (g.restrict K) (f.restrict K) := ContinuousMap.dist_apply_le_dist _
  have h2 : dist (g.restrict K) (f.restrict K) < ε := hgU
  have h3 : dist (g x) (f x) < ε := lt_of_le_of_lt h1 h2
  rwa [Real.dist_eq] at h3

/-- A sequence of functionals on the continuous functions of compact support
on `ℝ³`: additive, homogeneous, positive, and bounded on each cube by a
constant times the supremum of the function. For the measures `μ_R` of the
manuscript the last property is the bound on the masses of cubes. -/
structure IsVagueBounded (I : ℕ → (Space → ℝ) → ℝ) : Prop where
  /-- Additivity. -/
  add : ∀ n (f g : Space → ℝ), Continuous f → HasCompactSupport f → Continuous g →
    HasCompactSupport g → I n (fun x => f x + g x) = I n f + I n g
  /-- Homogeneity. -/
  smul : ∀ n (c : ℝ) (f : Space → ℝ), Continuous f → HasCompactSupport f →
    I n (fun x => c * f x) = c * I n f
  /-- Positivity. -/
  nonneg : ∀ n (f : Space → ℝ), Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) → 0 ≤ I n f
  /-- Bounded masses on cubes. -/
  bound : ∀ L : ℕ, ∃ C : ℝ, ∀ n (f : Space → ℝ) (M : ℝ), Continuous f → SuppIn L f →
    (∀ x, |f x| ≤ M) → |I n f| ≤ C * M

theorem IsVagueBounded.sub {I : ℕ → (Space → ℝ) → ℝ} (hI : IsVagueBounded I) (n : ℕ)
    {f g : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : I n (fun x => f x - g x) = I n f - I n g := by
  have h := hI.add n (fun x => f x - g x) g (hf.sub hg) (hfc.sub hgc) hg hgc
  have e : (fun x => f x - g x + g x) = f := funext fun x => sub_add_cancel _ _
  rw [e] at h
  linarith

/-- A product with a tent function vanishes outside a cube. -/
theorem suppIn_tent_mul (L : ℕ) (g : Space → ℝ) :
    SuppIn (2 * (L + 1) : ℕ) fun x => tent ((L : ℝ) + 1) x * g x := by
  have hρ : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  intro x hx k
  have h1 : tent ((L : ℝ) + 1) x ≠ 0 := fun h0 => hx (by
    show tent ((L : ℝ) + 1) x * g x = 0
    rw [h0, zero_mul])
  have h2 := suppIn_tent hρ x h1 k
  push_cast
  exact h2

/-- **The subsequence.** A sequence of positive functionals with bounded
masses has a subsequence that converges on every continuous function of
compact support. -/
theorem IsVagueBounded.exists_subseq_tendsto {I : ℕ → (Space → ℝ) → ℝ} (hI : IsVagueBounded I) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ f : Space → ℝ, Continuous f → HasCompactSupport f →
      ∃ l : ℝ, Tendsto (fun n => I (φ n) f) atTop (𝓝 l) := by
  obtain ⟨s, hsc, hs⟩ := exists_countable_dense_continuousMap
  have : Countable s := hsc.to_subtype
  choose C hC using hI.bound
  -- the countable family of tests
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ × s → Space → ℝ,
      ψ = fun i x => tent ((i.1 : ℝ) + 1) x * (i.2 : C(Space, ℝ)) x := ⟨_, rfl⟩
  have hψc : ∀ i, Continuous (ψ i) := fun i => by
    rw [hψ]
    exact (continuous_tent _).mul (i.2 : C(Space, ℝ)).continuous
  have hψs : ∀ i : ℕ × s, SuppIn (2 * (i.1 + 1) : ℕ) (ψ i) := fun i => by
    rw [hψ]
    exact suppIn_tent_mul i.1 _
  have hbd : ∀ i : ℕ × s, ∃ M : ℝ, ∀ x, |ψ i x| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (hψs i).hasCompactSupport.exists_bound_of_continuous (hψc i)
    exact ⟨M, fun x => by
      have := hM x
      rwa [Real.norm_eq_abs] at this⟩
  choose M hM using hbd
  obtain ⟨φ, hφ, l, hl⟩ := exists_subseq_forall_tendsto (fun n i => I n (ψ i))
    (fun i => C (2 * (i.1 + 1)) * M i)
    (fun n i => hC _ n (ψ i) (M i) (hψc i) (hψs i) (hM i))
  refine ⟨φ, hφ, fun f hf hfc => ?_⟩
  obtain ⟨L, hL⟩ := exists_suppIn hfc
  have hρ : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
  -- a test of the family close to `f` on the cube of radius `2 (L + 1)`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |C (2 * (L + 1))| + 1 := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (4 * c) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  obtain ⟨g, hgs, hg⟩ := hs ⟨f, hf⟩ (Metric.closedBall (0 : Space) (2 * ((L : ℝ) + 1)))
    (isCompact_closedBall _ _) δ hδpos
  obtain ⟨i, hi⟩ : ∃ i : ℕ × s, i = (L, ⟨g, hgs⟩) := ⟨_, rfl⟩
  have hψi : ∀ x, ψ i x = tent ((L : ℝ) + 1) x * g x := fun x => by rw [hψ, hi]
  have hft : ∀ x, f x = tent ((L : ℝ) + 1) x * f x := fun x => by
    by_cases hx : f x = 0
    · rw [hx, mul_zero]
    · have h1 : ‖x‖ ≤ (L : ℝ) + 1 :=
        ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg L)).mpr fun k => by
          rw [Real.norm_eq_abs]
          exact hL x hx k).trans (by linarith)
      rw [tent_eq_one hρ h1, one_mul]
  have hsmall : ∀ x, |ψ i x - f x| ≤ δ := fun x => by
    have e : ψ i x - f x = tent ((L : ℝ) + 1) x * (g x - f x) := by
      rw [hψi, mul_sub, ← hft]
    rw [e]
    by_cases hx : ‖x‖ ≤ 2 * ((L : ℝ) + 1)
    · have h1 : |g x - f x| < δ := hg x (mem_closedBall_zero_iff.mpr hx)
      rw [abs_mul, abs_of_nonneg (tent_nonneg _ _)]
      calc tent ((L : ℝ) + 1) x * |g x - f x| ≤ 1 * |g x - f x| :=
            mul_le_mul_of_nonneg_right (tent_le_one _ _) (abs_nonneg _)
        _ ≤ δ := by linarith
    · rw [tent_eq_zero hρ (not_le.mp hx).le, zero_mul, abs_zero]
      exact hδpos.le
  have hdiffc : Continuous fun x => ψ i x - f x := (hψc i).sub hf
  have hdiffs : SuppIn (2 * (L + 1) : ℕ) fun x => ψ i x - f x := by
    have hi1 : i.1 = L := by rw [hi]
    have h1 : SuppIn (2 * (L + 1) : ℕ) (ψ i) := by
      have := hψs i
      rwa [hi1] at this
    refine h1.sub (hL.mono ?_)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hclose : ∀ n, |I n (ψ i) - I n f| ≤ c * δ := fun n => by
    have h1 := hC (2 * (L + 1)) n _ δ hdiffc hdiffs hsmall
    rw [hI.sub n (hψc i) (hψs i).hasCompactSupport hf hfc] at h1
    calc |I n (ψ i) - I n f| ≤ C (2 * (L + 1)) * δ := h1
      _ ≤ |C (2 * (L + 1))| * δ := mul_le_mul_of_nonneg_right (le_abs_self _) hδpos.le
      _ ≤ c * δ := by
          rw [hc]
          nlinarith
  have hcδ : c * δ = ε / 4 := by
    rw [hδ]
    field_simp
  -- the test of the family converges along the subsequence
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp (hl i).cauchySeq (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq] at h1 ⊢
  have h2 := hclose (φ n)
  have h3 := hclose (φ N)
  rw [hcδ] at h2 h3
  have h4 : I (φ n) f - I (φ N) f = -(I (φ n) (ψ i) - I (φ n) f) +
      (I (φ n) (ψ i) - I (φ N) (ψ i)) + (I (φ N) (ψ i) - I (φ N) f) := by ring
  rw [h4]
  calc |-(I (φ n) (ψ i) - I (φ n) f) + (I (φ n) (ψ i) - I (φ N) (ψ i)) +
        (I (φ N) (ψ i) - I (φ N) f)|
      ≤ |-(I (φ n) (ψ i) - I (φ n) f) + (I (φ n) (ψ i) - I (φ N) (ψ i))| +
        |I (φ N) (ψ i) - I (φ N) f| := abs_add_le _ _
    _ ≤ |-(I (φ n) (ψ i) - I (φ n) f)| + |I (φ n) (ψ i) - I (φ N) (ψ i)| +
        |I (φ N) (ψ i) - I (φ N) f| := by
        have := abs_add_le (-(I (φ n) (ψ i) - I (φ n) f)) (I (φ n) (ψ i) - I (φ N) (ψ i))
        linarith
    _ < ε := by
        rw [abs_neg]
        linarith

/-- **Vague compactness.** A sequence of positive functionals with bounded
masses has a subsequence that converges, on every continuous function of
compact support, to the integral against a regular measure. -/
theorem IsVagueBounded.exists_measure_tendsto {I : ℕ → (Space → ℝ) → ℝ}
    (hI : IsVagueBounded I) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure Space, ν.Regular ∧
      ∀ f : Space → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun n => I (φ n) f) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨φ, hφ, h⟩ := hI.exists_subseq_tendsto
  choose l hl using h
  -- the limit is a positive linear functional
  let Λ₀ : C_c(Space, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun F => l F F.continuous F.hasCompactSupport
      map_add' := fun F G => by
        have h1 := hl (F + G) (F + G).continuous (F + G).hasCompactSupport
        have h2 := (hl F F.continuous F.hasCompactSupport).add
          (hl G G.continuous G.hasCompactSupport)
        have e : ∀ n, I (φ n) (F + G) = I (φ n) F + I (φ n) G := fun n =>
          hI.add (φ n) F G F.continuous F.hasCompactSupport G.continuous G.hasCompactSupport
        exact tendsto_nhds_unique h1 (h2.congr fun n => (e n).symm)
      map_smul' := fun c F => by
        have h1 := hl (c • F) (c • F).continuous (c • F).hasCompactSupport
        have h2 := (hl F F.continuous F.hasCompactSupport).const_mul c
        have e : ∀ n, I (φ n) (c • F) = c * I (φ n) F := fun n =>
          hI.smul (φ n) c F F.continuous F.hasCompactSupport
        exact tendsto_nhds_unique h1 (h2.congr fun n => (e n).symm) }
  have hpos : ∀ F : C_c(Space, ℝ), 0 ≤ F → 0 ≤ Λ₀ F := fun F hF =>
    ge_of_tendsto' (hl F F.continuous F.hasCompactSupport) fun n =>
      hI.nonneg (φ n) F F.continuous F.hasCompactSupport fun x => hF x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : C_c(Space, ℝ) →ₚ[ℝ] ℝ, ∀ F, Λ F = Λ₀ F :=
    ⟨PositiveLinearMap.mk₀ Λ₀ hpos, fun _ => rfl⟩
  refine ⟨φ, hφ, RealRMK.rieszMeasure Λ, inferInstance, fun f hf hfc => ?_⟩
  have h1 := RealRMK.integral_rieszMeasure Λ ⟨⟨f, hf⟩, hfc⟩
  rw [hΛ] at h1
  have h2 : ∫ x, f x ∂RealRMK.rieszMeasure Λ = l f hf hfc := h1
  rw [h2]
  exact hl f hf hfc

end HigherVoa.Ising
