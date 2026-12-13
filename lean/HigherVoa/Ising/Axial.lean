module

public import HigherVoa.Ising.Record
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The pair function along an axis, from the transfer moments

Section 5 uses two consequences of the transfer moments.

* "For `b` supported at one site, monotonicity follows from `0 ≤ r ≤ 1` and
  log convexity follows by Cauchy–Schwarz."
* "The estimates stated below criticality pass to the critical free state by
  monotone convergence on each finite set of sites. Indeed the free limit is
  a supremum of finite-volume ferromagnetic moments, each left continuous in
  the coupling."

Only the test at one site is treated here, so no limit of measures is
taken: the two inequalities are closed conditions on finitely many values of
the pair function, and they pass to the limit of the pair function from
below in the coupling.

## Main statements

* `Ising.moment_step`: the moments of a finite measure on `[0, 1]` are
  nonincreasing and log convex.
* `Ising.tendsto_G_left`: the pair function of the free state is left
  continuous in the coupling.
* `Ising.AxialRegular.of_below`: regularity of the pair function along an
  axis at a coupling, from the transfer moments at the smaller couplings.
* `Ising.pointwiseOn_record_of_inputs`: the record case of the pointwise
  bound (3) at a coupling `β > 0`, from the spatial comparison at `β` and
  the transfer moments below `β`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### Moments of a measure on the unit interval -/

/-- The moments `m_n = ∫ r^n dμ` of a finite measure on `[0, 1]` satisfy
`m_{n+1} ≤ m_n` and `m_{n+1}² ≤ m_n m_{n+2}`. -/
theorem moment_step {μ : Measure ℝ} [IsFiniteMeasure μ] (h01 : μ (Set.Icc 0 1)ᶜ = 0) (n : ℕ) :
    ∫ r, r ^ (n + 1) ∂μ ≤ ∫ r, r ^ n ∂μ ∧
      (∫ r, r ^ (n + 1) ∂μ) ^ 2 ≤ (∫ r, r ^ n ∂μ) * ∫ r, r ^ (n + 2) ∂μ := by
  have hae : ∀ᵐ r ∂μ, r ∈ Set.Icc (0 : ℝ) 1 := mem_ae_iff.mpr h01
  have hint : ∀ k : ℕ, Integrable (fun r : ℝ => r ^ k) μ := fun k =>
    Integrable.of_bound (continuous_pow k).aestronglyMeasurable 1 (hae.mono fun r hr => by
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hr.1]
      exact pow_le_one₀ hr.1 hr.2)
  constructor
  · exact integral_mono_ae (hint _) (hint _) (hae.mono fun r hr =>
      pow_le_pow_of_le_one hr.1 hr.2 (Nat.le_succ n))
  · have hq : ∀ t : ℝ, 0 ≤ (∫ r, r ^ (n + 2) ∂μ) * (t * t) + 2 * (∫ r, r ^ (n + 1) ∂μ) * t +
        ∫ r, r ^ n ∂μ := by
      intro t
      have h0 : 0 ≤ ∫ r, r ^ n * (r * t + 1) ^ 2 ∂μ :=
        integral_nonneg_of_ae (hae.mono fun r hr => mul_nonneg (pow_nonneg hr.1 n) (sq_nonneg _))
      have e : (fun r : ℝ => r ^ n * (r * t + 1) ^ 2) =
          fun r => t * t * r ^ (n + 2) + 2 * t * r ^ (n + 1) + r ^ n := by
        funext r
        ring
      have hf2 : Integrable (fun r : ℝ => t * t * r ^ (n + 2)) μ := (hint _).const_mul _
      have hf3 : Integrable (fun r : ℝ => 2 * t * r ^ (n + 1)) μ := (hint _).const_mul _
      have hf1 : Integrable (fun r : ℝ => t * t * r ^ (n + 2) + 2 * t * r ^ (n + 1)) μ :=
        hf2.add hf3
      rw [e, integral_add hf1 (hint n), integral_add hf2 hf3, integral_const_mul,
        integral_const_mul] at h0
      linarith
    have hd := discrim_le_zero hq
    unfold discrim at hd
    nlinarith

/-- At a coupling with the transfer moments, the pair function along an axis
is nonincreasing and log convex: the test at one site. -/
theorem AxialRegular.of_transferMoments {β : ℝ} (h : TransferMoments β) : AxialRegular β := by
  obtain ⟨μ, hfin, h01, hmom⟩ := h {0} fun _ => 1
  have hax : ∀ n : ℕ, ax β n = ∫ r, r ^ n ∂μ := by
    intro n
    rw [← hmom n]
    simp [ax, axis]
  have := hfin
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [hax, hax]
    exact (moment_step h01 n).1
  · rw [hax, hax, hax]
    exact (moment_step h01 n).2

/-! ### Left continuity in the coupling -/

section General

variable {V : Type*} [DecidableEq V]

/-- A finite-volume correlation is continuous in the couplings. -/
theorem continuous_corr {ι : Type*} [TopologicalSpace ι] {K : ι → Sym2 V → ℝ}
    (hK : ∀ e, Continuous fun t => K t e) (Λ A : Finset V) :
    Continuous fun t => corr (K t) Λ A := by
  have hs : ∀ B : Finset V, Continuous fun t => spinSum (K t) Λ B := by
    intro B
    unfold spinSum energy
    exact continuous_finsetSum _ fun S _ => continuous_const.mul
      (Real.continuous_exp.comp (continuous_finsetSum _ fun e _ => (hK e).mul continuous_const))
  by_cases hA : A ⊆ Λ
  · simp only [corr_of_subset _ hA]
    exact (hs A).div (hs ∅) fun t => (spinSum_empty_pos (K t) Λ).ne'
  · simp only [corr_of_not_subset _ hA]
    exact continuous_const

end General

theorem continuous_nnCoupling (e : Sym2 Site) : Continuous fun β : ℝ => nnCoupling β e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [nnCoupling_mk]
    by_cases h : dist1 x y = 1
    · simp only [h, ite_true]
      exact continuous_id
    · simp only [h, ite_false]
      exact continuous_const

/-- The pair function of the free state is left continuous in the coupling:
it is a supremum of finite-volume pair functions, each continuous and
nondecreasing in the coupling. -/
theorem tendsto_G_left {β : ℝ} (hβ : 0 < β) (x y : Site) :
    Tendsto (fun β' => G β' x y) (𝓝[<] β) (𝓝 (G β x y)) := by
  have hpos : ∀ᶠ β' in 𝓝[<] β, 0 ≤ β' ∧ β' < β :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hβ) fun b hb => ⟨hb.1.le, hb.2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have ha' : a < ⨆ Λ : Finset Site, corr (nnCoupling β) Λ ({x} ∆ {y}) := ha
    obtain ⟨Λ, hΛ⟩ := exists_lt_of_lt_ciSup ha'
    have hc := (continuous_corr continuous_nnCoupling Λ ({x} ∆ {y})).tendsto β
    have hev : ∀ᶠ β' in 𝓝[<] β, a < corr (nnCoupling β') Λ ({x} ∆ {y}) :=
      (hc.eventually (lt_mem_nhds hΛ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev] with β' h
    exact h.trans_le (corr_le_corrInf _ _ _)
  · filter_upwards [hpos] with β' h
    exact (G_mono h.1 h.2.le x y).trans_lt ha

/-- Regularity of the pair function along an axis passes to a coupling from
the smaller couplings. -/
theorem AxialRegular.of_below {β : ℝ} (hβ : 0 < β)
    (h : ∀ β', 0 ≤ β' → β' < β → AxialRegular β') : AxialRegular β := by
  have hev : ∀ᶠ β' in 𝓝[<] β, AxialRegular β' :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hβ) fun b hb => h b hb.1.le hb.2
  have ht : ∀ n, Tendsto (fun β' => ax β' n) (𝓝[<] β) (𝓝 (ax β n)) := fun n =>
    tendsto_G_left hβ 0 (axis n)
  refine ⟨fun n => ?_, fun n => ?_⟩
  · exact le_of_tendsto_of_tendsto (ht (n + 1)) (ht n) (hev.mono fun b hb => hb.1 n)
  · exact le_of_tendsto_of_tendsto ((ht (n + 1)).pow 2) ((ht n).mul (ht (n + 2)))
      (hev.mono fun b hb => hb.2 n)

/-- Regularity of the pair function along an axis at a coupling `β > 0`,
from the transfer moments at the couplings below `β`. -/
theorem AxialRegular.of_transferMoments_below {β : ℝ} (hβ : 0 < β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') : AxialRegular β :=
  AxialRegular.of_below hβ fun β' h0 h1 => AxialRegular.of_transferMoments (hT β' h0 h1)

/-- **The record case of the pointwise bound (3) from the published
inputs.** At a coupling `β > 0` where the spatial comparison holds and below
which the transfer moments hold, the bound (3) holds on the radii that
satisfy (19). The sliding bound is not used. -/
theorem pointwiseOn_record_of_inputs {β : ℝ} (hβ : 0 < β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') : PointwiseOn β (IsRecord β) :=
  pointwiseOn_record hβ.le hS (AxialRegular.of_transferMoments_below hβ hT)

end HigherVoa.Ising
