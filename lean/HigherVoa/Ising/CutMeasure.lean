module

public import HigherVoa.Ising.CouplingDeriv
public import HigherVoa.Ising.TwoComponents
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Piecewise

/-!
# The measure on the response to opening a cut

This file proves (off) and (diag) in Section 8.2.

The couplings move along the linear path `linePath K₀ K₁` from the cut graph
to the full one. The manuscript's measure `ν` on the parameter, the oriented
bond `(u, v)`, the endpoints `a, z` in the box `U` and the two components is

`∫ F dν = (N X)⁻¹ ∑_e ∫ dK_e ∑_{(u,v)} ∑_{a,z ∈ U}
  G(u,a) E^{ua,0}[ B(v,z) E_H^{vz,0}[ F(u, v, a, z, C, C') ] ]`,

where `C` is the component of `u`, `H` the region outside `C`, `B` its pair
function and `C'` the component of `v` in `H`. Here `cutDensity` is the
integrand at fixed couplings and `cutInt` its integral over the path, both
without the factor `(N X)⁻¹`.

## Main statements

* `Ising.cutDensity_exchange`, `Ising.cutInt_exchange`: exchanging the
  triples `(u, a, C)` and `(v, z, C')` preserves the measure.
* `Ising.cutInt_marginal`: the marginal at `a, z` is `G₁(a,z) - G₀(a,z)`.
* `Ising.cutDensity_off`, `Ising.cutInt_off`: inequality (off).
* `Ising.cutDensity_diag`, `Ising.cutInt_diag`: inequality (diag).
* `Ising.cutInt_sq_le`: the Cauchy–Schwarz inequality for the measure.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped symmDiff

namespace HigherVoa.Ising

section Orient

variable {V : Type*}

/-- The sum of a function of an oriented bond over the two orientations of
an edge. -/
def orientSum (g : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => g u v + g v u, fun _ _ => add_comm _ _⟩

@[simp]
theorem orientSum_mk (g : V → V → ℝ) (u v : V) : orientSum g s(u, v) = g u v + g v u :=
  rfl

theorem orientSum_swap (g : V → V → ℝ) (e : Sym2 V) :
    orientSum (fun u v => g v u) e = orientSum g e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [orientSum_mk]
    exact add_comm _ _

theorem orientSum_add (g h : V → V → ℝ) (e : Sym2 V) :
    orientSum (fun u v => g u v + h u v) e = orientSum g e + orientSum h e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [orientSum_mk]
    ring

theorem orientSum_const_mul (c : ℝ) (g : V → V → ℝ) (e : Sym2 V) :
    orientSum (fun u v => c * g u v) e = c * orientSum g e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [orientSum_mk]
    ring

theorem orientSum_nonneg {g : V → V → ℝ} (h : ∀ u v, 0 ≤ g u v) (e : Sym2 V) :
    0 ≤ orientSum g e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [orientSum_mk]
    exact add_nonneg (h u v) (h v u)

theorem orientSum_mono {g g' : V → V → ℝ} (h : ∀ u v, g u v ≤ g' u v) (e : Sym2 V) :
    orientSum g e ≤ orientSum g' e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [orientSum_mk]
    exact add_le_add (h u v) (h v u)

theorem continuous_orientSum {ι : Type*} [TopologicalSpace ι] {g : ι → V → V → ℝ}
    (h : ∀ u v, Continuous fun t => g t u v) (e : Sym2 V) :
    Continuous fun t => orientSum (g t) e := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [orientSum_mk]
    exact (h u v).add (h v u)

theorem continuous_linePath (K K' : Sym2 V → ℝ) (e : Sym2 V) :
    Continuous fun t => linePath K K' t e := by
  unfold linePath
  exact continuous_const.add (continuous_id.mul continuous_const)

theorem linePath_le {K K' : Sym2 V → ℝ} (hKK' : ∀ e, K e ≤ K' e) {t : ℝ} (ht : t ≤ 1)
    (e : Sym2 V) : linePath K K' t e ≤ K' e := by
  unfold linePath
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (hKK' e))]

end Orient

variable {V : Type*} [DecidableEq V]

/-! ### Linearity of the mean under a marked pair -/

/-- The weight of an occupied set under a marked pair. -/
def markWeight (K : Sym2 V → ℝ) (Λ : Finset V) (x y : V) (H : Finset (Sym2 V)) : ℝ :=
  if x ∈ Λ ∧ y ∈ Λ then dcInner K H ({x} ∆ {y}) ∅ / htSum K Λ ∅ ^ 2 else 0

theorem markMean_eq_sum (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (x y : V) :
    markMean K Λ Φ x y = ∑ H ∈ (edges Λ).powerset, Φ H * markWeight K Λ x y H := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · rw [markMean, ite_eq_left h, dcMean, dcSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [markWeight, ite_eq_left h, mul_div_assoc]
  · rw [markMean, ite_eq_right h]
    refine (Finset.sum_eq_zero fun H _ => ?_).symm
    rw [markWeight, ite_eq_right h, mul_zero]

theorem markMean_of_notMem (K : Sym2 V → ℝ) {Λ : Finset V} (Φ : Finset (Sym2 V) → ℝ) {x y : V}
    (h : ¬ (x ∈ Λ ∧ y ∈ Λ)) : markMean K Λ Φ x y = 0 := by
  rw [markMean, ite_eq_right h]

theorem pair_of_notMem (K : Sym2 V → ℝ) {Λ : Finset V} {x y : V} (h : ¬ (x ∈ Λ ∧ y ∈ Λ)) :
    pair K Λ x y = 0 := by
  rw [pair, ite_eq_right h]

theorem markMean_add (K : Sym2 V → ℝ) (Λ : Finset V) (Φ Ψ : Finset (Sym2 V) → ℝ) (x y : V) :
    markMean K Λ (fun H => Φ H + Ψ H) x y = markMean K Λ Φ x y + markMean K Λ Ψ x y := by
  simp only [markMean_eq_sum, add_mul, Finset.sum_add_distrib]

theorem markMean_const_mul (K : Sym2 V → ℝ) (Λ : Finset V) (c : ℝ) (Φ : Finset (Sym2 V) → ℝ)
    (x y : V) : markMean K Λ (fun H => c * Φ H) x y = c * markMean K Λ Φ x y := by
  simp only [markMean_eq_sum, mul_assoc, Finset.mul_sum]

theorem markMean_mul_const (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (c : ℝ)
    (x y : V) : markMean K Λ (fun H => Φ H * c) x y = markMean K Λ Φ x y * c := by
  simp only [markMean_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun H _ => by ring

theorem markMean_sum {ι : Type*} (K : Sym2 V → ℝ) (Λ : Finset V) (s : Finset ι)
    (Φ : ι → Finset (Sym2 V) → ℝ) (x y : V) :
    markMean K Λ (fun H => ∑ i ∈ s, Φ i H) x y = ∑ i ∈ s, markMean K Λ (Φ i) x y := by
  simp only [markMean_eq_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Formula (7) with the convention of `markMean`: for all sites,
`G(v,z) P^{vz,0}(w ∈ C_v) = G(v,w) G(w,z)`. -/
theorem markMean_visit (K : Sym2 V → ℝ) (Λ : Finset V) (v z w : V) :
    markMean K Λ (fun H => if w ∈ cluster H v then 1 else 0) v z =
      pair K Λ v w * pair K Λ w z := by
  by_cases hvz : v ∈ Λ ∧ z ∈ Λ
  · by_cases hw : w ∈ Λ
    · rw [markMean_of_mem K _ hvz.1 hvz.2, ← dcMean_visit K hvz.1 hvz.2 hw]
      congr 1
      funext H
      rw [connInd_eq_ite]
    · rw [pair_of_notMem K (fun h => hw h.2), zero_mul, markMean_eq_sum]
      refine Finset.sum_eq_zero fun H hH => ?_
      rw [ite_eq_right (fun hc : w ∈ cluster H v =>
        hw (cluster_subset (mem_powerset.mp hH) hvz.1 hc)), zero_mul]
  · rw [markMean_of_notMem K _ hvz]
    rcases not_and_or.mp hvz with h | h
    · rw [pair_of_notMem K (fun hc => h hc.1), zero_mul]
    · rw [pair_of_notMem K (x := w) (y := z) (fun hc => h hc.2), mul_zero]

/-- The bound on two visits with the convention of `markMean`, for all
sites. -/
theorem markMean_twoVisit_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (v z w y : V) :
    markMean K Λ (fun H => (if w ∈ cluster H v then 1 else 0) *
        (if y ∈ cluster H v then 1 else 0)) v z ≤
      pair K Λ w y * (pair K Λ v w * pair K Λ z y + pair K Λ v y * pair K Λ z w) := by
  have hR : 0 ≤ pair K Λ w y * (pair K Λ v w * pair K Λ z y + pair K Λ v y * pair K Λ z w) :=
    mul_nonneg (pair_nonneg hK Λ w y)
      (add_nonneg (mul_nonneg (pair_nonneg hK Λ v w) (pair_nonneg hK Λ z y))
        (mul_nonneg (pair_nonneg hK Λ v y) (pair_nonneg hK Λ z w)))
  by_cases hvz : v ∈ Λ ∧ z ∈ Λ
  · by_cases hwy : w ∈ Λ ∧ y ∈ Λ
    · rw [markMean_of_mem K _ hvz.1 hvz.2]
      have h := twoVisit_le hK hvz.1 hvz.2 hwy.1 hwy.2
      rw [twoVisit] at h
      simpa only [connInd_eq_ite] using h
    · rw [markMean_eq_sum]
      refine le_of_eq_of_le (Finset.sum_eq_zero fun H hH => ?_) hR
      have hsub := cluster_subset (mem_powerset.mp hH) hvz.1
      rcases not_and_or.mp hwy with h | h
      · rw [ite_eq_right (fun hc : w ∈ cluster H v => h (hsub hc)), zero_mul, zero_mul]
      · rw [ite_eq_right (fun hc : y ∈ cluster H v => h (hsub hc)), mul_zero, zero_mul]
  · rw [markMean_of_notMem K _ hvz]
    exact hR

/-! ### Signs and monotonicity of the pair function and its response -/

theorem pair_mono_coupling {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hKK' : ∀ e, K e ≤ K' e)
    (Λ : Finset V) (x y : V) : pair K Λ x y ≤ pair K' Λ x y := by
  unfold pair
  split_ifs
  · exact corr_mono_coupling hK hKK' Λ _
  · exact le_rfl

theorem corrResp_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (e : Sym2 V)
    (A : Finset V) : 0 ≤ corrResp K Λ e A := by
  unfold corrResp
  exact sub_nonneg.mpr (corr_mul_le hK Λ A e.toFinset)

/-- The pair function is nondecreasing in each coupling: its response is
nonnegative. -/
theorem pairResp_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (e : Sym2 V)
    (a z : V) : 0 ≤ pairResp K Λ e a z := by
  unfold pairResp
  split_ifs
  · exact corrResp_nonneg hK Λ e _
  · exact le_rfl

/-! ### Continuity in the couplings -/

section Continuity

variable {ι : Type*} [TopologicalSpace ι] {K : ι → Sym2 V → ℝ}

theorem continuous_htSum (hK : ∀ e, Continuous fun t => K t e) (Λ A : Finset V) :
    Continuous fun t => htSum (K t) Λ A := by
  unfold htSum htWeight
  exact continuous_finsetSum _ fun F _ =>
    (continuous_finsetProd _ fun e _ => Real.continuous_sinh.comp (hK e)).mul
      (continuous_finsetProd _ fun e _ => Real.continuous_cosh.comp (hK e))

theorem continuous_dcInner (hK : ∀ e, Continuous fun t => K t e) (H : Finset (Sym2 V))
    (A B : Finset V) : Continuous fun t => dcInner (K t) H A B := by
  unfold dcInner dcWeight
  exact continuous_finsetSum _ fun F₁ _ => continuous_finsetSum _ fun F₂ _ =>
    (continuous_finsetProd _ fun e _ =>
      (Real.continuous_sinh.comp (hK e)).mul (Real.continuous_cosh.comp (hK e))).mul
      (continuous_finsetProd _ fun e _ => (Real.continuous_sinh.comp (hK e)).pow 2)

theorem continuous_corr_coupling (hK : ∀ e, Continuous fun t => K t e) (Λ A : Finset V) :
    Continuous fun t => corr (K t) Λ A := by
  by_cases hA : A ⊆ Λ
  · simp only [corr_eq_htSum _ hA]
    exact (continuous_htSum hK Λ A).div (continuous_htSum hK Λ ∅)
      fun t => (htSum_empty_pos (K t) Λ).ne'
  · simp only [corr_of_not_subset _ hA]
    exact continuous_const

theorem continuous_pair_coupling (hK : ∀ e, Continuous fun t => K t e) (Λ : Finset V) (x y : V) :
    Continuous fun t => pair (K t) Λ x y := by
  unfold pair
  exact continuous_if_const _ (fun _ => continuous_corr_coupling hK Λ _) fun _ => continuous_const

theorem continuous_corrResp (hK : ∀ e, Continuous fun t => K t e) (Λ : Finset V) (e : Sym2 V)
    (A : Finset V) : Continuous fun t => corrResp (K t) Λ e A := by
  unfold corrResp
  exact (continuous_corr_coupling hK Λ _).sub
    ((continuous_corr_coupling hK Λ _).mul (continuous_corr_coupling hK Λ _))

theorem continuous_pairResp (hK : ∀ e, Continuous fun t => K t e) (Λ : Finset V) (e : Sym2 V)
    (a z : V) : Continuous fun t => pairResp (K t) Λ e a z := by
  unfold pairResp
  exact continuous_if_const _ (fun _ => continuous_corrResp hK Λ e _) fun _ => continuous_const

theorem continuous_fourResp (hK : ∀ e, Continuous fun t => K t e) (Λ : Finset V) (e : Sym2 V)
    (a z w b : V) : Continuous fun t => fourResp (K t) Λ e a z w b := by
  unfold fourResp
  exact continuous_if_const _ (fun _ => continuous_corrResp hK Λ e _) fun _ => continuous_const

theorem continuous_J4Resp (hK : ∀ e, Continuous fun t => K t e) (Λ : Finset V) (e : Sym2 V)
    (a z w b : V) : Continuous fun t => J4Resp (K t) Λ e a z w b := by
  have p := continuous_pair_coupling hK Λ
  have r := continuous_pairResp hK Λ e
  have h1 := ((r a z).mul (p w b)).add ((p a z).mul (r w b))
  have h2 := (h1.add ((r a w).mul (p z b))).add ((p a w).mul (r z b))
  have h3 := (h2.add ((r a b).mul (p z w))).add ((p a b).mul (r z w))
  unfold J4Resp
  exact (h3.sub (continuous_fourResp hK Λ e a z w b)).div_const 2

theorem continuous_markMean (hK : ∀ e, Continuous fun t => K t e) (Λ : Finset V)
    {Φ : ι → Finset (Sym2 V) → ℝ} (hΦ : ∀ H, Continuous fun t => Φ t H) (x y : V) :
    Continuous fun t => markMean (K t) Λ (Φ t) x y := by
  unfold markMean
  refine continuous_if_const _ (fun _ => ?_) fun _ => continuous_const
  unfold dcMean dcSum
  exact (continuous_finsetSum _ fun H _ => (hΦ H).mul (continuous_dcInner hK H _ _)).div
    ((continuous_htSum hK Λ ∅).pow 2) fun t => pow_ne_zero 2 (htSum_empty_pos (K t) Λ).ne'

end Continuity

/-! ### The measure at fixed couplings -/

/-- The integrand of the measure `ν` at fixed couplings `K`, with the path
increments `dK`: the sum over the edges of `Λ`, the two orientations
`(u, v)` and the endpoints `a, z` in `U` of
`G(u,a) E^{ua,0}[ B(v,z) E_H^{vz,0}[ F u v a z C C' ] ]`. -/
def cutDensity (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    (F : V → V → V → V → Finset V → Finset V → ℝ) : ℝ :=
  ∑ e ∈ edges Λ, dK e * orientSum (fun u v => ∑ a ∈ U, ∑ z ∈ U,
    markMean K Λ (fun H => markMean K (Λ \ cluster H u)
      (fun H' => F u v a z (cluster H u) (cluster H' v)) v z) u a) e

/-- The sum over the second endpoint taken inside the first mean. -/
theorem cutDensity_eq_inner (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    (F : V → V → V → V → Finset V → Finset V → ℝ) :
    cutDensity K dK Λ U F = ∑ e ∈ edges Λ, dK e * orientSum (fun u v => ∑ a ∈ U,
      markMean K Λ (fun H => ∑ z ∈ U, markMean K (Λ \ cluster H u)
        (fun H' => F u v a z (cluster H u) (cluster H' v)) v z) u a) e := by
  simp only [cutDensity, markMean_sum]

/-- A function that does not depend on the second component is integrated
against the pair function of the region outside the first. -/
theorem cutDensity_first (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    (f : V → V → V → V → Finset V → ℝ) :
    cutDensity K dK Λ U (fun u v a z C _ => f u v a z C) =
      ∑ e ∈ edges Λ, dK e * orientSum (fun u v => ∑ a ∈ U, ∑ z ∈ U,
        markMean K Λ (fun H => f u v a z (cluster H u) * pair K (Λ \ cluster H u) v z) u a) e := by
  simp only [cutDensity, markMean_const]

/-- **Exchange.** Exchanging the triples `(u, a, C)` and `(v, z, C')`
preserves the measure. -/
theorem cutDensity_exchange (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    (F : V → V → V → V → Finset V → Finset V → ℝ) :
    cutDensity K dK Λ U (fun u v a z C C' => F v u z a C' C) = cutDensity K dK Λ U F := by
  unfold cutDensity
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← orientSum_swap (fun u v => ∑ a ∈ U, ∑ z ∈ U, markMean K Λ (fun H =>
    markMean K (Λ \ cluster H u) (fun H' => F u v a z (cluster H u) (cluster H' v)) v z) u a) e]
  congr 2
  funext u v
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  exact markMean_exchange K Λ (fun C C' => F v u a z C' C) u z v a

theorem cutDensity_nonneg {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    (Λ U : Finset V) {F : V → V → V → V → Finset V → Finset V → ℝ}
    (hF : ∀ u v a z C C', 0 ≤ F u v a z C C') : 0 ≤ cutDensity K dK Λ U F :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hdK e) (orientSum_nonneg (fun u v =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ =>
      markMean_nonneg hK Λ (fun _ => markMean_nonneg hK _ (fun _ => hF u v a z _ _) v z) u a) e)

/-- Comparison of two integrands through their sums over the second
endpoint and the second component, at a fixed first component. -/
theorem cutDensity_le_inner {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    (Λ U : Finset V) {F G : V → V → V → V → Finset V → Finset V → ℝ}
    (h : ∀ u v a C, ∑ z ∈ U, markMean K (Λ \ C) (fun H' => F u v a z C (cluster H' v)) v z ≤
      ∑ z ∈ U, markMean K (Λ \ C) (fun H' => G u v a z C (cluster H' v)) v z) :
    cutDensity K dK Λ U F ≤ cutDensity K dK Λ U G := by
  rw [cutDensity_eq_inner K dK Λ U F, cutDensity_eq_inner K dK Λ U G]
  refine Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (orientSum_mono (fun u v => ?_) e) (hdK e)
  exact Finset.sum_le_sum fun a _ => markMean_mono hK Λ (fun H => h u v a (cluster H u)) u a

theorem cutDensity_congr_inner (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    {F G : V → V → V → V → Finset V → Finset V → ℝ}
    (h : ∀ u v a C, ∑ z ∈ U, markMean K (Λ \ C) (fun H' => F u v a z C (cluster H' v)) v z =
      ∑ z ∈ U, markMean K (Λ \ C) (fun H' => G u v a z C (cluster H' v)) v z) :
    cutDensity K dK Λ U F = cutDensity K dK Λ U G := by
  rw [cutDensity_eq_inner K dK Λ U F, cutDensity_eq_inner K dK Λ U G]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  funext u v
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext H
  exact h u v a (cluster H u)

theorem cutDensity_mono {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    (Λ U : Finset V) {F G : V → V → V → V → Finset V → Finset V → ℝ}
    (h : ∀ u v a z C C', F u v a z C C' ≤ G u v a z C C') :
    cutDensity K dK Λ U F ≤ cutDensity K dK Λ U G :=
  cutDensity_le_inner hK hdK Λ U fun u v a C =>
    Finset.sum_le_sum fun z _ => markMean_mono hK _ (fun _ => h u v a z C _) v z

theorem cutDensity_add (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    (F G : V → V → V → V → Finset V → Finset V → ℝ) :
    cutDensity K dK Λ U (fun u v a z C C' => F u v a z C C' + G u v a z C C') =
      cutDensity K dK Λ U F + cutDensity K dK Λ U G := by
  unfold cutDensity
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_add, ← orientSum_add]
  congr 2
  funext u v
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← markMean_add]
  congr 1
  funext H
  rw [← markMean_add]

theorem cutDensity_const_mul (K dK : Sym2 V → ℝ) (Λ U : Finset V) (c : ℝ)
    (F : V → V → V → V → Finset V → Finset V → ℝ) :
    cutDensity K dK Λ U (fun u v a z C C' => c * F u v a z C C') = c * cutDensity K dK Λ U F := by
  unfold cutDensity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_left_comm c, ← orientSum_const_mul c]
  congr 2
  funext u v
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← markMean_const_mul]
  congr 1
  funext H
  rw [← markMean_const_mul]

theorem cutDensity_zero (K dK : Sym2 V → ℝ) (Λ U : Finset V) :
    cutDensity K dK Λ U (fun _ _ _ _ _ _ => 0) = 0 := by
  have h := cutDensity_const_mul K dK Λ U 0 (fun _ _ _ _ _ _ => 0)
  simpa only [zero_mul] using h

theorem cutDensity_sum {ι : Type*} (K dK : Sym2 V → ℝ) (Λ U : Finset V) (t : Finset ι)
    (F : ι → V → V → V → V → Finset V → Finset V → ℝ) :
    cutDensity K dK Λ U (fun u v a z C C' => ∑ i ∈ t, F i u v a z C C') =
      ∑ i ∈ t, cutDensity K dK Λ U (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using cutDensity_zero K dK Λ U
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    rw [cutDensity_add K dK Λ U (F i) (fun u v a z C C' => ∑ j ∈ t, F j u v a z C C'), ih]

/-- **The marginal at the two endpoints** is the response of the pair
function, by (bond). -/
theorem cutDensity_marginal (K dK : Sym2 V → ℝ) {Λ U : Finset V} (hU : U ⊆ Λ) (φ : V → V → ℝ) :
    cutDensity K dK Λ U (fun _ _ a z _ _ => φ a z) =
      ∑ a ∈ U, ∑ z ∈ U, φ a z * ∑ e ∈ edges Λ, dK e * pairResp K Λ e a z := by
  rw [cutDensity_first K dK Λ U (fun _ _ a z _ => φ a z)]
  have key : ∀ e ∈ edges Λ, orientSum (fun u v => ∑ a ∈ U, ∑ z ∈ U,
      markMean K Λ (fun H => φ a z * pair K (Λ \ cluster H u) v z) u a) e =
      ∑ a ∈ U, ∑ z ∈ U, φ a z * pairResp K Λ e a z := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, huv⟩ := mk_mem_edges.mp he
      rw [orientSum_mk, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [markMean_const_mul, markMean_const_mul, ← mul_add, markMean_of_mem K _ hu (hU ha),
        markMean_of_mem K _ hv (hU ha), pairResp_eq_dcMean K huv hu hv (hU ha) (hU hz)]
  calc _ = ∑ e ∈ edges Λ, dK e * ∑ a ∈ U, ∑ z ∈ U, φ a z * pairResp K Λ e a z :=
        Finset.sum_congr rfl fun e he => by rw [key e he]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun e _ => ?_
        ring

/-! ### Lost and surviving rows -/

/-- `D_C(w, Y)`: the part of the row of `w` over the box `U` that is lost
when `C` is deleted. Divided by `X` it is `ℓ_C(w)`. -/
def lossRow (K : Sym2 V → ℝ) (Λ U C : Finset V) (w : V) : ℝ :=
  ∑ b ∈ U, (pair K Λ w b - pair K (Λ \ C) w b)

/-- `B(w, Y)`: the row of `w` over the box `U` in the region without `C`.
Divided by `X` it is `p_C(w)`. -/
def survRow (K : Sym2 V → ℝ) (Λ U C : Finset V) (w : V) : ℝ :=
  ∑ b ∈ U, pair K (Λ \ C) w b

theorem lossRow_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U C : Finset V) (w : V) :
    0 ≤ lossRow K Λ U C w :=
  Finset.sum_nonneg fun b _ => sub_nonneg.mpr (pair_outside_le hK Λ C w b)

theorem survRow_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U C : Finset V) (w : V) :
    0 ≤ survRow K Λ U C w :=
  Finset.sum_nonneg fun b _ => pair_nonneg hK _ w b

theorem lossRow_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U C : Finset V) (w : V) :
    lossRow K Λ U C w ≤ ∑ b ∈ U, pair K Λ w b :=
  Finset.sum_le_sum fun b _ => sub_le_self _ (pair_nonneg hK _ w b)

theorem survRow_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U C : Finset V) (w : V) :
    survRow K Λ U C w ≤ ∑ b ∈ U, pair K Λ w b :=
  Finset.sum_le_sum fun b _ => pair_outside_le hK Λ C w b

theorem continuous_lossRow {ι : Type*} [TopologicalSpace ι] {K : ι → Sym2 V → ℝ}
    (hK : ∀ e, Continuous fun t => K t e) (Λ U C : Finset V) (w : V) :
    Continuous fun t => lossRow (K t) Λ U C w := by
  unfold lossRow
  exact continuous_finsetSum _ fun b _ =>
    (continuous_pair_coupling hK Λ w b).sub (continuous_pair_coupling hK (Λ \ C) w b)

theorem continuous_survRow {ι : Type*} [TopologicalSpace ι] {K : ι → Sym2 V → ℝ}
    (hK : ∀ e, Continuous fun t => K t e) (Λ U C : Finset V) (w : V) :
    Continuous fun t => survRow (K t) Λ U C w := by
  unfold survRow
  exact continuous_finsetSum _ fun b _ => continuous_pair_coupling hK (Λ \ C) w b

/-! ### The inequalities (off) and (diag) at fixed couplings -/

/-- One positive term of (four). -/
theorem markMean_loss_le_J4Term {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    (u v a z w b : V) :
    markMean K Λ (fun H => pair K (Λ \ cluster H u) v z *
      (pair K Λ w b - pair K (Λ \ cluster H u) w b)) u a ≤ J4Term K Λ u v a z w b := by
  unfold markMean
  split_ifs with h
  · unfold J4Term
    refine dcMean_mono hK Λ (fun H => ?_) _ _
    have h1 := J4_nonneg hK (Λ \ cluster H u) v z w b
    have h2 := mul_nonneg (pair_nonneg hK (Λ \ cluster H u) v w)
      (sub_nonneg.mpr (pair_outside_le hK Λ (cluster H u) b z))
    have h3 := mul_nonneg (pair_nonneg hK (Λ \ cluster H u) v b)
      (sub_nonneg.mpr (pair_outside_le hK Λ (cluster H u) z w))
    linarith
  · exact J4Term_nonneg hK Λ u v a z w b

/-- **Inequality (off) at fixed couplings.** The loss of a row at the sites
`w` weighted by a kernel `r(z, w) ≥ 0` is bounded by the response of the
fourth cumulant, by the term `B(v,z) D_C(w,b)` of (four). -/
theorem cutDensity_off {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    {Λ U : Finset V} (hU : U ⊆ Λ) {r : V → V → ℝ} (hr : ∀ z w, 0 ≤ r z w) :
    cutDensity K dK Λ U (fun _ _ _ z C _ => ∑ w ∈ U, r z w * lossRow K Λ U C w) ≤
      ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U,
        r z w * ∑ e ∈ edges Λ, dK e * J4Resp K Λ e a z w b := by
  rw [cutDensity_first K dK Λ U (fun _ _ _ z C => ∑ w ∈ U, r z w * lossRow K Λ U C w)]
  have one : ∀ u v a z : V, markMean K Λ (fun H =>
      (∑ w ∈ U, r z w * lossRow K Λ U (cluster H u) w) * pair K (Λ \ cluster H u) v z) u a ≤
      ∑ w ∈ U, ∑ b ∈ U, r z w * J4Term K Λ u v a z w b := by
    intro u v a z
    have hfun : (fun H => (∑ w ∈ U, r z w * lossRow K Λ U (cluster H u) w) *
        pair K (Λ \ cluster H u) v z) =
        fun H => ∑ w ∈ U, ∑ b ∈ U, r z w * (pair K (Λ \ cluster H u) v z *
          (pair K Λ w b - pair K (Λ \ cluster H u) w b)) := by
      funext H
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [lossRow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfun, markMean_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [markMean_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [markMean_const_mul]
    exact mul_le_mul_of_nonneg_left (markMean_loss_le_J4Term hK Λ u v a z w b) (hr z w)
  have key : ∀ e ∈ edges Λ, orientSum (fun u v => ∑ a ∈ U, ∑ z ∈ U,
      markMean K Λ (fun H => (∑ w ∈ U, r z w * lossRow K Λ U (cluster H u) w) *
        pair K (Λ \ cluster H u) v z) u a) e ≤
      ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, r z w * J4Resp K Λ e a z w b := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, huv⟩ := mk_mem_edges.mp he
      rw [orientSum_mk, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z hz => ?_
      refine (add_le_add (one u v a z) (one v u a z)).trans (le_of_eq ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← mul_add, J4Resp_eq K huv hu hv (hU ha) (hU hz) (hU hw) (hU hb)]
  calc _ ≤ ∑ e ∈ edges Λ, dK e *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, r z w * J4Resp K Λ e a z w b :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (key e he) (hdK e)
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
        ring

/-- **Inequality (diag) at fixed couplings.** The loss at the endpoint `z₀`
itself is bounded through Lemma 8.2: the first term of (repeat) is kept. -/
theorem cutDensity_diag {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    {Λ U : Finset V} (hU : U ⊆ Λ) {z₀ : V} (hz₀ : z₀ ∈ U) {w : V} (hw : w ∈ Λ) :
    cutDensity K dK Λ U (fun _ _ _ z C _ =>
        if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0) ≤
      (∑ a ∈ U, pair K Λ a z₀) * ∑ e ∈ edges Λ, dK e * pairResp K Λ e z₀ w := by
  rw [cutDensity_first K dK Λ U
    (fun _ _ _ z C => if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0)]
  have one : ∀ u v a : V, u ∈ Λ → a ∈ U → ∑ z ∈ U, markMean K Λ (fun H =>
      (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ cluster H u) z₀ w else 0) *
        pair K (Λ \ cluster H u) v z) u a ≤
      dcMean K Λ (fun H => pair K (Λ \ cluster H u) v z₀ *
          (pair K Λ z₀ w - pair K (Λ \ cluster H u) z₀ w) +
        pair K (Λ \ cluster H u) v w * connInd H u z₀) ({u} ∆ {a}) ∅ := by
    intro u v a hu ha
    have hzero : ∀ z ∈ U, z ≠ z₀ → markMean K Λ (fun H =>
        (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ cluster H u) z₀ w else 0) *
          pair K (Λ \ cluster H u) v z) u a = 0 := by
      intro z _ hz
      have hfun : (fun H => (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ cluster H u) z₀ w
          else 0) * pair K (Λ \ cluster H u) v z) = fun _ => (0 : ℝ) :=
        funext fun H => by rw [ite_eq_right hz, zero_mul]
      rw [hfun, markMean_const, zero_mul]
    rw [Finset.sum_eq_single_of_mem z₀ hz₀ hzero, markMean_of_mem K _ hu (hU ha)]
    refine dcMean_mono hK Λ (fun H => ?_) _ _
    rw [ite_eq_left rfl, mul_comm]
    exact le_add_of_nonneg_right (mul_nonneg (pair_nonneg hK _ _ _) (connInd_nonneg H u z₀))
  have key : ∀ e ∈ edges Λ, orientSum (fun u v => ∑ a ∈ U, ∑ z ∈ U,
      markMean K Λ (fun H =>
        (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ cluster H u) z₀ w else 0) *
          pair K (Λ \ cluster H u) v z) u a) e ≤
      ∑ a ∈ U, pair K Λ a z₀ * pairResp K Λ e z₀ w := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, huv⟩ := mk_mem_edges.mp he
      rw [orientSum_mk, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      refine (add_le_add (one u v a hu ha) (one v u a hv ha)).trans (le_of_eq ?_)
      exact repeat_response K huv hu hv (hU ha) (hU hz₀) hw
  calc _ ≤ ∑ e ∈ edges Λ, dK e * ∑ a ∈ U, pair K Λ a z₀ * pairResp K Λ e z₀ w :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (key e he) (hdK e)
    _ = _ := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
        ring

/-! ### The measure on the path -/

/-- Continuity in the parameter of a function on the space of the measure. -/
def CutCont (F : ℝ → V → V → V → V → Finset V → Finset V → ℝ) : Prop :=
  ∀ u v a z C C', Continuous fun s => F s u v a z C C'

/-- The integral of `F` against the measure `ν` of Section 8.2, before the
normalization by `(N X)⁻¹`: the integral of `cutDensity` along the linear
path of couplings from `K₀` to `K₁`. -/
def cutInt (K₀ K₁ : Sym2 V → ℝ) (Λ U : Finset V)
    (F : ℝ → V → V → V → V → Finset V → Finset V → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U (F s)

theorem continuous_cutDensity {ι : Type*} [TopologicalSpace ι] {K : ι → Sym2 V → ℝ}
    (hK : ∀ e, Continuous fun t => K t e) (dK : Sym2 V → ℝ) (Λ U : Finset V)
    {F : ι → V → V → V → V → Finset V → Finset V → ℝ}
    (hF : ∀ u v a z C C', Continuous fun t => F t u v a z C C') :
    Continuous fun t => cutDensity (K t) dK Λ U (F t) := by
  unfold cutDensity
  refine continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_orientSum (fun u v => ?_) e)
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun z _ =>
    continuous_markMean hK Λ
      (fun H => continuous_markMean hK _ (fun H' => hF u v a z _ _) v z) u a

theorem CutCont.continuous_density {F : ℝ → V → V → V → V → Finset V → Finset V → ℝ}
    (hF : CutCont F) (K₀ K₁ : Sym2 V → ℝ) (Λ U : Finset V) :
    Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U (F s) :=
  continuous_cutDensity (continuous_linePath K₀ K₁) _ Λ U hF

theorem cutInt_exchange (K₀ K₁ : Sym2 V → ℝ) (Λ U : Finset V)
    (F : ℝ → V → V → V → V → Finset V → Finset V → ℝ) :
    cutInt K₀ K₁ Λ U (fun s u v a z C C' => F s v u z a C' C) = cutInt K₀ K₁ Λ U F := by
  unfold cutInt
  simp only [cutDensity_exchange]

theorem cutInt_nonneg {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    (Λ U : Finset V) {F : ℝ → V → V → V → V → Finset V → Finset V → ℝ}
    (hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v a z C C', 0 ≤ F s u v a z C C') :
    0 ≤ cutInt K₀ K₁ Λ U F :=
  intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    cutDensity_nonneg (fun e => linePath_nonneg h₀ h₁ hs.1 e) (fun e => sub_nonneg.mpr (h₁ e))
      Λ U (hF s hs)

theorem cutInt_mono {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    (Λ U : Finset V) {F G : ℝ → V → V → V → V → Finset V → Finset V → ℝ} (hF : CutCont F)
    (hG : CutCont G)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v a z C C', F s u v a z C C' ≤ G s u v a z C C') :
    cutInt K₀ K₁ Λ U F ≤ cutInt K₀ K₁ Λ U G :=
  intervalIntegral.integral_mono_on zero_le_one
    ((hF.continuous_density K₀ K₁ Λ U).intervalIntegrable 0 1)
    ((hG.continuous_density K₀ K₁ Λ U).intervalIntegrable 0 1) fun s hs =>
      cutDensity_mono (fun e => linePath_nonneg h₀ h₁ hs.1 e) (fun e => sub_nonneg.mpr (h₁ e))
        Λ U (h s hs)

theorem cutInt_add (K₀ K₁ : Sym2 V → ℝ) (Λ U : Finset V)
    {F G : ℝ → V → V → V → V → Finset V → Finset V → ℝ} (hF : CutCont F) (hG : CutCont G) :
    cutInt K₀ K₁ Λ U (fun s u v a z C C' => F s u v a z C C' + G s u v a z C C') =
      cutInt K₀ K₁ Λ U F + cutInt K₀ K₁ Λ U G := by
  unfold cutInt
  simp only [cutDensity_add]
  exact intervalIntegral.integral_add ((hF.continuous_density K₀ K₁ Λ U).intervalIntegrable 0 1)
    ((hG.continuous_density K₀ K₁ Λ U).intervalIntegrable 0 1)

theorem cutInt_const_mul (K₀ K₁ : Sym2 V → ℝ) (Λ U : Finset V) (c : ℝ)
    (F : ℝ → V → V → V → V → Finset V → Finset V → ℝ) :
    cutInt K₀ K₁ Λ U (fun s u v a z C C' => c * F s u v a z C C') = c * cutInt K₀ K₁ Λ U F := by
  unfold cutInt
  simp only [cutDensity_const_mul]
  exact intervalIntegral.integral_const_mul c _

/-- The fundamental theorem of calculus on the unit interval, for a
continuous derivative. -/
theorem integral_deriv_unit {f f' : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (hc : Continuous f') : ∫ s in (0 : ℝ)..1, f' s = f 1 - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable 0 1)

/-- The integral of the response of the pair function along the path. -/
theorem integral_pairResp (K₀ K₁ : Sym2 V → ℝ) (Λ : Finset V) (a z : V) :
    ∫ s in (0 : ℝ)..1, ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z =
      pair K₁ Λ a z - pair K₀ Λ a z := by
  have hc : Continuous fun s =>
      ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z :=
    continuous_finsetSum _ fun e _ =>
      continuous_const.mul (continuous_pairResp (continuous_linePath K₀ K₁) Λ e a z)
  have h := integral_deriv_unit (f := fun s => pair (linePath K₀ K₁ s) Λ a z)
    (fun s => hasDerivAt_pair Λ (fun e _ => hasDerivAt_linePath K₀ K₁ e s) a z) hc
  simpa only [linePath_one, linePath_zero] using h

/-- **The marginal of the measure at the two endpoints** is the increment
`Δ(a, z) = G₁(a, z) - G₀(a, z)` of the pair function. -/
theorem cutInt_marginal (K₀ K₁ : Sym2 V → ℝ) {Λ U : Finset V} (hU : U ⊆ Λ) (φ : V → V → ℝ) :
    cutInt K₀ K₁ Λ U (fun _ _ _ a z _ _ => φ a z) =
      ∑ a ∈ U, ∑ z ∈ U, φ a z * (pair K₁ Λ a z - pair K₀ Λ a z) := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s => ∑ a ∈ U, ∑ z ∈ U, φ a z * pair (linePath K₀ K₁ s) Λ a z)
      (∑ a ∈ U, ∑ z ∈ U, φ a z *
        ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z) s := fun s =>
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun z _ =>
      (hasDerivAt_pair Λ (fun e _ => hasDerivAt_linePath K₀ K₁ e s) a z).const_mul (φ a z)
  have hc : Continuous fun s => ∑ a ∈ U, ∑ z ∈ U, φ a z *
      ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun z _ =>
      continuous_const.mul (continuous_finsetSum _ fun e _ =>
        continuous_const.mul (continuous_pairResp (continuous_linePath K₀ K₁) Λ e a z))
  have h := integral_deriv_unit hd hc
  simp only [linePath_one, linePath_zero] at h
  unfold cutInt
  simp only [cutDensity_marginal _ _ hU φ]
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- The total mass of the measure. -/
theorem cutInt_one (K₀ K₁ : Sym2 V → ℝ) {Λ U : Finset V} (hU : U ⊆ Λ) :
    cutInt K₀ K₁ Λ U (fun _ _ _ _ _ _ _ => 1) =
      ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) := by
  rw [cutInt_marginal K₀ K₁ hU (fun _ _ => 1)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => one_mul _

/-- **Inequality (off).** For a kernel `r ≥ 0`, the integral of
`∑_w r(z, w) D_C(w, Y)` is at most `∑ r(z, w) J₁(a, z, w, b)` over the box.
The fourth cumulant of the initial graph was discarded. -/
theorem cutInt_off {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    {Λ U : Finset V} (hU : U ⊆ Λ) {r : V → V → ℝ} (hr : ∀ z w, 0 ≤ r z w) :
    cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
        ∑ w ∈ U, r z w * lossRow (linePath K₀ K₁ s) Λ U C w) ≤
      ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, r z w * J4 K₁ Λ a z w b := by
  have hL : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ z C _ => ∑ w ∈ U, r z w * lossRow (linePath K₀ K₁ s) Λ U C w) :=
    continuous_cutDensity (continuous_linePath K₀ K₁) _ Λ U fun _ _ _ z C _ =>
      continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_lossRow (continuous_linePath K₀ K₁) Λ U C w)
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s => ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, r z w * J4 (linePath K₀ K₁ s) Λ a z w b)
      (∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, r z w *
        ∑ e ∈ edges Λ, (K₁ e - K₀ e) * J4Resp (linePath K₀ K₁ s) Λ e a z w b) s := fun s =>
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun z _ => HasDerivAt.fun_sum fun w _ =>
      HasDerivAt.fun_sum fun b _ =>
        (hasDerivAt_J4 Λ (fun e _ => hasDerivAt_linePath K₀ K₁ e s) a z w b).const_mul (r z w)
  have hR : Continuous fun s => ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, r z w *
      ∑ e ∈ edges Λ, (K₁ e - K₀ e) * J4Resp (linePath K₀ K₁ s) Λ e a z w b :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun z _ =>
      continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun b _ =>
        continuous_const.mul (continuous_finsetSum _ fun e _ =>
          continuous_const.mul (continuous_J4Resp (continuous_linePath K₀ K₁) Λ e a z w b))
  have hint := integral_deriv_unit hd hR
  simp only [linePath_one, linePath_zero] at hint
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hL.intervalIntegrable 0 1)
    (hR.intervalIntegrable 0 1) fun s hs =>
      cutDensity_off (fun e => linePath_nonneg h₀ h₁ hs.1 e) (fun e => sub_nonneg.mpr (h₁ e))
        hU hr
  have h0 : 0 ≤ ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, r z w * J4 K₀ Λ a z w b :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun w _ =>
      Finset.sum_nonneg fun b _ => mul_nonneg (hr z w) (J4_nonneg h₀ Λ a z w b)
  unfold cutInt
  linarith

/-- **Inequality (diag).** The integral of the loss `D_C(z₀, w)` at the
endpoint `z = z₀` is at most `G₁(z₀, Y) Δ(z₀, w)`. -/
theorem cutInt_diag {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    {Λ U : Finset V} (hU : U ⊆ Λ) {z₀ : V} (hz₀ : z₀ ∈ U) {w : V} (hw : w ∈ Λ) :
    cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ => if z = z₀ then
        pair (linePath K₀ K₁ s) Λ z₀ w - pair (linePath K₀ K₁ s) (Λ \ C) z₀ w else 0) ≤
      (∑ a ∈ U, pair K₁ Λ a z₀) * (pair K₁ Λ z₀ w - pair K₀ Λ z₀ w) := by
  have hL : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ z C _ => if z = z₀ then
        pair (linePath K₀ K₁ s) Λ z₀ w - pair (linePath K₀ K₁ s) (Λ \ C) z₀ w else 0) :=
    continuous_cutDensity (continuous_linePath K₀ K₁) _ Λ U fun _ _ _ z C _ =>
      continuous_if_const _
        (fun _ => (continuous_pair_coupling (continuous_linePath K₀ K₁) Λ z₀ w).sub
          (continuous_pair_coupling (continuous_linePath K₀ K₁) (Λ \ C) z₀ w))
        fun _ => continuous_const
  have hR : Continuous fun s => (∑ a ∈ U, pair K₁ Λ a z₀) *
      ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e z₀ w :=
    continuous_const.mul (continuous_finsetSum _ fun e _ =>
      continuous_const.mul (continuous_pairResp (continuous_linePath K₀ K₁) Λ e z₀ w))
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
        (fun _ _ _ z C _ => if z = z₀ then
          pair (linePath K₀ K₁ s) Λ z₀ w - pair (linePath K₀ K₁ s) (Λ \ C) z₀ w else 0) ≤
      (∑ a ∈ U, pair K₁ Λ a z₀) *
        ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e z₀ w := by
    intro s hs
    have hKs : ∀ e, 0 ≤ linePath K₀ K₁ s e := fun e => linePath_nonneg h₀ h₁ hs.1 e
    refine (cutDensity_diag hKs (fun e => sub_nonneg.mpr (h₁ e)) hU hz₀ hw).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · exact Finset.sum_le_sum fun a _ =>
        pair_mono_coupling hKs (fun e => linePath_le h₁ hs.2 e) Λ a z₀
    · exact Finset.sum_nonneg fun e _ =>
        mul_nonneg (sub_nonneg.mpr (h₁ e)) (pairResp_nonneg hKs Λ e z₀ w)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hL.intervalIntegrable 0 1)
    (hR.intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_const_mul, integral_pairResp] at hmono
  exact hmono

/-- **Cauchy–Schwarz for the measure.** -/
theorem cutInt_sq_le {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    (Λ U : Finset V) {Z : ℝ → V → V → V → V → Finset V → Finset V → ℝ} (hZ : CutCont Z) :
    cutInt K₀ K₁ Λ U Z ^ 2 ≤ cutInt K₀ K₁ Λ U (fun _ _ _ _ _ _ _ => 1) *
      cutInt K₀ K₁ Λ U (fun s u v a z C C' => Z s u v a z C C' ^ 2) := by
  have hZ2 : CutCont fun s u v a z C C' => Z s u v a z C C' ^ 2 :=
    fun u v a z C C' => (hZ u v a z C C').pow 2
  have key : ∀ c : ℝ, 0 ≤ cutInt K₀ K₁ Λ U (fun _ _ _ _ _ _ _ => 1) * (c * c) +
      (-2 * cutInt K₀ K₁ Λ U Z) * c +
      cutInt K₀ K₁ Λ U (fun s u v a z C C' => Z s u v a z C C' ^ 2) := by
    intro c
    have hpos : 0 ≤ cutInt K₀ K₁ Λ U (fun s u v a z C C' => Z s u v a z C C' ^ 2 +
        ((-2 * c) * Z s u v a z C C' + c ^ 2 * 1)) :=
      cutInt_nonneg h₀ h₁ Λ U fun s _ u v a z C C' => by
        nlinarith [sq_nonneg (Z s u v a z C C' - c)]
    have hF' : CutCont fun s u v a z C C' => (-2 * c) * Z s u v a z C C' :=
      fun u v a z C C' => continuous_const.mul (hZ u v a z C C')
    have hG' : CutCont fun (_ : ℝ) (_ _ _ _ : V) (_ _ : Finset V) => c ^ 2 * (1 : ℝ) :=
      fun _ _ _ _ _ _ => continuous_const
    have hG : CutCont fun s u v a z C C' => (-2 * c) * Z s u v a z C C' + c ^ 2 * 1 :=
      fun u v a z C C' => (hF' u v a z C C').add (hG' u v a z C C')
    have e1 : cutInt K₀ K₁ Λ U (fun s u v a z C C' => Z s u v a z C C' ^ 2 +
        ((-2 * c) * Z s u v a z C C' + c ^ 2 * 1)) =
        cutInt K₀ K₁ Λ U (fun s u v a z C C' => Z s u v a z C C' ^ 2) +
          ((-2 * c) * cutInt K₀ K₁ Λ U Z +
            c ^ 2 * cutInt K₀ K₁ Λ U (fun _ _ _ _ _ _ _ => 1)) := by
      rw [cutInt_add K₀ K₁ Λ U hZ2 hG, cutInt_add K₀ K₁ Λ U hF' hG', cutInt_const_mul,
        cutInt_const_mul]
    rw [e1] at hpos
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

end HigherVoa.Ising
