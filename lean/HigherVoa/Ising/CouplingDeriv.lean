module

public import HigherVoa.Ising.BondResponse
public import HigherVoa.Ising.FreeState
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Derivatives in the couplings and the monotonicity of the fourth cumulant

Section 8 uses two consequences of Lemma 8.1.

* The responses of `HigherVoa.Ising.BondResponse` are derivatives. Along a
  differentiable path of couplings, a spin product has the derivative
  `∑_e K'_e (⟨σ_A σ_e⟩ - ⟨σ_A⟩ ⟨σ_e⟩)`, and the pair function, the four-point
  function and the fourth cumulant `J` have the derivatives
  `∑_e K'_e M_e`, and so on.
* `0 ≤ J_D ≤ J_c`: with ferromagnetic couplings `J` does not decrease when
  couplings are increased or sites are added, and on a finite region it is
  at most the `J` of the free state with larger couplings. Every term of
  (four) is nonnegative, so `J` has a nonnegative derivative along the
  linear path between two families of couplings.

## Main statements

* `Ising.hasDerivAt_corr`, `Ising.hasDerivAt_pair`, `Ising.hasDerivAt_J4`.
* `Ising.J4_mono_coupling`, `Ising.J4_mono_region`.
* `Ising.J4_le_J4Inf_of_le`: `J_D ≤ J_c`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### The derivative of a spin sum -/

theorem not_isDiag_of_mem_edges {Λ : Finset V} {e : Sym2 V} (he : e ∈ edges Λ) : ¬ e.IsDiag :=
  (mem_filter.mp he).2

theorem toFinset_subset_of_mem_edges {Λ : Finset V} {e : Sym2 V} (he : e ∈ edges Λ) :
    e.toFinset ⊆ Λ := fun _ hx => mem_of_mem_edges he (Sym2.mem_toFinset.mp hx)

/-- `σ_A σ_x σ_y = σ_{A ∆ {x, y}}` for an edge `x y`. -/
theorem prod_spin_mul_bond (S A : Finset V) {e : Sym2 V} (he : ¬ e.IsDiag) :
    (∏ x ∈ A, spin S x) * bond S e = ∏ x ∈ A ∆ e.toFinset, spin S x := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := fun h => he (Sym2.mk_isDiag_iff.mpr h)
    rw [Sym2.toFinset_mk_eq, ← prod_spin_mul, Finset.prod_pair hxy, bond_mk]

theorem hasDerivAt_energy {K : ℝ → Sym2 V → ℝ} {K' : Sym2 V → ℝ} {s : ℝ} (Λ S : Finset V)
    (hK : ∀ e ∈ edges Λ, HasDerivAt (fun t => K t e) (K' e) s) :
    HasDerivAt (fun t => energy (K t) Λ S) (∑ e ∈ edges Λ, K' e * bond S e) s := by
  unfold energy
  exact HasDerivAt.fun_sum fun e he => (hK e he).mul_const (bond S e)

theorem hasDerivAt_spinSum {K : ℝ → Sym2 V → ℝ} {K' : Sym2 V → ℝ} {s : ℝ} (Λ A : Finset V)
    (hK : ∀ e ∈ edges Λ, HasDerivAt (fun t => K t e) (K' e) s) :
    HasDerivAt (fun t => spinSum (K t) Λ A)
      (∑ e ∈ edges Λ, K' e * spinSum (K s) Λ (A ∆ e.toFinset)) s := by
  have h1 : HasDerivAt (fun t => spinSum (K t) Λ A)
      (∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) *
        (Real.exp (energy (K s) Λ S) * ∑ e ∈ edges Λ, K' e * bond S e)) s := by
    unfold spinSum
    exact HasDerivAt.fun_sum fun S _ => ((hasDerivAt_energy Λ S hK).exp).const_mul _
  refine h1.congr_deriv ?_
  unfold spinSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun S _ => ?_
  rw [← prod_spin_mul_bond S A (not_isDiag_of_mem_edges he)]
  ring

/-- **The derivative of a spin product along a path of couplings.** -/
theorem hasDerivAt_corr {K : ℝ → Sym2 V → ℝ} {K' : Sym2 V → ℝ} {s : ℝ} (Λ A : Finset V)
    (hK : ∀ e ∈ edges Λ, HasDerivAt (fun t => K t e) (K' e) s) :
    HasDerivAt (fun t => corr (K t) Λ A) (∑ e ∈ edges Λ, K' e * corrResp (K s) Λ e A) s := by
  by_cases hA : A ⊆ Λ
  · have hz := (spinSum_empty_pos (K s) Λ).ne'
    have hq := (hasDerivAt_spinSum Λ A hK).div (hasDerivAt_spinSum Λ ∅ hK) hz
    have hfun : (fun t => corr (K t) Λ A) = fun t => spinSum (K t) Λ A / spinSum (K t) Λ ∅ :=
      funext fun t => corr_of_subset (K t) hA
    rw [hfun]
    refine hq.congr_deriv ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun e he => ?_
    have hT := toFinset_subset_of_mem_edges he
    have hbot : (∅ : Finset V) ∆ e.toFinset = e.toFinset := by
      rw [← Finset.bot_eq_empty, bot_symmDiff]
    rw [corrResp, corr_of_subset _ (symmDiff_subset hA hT), corr_of_subset _ hA,
      corr_of_subset _ hT, hbot]
    field_simp
  · have hfun : (fun t => corr (K t) Λ A) = fun _ => (0 : ℝ) :=
      funext fun t => corr_of_not_subset (K t) hA
    have hzero : ∑ e ∈ edges Λ, K' e * corrResp (K s) Λ e A = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hT := toFinset_subset_of_mem_edges he
      have hA' : ¬ A ∆ e.toFinset ⊆ Λ := fun h => hA (by
        have h2 := symmDiff_subset h hT
        rwa [symmDiff_symmDiff_cancel_right] at h2)
      rw [corrResp, corr_of_not_subset _ hA', corr_of_not_subset _ hA]
      ring
    rw [hfun, hzero]
    exact hasDerivAt_const s 0

/-- The derivative of the pair function: `∑_e K'_e M_e(a, z)`. -/
theorem hasDerivAt_pair {K : ℝ → Sym2 V → ℝ} {K' : Sym2 V → ℝ} {s : ℝ} (Λ : Finset V)
    (hK : ∀ e ∈ edges Λ, HasDerivAt (fun t => K t e) (K' e) s) (a z : V) :
    HasDerivAt (fun t => pair (K t) Λ a z) (∑ e ∈ edges Λ, K' e * pairResp (K s) Λ e a z) s := by
  by_cases h : a ∈ Λ ∧ z ∈ Λ
  · have hfun : (fun t => pair (K t) Λ a z) = fun t => corr (K t) Λ ({a} ∆ {z}) :=
      funext fun t => pair_of_mem (K t) h.1 h.2
    have hsum : ∑ e ∈ edges Λ, K' e * pairResp (K s) Λ e a z =
        ∑ e ∈ edges Λ, K' e * corrResp (K s) Λ e ({a} ∆ {z}) :=
      Finset.sum_congr rfl fun e _ => by rw [pairResp, ite_eq_left h]
    rw [hfun, hsum]
    exact hasDerivAt_corr Λ _ hK
  · have hfun : (fun t => pair (K t) Λ a z) = fun _ => (0 : ℝ) := funext fun t => by
      unfold pair
      rw [ite_eq_right h]
    have hsum : ∑ e ∈ edges Λ, K' e * pairResp (K s) Λ e a z = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [pairResp, ite_eq_right h, mul_zero]
    rw [hfun, hsum]
    exact hasDerivAt_const s 0

/-- The derivative of the four-point function. -/
theorem hasDerivAt_four {K : ℝ → Sym2 V → ℝ} {K' : Sym2 V → ℝ} {s : ℝ} (Λ : Finset V)
    (hK : ∀ e ∈ edges Λ, HasDerivAt (fun t => K t e) (K' e) s) (a z w b : V) :
    HasDerivAt (fun t => four (K t) Λ a z w b)
      (∑ e ∈ edges Λ, K' e * fourResp (K s) Λ e a z w b) s := by
  by_cases h : a ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ ∧ b ∈ Λ
  · have hfun : (fun t => four (K t) Λ a z w b) =
        fun t => corr (K t) Λ ({a} ∆ {z} ∆ {w} ∆ {b}) :=
      funext fun t => four_of_mem (K t) h.1 h.2.1 h.2.2.1 h.2.2.2
    have hsum : ∑ e ∈ edges Λ, K' e * fourResp (K s) Λ e a z w b =
        ∑ e ∈ edges Λ, K' e * corrResp (K s) Λ e ({a} ∆ {z} ∆ {w} ∆ {b}) :=
      Finset.sum_congr rfl fun e _ => by rw [fourResp, ite_eq_left h]
    rw [hfun, hsum]
    exact hasDerivAt_corr Λ _ hK
  · have hfun : (fun t => four (K t) Λ a z w b) = fun _ => (0 : ℝ) := funext fun t => by
      unfold four
      rw [ite_eq_right h]
    have hsum : ∑ e ∈ edges Λ, K' e * fourResp (K s) Λ e a z w b = 0 :=
      Finset.sum_eq_zero fun e _ => by rw [fourResp, ite_eq_right h, mul_zero]
    rw [hfun, hsum]
    exact hasDerivAt_const s 0

/-- **The derivative of the fourth cumulant** `J` along a path of couplings:
`∑_e K'_e J4Resp_e`. With `Ising.J4Resp_eq` this is (four) of Lemma 8.1 as a
statement about derivatives. -/
theorem hasDerivAt_J4 {K : ℝ → Sym2 V → ℝ} {K' : Sym2 V → ℝ} {s : ℝ} (Λ : Finset V)
    (hK : ∀ e ∈ edges Λ, HasDerivAt (fun t => K t e) (K' e) s) (a z w b : V) :
    HasDerivAt (fun t => J4 (K t) Λ a z w b)
      (∑ e ∈ edges Λ, K' e * J4Resp (K s) Λ e a z w b) s := by
  have h := ((((hasDerivAt_pair Λ hK a z).mul (hasDerivAt_pair Λ hK w b)).add
    ((hasDerivAt_pair Λ hK a w).mul (hasDerivAt_pair Λ hK z b))).add
    ((hasDerivAt_pair Λ hK a b).mul (hasDerivAt_pair Λ hK z w))).sub
    (hasDerivAt_four Λ hK a z w b) |>.div_const 2
  refine HasDerivAt.congr_deriv (f := fun t => J4 (K t) Λ a z w b) h ?_
  unfold J4Resp
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ => by ring

/-! ### The linear path between two families of couplings -/

/-- The linear path of couplings from `K` to `K'`. -/
def linePath (K K' : Sym2 V → ℝ) (t : ℝ) (e : Sym2 V) : ℝ := K e + t * (K' e - K e)

omit [DecidableEq V] in
theorem linePath_zero (K K' : Sym2 V → ℝ) : linePath K K' 0 = K := by
  funext e
  simp [linePath]

omit [DecidableEq V] in
theorem linePath_one (K K' : Sym2 V → ℝ) : linePath K K' 1 = K' := by
  funext e
  simp [linePath]

omit [DecidableEq V] in
theorem hasDerivAt_linePath (K K' : Sym2 V → ℝ) (e : Sym2 V) (t : ℝ) :
    HasDerivAt (fun t => linePath K K' t e) (K' e - K e) t := by
  unfold linePath
  have h := ((hasDerivAt_id t).mul_const (K' e - K e)).const_add (K e)
  simpa using h

omit [DecidableEq V] in
theorem linePath_nonneg {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hKK' : ∀ e, K e ≤ K' e) {t : ℝ}
    (ht : 0 ≤ t) (e : Sym2 V) : 0 ≤ linePath K K' t e :=
  add_nonneg (hK e) (mul_nonneg ht (sub_nonneg.mpr (hKK' e)))

/-! ### Monotonicity of the fourth cumulant -/

theorem J4_eq_zero_of_not_mem (K : Sym2 V → ℝ) {Λ : Finset V} {a z w b : V}
    (h : ¬ (a ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ ∧ b ∈ Λ)) : J4 K Λ a z w b = 0 := by
  unfold J4 pair four
  by_cases ha : a ∈ Λ <;> by_cases hz : z ∈ Λ <;> by_cases hw : w ∈ Λ <;>
    by_cases hb : b ∈ Λ <;> simp_all

/-- **Monotonicity of `J` in the couplings.** With ferromagnetic couplings
the fourth cumulant `J = -U₄/2` of four sites does not decrease when
couplings are increased. -/
theorem J4_mono_coupling {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hKK' : ∀ e, K e ≤ K' e)
    (Λ : Finset V) (a z w b : V) : J4 K Λ a z w b ≤ J4 K' Λ a z w b := by
  by_cases h : a ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ ∧ b ∈ Λ
  · obtain ⟨ha, hz, hw, hb⟩ := h
    have hder : ∀ t : ℝ, HasDerivAt (fun t => J4 (linePath K K' t) Λ a z w b)
        (∑ e ∈ edges Λ, (K' e - K e) * J4Resp (linePath K K' t) Λ e a z w b) t := fun t =>
      hasDerivAt_J4 Λ (fun e _ => hasDerivAt_linePath K K' e t) a z w b
    have hnn : ∀ t : ℝ, 0 ≤ t →
        0 ≤ ∑ e ∈ edges Λ, (K' e - K e) * J4Resp (linePath K K' t) Λ e a z w b := by
      intro t ht
      refine Finset.sum_nonneg fun e he => mul_nonneg (sub_nonneg.mpr (hKK' e)) ?_
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv, huv⟩ := mk_mem_edges.mp he
        exact J4Resp_nonneg (linePath_nonneg hK hKK' ht) huv hu hv ha hz hw hb
    have hmono : MonotoneOn (fun t => J4 (linePath K K' t) Λ a z w b) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hder t).continuousAt.continuousWithinAt)
        (fun t _ => (hder t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(hder t).deriv]
      exact hnn t (interior_subset ht).1
    have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    simpa only [linePath_zero, linePath_one] using h01
  · rw [J4_eq_zero_of_not_mem K h, J4_eq_zero_of_not_mem K' h]

theorem pair_restrict (K : Sym2 V → ℝ) {Λ Λ' : Finset V} (h : Λ ⊆ Λ') {x y : V} (hx : x ∈ Λ)
    (hy : y ∈ Λ) :
    pair (fun e => if e ∈ edges Λ then K e else 0) Λ' x y = pair K Λ x y := by
  rw [pair_of_mem _ (h hx) (h hy), pair_of_mem K hx hy, corr_restrict K h (pair_subset hx hy)]

theorem four_restrict (K : Sym2 V → ℝ) {Λ Λ' : Finset V} (h : Λ ⊆ Λ') {x y z w : V} (hx : x ∈ Λ)
    (hy : y ∈ Λ) (hz : z ∈ Λ) (hw : w ∈ Λ) :
    four (fun e => if e ∈ edges Λ then K e else 0) Λ' x y z w = four K Λ x y z w := by
  rw [four_of_mem _ (h hx) (h hy) (h hz) (h hw), four_of_mem K hx hy hz hw,
    corr_restrict K h (four_subset hx hy hz hw)]

/-- **Monotonicity of `J` in the region.** With ferromagnetic couplings, and
the convention that `J` vanishes when a site is outside the region, `J` does
not decrease when sites are added. -/
theorem J4_mono_region {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ Λ' : Finset V} (h : Λ ⊆ Λ')
    (a z w b : V) : J4 K Λ a z w b ≤ J4 K Λ' a z w b := by
  by_cases hm : a ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ ∧ b ∈ Λ
  · obtain ⟨ha, hz, hw, hb⟩ := hm
    have hres : J4 (fun e => if e ∈ edges Λ then K e else 0) Λ' a z w b = J4 K Λ a z w b := by
      unfold J4
      rw [pair_restrict K h ha hz, pair_restrict K h hw hb, pair_restrict K h ha hw,
        pair_restrict K h hz hb, pair_restrict K h ha hb, pair_restrict K h hz hw,
        four_restrict K h ha hz hw hb]
    rw [← hres]
    refine J4_mono_coupling (fun e => ?_) (fun e => ?_) Λ' a z w b
    · split_ifs
      · exact hK e
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact hK e
  · rw [J4_eq_zero_of_not_mem K hm]
    exact J4_nonneg hK Λ' a z w b

/-- On a finite region `J` is at most the `J` of the free state. -/
theorem J4_le_J4Inf {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (a z w b : V) :
    J4 K Λ a z w b ≤ J4Inf K a z w b :=
  Monotone.ge_of_tendsto (f := fun Λ : Finset V => J4 K Λ a z w b)
    (fun _ _ h => J4_mono_region hK h a z w b) (tendsto_J4 hK a z w b) Λ

/-- `J` of the free state does not decrease when ferromagnetic couplings are
increased. -/
theorem J4Inf_mono_coupling {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hKK' : ∀ e, K e ≤ K' e)
    (a z w b : V) : J4Inf K a z w b ≤ J4Inf K' a z w b :=
  le_of_tendsto_of_tendsto' (tendsto_J4 hK a z w b)
    (tendsto_J4 (fun e => (hK e).trans (hKK' e)) a z w b)
    fun Λ => J4_mono_coupling hK hKK' Λ a z w b

/-- **`0 ≤ J_D ≤ J_c`.** The fourth cumulant of a finite region with
ferromagnetic couplings at most those of `K'`, with the convention for sites
outside the region, is at most the fourth cumulant of the free state of
`K'`. -/
theorem J4_le_J4Inf_of_le {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hKK' : ∀ e, K e ≤ K' e)
    (Λ : Finset V) (a z w b : V) : J4 K Λ a z w b ≤ J4Inf K' a z w b :=
  (J4_le_J4Inf hK Λ a z w b).trans (J4Inf_mono_coupling hK hKK' a z w b)

end HigherVoa.Ising
