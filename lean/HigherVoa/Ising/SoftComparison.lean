module

public import HigherVoa.Ising.CutEndpoint
public import HigherVoa.Ising.Penalized

/-!
# The second direction of the variance comparison

This file derives the finite inequality for Theorem 10.1 from the conclusions
of Lemma 9.1.

Notation. `c = t / X`. `penForm K Λ U S c f` is `P_t(f, f)` for the pair
function of the region `Λ` compressed to the box `U`, with `E` the indicator
of the shell `S`; `residual K Λ U S c f` is `W_t = f − (t/X) E P_t f`, zero
outside the box; `penRow` is `P_t f` and `penEntry` the entries of `P_t`.
`shellExp c S C` is `exp(−t |C ∩ S| / X)` and `clockRow K Λ U S c f v` is
`∑_z f_z B(v,z) E^{vz,0} exp(−t |C_{vz} ∩ S| / X)`, the right side of (clock)
summed against the test.

## Main statements

* `pairMat_psd`: the pair function is positive semidefinite, so `P_t`
  exists for every `t ≥ 0`, also on a region with deleted sites.
* `hasDerivAt_penForm`, `penForm_sub_eq_cutInt`: formula (soft) along the
  path and its integral, `P_t¹(f,f) − P_t⁰(f,f) = ∫ (W_t)_a (W_t)_z dν`.
* `cutDensity_exchange_split`: the identity (exchange), from the symmetry
  of the joint law of the two components before any conditioning.
* `abs_residual_sub_le`: changing the graph for the second row.
* `sum_markMean_second`: a single conditional sum, `∑_z B(v,z)(W_t^H)_z =
  (P_t^H f)_v` against the conditional sum of the clock term.
* `abs_cutDensity_soft_le`, `abs_penForm_sub_le`: Theorem 10.1 with an
  explicit error, at fixed couplings and integrated along the path.
* `neg_le_penForm_sub`: the lower bound on the increment for `f ≥ 0`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### The pair function is positive semidefinite -/

theorem prod_spin_symmDiff_pair (S : Finset V) (a z : V) :
    ∏ x ∈ ({a} : Finset V) ∆ {z}, spin S x = spin S a * spin S z := by
  by_cases h : a = z
  · subst h
    rw [symmDiff_self, Finset.bot_eq_empty, Finset.prod_empty]
    rcases spin_eq_one_or S a with h | h <;> rw [h] <;> norm_num
  · have e : ({a} : Finset V) ∆ {z} = {a, z} := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (h1 | h1)
        · exact Or.inl ⟨h1, fun h2 => h (h1.symm.trans h2)⟩
        · exact Or.inr ⟨h1, fun h2 => h (h2.symm.trans h1)⟩
    rw [e, Finset.prod_pair h]

/-- The pair function of a region is positive semidefinite:
`∑ x_a x_z G(a,z) = ⟨(∑ x_a σ_a)²⟩`, the sum over the sites of the region. -/
theorem sum_mul_pair_nonneg (K : Sym2 V → ℝ) (Λ T : Finset V) (x : V → ℝ) :
    0 ≤ ∑ a ∈ T, ∑ z ∈ T, x a * x z * pair K Λ a z := by
  obtain ⟨y, hy⟩ : ∃ y : V → ℝ, y = fun a => if a ∈ Λ then x a else 0 := ⟨_, rfl⟩
  have hy1 : ∀ a, a ∈ Λ → y a = x a := fun a ha => by rw [hy]; exact ite_eq_left ha
  have hy0 : ∀ a, a ∉ Λ → y a = 0 := fun a ha => by rw [hy]; exact ite_eq_right ha
  have hterm : ∀ a z, x a * x z * pair K Λ a z =
      (∑ S ∈ Λ.powerset, y a * spin S a * (y z * spin S z) * Real.exp (energy K Λ S)) /
        spinSum K Λ ∅ := by
    intro a z
    by_cases ha : a ∈ Λ
    · by_cases hz : z ∈ Λ
      · have hsub : ({a} : Finset V) ∆ {z} ⊆ Λ := by
          intro w hw
          rcases Finset.mem_symmDiff.mp hw with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [Finset.mem_singleton.mp h1]
            exact ha
          · rw [Finset.mem_singleton.mp h1]
            exact hz
        rw [pair_of_mem K ha hz, corr_of_subset K hsub, spinSum, hy1 a ha, hy1 z hz,
          ← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [prod_spin_symmDiff_pair]
        ring
      · have h0 : pair K Λ a z = 0 := pair_of_notMem K fun h => hz h.2
        rw [h0, mul_zero, hy0 z hz]
        simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_div]
    · have h0 : pair K Λ a z = 0 := pair_of_notMem K fun h => ha h.1
      rw [h0, mul_zero, hy0 a ha]
      simp only [zero_mul, Finset.sum_const_zero, zero_div]
  have hsq : ∀ S, (∑ a ∈ T, y a * spin S a) ^ 2 * Real.exp (energy K Λ S) =
      ∑ a ∈ T, ∑ z ∈ T, y a * spin S a * (y z * spin S z) * Real.exp (energy K Λ S) := by
    intro S
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
  have hmain : ∑ a ∈ T, ∑ z ∈ T, x a * x z * pair K Λ a z =
      (∑ S ∈ Λ.powerset, (∑ a ∈ T, y a * spin S a) ^ 2 * Real.exp (energy K Λ S)) /
        spinSum K Λ ∅ := by
    calc ∑ a ∈ T, ∑ z ∈ T, x a * x z * pair K Λ a z
        = ∑ a ∈ T, ∑ z ∈ T, (∑ S ∈ Λ.powerset,
            y a * spin S a * (y z * spin S z) * Real.exp (energy K Λ S)) / spinSum K Λ ∅ :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => hterm a z
      _ = (∑ a ∈ T, ∑ z ∈ T, ∑ S ∈ Λ.powerset,
            y a * spin S a * (y z * spin S z) * Real.exp (energy K Λ S)) / spinSum K Λ ∅ := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun a _ => (Finset.sum_div _ _ _).symm
      _ = (∑ S ∈ Λ.powerset, ∑ a ∈ T, ∑ z ∈ T,
            y a * spin S a * (y z * spin S z) * Real.exp (energy K Λ S)) / spinSum K Λ ∅ := by
          congr 1
          calc ∑ a ∈ T, ∑ z ∈ T, ∑ S ∈ Λ.powerset,
                y a * spin S a * (y z * spin S z) * Real.exp (energy K Λ S)
              = ∑ a ∈ T, ∑ S ∈ Λ.powerset, ∑ z ∈ T,
                  y a * spin S a * (y z * spin S z) * Real.exp (energy K Λ S) :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun S _ => (hsq S).symm
  rw [hmain]
  exact div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (spinSum_empty_pos K Λ).le

/-! ### Matrices on the box -/

/-- A function on the box extended by zero. -/
def extend0 (U : Finset V) (x : U → ℝ) (a : V) : ℝ := if h : a ∈ U then x ⟨a, h⟩ else 0

theorem extend0_coe (U : Finset V) (x : U → ℝ) (a : U) : extend0 U x a = x a := by
  unfold extend0
  rw [dite_eq_left a.2]

omit [DecidableEq V] in
theorem sum_coe_sum_coe (U : Finset V) (F : V → V → ℝ) :
    ∑ a : U, ∑ z : U, F a z = ∑ a ∈ U, ∑ z ∈ U, F a z := by
  have h1 : ∀ a : V, ∑ z : U, F a z = ∑ z ∈ U, F a z := fun a =>
    Finset.sum_coe_sort U (fun z => F a z)
  have h2 : ∑ a : U, ∑ z ∈ U, F a z = ∑ a ∈ U, ∑ z ∈ U, F a z :=
    Finset.sum_coe_sort U (fun a => ∑ z ∈ U, F a z)
  rw [← h2]
  exact Finset.sum_congr rfl fun a _ => h1 a

/-- The pair function of the region `Λ` compressed to the box `U`. -/
def pairMat (K : Sym2 V → ℝ) (Λ U : Finset V) : Matrix U U ℝ := fun a z => pair K Λ a z

/-- The indicator of the shell `S` on the box. -/
def shellVec (U S : Finset V) : U → ℝ := fun a => if (a : V) ∈ S then 1 else 0

theorem shellVec_nonneg (U S : Finset V) (a : U) : 0 ≤ shellVec U S a := by
  unfold shellVec
  split_ifs <;> norm_num

theorem shellVec_le_one (U S : Finset V) (a : U) : shellVec U S a ≤ 1 := by
  unfold shellVec
  split_ifs <;> norm_num

theorem pairMat_transpose (K : Sym2 V → ℝ) (Λ U : Finset V) :
    (pairMat K Λ U)ᵀ = pairMat K Λ U := by
  ext a z
  exact pair_comm K Λ z a

theorem pairMat_psd (K : Sym2 V → ℝ) (Λ U : Finset V) (x : U → ℝ) :
    0 ≤ x ⬝ᵥ pairMat K Λ U *ᵥ x := by
  have h := sum_mul_pair_nonneg K Λ U (extend0 U x)
  have e : x ⬝ᵥ pairMat K Λ U *ᵥ x =
      ∑ a : U, ∑ z : U, extend0 U x a * extend0 U x z * pair K Λ a z := by
    change ∑ a : U, x a * ∑ z : U, pair K Λ a z * x z = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [extend0_coe, extend0_coe]
    ring
  rw [e, sum_coe_sum_coe U (fun a z => extend0 U x a * extend0 U x z * pair K Λ a z)]
  exact h

/-- `1 + c G E` is invertible on every region, for every `c ≥ 0`. -/
theorem penMat_det_ne_zero (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c) :
    (1 + c • (pairMat K Λ U * diagonal (shellVec U S))).det ≠ 0 :=
  det_one_add_ne_zero hc (pairMat_psd K Λ U) (shellVec_nonneg U S)

/-- The matrix `P_t` of the region `Λ` on the box `U`, with `c = t / X`. -/
def penMat (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) : Matrix U U ℝ :=
  pen c (pairMat K Λ U) (diagonal (shellVec U S))

/-- `P_t(f, f)`. -/
def penForm (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) : ℝ :=
  (fun a : U => f a) ⬝ᵥ penMat K Λ U S c *ᵥ (fun a : U => f a)

/-- The entries of `P_t`, zero outside the box. -/
def penEntry (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (a z : V) : ℝ :=
  if h : a ∈ U ∧ z ∈ U then penMat K Λ U S c ⟨a, h.1⟩ ⟨z, h.2⟩ else 0

/-- `(P_t f)_v`, zero outside the box. -/
def penRow (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) (v : V) : ℝ :=
  if h : v ∈ U then (penMat K Λ U S c *ᵥ fun a : U => f a) ⟨v, h⟩ else 0

/-- `W_t = f − (t/X) E P_t f`, zero outside the box. -/
def residual (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) (a : V) : ℝ :=
  if h : a ∈ U then
    resid c (pairMat K Λ U) (diagonal (shellVec U S)) (fun b : U => f b) ⟨a, h⟩ else 0

theorem residual_of_mem (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) {a : V}
    (h : a ∈ U) : residual K Λ U S c f a =
      resid c (pairMat K Λ U) (diagonal (shellVec U S)) (fun b : U => f b) ⟨a, h⟩ := by
  unfold residual
  rw [dite_eq_left h]

theorem residual_coe (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) (a : U) :
    residual K Λ U S c f a =
      resid c (pairMat K Λ U) (diagonal (shellVec U S)) (fun b : U => f b) a :=
  residual_of_mem K Λ U S c f a.2

theorem penEntry_of_mem (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) {a z : V} (ha : a ∈ U)
    (hz : z ∈ U) : penEntry K Λ U S c a z = penMat K Λ U S c ⟨a, ha⟩ ⟨z, hz⟩ := by
  unfold penEntry
  rw [dite_eq_left ⟨ha, hz⟩]

theorem penRow_of_mem (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) {v : V}
    (h : v ∈ U) : penRow K Λ U S c f v = (penMat K Λ U S c *ᵥ fun a : U => f a) ⟨v, h⟩ := by
  unfold penRow
  rw [dite_eq_left h]

theorem continuous_pairMat {ι : Type*} [TopologicalSpace ι] {K : ι → Sym2 V → ℝ}
    (hK : ∀ e, Continuous fun t => K t e) (Λ U : Finset V) :
    Continuous fun t => pairMat (K t) Λ U :=
  continuous_matrix fun a z => continuous_pair_coupling hK Λ a z

theorem continuous_residual {ι : Type*} [TopologicalSpace ι] {K : ι → Sym2 V → ℝ}
    (hK : ∀ e, Continuous fun t => K t e) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c) (f : V → ℝ)
    (a : V) : Continuous fun t => residual (K t) Λ U S c f a := by
  by_cases h : a ∈ U
  · have h1 := continuous_resid (continuous_pairMat hK Λ U) c (diagonal (shellVec U S))
      (fun t => penMat_det_ne_zero (K t) Λ U S hc) (fun b : U => f b)
    have h2 := (continuous_apply (⟨a, h⟩ : U)).comp h1
    have e : (fun t => residual (K t) Λ U S c f a) = fun t =>
        resid c (pairMat (K t) Λ U) (diagonal (shellVec U S)) (fun b : U => f b) ⟨a, h⟩ :=
      funext fun t => residual_of_mem (K t) Λ U S c f h
    rw [e]
    exact h2
  · have e : (fun t => residual (K t) Λ U S c f a) = fun _ => 0 := by
      funext t
      unfold residual
      rw [dite_eq_right h]
    rw [e]
    exact continuous_const

/-- **A single conditional sum**: `∑_z G(v,z) (W_t)_z = (P_t f)_v` for `v`
in the box. -/
theorem sum_pair_mul_residual (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c)
    (f : V → ℝ) {v : V} (hv : v ∈ U) :
    ∑ z ∈ U, pair K Λ v z * residual K Λ U S c f z = penRow K Λ U S c f v := by
  have h := congrFun (mulVec_resid (penMat_det_ne_zero K Λ U S hc) (fun b : U => f b)) ⟨v, hv⟩
  have e1 : (pairMat K Λ U *ᵥ resid c (pairMat K Λ U) (diagonal (shellVec U S))
      (fun b : U => f b)) ⟨v, hv⟩ = ∑ z ∈ U, pair K Λ v z * residual K Λ U S c f z := by
    rw [← Finset.sum_coe_sort U (fun z => pair K Λ v z * residual K Λ U S c f z)]
    change ∑ z : U, pair K Λ v z * resid c (pairMat K Λ U) (diagonal (shellVec U S))
      (fun b : U => f b) z = ∑ z : U, pair K Λ v z * residual K Λ U S c f z
    exact Finset.sum_congr rfl fun z _ => by rw [residual_coe]
  rw [← e1, h, penRow_of_mem K Λ U S c f hv]
  rfl

omit [DecidableEq V] in
/-- A quadratic form on the box written with sums over the box. -/
theorem dotProduct_mulVec_eq_sum (U : Finset V) (W : U → ℝ) (R : V → ℝ)
    (hWR : ∀ a : U, R a = W a) (D : V → V → ℝ) :
    W ⬝ᵥ (fun a z : U => D a z) *ᵥ W = ∑ a ∈ U, ∑ z ∈ U, R a * R z * D a z := by
  rw [← sum_coe_sum_coe U (fun a z => R a * R z * D a z)]
  change ∑ a : U, W a * ∑ z : U, D a z * W z = ∑ a : U, ∑ z : U, R a * R z * D a z
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hWR a, hWR z]
  ring

/-- **Formula (soft)** along the straight path of couplings. -/
theorem hasDerivAt_penForm (K₀ K₁ : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c)
    (f : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => penForm (linePath K₀ K₁ t) Λ U S c f)
      (∑ a ∈ U, ∑ z ∈ U, residual (linePath K₀ K₁ s) Λ U S c f a *
        residual (linePath K₀ K₁ s) Λ U S c f z *
          ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z) s := by
  have h := hasDerivAt_quad (G := fun t => pairMat (linePath K₀ K₁ t) Λ U)
    (G' := fun a z : U => ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z)
    (E := diagonal (shellVec U S)) (c := c) (s₀ := s)
    (fun a z => hasDerivAt_pair Λ (fun e _ => hasDerivAt_linePath K₀ K₁ e s) a z)
    (continuous_pairMat (continuous_linePath K₀ K₁) Λ U)
    (fun t => penMat_det_ne_zero (linePath K₀ K₁ t) Λ U S hc)
    (pairMat_transpose _ Λ U) (diagonal_transpose _) (fun b : U => f b)
  exact h.congr_deriv (dotProduct_mulVec_eq_sum U _ (residual (linePath K₀ K₁ s) Λ U S c f)
    (fun a => residual_coe _ Λ U S c f a)
    (fun a z => ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z))

/-- **The increment as an integral against `ν`**:
`P_t¹(f,f) − P_t⁰(f,f) = ∫ (W_t)_a (W_t)_z dν`, before the factor `1/(N X)`. -/
theorem penForm_sub_eq_cutInt (K₀ K₁ : Sym2 V → ℝ) {Λ U : Finset V} (hU : U ⊆ Λ)
    (S : Finset V) {c : ℝ} (hc : 0 ≤ c) (f : V → ℝ) :
    penForm K₁ Λ U S c f - penForm K₀ Λ U S c f =
      cutInt K₀ K₁ Λ U (fun s _ _ a z _ _ => residual (linePath K₀ K₁ s) Λ U S c f a *
        residual (linePath K₀ K₁ s) Λ U S c f z) := by
  have hcont : Continuous fun s => ∑ a ∈ U, ∑ z ∈ U, residual (linePath K₀ K₁ s) Λ U S c f a *
      residual (linePath K₀ K₁ s) Λ U S c f z *
        ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun z _ =>
      ((continuous_residual (continuous_linePath K₀ K₁) Λ U S hc f a).mul
        (continuous_residual (continuous_linePath K₀ K₁) Λ U S hc f z)).mul
        (continuous_finsetSum _ fun e _ => continuous_const.mul
          (continuous_pairResp (continuous_linePath K₀ K₁) Λ e a z))
  have h := integral_deriv_unit (fun s => hasDerivAt_penForm K₀ K₁ Λ U S hc f s) hcont
  simp only [linePath_one, linePath_zero] at h
  rw [← h]
  unfold cutInt
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact (cutDensity_marginal (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) hU
    (fun a z => residual (linePath K₀ K₁ s) Λ U S c f a *
      residual (linePath K₀ K₁ s) Λ U S c f z)).symm

/-! ### Changing the graph for the second row -/

/-- The change of `W_t` when the component `C` is removed, at a site of the
box: `|W − W^H|_z ≤ c m 1_{z ∈ S} (D_C(z,Y) + c ∑_w |P_t^H(z,w)| D_C(w,Y))`
when `|W| ≤ m` on the box. -/
theorem abs_residual_sub_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U S C : Finset V) {c : ℝ}
    (hc : 0 ≤ c) (f : V → ℝ) {m : ℝ} (hW : ∀ b ∈ U, |residual K Λ U S c f b| ≤ m) {z : V}
    (hz : z ∈ U) :
    |residual K Λ U S c f z - residual K (Λ \ C) U S c f z| ≤
      c * m * ((if z ∈ S then lossRow K Λ U C z else 0) +
        c * (if z ∈ S then ∑ w ∈ U, |penEntry K (Λ \ C) U S c z w| * lossRow K Λ U C w
          else 0)) := by
  have h := abs_resid_sub_le hc (G := pairMat K Λ U) (G' := pairMat K (Λ \ C) U)
    (d := shellVec U S) (penMat_det_ne_zero K Λ U S hc) (penMat_det_ne_zero K (Λ \ C) U S hc)
    (shellVec_nonneg U S) (shellVec_le_one U S) (fun a b => pair_outside_le hK Λ C a b)
    (fun b : U => f b) (m := m)
    (fun b => by
      rw [← residual_coe]
      exact hW b b.2) ⟨z, hz⟩
  have eℓ : ∀ w : U, ∑ b : U, (pairMat K Λ U w b - pairMat K (Λ \ C) U w b) =
      lossRow K Λ U C w := fun w =>
    Finset.sum_coe_sort U (fun b => pair K Λ w b - pair K (Λ \ C) w b)
  have eP : ∑ w : U, |pen c (pairMat K (Λ \ C) U) (diagonal (shellVec U S)) ⟨z, hz⟩ w| *
      ∑ b : U, (pairMat K Λ U w b - pairMat K (Λ \ C) U w b) =
      ∑ w ∈ U, |penEntry K (Λ \ C) U S c z w| * lossRow K Λ U C w := by
    rw [← Finset.sum_coe_sort U (fun w => |penEntry K (Λ \ C) U S c z w| * lossRow K Λ U C w)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [eℓ w, penEntry_of_mem K (Λ \ C) U S c hz w.2]
    rfl
  rw [eℓ ⟨z, hz⟩, eP] at h
  rw [residual_of_mem K Λ U S c f hz, residual_of_mem K (Λ \ C) U S c f hz]
  by_cases hzS : z ∈ S
  · have hd : shellVec U S ⟨z, hz⟩ = 1 := ite_eq_left hzS
    rw [hd, one_mul, one_mul] at h
    rw [ite_eq_left hzS, ite_eq_left hzS]
    exact h
  · have hd : shellVec U S ⟨z, hz⟩ = 0 := ite_eq_right hzS
    rw [hd, zero_mul, zero_mul] at h
    rw [ite_eq_right hzS, ite_eq_right hzS]
    exact h

/-! ### The clock term -/

/-- `exp(−c |C ∩ S|)`: with `c = t / X`, the probability that no clock on the
shell rings on `C` up to time `t`. -/
def shellExp (c : ℝ) (S C : Finset V) : ℝ := Real.exp (-(c * ((C ∩ S).card : ℝ)))

theorem shellExp_pos (c : ℝ) (S C : Finset V) : 0 < shellExp c S C := Real.exp_pos _

theorem shellExp_le_one {c : ℝ} (hc : 0 ≤ c) (S C : Finset V) : shellExp c S C ≤ 1 := by
  unfold shellExp
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hc (Nat.cast_nonneg _)))

/-- The right side of (clock) summed against the test:
`∑_z f_z G(v,z) E^{vz,0} exp(−c |C_{vz} ∩ S|)`. By (clock) it is the mean of
`(B_t f)_v` over the erasures. -/
def clockRow (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) (v : V) : ℝ :=
  ∑ z ∈ U, f z * markMean K Λ (fun H' => shellExp c S (cluster H' v)) v z

/-- The sum over the second endpoint and the second component at a fixed
first component: `∑_z G(v,z) E^{vz,0}[A (W_z − f_z e^{−c|C'∩S|})] =
A ((P_t f)_v − clockRow_v)`. -/
theorem sum_markMean_second (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c)
    (f : V → ℝ) (A : ℝ) {v : V} (hv : v ∈ U) :
    ∑ z ∈ U, markMean K Λ (fun H' => A * (residual K Λ U S c f z -
        f z * shellExp c S (cluster H' v))) v z =
      A * (penRow K Λ U S c f v - clockRow K Λ U S c f v) := by
  have hz : ∀ z, markMean K Λ (fun H' => A * (residual K Λ U S c f z -
      f z * shellExp c S (cluster H' v))) v z =
      A * (pair K Λ v z * residual K Λ U S c f z) -
        A * (f z * markMean K Λ (fun H' => shellExp c S (cluster H' v)) v z) := by
    intro z
    have e : (fun H' : Finset (Sym2 V) => A * (residual K Λ U S c f z -
        f z * shellExp c S (cluster H' v))) = fun H' =>
        A * residual K Λ U S c f z + -(A * f z) * shellExp c S (cluster H' v) := by
      funext H'
      ring
    rw [e, markMean_add K Λ (fun _ => A * residual K Λ U S c f z)
      (fun H' => -(A * f z) * shellExp c S (cluster H' v)), markMean_const,
      markMean_const_mul]
    ring
  rw [Finset.sum_congr rfl fun z _ => hz z, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_pair_mul_residual K Λ U S hc f hv, ← mul_sub]
  rfl

/-! ### Comparison of integrands with memberships -/

/-- Comparison through the sums over the second endpoint, needed only at
the varied bonds and for first endpoints in the box. -/
theorem cutDensity_le_inner' {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    (Λ U : Finset V) {F G : V → V → V → V → Finset V → Finset V → ℝ}
    (h : ∀ u v, s(u, v) ∈ edges Λ → dK s(u, v) ≠ 0 → ∀ a ∈ U, ∀ C,
      ∑ z ∈ U, markMean K (Λ \ C) (fun H' => F u v a z C (cluster H' v)) v z ≤
        ∑ z ∈ U, markMean K (Λ \ C) (fun H' => G u v a z C (cluster H' v)) v z) :
    cutDensity K dK Λ U F ≤ cutDensity K dK Λ U G := by
  rw [cutDensity_eq_inner K dK Λ U F, cutDensity_eq_inner K dK Λ U G]
  refine Finset.sum_le_sum fun e he => ?_
  by_cases hd : dK e = 0
  · rw [hd, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (hdK e)
    induction e using Sym2.ind with
    | _ u v =>
      have he' : s(v, u) ∈ edges Λ := by
        rw [Sym2.eq_swap]
        exact he
      have hd' : dK s(v, u) ≠ 0 := by
        rw [Sym2.eq_swap]
        exact hd
      rw [orientSum_mk, orientSum_mk]
      exact add_le_add
        (Finset.sum_le_sum fun a ha =>
          markMean_mono hK Λ (fun H => h u v he hd a ha (cluster H u)) u a)
        (Finset.sum_le_sum fun a ha =>
          markMean_mono hK Λ (fun H => h v u he' hd' a ha (cluster H v)) v a)

theorem cutDensity_mono' {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    (Λ U : Finset V) {F G : V → V → V → V → Finset V → Finset V → ℝ}
    (h : ∀ u v, s(u, v) ∈ edges Λ → dK s(u, v) ≠ 0 → ∀ a ∈ U, ∀ z ∈ U, ∀ C C',
      F u v a z C C' ≤ G u v a z C C') :
    cutDensity K dK Λ U F ≤ cutDensity K dK Λ U G :=
  cutDensity_le_inner' hK hdK Λ U fun u v he hd a ha C =>
    Finset.sum_le_sum fun z hz => markMean_mono hK _ (fun _ => h u v he hd a ha z hz C _) v z

theorem cutDensity_neg (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    (F : V → V → V → V → Finset V → Finset V → ℝ) :
    cutDensity K dK Λ U (fun u v a z C C' => -F u v a z C C') = -cutDensity K dK Λ U F := by
  have h := cutDensity_const_mul K dK Λ U (-1) F
  simpa only [neg_one_mul] using h

theorem cutDensity_sub (K dK : Sym2 V → ℝ) (Λ U : Finset V)
    (F G : V → V → V → V → Finset V → Finset V → ℝ) :
    cutDensity K dK Λ U (fun u v a z C C' => F u v a z C C' - G u v a z C C') =
      cutDensity K dK Λ U F - cutDensity K dK Λ U G := by
  have h := cutDensity_add K dK Λ U F (fun u v a z C C' => -G u v a z C C')
  rw [cutDensity_neg] at h
  simpa only [sub_eq_add_neg] using h

/-- A bound on the absolute value through the sums over the second
endpoint. -/
theorem abs_cutDensity_le_inner {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    (Λ U : Finset V) {F G : V → V → V → V → Finset V → Finset V → ℝ}
    (h : ∀ u v, s(u, v) ∈ edges Λ → dK s(u, v) ≠ 0 → ∀ a ∈ U, ∀ C,
      |∑ z ∈ U, markMean K (Λ \ C) (fun H' => F u v a z C (cluster H' v)) v z| ≤
        ∑ z ∈ U, markMean K (Λ \ C) (fun H' => G u v a z C (cluster H' v)) v z) :
    |cutDensity K dK Λ U F| ≤ cutDensity K dK Λ U G := by
  rw [abs_le]
  constructor
  · have h1 := cutDensity_le_inner' hK hdK Λ U (F := fun u v a z C C' => -F u v a z C C')
      (G := G) fun u v he hd a ha C => by
        have h2 := (abs_le.mp (h u v he hd a ha C)).1
        have e : ∑ z ∈ U, markMean K (Λ \ C) (fun H' => -F u v a z C (cluster H' v)) v z =
            -∑ z ∈ U, markMean K (Λ \ C) (fun H' => F u v a z C (cluster H' v)) v z := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h3 := markMean_const_mul K (Λ \ C) (-1)
            (fun H' => F u v a z C (cluster H' v)) v z
          simpa only [neg_one_mul] using h3
        rw [e]
        linarith
    rw [cutDensity_neg] at h1
    linarith
  · exact cutDensity_le_inner' hK hdK Λ U fun u v he hd a ha C =>
      (abs_le.mp (h u v he hd a ha C)).2

/-- A pointwise bound on the absolute value, at the varied bonds and for
endpoints in the box. -/
theorem abs_cutDensity_le {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    (Λ U : Finset V) {F G : V → V → V → V → Finset V → Finset V → ℝ}
    (h : ∀ u v, s(u, v) ∈ edges Λ → dK s(u, v) ≠ 0 → ∀ a ∈ U, ∀ z ∈ U, ∀ C C',
      |F u v a z C C'| ≤ G u v a z C C') :
    |cutDensity K dK Λ U F| ≤ cutDensity K dK Λ U G := by
  rw [abs_le]
  constructor
  · have h1 := cutDensity_mono' hK hdK Λ U (F := fun u v a z C C' => -F u v a z C C')
      (G := G) fun u v he hd a ha z hz C C' => by
        have h2 := (abs_le.mp (h u v he hd a ha z hz C C')).1
        linarith
    rw [cutDensity_neg] at h1
    linarith
  · exact cutDensity_mono' hK hdK Λ U fun u v he hd a ha z hz C C' =>
      (abs_le.mp (h u v he hd a ha z hz C C')).2

/-! ### The exchange identity -/

/-- **The identity (exchange)** at fixed couplings: for a deterministic `W`,
a function `r` of the first component and its endpoint, and any `W^H`,
`∫ [W_a W_z − r_a(C) r_z(C')] dν =
 ∫ [W_a + r_a(C)] [W_z − W^H_z] dν + ∫ [W_a + r_a(C)] [W^H_z − r_z(C')] dν`.
The two mixed integrals cancel under the exchange of `(u, a, C)` with
`(v, z, C')` in the joint law. -/
theorem cutDensity_exchange_split (K dK : Sym2 V → ℝ) (Λ U : Finset V) (W : V → ℝ)
    (r WH : Finset V → V → ℝ) :
    cutDensity K dK Λ U (fun _ _ a z _ _ => W a * W z) -
        cutDensity K dK Λ U (fun _ _ a z C C' => r C a * r C' z) =
      cutDensity K dK Λ U (fun _ _ a z C _ => (W a + r C a) * (W z - WH C z)) +
        cutDensity K dK Λ U (fun _ _ a z C C' => (W a + r C a) * (WH C z - r C' z)) := by
  have hx : cutDensity K dK Λ U (fun _ _ a z _ C' => W a * r C' z) =
      cutDensity K dK Λ U (fun _ _ a z C _ => r C a * W z) := by
    have h := cutDensity_exchange K dK Λ U (fun _ _ a z C _ => r C a * W z)
    have e : (fun (_ _ : V) a z (_ C' : Finset V) => W a * r C' z) =
        fun (_ _ : V) a z (_ C' : Finset V) => r C' z * W a := by
      funext _ _ a z _ C'
      ring
    rw [e]
    exact h
  have h1 := cutDensity_add K dK Λ U (fun _ _ a z C _ => (W a + r C a) * (W z - WH C z))
    (fun _ _ a z C C' => (W a + r C a) * (WH C z - r C' z))
  have h2 := cutDensity_sub K dK Λ U (fun _ _ a z _ _ => W a * W z)
    (fun _ _ a z _ C' => W a * r C' z)
  have h3 := cutDensity_sub K dK Λ U (fun _ _ a z C _ => r C a * W z)
    (fun _ _ a z C C' => r C a * r C' z)
  have h4 := cutDensity_add K dK Λ U (fun _ _ a z _ C' => W a * W z - W a * r C' z)
    (fun _ _ a z C C' => r C a * W z - r C a * r C' z)
  have e : (fun (_ _ : V) a z C C' => (W a + r C a) * (W z - WH C z) +
      (W a + r C a) * (WH C z - r C' z)) =
      fun (_ _ : V) a z C C' => W a * W z - W a * r C' z + (r C a * W z - r C a * r C' z) := by
    funext _ _ a z C C'
    ring
  rw [e, h4, h2, h3, hx] at h1
  linarith

/-! ### Theorem 10.1 at fixed couplings -/

/-- **Theorem 10.1 at fixed couplings**, with the conclusions of Lemma 9.1
as hypotheses: `hWm` is the bound on `W_t`, `hRent` with `hRrow` is (tail)
for every depleted graph, and `hrow` is (relative) with (clock) for every
depleted graph, with an error proportional to the surviving row. The
varied bonds have both ends in the box (`hcut`). -/
theorem abs_cutDensity_soft_le {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    {Λ U S : Finset V} (hcut : ∀ u v, s(u, v) ∈ edges Λ → dK s(u, v) ≠ 0 → u ∈ U ∧ v ∈ U)
    {c : ℝ} (hc : 0 ≤ c) {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {Wm : ℝ} (hWm0 : 0 ≤ Wm)
    (hWm : ∀ a ∈ U, |residual K Λ U S c f a| ≤ Wm) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ U, ∑ b ∈ U, pair K Λ w b ≤ M) {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ)
    {Rem : Finset V → V → V → ℝ} (hR0 : ∀ C z w, 0 ≤ Rem C z w)
    (hRrow : ∀ C, ∀ z ∈ S, ∑ w ∈ U, Rem C z w ≤ ρ)
    (hRent : ∀ C, ∀ z ∈ S, ∀ w ∈ U, |penEntry K (Λ \ C) U S c z w| ≤ Rem C z w + κ) {ε : ℝ}
    (hrow : ∀ C, ∀ v ∈ U, |clockRow K (Λ \ C) U S c f v - penRow K (Λ \ C) U S c f v| ≤
      ε * survRow K Λ U C v) :
    |cutDensity K dK Λ U (fun _ _ a z _ _ =>
          residual K Λ U S c f a * residual K Λ U S c f z) -
        cutDensity K dK Λ U (fun _ _ a z C C' =>
          f a * f z * (shellExp c S C * shellExp c S C'))| ≤
      (Wm + 1) * (c * Wm) * cutDensity K dK Λ U
          (fun _ _ _ z C _ => if z ∈ S then lossRow K Λ U C z else 0) +
        (Wm + 1) * (c * Wm * (c * (ρ * M)) + ε) *
          cutDensity K dK Λ U (fun _ _ _ _ _ _ => 1) +
        (Wm + 1) * (c * Wm * (c * κ)) *
          cutDensity K dK Λ U (fun _ _ _ _ C _ => ∑ w ∈ U, lossRow K Λ U C w) := by
  have hsplit := cutDensity_exchange_split K dK Λ U (residual K Λ U S c f)
    (fun C a => f a * shellExp c S C) (fun C z => residual K (Λ \ C) U S c f z)
  have e0 : (fun (_ _ : V) a z C C' => f a * shellExp c S C * (f z * shellExp c S C')) =
      fun (_ _ : V) a z C C' => f a * f z * (shellExp c S C * shellExp c S C') := by
    funext _ _ a z C C'
    ring
  rw [e0] at hsplit
  rw [hsplit]
  -- the first bracket is bounded
  have hA : ∀ a ∈ U, ∀ C, |residual K Λ U S c f a + f a * shellExp c S C| ≤ Wm + 1 := by
    intro a ha C
    have h1 : |f a * shellExp c S C| ≤ 1 := by
      rw [abs_mul, abs_of_pos (shellExp_pos c S C)]
      calc |f a| * shellExp c S C ≤ 1 * 1 :=
            mul_le_mul (hf a ha) (shellExp_le_one hc S C) (shellExp_pos c S C).le zero_le_one
        _ = 1 := one_mul 1
    exact (abs_add_le _ _).trans (add_le_add (hWm a ha) h1)
  -- the second row on the depleted graph
  have hℓ0 : ∀ C w, 0 ≤ lossRow K Λ U C w := fun C w => lossRow_nonneg hK Λ U C w
  have hℓM : ∀ C, ∀ w ∈ U, lossRow K Λ U C w ≤ M := fun C w hw =>
    (lossRow_le hK Λ U C w).trans (hM w hw)
  have htail : ∀ C z, (if z ∈ S then
      ∑ w ∈ U, |penEntry K (Λ \ C) U S c z w| * lossRow K Λ U C w else 0) ≤
      ρ * M + κ * ∑ w ∈ U, lossRow K Λ U C w := by
    intro C z
    have hrhs : 0 ≤ ρ * M + κ * ∑ w ∈ U, lossRow K Λ U C w :=
      add_nonneg (mul_nonneg hρ hM0) (mul_nonneg hκ (Finset.sum_nonneg fun w _ => hℓ0 C w))
    by_cases hz : z ∈ S
    · rw [ite_eq_left hz]
      calc ∑ w ∈ U, |penEntry K (Λ \ C) U S c z w| * lossRow K Λ U C w
          ≤ ∑ w ∈ U, (Rem C z w * M + κ * lossRow K Λ U C w) := by
            refine Finset.sum_le_sum fun w hw => ?_
            calc |penEntry K (Λ \ C) U S c z w| * lossRow K Λ U C w
                ≤ (Rem C z w + κ) * lossRow K Λ U C w :=
                  mul_le_mul_of_nonneg_right (hRent C z hz w hw) (hℓ0 C w)
              _ = Rem C z w * lossRow K Λ U C w + κ * lossRow K Λ U C w := add_mul _ _ _
              _ ≤ Rem C z w * M + κ * lossRow K Λ U C w :=
                  add_le_add (mul_le_mul_of_nonneg_left (hℓM C w hw) (hR0 C z w)) le_rfl
        _ = (∑ w ∈ U, Rem C z w) * M + κ * ∑ w ∈ U, lossRow K Λ U C w := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ ≤ ρ * M + κ * ∑ w ∈ U, lossRow K Λ U C w :=
            add_le_add (mul_le_mul_of_nonneg_right (hRrow C z hz) hM0) le_rfl
    · rw [ite_eq_right hz]
      exact hrhs
  have hdiff : ∀ C, ∀ z ∈ U, |residual K Λ U S c f z - residual K (Λ \ C) U S c f z| ≤
      c * Wm * ((if z ∈ S then lossRow K Λ U C z else 0) +
        c * (ρ * M + κ * ∑ w ∈ U, lossRow K Λ U C w)) := by
    intro C z hz
    refine (abs_residual_sub_le hK Λ U S C hc f hWm hz).trans ?_
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (htail C z) hc)) (mul_nonneg hc hWm0)
  have h1 : |cutDensity K dK Λ U (fun _ _ a z C _ =>
      (residual K Λ U S c f a + f a * shellExp c S C) *
        (residual K Λ U S c f z - residual K (Λ \ C) U S c f z))| ≤
      cutDensity K dK Λ U (fun _ _ _ z C _ =>
        (Wm + 1) * (c * Wm) * (if z ∈ S then lossRow K Λ U C z else 0) +
          ((Wm + 1) * (c * Wm * (c * (ρ * M))) * 1 +
            (Wm + 1) * (c * Wm * (c * κ)) * ∑ w ∈ U, lossRow K Λ U C w)) := by
    refine abs_cutDensity_le hK hdK Λ U fun u v _ _ a ha z hz C C' => ?_
    rw [abs_mul]
    calc |residual K Λ U S c f a + f a * shellExp c S C| *
          |residual K Λ U S c f z - residual K (Λ \ C) U S c f z|
        ≤ (Wm + 1) * (c * Wm * ((if z ∈ S then lossRow K Λ U C z else 0) +
            c * (ρ * M + κ * ∑ w ∈ U, lossRow K Λ U C w))) :=
          mul_le_mul (hA a ha C) (hdiff C z hz) (abs_nonneg _) (by linarith)
      _ = _ := by ring
  have h2 : |cutDensity K dK Λ U (fun _ _ a z C C' =>
      (residual K Λ U S c f a + f a * shellExp c S C) *
        (residual K (Λ \ C) U S c f z - f z * shellExp c S C'))| ≤
      cutDensity K dK Λ U (fun _ _ _ _ _ _ => (Wm + 1) * ε * 1) := by
    refine abs_cutDensity_le_inner hK hdK Λ U fun u v he hd a ha C => ?_
    have hv := (hcut u v he hd).2
    rw [sum_markMean_second K (Λ \ C) U S hc f _ hv,
      Finset.sum_congr rfl fun z _ => markMean_const K (Λ \ C) ((Wm + 1) * ε * 1) v z,
      ← Finset.mul_sum, abs_mul]
    have h3 := hrow C v hv
    rw [abs_sub_comm] at h3
    calc |residual K Λ U S c f a + f a * shellExp c S C| *
          |penRow K (Λ \ C) U S c f v - clockRow K (Λ \ C) U S c f v|
        ≤ (Wm + 1) * (ε * survRow K Λ U C v) :=
          mul_le_mul (hA a ha C) h3 (abs_nonneg _) (by linarith)
      _ = (Wm + 1) * ε * 1 * ∑ z ∈ U, pair K (Λ \ C) v z := by
          unfold survRow
          ring
  have l1 := cutDensity_add K dK Λ U
    (fun _ _ _ z C _ => (Wm + 1) * (c * Wm) * (if z ∈ S then lossRow K Λ U C z else 0))
    (fun _ _ _ _ C _ => (Wm + 1) * (c * Wm * (c * (ρ * M))) * 1 +
      (Wm + 1) * (c * Wm * (c * κ)) * ∑ w ∈ U, lossRow K Λ U C w)
  have l2 := cutDensity_add K dK Λ U
    (fun _ _ _ _ _ _ => (Wm + 1) * (c * Wm * (c * (ρ * M))) * 1)
    (fun _ _ _ _ C _ => (Wm + 1) * (c * Wm * (c * κ)) * ∑ w ∈ U, lossRow K Λ U C w)
  have l3 := cutDensity_const_mul K dK Λ U ((Wm + 1) * (c * Wm))
    (fun _ _ _ z C _ => if z ∈ S then lossRow K Λ U C z else 0)
  have l4 := cutDensity_const_mul K dK Λ U ((Wm + 1) * (c * Wm * (c * (ρ * M))))
    (fun _ _ _ _ _ _ => 1)
  have l5 := cutDensity_const_mul K dK Λ U ((Wm + 1) * (c * Wm * (c * κ)))
    (fun _ _ _ _ C _ => ∑ w ∈ U, lossRow K Λ U C w)
  have l6 := cutDensity_const_mul K dK Λ U ((Wm + 1) * ε) (fun _ _ _ _ _ _ => 1)
  rw [l1, l2, l3, l4, l5] at h1
  rw [l6] at h2
  have htri := abs_add_le
    (cutDensity K dK Λ U (fun _ _ a z C _ => (residual K Λ U S c f a + f a * shellExp c S C) *
      (residual K Λ U S c f z - residual K (Λ \ C) U S c f z)))
    (cutDensity K dK Λ U (fun _ _ a z C C' =>
      (residual K Λ U S c f a + f a * shellExp c S C) *
        (residual K (Λ \ C) U S c f z - f z * shellExp c S C')))
  refine htri.trans ?_
  linarith

/-! ### Theorem 10.1 along the path -/

/-- A pointwise bound on the unit interval gives a bound on the integral. -/
theorem abs_integral_unit_le {d B : ℝ → ℝ} (hd : Continuous d) (hB : Continuous B)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, |d s| ≤ B s) :
    |∫ s in (0 : ℝ)..1, d s| ≤ ∫ s in (0 : ℝ)..1, B s := by
  have hnB : Continuous fun s => -B s := hB.neg
  have hup := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hd.intervalIntegrable 0 1) (hB.intervalIntegrable 0 1) fun s hs => (abs_le.mp (h s hs)).2
  have hlo := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hnB.intervalIntegrable 0 1) (hd.intervalIntegrable 0 1)
    fun s hs => (abs_le.mp (h s hs)).1
  rw [intervalIntegral.integral_neg] at hlo
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Linearity of the integral over the unit interval for three continuous
terms. -/
theorem integral_unit_lin3 (a b c : ℝ) {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) :
    ∫ s in (0 : ℝ)..1, (a * f s + b * g s + c * h s) =
      a * (∫ s in (0 : ℝ)..1, f s) + b * (∫ s in (0 : ℝ)..1, g s) +
        c * ∫ s in (0 : ℝ)..1, h s := by
  have haf : Continuous fun s => a * f s := continuous_const.mul hf
  have hbg : Continuous fun s => b * g s := continuous_const.mul hg
  have hch : Continuous fun s => c * h s := continuous_const.mul hh
  have hab : Continuous fun s => a * f s + b * g s := haf.add hbg
  rw [intervalIntegral.integral_add (hab.intervalIntegrable 0 1) (hch.intervalIntegrable 0 1),
    intervalIntegral.integral_add (haf.intervalIntegrable 0 1) (hbg.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- **Theorem 10.1 on a finite region**, with the conclusions of Lemma 9.1
as hypotheses, uniformly along the path. The left side is the distance
between `P_t¹(f,f) − P_t⁰(f,f)` and
`∫ f_a f_z exp(−t (|C ∩ S| + |C' ∩ S|)/X) dν`, before the factor `1/(N X)`.
On the right, the first integral is `X Ω` of Proposition 8.5, the second
sum is the mass of `ν`, and the last is `J₁(Y,Y,Y,Y)`. -/
theorem abs_penForm_sub_le {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    {Λ U S : Finset V} (hU : U ⊆ Λ)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ U ∧ v ∈ U)
    {c : ℝ} (hc : 0 ≤ c) {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {Wm : ℝ} (hWm0 : 0 ≤ Wm)
    (hWm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ U,
      |residual (linePath K₀ K₁ s) Λ U S c f a| ≤ Wm)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) {ρ κ : ℝ} (hρ : 0 ≤ ρ)
    (hκ : 0 ≤ κ) {Rem : ℝ → Finset V → V → V → ℝ} (hR0 : ∀ s C z w, 0 ≤ Rem s C z w)
    (hRrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∑ w ∈ U, Rem s C z w ≤ ρ)
    (hRent : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∀ w ∈ U,
      |penEntry (linePath K₀ K₁ s) (Λ \ C) U S c z w| ≤ Rem s C z w + κ) {ε : ℝ}
    (hrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ v ∈ U,
      |clockRow (linePath K₀ K₁ s) (Λ \ C) U S c f v -
        penRow (linePath K₀ K₁ s) (Λ \ C) U S c f v| ≤
        ε * survRow (linePath K₀ K₁ s) Λ U C v) :
    |penForm K₁ Λ U S c f - penForm K₀ Λ U S c f -
        cutInt K₀ K₁ Λ U (fun _ _ _ a z C C' =>
          f a * f z * (shellExp c S C * shellExp c S C'))| ≤
      (Wm + 1) * (c * Wm) * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (c * Wm * (c * (ρ * M)) + ε) *
          ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) +
        (Wm + 1) * (c * Wm * (c * κ)) *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, J4 K₁ Λ a z w b := by
  have hKc := continuous_linePath K₀ K₁
  -- continuity of the five densities
  have cW : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ a z _ _ => residual (linePath K₀ K₁ s) Λ U S c f a *
        residual (linePath K₀ K₁ s) Λ U S c f z) :=
    continuous_cutDensity hKc _ Λ U fun _ _ a z _ _ =>
      (continuous_residual hKc Λ U S hc f a).mul (continuous_residual hKc Λ U S hc f z)
  have cR : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ a z C C' => f a * f z * (shellExp c S C * shellExp c S C')) :=
    continuous_cutDensity hKc _ Λ U fun _ _ _ _ _ _ => continuous_const
  have cΩ : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ z C _ => if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) :=
    continuous_cutDensity hKc _ Λ U fun _ _ _ z C _ =>
      continuous_if_const _ (fun _ => continuous_lossRow hKc Λ U C z) fun _ => continuous_const
  have c1 : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ _ _ _ => 1) :=
    continuous_cutDensity hKc _ Λ U fun _ _ _ _ _ _ => continuous_const
  have cL : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ _ C _ => ∑ w ∈ U, lossRow (linePath K₀ K₁ s) Λ U C w) :=
    continuous_cutDensity hKc _ Λ U fun _ _ _ _ C _ =>
      continuous_finsetSum _ fun w _ => continuous_lossRow hKc Λ U C w
  -- the bound at each point of the path
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
          (fun _ _ a z _ _ => residual (linePath K₀ K₁ s) Λ U S c f a *
            residual (linePath K₀ K₁ s) Λ U S c f z) -
        cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
          (fun _ _ a z C C' => f a * f z * (shellExp c S C * shellExp c S C'))| ≤
      (Wm + 1) * (c * Wm) * cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
          (fun _ _ _ z C _ => if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (c * Wm * (c * (ρ * M)) + ε) *
          cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U (fun _ _ _ _ _ _ => 1) +
        (Wm + 1) * (c * Wm * (c * κ)) *
          cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
            (fun _ _ _ _ C _ => ∑ w ∈ U, lossRow (linePath K₀ K₁ s) Λ U C w) := by
    intro s hs
    have hKs : ∀ e, 0 ≤ linePath K₀ K₁ s e := fun e => linePath_nonneg h₀ h₁ hs.1 e
    have hKs1 : ∀ e, linePath K₀ K₁ s e ≤ K₁ e := fun e => linePath_le h₁ hs.2 e
    exact abs_cutDensity_soft_le hKs (fun e => sub_nonneg.mpr (h₁ e)) hcut hc hf hWm0
      (hWm s hs) hM0
      (fun w hw => (Finset.sum_le_sum fun b _ => pair_mono_coupling hKs hKs1 Λ w b).trans
        (hM w hw))
      hρ hκ (hR0 s) (hRrow s hs) (hRent s hs) (hrow s hs)
  -- integrate
  have hD : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
        (fun _ _ a z _ _ => residual (linePath K₀ K₁ s) Λ U S c f a *
          residual (linePath K₀ K₁ s) Λ U S c f z) -
      cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
        (fun _ _ a z C C' => f a * f z * (shellExp c S C * shellExp c S C')) := cW.sub cR
  have hB : Continuous fun s =>
      (Wm + 1) * (c * Wm) * cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
          (fun _ _ _ z C _ => if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (c * Wm * (c * (ρ * M)) + ε) *
          cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U (fun _ _ _ _ _ _ => 1) +
        (Wm + 1) * (c * Wm * (c * κ)) *
          cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
            (fun _ _ _ _ C _ => ∑ w ∈ U, lossRow (linePath K₀ K₁ s) Λ U C w) :=
    ((continuous_const.mul cΩ).add (continuous_const.mul c1)).add (continuous_const.mul cL)
  have hint := abs_integral_unit_le hD hB hpt
  have eD : ∫ s in (0 : ℝ)..1, (cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
        (fun _ _ a z _ _ => residual (linePath K₀ K₁ s) Λ U S c f a *
          residual (linePath K₀ K₁ s) Λ U S c f z) -
      cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
        (fun _ _ a z C C' => f a * f z * (shellExp c S C * shellExp c S C'))) =
      penForm K₁ Λ U S c f - penForm K₀ Λ U S c f -
        cutInt K₀ K₁ Λ U (fun _ _ _ a z C C' =>
          f a * f z * (shellExp c S C * shellExp c S C')) := by
    rw [intervalIntegral.integral_sub (cW.intervalIntegrable 0 1) (cR.intervalIntegrable 0 1),
      penForm_sub_eq_cutInt K₀ K₁ hU S hc f]
    rfl
  have eB : ∫ s in (0 : ℝ)..1,
      ((Wm + 1) * (c * Wm) * cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
          (fun _ _ _ z C _ => if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (c * Wm * (c * (ρ * M)) + ε) *
          cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U (fun _ _ _ _ _ _ => 1) +
        (Wm + 1) * (c * Wm * (c * κ)) *
          cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
            (fun _ _ _ _ C _ => ∑ w ∈ U, lossRow (linePath K₀ K₁ s) Λ U C w)) =
      (Wm + 1) * (c * Wm) * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (c * Wm * (c * (ρ * M)) + ε) * cutInt K₀ K₁ Λ U (fun _ _ _ _ _ _ _ => 1) +
        (Wm + 1) * (c * Wm * (c * κ)) * cutInt K₀ K₁ Λ U (fun s _ _ _ _ C _ =>
          ∑ w ∈ U, lossRow (linePath K₀ K₁ s) Λ U C w) := by
    rw [integral_unit_lin3 _ _ _ cΩ c1 cL]
    rfl
  have hoff := cutInt_off h₀ h₁ hU (r := fun _ _ => 1) (fun _ _ => zero_le_one)
  simp only [one_mul] at hoff
  have hκ' : 0 ≤ (Wm + 1) * (c * Wm * (c * κ)) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hc hWm0) (mul_nonneg hc hκ))
  have hoff' := mul_le_mul_of_nonneg_left hoff hκ'
  rw [eD, eB, cutInt_one K₀ K₁ hU] at hint
  exact hint.trans (by linarith)

/-- **The lower bound of Theorem 10.1** for a nonnegative test: the
increment `P_t¹(f,f) − P_t⁰(f,f)` is at least minus the error. At finite
size the increment itself can be negative. -/
theorem neg_le_penForm_sub {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    {Λ U S : Finset V} (hU : U ⊆ Λ)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ U ∧ v ∈ U)
    {c : ℝ} (hc : 0 ≤ c) {f : V → ℝ} (hf0 : ∀ a ∈ U, 0 ≤ f a) (hf : ∀ a ∈ U, f a ≤ 1)
    {Wm : ℝ} (hWm0 : 0 ≤ Wm)
    (hWm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ U,
      |residual (linePath K₀ K₁ s) Λ U S c f a| ≤ Wm)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) {ρ κ : ℝ} (hρ : 0 ≤ ρ)
    (hκ : 0 ≤ κ) {Rem : ℝ → Finset V → V → V → ℝ} (hR0 : ∀ s C z w, 0 ≤ Rem s C z w)
    (hRrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∑ w ∈ U, Rem s C z w ≤ ρ)
    (hRent : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∀ w ∈ U,
      |penEntry (linePath K₀ K₁ s) (Λ \ C) U S c z w| ≤ Rem s C z w + κ) {ε : ℝ}
    (hrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ v ∈ U,
      |clockRow (linePath K₀ K₁ s) (Λ \ C) U S c f v -
        penRow (linePath K₀ K₁ s) (Λ \ C) U S c f v| ≤
        ε * survRow (linePath K₀ K₁ s) Λ U C v) :
    -((Wm + 1) * (c * Wm) * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (c * Wm * (c * (ρ * M)) + ε) *
          ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) +
        (Wm + 1) * (c * Wm * (c * κ)) *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, J4 K₁ Λ a z w b) ≤
      penForm K₁ Λ U S c f - penForm K₀ Λ U S c f := by
  have habs : ∀ a ∈ U, |f a| ≤ 1 := fun a ha => by
    rw [abs_of_nonneg (hf0 a ha)]
    exact hf a ha
  have h := (abs_le.mp (abs_penForm_sub_le h₀ h₁ hU hcut hc habs hWm0 hWm hM0 hM hρ hκ hR0
    hRrow hRent hrow)).1
  have hpos : 0 ≤ cutInt K₀ K₁ Λ U (fun _ _ _ a z C C' =>
      f a * f z * (shellExp c S C * shellExp c S C')) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs => ?_
    have h0 := cutDensity_mono' (fun e => linePath_nonneg h₀ h₁ hs.1 e)
      (fun e => sub_nonneg.mpr (h₁ e)) Λ U (F := fun _ _ _ _ _ _ => 0)
      (G := fun _ _ a z C C' => f a * f z * (shellExp c S C * shellExp c S C'))
      fun _ _ _ _ a ha z hz C C' => mul_nonneg (mul_nonneg (hf0 a ha) (hf0 z hz))
        (mul_nonneg (shellExp_pos c S C).le (shellExp_pos c S C').le)
    rw [cutDensity_zero] at h0
    exact h0
  linarith

end HigherVoa.Ising
