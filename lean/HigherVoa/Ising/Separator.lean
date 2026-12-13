module

public import HigherVoa.Ising.Variance
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Orthogonality across the shell, on the lattice

Corollary 10.2 of the manuscript says that the residuals of a test inside the
cube and of a test outside it, after projection on the spins of the shell, are
orthogonal in the limiting covariance. The lattice part of its proof reads: by
Proposition 7.1 the matrix `A = P_∞^{D₀} − P_∞^{D₁}` is positive semidefinite;
the graph `D₀` is disconnected, so the mixed entry of `P_∞^{D₀}` is zero; on
each diagonal, for fixed `t`,

`0 ≤ A(f, f) ≤ (P_t^{D₀} − P_∞^{D₁})(f, f) ≤ (P_t^{D₁} − P_∞^{D₁})(f, f) + o(N X)`,

the last step by Theorem 10.1; then "apply Cauchy–Schwarz to `A` and take the
free limit at fixed `R`".

This file proves these statements for the free state, in which the limit
`D₁ ↑ ℤ³` has been taken. With `E¹ = P_∞` of the nearest-neighbour couplings,
`E⁰ = P_∞` of the couplings cut along the cube and
`B(f, g) = E¹(f + g) − E¹(f) − E¹(g)`, twice the mixed entry of `P_∞^{D₁}`,

`B(f, g)² ≤ 4 (E⁰ − E¹)(f) (E⁰ − E¹)(g)
        ≤ 4 (P_t(f) − E¹(f) + ε N X) (P_t(g) − E¹(g) + ε N X)`

for nonnegative tests at most one, `f` vanishing outside the cube and `g`
vanishing on it, at all large radii of a sequence with (tight) and small
block sums.

The free limit is taken on the penalized forms, as in `CubeCut`: `P_∞` of the
free state is the limit of `P_t` as `t → ∞`, so it is a quadratic form, and
the comparison of Proposition 7.1 passes to it from the finite regions
through `P_t`. The invertibility of the Gram matrix of the observed spins is
not used.

## Main statements

* `tendsto_penFormInf_atTop`: `P_t → P_∞` in the free state.
* `exactFormInf_add_smul`: `P_∞` of the free state is a quadratic form.
* `exactFormInf_anti_cut`: Proposition 7.1 for the opening of a cut, in the
  free state, for every real test.
* `exactFormInf_add_of_cut`: with no coupling across the cut, the mixed
  entry of `P_∞` between a test inside and a test outside is zero.
* `exactFormInf_cross_sq_le`: **Cauchy–Schwarz for `A`**.
* `eventually_penFormInf_le_add`: the last sentence of Theorem 10.1 in the
  free state.
* `eventually_cross_sq_le`: **the lattice inequality of Corollary 10.2**
  along a sequence of radii.
* `eventually_shell_subset_box`: the shell `S_{R,h}` satisfies the
  hypotheses on the observed set at all large radii.

Not in this file: the continuum limit of the right side (Lemma 6.2), and
(tight), which is a hypothesis of `eventually_penFormInf_le_add` and
`eventually_cross_sq_le`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Filter
open scoped Topology

namespace HigherVoa.Ising

/-! ### Quadratic forms along a line -/

section Quadratic

variable {n : Type*} [Fintype n]

/-- The form of a matrix along a line:
`Q(f + s g) = Q(f) + s (Q(f + g) − Q(f) − Q(g)) + s² Q(g)`. -/
theorem quad_add_mul (M : Matrix n n ℝ) (f g : n → ℝ) (s : ℝ) :
    (fun i => f i + s * g i) ⬝ᵥ M *ᵥ (fun i => f i + s * g i) = f ⬝ᵥ M *ᵥ f +
      s * ((fun i => f i + g i) ⬝ᵥ M *ᵥ (fun i => f i + g i) - f ⬝ᵥ M *ᵥ f -
        g ⬝ᵥ M *ᵥ g) + s ^ 2 * (g ⬝ᵥ M *ᵥ g) := by
  have e1 : (fun i => f i + s * g i) = f + s • g := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e2 : (fun i => f i + g i) = f + g := rfl
  rw [e1, e2]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

end Quadratic

/-- A real quadratic polynomial without negative values has nonpositive
discriminant: if `a + s b + s² c ≥ 0` for every `s`, then `b² ≤ 4 a c`. -/
theorem sq_le_of_quadratic_nonneg {a b c : ℝ} (h : ∀ s : ℝ, 0 ≤ a + s * b + s ^ 2 * c) :
    b ^ 2 ≤ 4 * (a * c) := by
  have hd : discrim c b a ≤ 0 := discrim_le_zero fun s => by linarith [h s]
  unfold discrim at hd
  linarith

/-- Enlarging the two nonnegative factors of a bound `q² ≤ 4 a₁ a₂`. -/
theorem sq_le_four_mul_of_le {q a₁ a₂ b₁ b₂ : ℝ} (h : q ^ 2 ≤ 4 * (a₁ * a₂)) (h1 : 0 ≤ a₁)
    (h2 : 0 ≤ a₂) (hb1 : a₁ ≤ b₁) (hb2 : a₂ ≤ b₂) : q ^ 2 ≤ 4 * (b₁ * b₂) := by
  have h3 := mul_le_mul hb1 hb2 h2 (h1.trans hb1)
  linarith

variable {V : Type*} [DecidableEq V]

/-! ### `P_t → P_∞` in the free state -/

theorem pairMatInf_transpose (K : Sym2 V → ℝ) (U : Finset V) :
    (pairMatInf K U)ᵀ = pairMatInf K U := by
  ext a z
  exact pairInf_comm K z a

/-- The form of the diagonal matrix of the shell: `⟨x, E x⟩ = ∑_{z ∈ S} x_z²`. -/
theorem dotProduct_shellVec (U S : Finset V) (x : V → ℝ) :
    (fun a : U => x a) ⬝ᵥ diagonal (shellVec U S) *ᵥ (fun a : U => x a) =
      ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) := by
  rw [← Finset.sum_coe_sort U (fun z => if z ∈ S then x z ^ 2 else 0)]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : (z : V) ∈ S
  · have e : shellVec U S z = 1 := ite_eq_left hz
    rw [e, one_mul, ite_eq_left hz]
    exact (sq _).symm
  · have e : shellVec U S z = 0 := ite_eq_right hz
    rw [e, zero_mul, mul_zero, ite_eq_right hz]

/-- **The penalized form of the free state is below every penalized
predictor on the shell**: `P_t(f, f) ≤ G(f − x, f − x) + c⁻¹ ∑_{z ∈ S} x_z²`. -/
theorem penFormInf_le_add {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V) {c : ℝ}
    (hc : 0 < c) (f x : V → ℝ) :
    penFormInf K U S c f ≤ pairFormInf K U (fun a => f a - (if a ∈ S then x a else 0)) +
      c⁻¹ * ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) := by
  have h := quad_pen_le hc (pairMatInf_transpose K U) (pairMatInf_psd hK U)
    (shellVec_nonneg U S) (fun a : U => f a) (fun a : U => x a)
  have e1 : ((fun a : U => f a) - diagonal (shellVec U S) *ᵥ fun a : U => x a) ⬝ᵥ
      pairMatInf K U *ᵥ ((fun a : U => f a) - diagonal (shellVec U S) *ᵥ fun a : U => x a) =
      pairFormInf K U (fun a => f a - (if a ∈ S then x a else 0)) :=
    dotProduct_mulVec_eq_sum U _ (fun a => f a - (if a ∈ S then x a else 0))
      (fun a => by
        rw [Pi.sub_apply, Matrix.mulVec_diagonal]
        by_cases ha : (a : V) ∈ S
        · have e : shellVec U S a = 1 := ite_eq_left ha
          rw [e, one_mul, ite_eq_left ha]
        · have e : shellVec U S a = 0 := ite_eq_right ha
          rw [e, zero_mul, ite_eq_right ha])
      (fun a z => pairInf K a z)
  rw [e1, dotProduct_shellVec U S x] at h
  exact h

/-- **`P_t → P_∞` in the free state** as `c = t / X → ∞`. -/
theorem tendsto_penFormInf_atTop {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    (f : V → ℝ) :
    Tendsto (fun c : ℝ => penFormInf K U S c f) atTop (𝓝 (exactFormInf K U S f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : exactFormInf K U S f < exactFormInf K U S f + ε / 2 :=
    lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℝ, X2 = ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X2 := by
    rw [hX2]
    exact Finset.sum_nonneg fun z _ => by split_ifs; exacts [sq_nonneg _, le_rfl]
  refine ⟨2 * X2 / ε + 1, fun c hcN => ?_⟩
  have hdiv : 0 ≤ 2 * X2 / ε := div_nonneg (by linarith) hε.le
  have hc : 0 < c := by linarith
  have h1 := exactFormInf_le_penFormInf hK U S hc.le f
  have h2 := penFormInf_le_add hK U S hc f x
  rw [← hX2] at h2
  have h3 : c⁻¹ * X2 ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ hc]
    have h4 : 2 * X2 ≤ c * ε := (div_le_iff₀ hε).mp (by linarith)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### `P_∞` of the free state is a quadratic form -/

/-- The penalized form of the free state along a line. -/
theorem penFormInf_add_smul (K : Sym2 V → ℝ) (U S : Finset V) (c : ℝ) (f g : V → ℝ)
    (s : ℝ) :
    penFormInf K U S c (fun a => f a + s * g a) = penFormInf K U S c f +
      s * (penFormInf K U S c (fun a => f a + g a) - penFormInf K U S c f -
        penFormInf K U S c g) + s ^ 2 * penFormInf K U S c g :=
  quad_add_mul (pen c (pairMatInf K U) (diagonal (shellVec U S)))
    (fun a : U => f a) (fun a : U => g a) s

/-- **`P_∞` of the free state is a quadratic form**: along a line,
`P_∞(f + s g) = P_∞(f) + s B(f, g) + s² P_∞(g)`, where
`B(f, g) = P_∞(f + g) − P_∞(f) − P_∞(g)` is twice the mixed entry. -/
theorem exactFormInf_add_smul {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    (f g : V → ℝ) (s : ℝ) :
    exactFormInf K U S (fun a => f a + s * g a) = exactFormInf K U S f +
      s * (exactFormInf K U S (fun a => f a + g a) - exactFormInf K U S f -
        exactFormInf K U S g) + s ^ 2 * exactFormInf K U S g := by
  refine tendsto_nhds_unique (tendsto_penFormInf_atTop hK U S fun a => f a + s * g a) ?_
  have h := ((tendsto_penFormInf_atTop hK U S f).add
    ((((tendsto_penFormInf_atTop hK U S fun a => f a + g a).sub
      (tendsto_penFormInf_atTop hK U S f)).sub
        (tendsto_penFormInf_atTop hK U S g)).const_mul s)).add
    ((tendsto_penFormInf_atTop hK U S g).const_mul (s ^ 2))
  exact (tendsto_congr fun c => penFormInf_add_smul K U S c f g s).mpr h

/-! ### Disconnection: the mixed entry of `P_∞` across a cut is zero -/

/-- With the bonds between `Q` and its complement at zero coupling, the form
of the free state at a test inside `Q` plus a test outside is the sum of the
two forms. -/
theorem pairFormInf_add_of_cut {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U : Finset V)
    {Q : Finset V} (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {f g : V → ℝ}
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    pairFormInf K U (fun a => f a + g a) = pairFormInf K U f + pairFormInf K U g :=
  tendsto_nhds_unique (tendsto_pairForm hK U fun a => f a + g a)
    ((tendsto_congr fun Λ => pairForm_add_of_cut hK Λ U hcut hfQ hgQ).mpr
      ((tendsto_pairForm hK U f).add (tendsto_pairForm hK U g)))

/-- The predictors split with the tests: the part of a predictor in `Q`
goes with the test inside `Q`, the part outside with the test outside. -/
theorem pairFormInf_split_of_cut {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    {Q : Finset V} (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {f g : V → ℝ}
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) (x y : V → ℝ) :
    pairFormInf K U
        (fun a => f a + g a - (if a ∈ S then (if a ∈ Q then x a else y a) else 0)) =
      pairFormInf K U (fun a => f a - (if a ∈ S then (if a ∈ Q then x a else 0) else 0)) +
        pairFormInf K U
          (fun a => g a - (if a ∈ S then (if a ∈ Q then 0 else y a) else 0)) := by
  have e : ∀ a, f a + g a - (if a ∈ S then (if a ∈ Q then x a else y a) else 0) =
      (f a - (if a ∈ S then (if a ∈ Q then x a else 0) else 0)) +
        (g a - (if a ∈ S then (if a ∈ Q then 0 else y a) else 0)) := by
    intro a
    by_cases hQ : a ∈ Q
    · rw [ite_eq_left hQ, ite_eq_left hQ, ite_eq_left hQ, ite_self]
      ring
    · rw [ite_eq_right hQ, ite_eq_right hQ, ite_eq_right hQ, ite_self]
      ring
  rw [funext e]
  exact pairFormInf_add_of_cut hK U hcut
    (f := fun a => f a - (if a ∈ S then (if a ∈ Q then x a else 0) else 0))
    (g := fun a => g a - (if a ∈ S then (if a ∈ Q then 0 else y a) else 0))
    (fun a ha => by
      rw [hfQ a ha, ite_eq_right ha, ite_self, sub_zero])
    (fun a ha => by
      rw [hgQ a ha, ite_eq_left ha, ite_self, sub_zero])

/-- A test inside `Q` does not use the part of a predictor outside `Q`. -/
theorem pairFormInf_inside_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    {Q : Finset V} (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {f : V → ℝ}
    (hfQ : ∀ a, a ∉ Q → f a = 0) (x : V → ℝ) :
    pairFormInf K U (fun a => f a - (if a ∈ S then (if a ∈ Q then x a else 0) else 0)) ≤
      pairFormInf K U (fun a => f a - (if a ∈ S then x a else 0)) := by
  have h := pairFormInf_split_of_cut hK U S hcut hfQ (g := fun _ => 0) (fun _ _ => rfl) x x
  simp only [add_zero, ite_self] at h
  have h0 := pairFormInf_nonneg hK U
    (fun a => 0 - (if a ∈ S then (if a ∈ Q then 0 else x a) else 0))
  linarith

/-- A test outside `Q` does not use the part of a predictor in `Q`. -/
theorem pairFormInf_outside_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    {Q : Finset V} (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {g : V → ℝ}
    (hgQ : ∀ a, a ∈ Q → g a = 0) (y : V → ℝ) :
    pairFormInf K U (fun a => g a - (if a ∈ S then (if a ∈ Q then 0 else y a) else 0)) ≤
      pairFormInf K U (fun a => g a - (if a ∈ S then y a else 0)) := by
  have h := pairFormInf_split_of_cut hK U S hcut (f := fun _ => 0) (fun _ _ => rfl) hgQ y y
  simp only [zero_add, ite_self] at h
  have h0 := pairFormInf_nonneg hK U
    (fun a => 0 - (if a ∈ S then (if a ∈ Q then y a else 0) else 0))
  linarith

/-- **The mixed entry of `P_∞` across a cut is zero.** In the free state of
couplings with no bond between `Q` and its complement, for `f` vanishing
outside `Q` and `g` vanishing on `Q`: `P_∞(f + g) = P_∞(f) + P_∞(g)`. The
exact predictors use the spins of the shell in `Q` and outside `Q`
separately. -/
theorem exactFormInf_add_of_cut {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    {Q : Finset V} (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {f g : V → ℝ}
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    exactFormInf K U S (fun a => f a + g a) =
      exactFormInf K U S f + exactFormInf K U S g := by
  refine le_antisymm ?_ (le_ciInf fun x => ?_)
  · have hxy : ∀ x y : V → ℝ, exactFormInf K U S (fun a => f a + g a) ≤
        pairFormInf K U (fun a => f a - (if a ∈ S then x a else 0)) +
          pairFormInf K U (fun a => g a - (if a ∈ S then y a else 0)) := by
      intro x y
      have h1 := exactFormInf_le hK U S (fun a => f a + g a)
        (fun a => if a ∈ Q then x a else y a)
      rw [pairFormInf_split_of_cut hK U S hcut hfQ hgQ x y] at h1
      have h2 := pairFormInf_inside_le hK U S hcut hfQ x
      have h3 := pairFormInf_outside_le hK U S hcut hgQ y
      linarith
    have h4 : ∀ y : V → ℝ, exactFormInf K U S (fun a => f a + g a) -
        pairFormInf K U (fun a => g a - (if a ∈ S then y a else 0)) ≤
        exactFormInf K U S f := fun y => le_ciInf fun x => by linarith [hxy x y]
    have h5 : exactFormInf K U S (fun a => f a + g a) - exactFormInf K U S f ≤
        exactFormInf K U S g := le_ciInf fun y => by linarith [h4 y]
    linarith
  · have h1 := pairFormInf_split_of_cut hK U S hcut hfQ hgQ x x
    simp only [ite_self] at h1
    have h2 := exactFormInf_le hK U S f (fun a => if a ∈ Q then x a else 0)
    have h3 := exactFormInf_le hK U S g (fun a => if a ∈ Q then 0 else x a)
    linarith

/-! ### The exact comparison for a cut, in the free state -/

/-- The comparison of the penalized forms across a cut, in the free state. -/
theorem penFormInf_sub_cut_le (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {U S Q : Finset Site}
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {c : ℝ} (hc : 0 < c) (f : Site → ℝ) :
    penFormInf K U S c f - penFormInf (cutCoupling K Q) U S c f ≤
      (∑ e ∈ edges U, K e) * (2 * ((∑ a ∈ U, |f a|) ^ 2 / c)) := by
  refine le_of_tendsto ((tendsto_penForm_region hK U S hc.le f).sub
    (tendsto_penForm_region (cutCoupling_nonneg hK Q) U S hc.le f)) ?_
  filter_upwards [eventually_ge_atTop U] with Λ hΛ
  exact penForm_sub_cut_le hD hK hΛ hcut hc f

/-- **The exact comparison for the opening of a cut, in the free state**
(Proposition 7.1). For nonnegative couplings on `ℤ³` and the input
`FieldCovarianceBound`: if the box `U` and the shell `S` contain both ends
of every bond of nonzero coupling between `Q` and its complement, then
`P_∞¹(f, f) ≤ P_∞⁰(f, f)` for every real `f`, where `P_∞⁰` belongs to the
couplings with those bonds deleted. -/
theorem exactFormInf_anti_cut (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {U S Q : Finset Site}
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    (f : Site → ℝ) : exactFormInf K U S f ≤ exactFormInf (cutCoupling K Q) U S f := by
  refine le_ciInf fun x => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ, Dn = ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) +
      (∑ e ∈ edges U, K e) * (2 * (∑ a ∈ U, |f a|) ^ 2) := ⟨_, rfl⟩
  have hDn0 : 0 ≤ Dn := by
    rw [hDn]
    exact add_nonneg (Finset.sum_nonneg fun z _ => by split_ifs; exacts [sq_nonneg _, le_rfl])
      (mul_nonneg (Finset.sum_nonneg fun e _ => hK e)
        (mul_nonneg zero_le_two (sq_nonneg _)))
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Dn + 1) / ε := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    exact div_pos (by linarith) hε
  have hcε : c * ε = Dn + 1 := by rw [hcdef, div_mul_cancel₀ _ hε.ne']
  have h1 := exactFormInf_le_penFormInf hK U S hc.le f
  have h2 := penFormInf_sub_cut_le hD hK hcut hc f
  have h3 := penFormInf_le_add (cutCoupling_nonneg hK Q) U S hc f x
  have h4 : c⁻¹ * ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) +
      (∑ e ∈ edges U, K e) * (2 * ((∑ a ∈ U, |f a|) ^ 2 / c)) = Dn / c := by
    rw [hDn]
    ring
  have h5 : Dn / c ≤ ε := by
    rw [div_le_iff₀ hc]
    linarith
  linarith

/-! ### Cauchy–Schwarz for the difference of the exact forms -/

/-- **Cauchy–Schwarz for `A = P_∞⁰ − P_∞¹`** (Corollary 10.2). For
nonnegative couplings on `ℤ³` and the input `FieldCovarianceBound`, let the
box `U` and the shell `S` contain both ends of every bond of nonzero
coupling between `Q` and its complement, and let `f` vanish outside `Q` and
`g` on `Q`. Then twice the mixed entry of `P_∞¹`,
`B(f, g) = P_∞¹(f + g) − P_∞¹(f) − P_∞¹(g)`, satisfies
`B(f, g)² ≤ 4 A(f, f) A(g, g)`: the form `A` is positive semidefinite and
the mixed entry of `P_∞⁰` is zero. -/
theorem exactFormInf_cross_sq_le (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {U S Q : Finset Site}
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {f g : Site → ℝ} (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    (exactFormInf K U S (fun a => f a + g a) - exactFormInf K U S f -
        exactFormInf K U S g) ^ 2 ≤
      4 * ((exactFormInf (cutCoupling K Q) U S f - exactFormInf K U S f) *
        (exactFormInf (cutCoupling K Q) U S g - exactFormInf K U S g)) := by
  have h₀ := cutCoupling_nonneg hK Q
  have hsplit := exactFormInf_add_of_cut h₀ U S
    (fun a b ha hb => cutCoupling_cut K Q ha hb) hfQ hgQ
  have hq : ∀ s : ℝ, 0 ≤
      (exactFormInf (cutCoupling K Q) U S f - exactFormInf K U S f) +
        s * -(exactFormInf K U S (fun a => f a + g a) - exactFormInf K U S f -
          exactFormInf K U S g) +
        s ^ 2 * (exactFormInf (cutCoupling K Q) U S g - exactFormInf K U S g) := by
    intro s
    have h1 := exactFormInf_anti_cut hD hK hcut (fun a => f a + s * g a)
    have h2 := exactFormInf_add_smul hK U S f g s
    have h3 := exactFormInf_add_smul h₀ U S f g s
    rw [hsplit] at h3
    rw [h2, h3] at h1
    linarith
  have h := sq_le_of_quadratic_nonneg hq
  rwa [neg_sq] at h

/-! ### The lattice inequality of Corollary 10.2 along a sequence of radii -/

/-- The shell of a rectangle lies in a box that contains the rectangle
enlarged by the width of the shell. -/
theorem cubeShell_subset_box {lo hi : Fin 3 → ℝ} {w : ℝ} {H : ℕ}
    (hlo : ∀ k, -(H : ℝ) ≤ lo k - w) (hhi : ∀ k, hi k + w ≤ (H : ℝ)) :
    cubeShell lo hi w ⊆ box H := fun i hi' => by
  rw [mem_cubeShell] at hi'
  exact mem_box_of_abs_le fun k => abs_le.mpr
    ⟨by linarith [(hi'.1 k).1, hlo k], by linarith [(hi'.1 k).2, hhi k]⟩

/-- **The shell `S_{R,h}` at large radii.** For the cube with corners `a`,
`b` and `h > 0` such that the cube enlarged by `h` lies in `[-(L - 2), L - 2]³`:
at all large `n` the width `h R_n` exceeds one and the shell of the scaled
cube lies in the box of radius `(L - 2) R_n`. So the shell satisfies the
hypotheses of `eventually_cross_sq_le` on the observed set. -/
theorem eventually_shell_subset_box {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {L : ℕ}
    (hL : 2 ≤ L) {a b : Fin 3 → ℝ} {h : ℝ} (hh : 0 < h)
    (hab : ∀ k, -((L : ℝ) - 2) ≤ a k - h ∧ b k + h ≤ (L : ℝ) - 2) :
    ∀ᶠ n in atTop, 1 < h * (R n : ℝ) ∧
      cubeShell (fun k => (R n : ℝ) * a k) (fun k => (R n : ℝ) * b k) (h * R n) ⊆
        box ((L - 2) * R n) := by
  have hL2 : (((L - 2 : ℕ)) : ℝ) = (L : ℝ) - 2 := by
    rw [Nat.cast_sub hL]
    norm_num
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hR).eventually_gt_atTop (1 / h)] with n hn
  have hRn : (0 : ℝ) ≤ (R n : ℝ) := Nat.cast_nonneg _
  refine ⟨?_, cubeShell_subset_box (fun k => ?_) fun k => ?_⟩
  · have h1 : 1 / h < (R n : ℝ) := hn
    rwa [div_lt_iff₀ hh, mul_comm] at h1
  · have h1 := mul_le_mul_of_nonneg_left (hab k).1 hRn
    rw [Nat.cast_mul, hL2]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hab k).2 hRn
    rw [Nat.cast_mul, hL2]
    linarith

/-- **The lower limit in Theorem 10.1, in the free state.** In the setting
of `eventually_penForm_le_add`, with the free exhaustion taken at fixed `n`:
`P_t⁰(f, f) ≤ P_t¹(f, f) + ε N X` for the penalized forms of the free states
of the cut and of the nearest-neighbour couplings, uniformly in the observed
set and the test. -/
theorem eventually_penFormInf_le_add {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) (hSl : SlidingBound β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hT : TightAlong β R)
    (hB : BlockSmallAlong β R) {L : ℕ} (hL : 3 ≤ L) {a b : Fin 3 → ℝ}
    (hab : ∀ k, -((L : ℝ) - 1) ≤ a k ∧ b k ≤ (L : ℝ) - 1) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (S : Finset Site) (f : Site → ℝ), S ⊆ box ((L - 2) * R n) →
      (∀ x, 0 ≤ f x) → (∀ x ∈ box (L * R n), f x ≤ 1) →
      penFormInf (cutCoupling (nnCoupling β)
          (cubeSites (fun k => (R n : ℝ) * a k) fun k => (R n : ℝ) * b k))
          (box (L * R n)) S (t * (X β (R n))⁻¹) f ≤
        penFormInf (nnCoupling β) (box (L * R n)) S (t * (X β (R n))⁻¹) f +
          ε * ((R n : ℝ) ^ 3 * X β (R n)) := by
  filter_upwards [eventually_penForm_le_add hβ hS hA hD hSl hR hT hB hL hab ht hε] with n hn
  intro S f hSb hf0 hf1
  have hc : 0 ≤ t * (X β (R n))⁻¹ := mul_nonneg ht (inv_nonneg.mpr (X_pos hβ _).le)
  refine le_of_tendsto_of_tendsto
    (tendsto_penForm_region (cutCoupling_nonneg (nnCoupling_nonneg hβ) _) (box (L * R n)) S
      hc f)
    ((tendsto_penForm_region (nnCoupling_nonneg hβ) (box (L * R n)) S hc f).add_const
      (ε * ((R n : ℝ) ^ 3 * X β (R n)))) ?_
  filter_upwards [eventually_ge_atTop (box (L * R n))] with Λ hΛ
  exact hn Λ S f hΛ hSb hf0 hf1

/-- **The lattice inequality of Corollary 10.2.** Let `β ≥ 0` satisfy the
inputs `SpatialComparison`, `AxialRegular`, `FieldCovarianceBound` and the
sliding bound, and let `R_n → ∞` be radii with (tight) and with small block
sums. Fix `L ≥ 3`, a cube with corners `a`, `b` in `[-(L - 1), L - 1]³`,
`t ≥ 0` and `ε > 0`. Then for all large `n`: for every observed set `S` in
the box of radius `(L - 2) R_n` that contains the shell of some width
`w > 1` of the scaled cube, and all tests `0 ≤ f, g ≤ 1` with `f` vanishing
outside the scaled cube and `g` on it,

`B(f, g)² ≤ 4 (P_t(f, f) − P_∞(f, f) + ε N X) (P_t(g, g) − P_∞(g, g) + ε N X)`,

where `P_t` and `P_∞` belong to the free state of the nearest-neighbour
couplings, compressed to the box of radius `L R_n`, the penalty is
`t / X_R`, and `B(f, g) = P_∞(f + g) − P_∞(f) − P_∞(g)` is twice the mixed
entry of `P_∞`. -/
theorem eventually_cross_sq_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) (hSl : SlidingBound β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hT : TightAlong β R)
    (hB : BlockSmallAlong β R) {L : ℕ} (hL : 3 ≤ L) {a b : Fin 3 → ℝ}
    (hab : ∀ k, -((L : ℝ) - 1) ≤ a k ∧ b k ≤ (L : ℝ) - 1) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (S : Finset Site) (w : ℝ) (f g : Site → ℝ), 1 < w →
      cubeShell (fun k => (R n : ℝ) * a k) (fun k => (R n : ℝ) * b k) w ⊆ S →
      S ⊆ box ((L - 2) * R n) →
      (∀ x, 0 ≤ f x) → (∀ x ∈ box (L * R n), f x ≤ 1) →
      (∀ x, 0 ≤ g x) → (∀ x ∈ box (L * R n), g x ≤ 1) →
      (∀ x, x ∉ cubeSites (fun k => (R n : ℝ) * a k) (fun k => (R n : ℝ) * b k) → f x = 0) →
      (∀ x, x ∈ cubeSites (fun k => (R n : ℝ) * a k) (fun k => (R n : ℝ) * b k) → g x = 0) →
      (exactFormInf (nnCoupling β) (box (L * R n)) S (fun x => f x + g x) -
          exactFormInf (nnCoupling β) (box (L * R n)) S f -
          exactFormInf (nnCoupling β) (box (L * R n)) S g) ^ 2 ≤
        4 * ((penFormInf (nnCoupling β) (box (L * R n)) S (t * (X β (R n))⁻¹) f -
              exactFormInf (nnCoupling β) (box (L * R n)) S f +
              ε * ((R n : ℝ) ^ 3 * X β (R n))) *
            (penFormInf (nnCoupling β) (box (L * R n)) S (t * (X β (R n))⁻¹) g -
              exactFormInf (nnCoupling β) (box (L * R n)) S g +
              ε * ((R n : ℝ) ^ 3 * X β (R n)))) := by
  filter_upwards [eventually_penFormInf_le_add hβ hS hA hD hSl hR hT hB hL hab ht hε] with
    n hn
  intro S w f g hw hshell hSb hf0 hf1 hg0 hg1 hfQ hgQ
  have hK := nnCoupling_nonneg hβ
  have hK₀ : ∀ e, 0 ≤ cutCoupling (nnCoupling β)
      (cubeSites (fun k => (R n : ℝ) * a k) fun k => (R n : ℝ) * b k) e :=
    cutCoupling_nonneg hK _
  have hc : 0 ≤ t * (X β (R n))⁻¹ := mul_nonneg ht (inv_nonneg.mpr (X_pos hβ _).le)
  have hSU : S ⊆ box (L * R n) :=
    hSb.trans (box_subset (Nat.mul_le_mul_right _ (Nat.sub_le L 2)))
  have hcut : ∀ u v,
      u ∈ cubeSites (fun k => (R n : ℝ) * a k) (fun k => (R n : ℝ) * b k) →
      v ∉ cubeSites (fun k => (R n : ℝ) * a k) (fun k => (R n : ℝ) * b k) →
      nnCoupling β s(u, v) ≠ 0 →
      (u ∈ box (L * R n) ∧ u ∈ S) ∧ v ∈ box (L * R n) ∧ v ∈ S := by
    intro u v hu hv hne
    have huv : dist1 u v = 1 := by
      by_contra h
      exact hne (by rw [nnCoupling_mk, ite_eq_right h])
    have h := mem_cubeShell_of_cut hw hu hv huv
    exact ⟨⟨hSU (hshell h.1), hshell h.1⟩, hSU (hshell h.2), hshell h.2⟩
  have hCS := exactFormInf_cross_sq_le hD hK hcut hfQ hgQ
  have hf2 := exactFormInf_anti_cut hD hK hcut f
  have hg2 := exactFormInf_anti_cut hD hK hcut g
  have hf3 := exactFormInf_le_penFormInf hK₀ (box (L * R n)) S hc f
  have hg3 := exactFormInf_le_penFormInf hK₀ (box (L * R n)) S hc g
  have hf4 := hn S f hSb hf0 hf1
  have hg4 := hn S g hSb hg0 hg1
  exact sq_le_four_mul_of_le hCS (sub_nonneg.mpr hf2) (sub_nonneg.mpr hg2) (by linarith)
    (by linarith)

end HigherVoa.Ising
