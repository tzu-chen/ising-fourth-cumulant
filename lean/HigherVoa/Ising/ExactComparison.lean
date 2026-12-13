module

public import HigherVoa.Ising.SignedTest
public import HigherVoa.Ising.Clock
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The exact comparison of Proposition 7.1

Section 7 of the manuscript sets `P_∞ = G − G_{·S} (G_{SS})⁻¹ G_{S·}`, the
limit of `P_t` as `t → ∞`, and Proposition 7.1 says that increasing bonds with
both ends in the shell `S` decreases `P_∞` in positive semidefinite order. Its
proof differentiates `P_∞(f, f)` in the coupling of one such bond `e = uv`: the
derivative is `M_e(W, W) = 2 G(u, W) G(v, W) − 2 J(u, v, W, W)`, where `W` is
`f` less its optimal exact predictor, `(G W)_S = 0`, and `J(u, v, W, W) ≥ 0`
for a signed `W` by the inequality of Ding, Song and Sun.

Here `P_∞(f, f)` is `Ising.exactForm`: the infimum over the predictors `x`
supported on the shell of `G(f − x, f − x)`. It is the value at a solution
of the normal equations (`exactForm_eq_of_normal`), which is the formula of
the manuscript when `G_{SS}` is invertible, and it is the limit of
`P_t(f, f)` (`tendsto_penForm_atTop`).

The monotonicity is proved through the penalized forms and not by
differentiating `P_∞`. By (soft), `d/ds P_t(f, f) = M(W_t, W_t)` along a
path of couplings. For a bond of the shell, `G(u, W_t) = (P_t f)_u` is of
order `c^{-1/2}` with `c = t / X`, and `J(u, v, W_t, W_t) ≥ 0`. Hence
`P_t¹(f, f) − P_t⁰(f, f) ≤ C / c`, and `c → ∞` gives the comparison of
`P_∞`. The statement that `M_e(W, W)` is the derivative of `P_∞(f, f)` is
not formalized; the manuscript uses only the monotonicity.

## Main statements

* `quad_pen_eq`, `quad_pen_le`: `P(f, f) = G(W, W) + c ⟨P f, E P f⟩` and
  `P(f, f) ≤ G(f − E y, f − E y) + c⁻¹ ⟨y, E y⟩` for every `y`.
* `exactForm_le_penForm`, `penForm_le_add`, `tendsto_penForm_atTop`:
  `P_∞ ≤ P_t`, the upper bound of `P_t` by a predictor, and `P_t → P_∞`.
* `exactForm_eq_of_normal`: `P_∞(f, f)` at a solution of the normal
  equations.
* `sum_mul_pairResp`: `M_e(W, W) = 2 G(u, W) G(v, W) − 2 J(u, v, W, W)` for
  every `W`.
* `sum_mul_pairResp_nonpos`: the right side of (hard),
  `M_e(W, W) = −2 J(u, v, W, W) ≤ 0` when `G(u, W) = 0`.
* `penForm_sub_le_of_shell`: `P_t¹(f, f) − P_t⁰(f, f) ≤ C / c` when the
  varied bonds have both ends in the shell.
* `exactForm_anti`: **the exact comparison**, `P_∞¹(f, f) ≤ P_∞⁰(f, f)`.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### The penalized matrix as a minimum -/

section Quadratic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `P(f, f) = G(W, W) + c ⟨P f, E P f⟩` with `W = f − c E P f`. -/
theorem quad_pen_eq {c : ℝ} {G E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0) (f : n → ℝ) :
    f ⬝ᵥ pen c G E *ᵥ f = resid c G E f ⬝ᵥ G *ᵥ resid c G E f +
      c * ((pen c G E *ᵥ f) ⬝ᵥ E *ᵥ (pen c G E *ᵥ f)) := by
  have h1 : resid c G E f ⬝ᵥ G *ᵥ resid c G E f =
      f ⬝ᵥ pen c G E *ᵥ f - c * ((pen c G E *ᵥ f) ⬝ᵥ E *ᵥ (pen c G E *ᵥ f)) := by
    rw [mulVec_resid h]
    unfold resid
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (E *ᵥ (pen c G E *ᵥ f)) (pen c G E *ᵥ f)]
  rw [h1]
  ring

/-- **The penalized form is below every penalized predictor**: for a
symmetric positive semidefinite `G`, a nonnegative diagonal `E` and `c > 0`,
`P(f, f) ≤ G(f − E y, f − E y) + c⁻¹ ⟨y, E y⟩` for every `y`. The difference
is `G(E δ, E δ) + c⁻¹ ⟨δ, E δ⟩` with `δ = c P f − y`. -/
theorem quad_pen_le {c : ℝ} (hc : 0 < c) {G : Matrix n n ℝ} (hsym : Gᵀ = G)
    (hG : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (f y : n → ℝ) :
    f ⬝ᵥ pen c G (diagonal d) *ᵥ f ≤
      (f - diagonal d *ᵥ y) ⬝ᵥ G *ᵥ (f - diagonal d *ᵥ y) +
        c⁻¹ * (y ⬝ᵥ diagonal d *ᵥ y) := by
  have hdet := det_one_add_ne_zero hc.le hG hd
  have hP := quad_pen_eq hdet f
  have hGW := mulVec_resid hdet f
  obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v = pen c G (diagonal d) *ᵥ f := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : n → ℝ, W = resid c G (diagonal d) f := ⟨_, rfl⟩
  rw [← hv, ← hW] at hP hGW
  rw [hGW] at hP
  obtain ⟨δ, hδ⟩ : ∃ δ : n → ℝ, δ = c • v - y := ⟨_, rfl⟩
  have hWf : W = f - c • (diagonal d *ᵥ v) := by
    rw [hW, hv]
    rfl
  have hfy : f - diagonal d *ᵥ y = W + diagonal d *ᵥ δ := by
    rw [hWf, hδ, Matrix.mulVec_sub, Matrix.mulVec_smul]
    abel
  have hsymm : ∀ a b : n → ℝ, a ⬝ᵥ G *ᵥ b = G *ᵥ a ⬝ᵥ b := by
    intro a b
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
  have hexp : (W + diagonal d *ᵥ δ) ⬝ᵥ G *ᵥ (W + diagonal d *ᵥ δ) =
      W ⬝ᵥ v + 2 * (diagonal d *ᵥ δ ⬝ᵥ v) +
        diagonal d *ᵥ δ ⬝ᵥ G *ᵥ (diagonal d *ᵥ δ) := by
    rw [Matrix.mulVec_add, hGW, add_dotProduct, dotProduct_add, dotProduct_add,
      hsymm W (diagonal d *ᵥ δ), hGW, dotProduct_comm v (diagonal d *ᵥ δ)]
    ring
  have hE1 : diagonal d *ᵥ δ ⬝ᵥ v = ∑ i, d i * δ i * v i := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
  have hE2 : y ⬝ᵥ diagonal d *ᵥ y = ∑ i, d i * y i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hE3 : v ⬝ᵥ diagonal d *ᵥ v = ∑ i, d i * v i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hyi : ∀ i, y i = c * v i - δ i := by
    intro i
    rw [hδ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsq : ∑ i, d i * y i ^ 2 =
      c ^ 2 * ∑ i, d i * v i ^ 2 - 2 * c * ∑ i, d i * δ i * v i + ∑ i, d i * δ i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hyi i]
      ring
  have hcc : c⁻¹ * (c ^ 2 * ∑ i, d i * v i ^ 2 - 2 * c * ∑ i, d i * δ i * v i +
      ∑ i, d i * δ i ^ 2) =
      c * ∑ i, d i * v i ^ 2 - 2 * ∑ i, d i * δ i * v i + c⁻¹ * ∑ i, d i * δ i ^ 2 := by
    have h1 : c⁻¹ * (c ^ 2 * ∑ i, d i * v i ^ 2 - 2 * c * ∑ i, d i * δ i * v i +
        ∑ i, d i * δ i ^ 2) =
        c⁻¹ * c * (c * ∑ i, d i * v i ^ 2 - 2 * ∑ i, d i * δ i * v i) +
          c⁻¹ * ∑ i, d i * δ i ^ 2 := by ring
    rw [h1, inv_mul_cancel₀ hc.ne', one_mul]
  have hQ := hG (diagonal d *ᵥ δ)
  have hD : 0 ≤ c⁻¹ * ∑ i, d i * δ i ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hc.le)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _))
  rw [← hv, hfy, hexp, hP, hE1, hE2, hE3, hsq, hcc]
  linarith

/-- `P ≤ G` as quadratic forms. -/
theorem quad_pen_le_quad {c : ℝ} (hc : 0 < c) {G : Matrix n n ℝ} (hsym : Gᵀ = G)
    (hG : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (f : n → ℝ) :
    f ⬝ᵥ pen c G (diagonal d) *ᵥ f ≤ f ⬝ᵥ G *ᵥ f := by
  have h := quad_pen_le hc hsym hG hd f 0
  rwa [Matrix.mulVec_zero, sub_zero, zero_dotProduct, mul_zero, add_zero] at h

end Quadratic

variable {V : Type*} [DecidableEq V]

/-! ### The exact form -/

/-- The quadratic form of the pair function of the region `Λ` on the box
`U`: `∑ g_a g_z G(a, z)`. -/
def pairForm (K : Sym2 V → ℝ) (Λ U : Finset V) (g : V → ℝ) : ℝ :=
  ∑ a ∈ U, ∑ z ∈ U, g a * g z * pair K Λ a z

theorem pairForm_nonneg (K : Sym2 V → ℝ) (Λ U : Finset V) (g : V → ℝ) :
    0 ≤ pairForm K Λ U g :=
  sum_mul_pair_nonneg K Λ U g

theorem pairForm_le_sq {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U : Finset V) (f : V → ℝ) :
    pairForm K Λ U f ≤ (∑ a ∈ U, |f a|) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ => ?_
  have h1 : |f a * f z * pair K Λ a z| ≤ |f a| * |f z| := by
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (abs_le.mpr ⟨by linarith [pair_nonneg hK Λ a z], pair_le_one K Λ a z⟩)
  exact (le_abs_self _).trans h1

/-- The form of a sum: the cross term is twice `∑ δ_a (G w)_a`. -/
theorem pairForm_add (K : Sym2 V → ℝ) (Λ U : Finset V) (w δ : V → ℝ) :
    pairForm K Λ U (fun a => w a + δ a) = pairForm K Λ U w +
      2 * ∑ a ∈ U, δ a * ∑ z ∈ U, pair K Λ a z * w z + pairForm K Λ U δ := by
  have hsw : ∑ a ∈ U, ∑ z ∈ U, w a * δ z * pair K Λ a z =
      ∑ a ∈ U, ∑ z ∈ U, δ a * w z * pair K Λ a z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by
      rw [pair_comm K Λ z a]
      ring
  have hcr : ∑ a ∈ U, δ a * ∑ z ∈ U, pair K Λ a z * w z =
      ∑ a ∈ U, ∑ z ∈ U, δ a * w z * pair K Λ a z :=
    Finset.sum_congr rfl fun a _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
  have e0 : pairForm K Λ U (fun a => w a + δ a) =
      ∑ a ∈ U, ∑ z ∈ U, (w a * w z * pair K Λ a z + w a * δ z * pair K Λ a z +
        δ a * w z * pair K Λ a z + δ a * δ z * pair K Λ a z) := by
    simp only [pairForm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  rw [e0]
  simp only [Finset.sum_add_distrib]
  rw [hsw, hcr]
  unfold pairForm
  ring

/-- **`P_∞(f, f)`**: the infimum over the predictors `x` supported on the
shell `S` of the form of the pair function at `f − x`. In the manuscript
`P_∞ = G − G_{·S} (G_{SS})⁻¹ G_{S·}`, which is the value at the solution of
the normal equations when `G_{SS}` is invertible
(`exactForm_eq_of_normal`). -/
def exactForm (K : Sym2 V → ℝ) (Λ U S : Finset V) (f : V → ℝ) : ℝ :=
  ⨅ x : V → ℝ, pairForm K Λ U fun a => f a - (if a ∈ S then x a else 0)

theorem exactForm_le (K : Sym2 V → ℝ) (Λ U S : Finset V) (f x : V → ℝ) :
    exactForm K Λ U S f ≤ pairForm K Λ U fun a => f a - (if a ∈ S then x a else 0) :=
  ciInf_le ⟨0, by
    rintro _ ⟨y, rfl⟩
    exact pairForm_nonneg K Λ U _⟩ x

theorem exactForm_nonneg (K : Sym2 V → ℝ) (Λ U S : Finset V) (f : V → ℝ) :
    0 ≤ exactForm K Λ U S f :=
  le_ciInf fun _ => pairForm_nonneg K Λ U _

/-- **The exact predictor**: at a solution `x` of the normal equations
`(G (f − x))_u = 0` for `u` in the shell, `P_∞(f, f) = G(f − x, f − x)`. -/
theorem exactForm_eq_of_normal (K : Sym2 V → ℝ) (Λ U S : Finset V) (f x : V → ℝ)
    (hx : ∀ u ∈ U, u ∈ S →
      ∑ z ∈ U, pair K Λ u z * (f z - (if z ∈ S then x z else 0)) = 0) :
    exactForm K Λ U S f = pairForm K Λ U fun a => f a - (if a ∈ S then x a else 0) := by
  refine le_antisymm (exactForm_le K Λ U S f x) (le_ciInf fun y => ?_)
  obtain ⟨w, hw⟩ : ∃ w : V → ℝ, w = fun a => f a - (if a ∈ S then x a else 0) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : V → ℝ, δ = fun a => if a ∈ S then x a - y a else 0 := ⟨_, rfl⟩
  have hsplit : (fun a => f a - (if a ∈ S then y a else 0)) = fun a => w a + δ a := by
    funext a
    simp only [hw, hδ]
    split_ifs <;> ring
  have hcross : ∑ a ∈ U, δ a * ∑ z ∈ U, pair K Λ a z * w z = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases haS : a ∈ S
    · have h1 : ∑ z ∈ U, pair K Λ a z * w z = 0 := by
        rw [hw]
        exact hx a ha haS
      rw [h1, mul_zero]
    · have h0 : δ a = 0 := by
        rw [hδ]
        exact ite_eq_right haS
      rw [h0, zero_mul]
  rw [← hw, hsplit, pairForm_add, hcross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (pairForm_nonneg K Λ U δ)

/-! ### The penalized forms and the exact form -/

/-- `P_t(f, f) = G(W_t, W_t) + c ∑_{z ∈ S} (P_t f)_z²`. -/
theorem penForm_eq (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c) (f : V → ℝ) :
    penForm K Λ U S c f = pairForm K Λ U (residual K Λ U S c f) +
      c * ∑ z ∈ U, (if z ∈ S then penRow K Λ U S c f z ^ 2 else 0) := by
  have h := quad_pen_eq (penMat_det_ne_zero K Λ U S hc) (fun a : U => f a)
  have e1 : resid c (pairMat K Λ U) (diagonal (shellVec U S)) (fun a : U => f a) ⬝ᵥ
      pairMat K Λ U *ᵥ resid c (pairMat K Λ U) (diagonal (shellVec U S)) (fun a : U => f a) =
      pairForm K Λ U (residual K Λ U S c f) :=
    dotProduct_mulVec_eq_sum U _ (residual K Λ U S c f) (fun a => residual_coe K Λ U S c f a)
      (fun a z => pair K Λ a z)
  have e2 : (pen c (pairMat K Λ U) (diagonal (shellVec U S)) *ᵥ fun a : U => f a) ⬝ᵥ
      diagonal (shellVec U S) *ᵥ
        (pen c (pairMat K Λ U) (diagonal (shellVec U S)) *ᵥ fun a : U => f a) =
      ∑ z ∈ U, (if z ∈ S then penRow K Λ U S c f z ^ 2 else 0) := by
    rw [← Finset.sum_coe_sort U (fun z => if z ∈ S then penRow K Λ U S c f z ^ 2 else 0)]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : (z : V) ∈ S
    · have e : shellVec U S z = 1 := ite_eq_left hz
      rw [e, one_mul, ite_eq_left hz, penRow_of_mem K Λ U S c f z.2]
      exact (sq _).symm
    · have e : shellVec U S z = 0 := ite_eq_right hz
      rw [e, zero_mul, mul_zero, ite_eq_right hz]
  rw [e1, e2] at h
  exact h

/-- `P_t ≤ G` as quadratic forms on the box. -/
theorem penForm_le_pairForm (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 < c)
    (f : V → ℝ) : penForm K Λ U S c f ≤ pairForm K Λ U f := by
  have h := quad_pen_le_quad hc (pairMat_transpose K Λ U) (pairMat_psd K Λ U)
    (shellVec_nonneg U S) (fun a : U => f a)
  have e : (fun a : U => f a) ⬝ᵥ pairMat K Λ U *ᵥ (fun a : U => f a) = pairForm K Λ U f :=
    dotProduct_mulVec_eq_sum U _ f (fun _ => rfl) (fun a z => pair K Λ a z)
  rw [e] at h
  exact h

/-- **`P_∞ ≤ P_t`**: the penalized residual `W_t` is `f` less a predictor
supported on the shell. -/
theorem exactForm_le_penForm (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c)
    (f : V → ℝ) : exactForm K Λ U S f ≤ penForm K Λ U S c f := by
  have h1 := exactForm_le K Λ U S f fun a => c * penRow K Λ U S c f a
  have hr : ∀ b ∈ U, f b - (if b ∈ S then c * penRow K Λ U S c f b else 0) =
      residual K Λ U S c f b := by
    intro b hb
    rw [residual_eq K Λ U S c f hb, mul_ite, mul_zero]
  have e : pairForm K Λ U (fun a => f a - (if a ∈ S then c * penRow K Λ U S c f a else 0)) =
      pairForm K Λ U (residual K Λ U S c f) :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun z hz => by
      simp only [hr a ha, hr z hz]
  rw [e] at h1
  have h2 := penForm_eq K Λ U S hc f
  have h3 : 0 ≤ c * ∑ z ∈ U, (if z ∈ S then penRow K Λ U S c f z ^ 2 else 0) :=
    mul_nonneg hc (Finset.sum_nonneg fun z _ => by split_ifs; exacts [sq_nonneg _, le_rfl])
  linarith

/-- **The penalized form is below every penalized predictor on the shell**:
`P_t(f, f) ≤ G(f − x, f − x) + c⁻¹ ∑_{z ∈ S} x_z²`. -/
theorem penForm_le_add (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 < c)
    (f x : V → ℝ) :
    penForm K Λ U S c f ≤ pairForm K Λ U (fun a => f a - (if a ∈ S then x a else 0)) +
      c⁻¹ * ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) := by
  have h := quad_pen_le hc (pairMat_transpose K Λ U) (pairMat_psd K Λ U) (shellVec_nonneg U S)
    (fun a : U => f a) (fun a : U => x a)
  have e1 : ((fun a : U => f a) - diagonal (shellVec U S) *ᵥ fun a : U => x a) ⬝ᵥ
      pairMat K Λ U *ᵥ ((fun a : U => f a) - diagonal (shellVec U S) *ᵥ fun a : U => x a) =
      pairForm K Λ U (fun a => f a - (if a ∈ S then x a else 0)) :=
    dotProduct_mulVec_eq_sum U _ (fun a => f a - (if a ∈ S then x a else 0))
      (fun a => by
        rw [Pi.sub_apply, Matrix.mulVec_diagonal]
        by_cases ha : (a : V) ∈ S
        · have e : shellVec U S a = 1 := ite_eq_left ha
          rw [e, one_mul, ite_eq_left ha]
        · have e : shellVec U S a = 0 := ite_eq_right ha
          rw [e, zero_mul, ite_eq_right ha])
      (fun a z => pair K Λ a z)
  have e2 : (fun a : U => x a) ⬝ᵥ diagonal (shellVec U S) *ᵥ (fun a : U => x a) =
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
  rw [e1, e2] at h
  exact h

/-- **`P_t → P_∞`** as `c = t / X → ∞`. -/
theorem tendsto_penForm_atTop (K : Sym2 V → ℝ) (Λ U S : Finset V) (f : V → ℝ) :
    Filter.Tendsto (fun c : ℝ => penForm K Λ U S c f) Filter.atTop
      (nhds (exactForm K Λ U S f)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : exactForm K Λ U S f < exactForm K Λ U S f + ε / 2 :=
    lt_add_of_pos_right _ (half_pos hε)
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hlt
  obtain ⟨X2, hX2⟩ : ∃ X2 : ℝ, X2 = ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X2 := by
    rw [hX2]
    exact Finset.sum_nonneg fun z _ => by split_ifs; exacts [sq_nonneg _, le_rfl]
  refine ⟨2 * X2 / ε + 1, fun c hcN => ?_⟩
  have hdiv : 0 ≤ 2 * X2 / ε := div_nonneg (by linarith) hε.le
  have hc : 0 < c := by linarith
  have h1 := exactForm_le_penForm K Λ U S hc.le f
  have h2 := penForm_le_add K Λ U S hc f x
  rw [← hX2] at h2
  have h3 : c⁻¹ * X2 ≤ ε / 2 := by
    rw [inv_mul_le_iff₀ hc]
    have h4 : 2 * X2 ≤ c * ε := (div_le_iff₀ hε).mp (by linarith)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The rows of `P_t f` on the shell are of order `c^{-1/2}`:
`c (P_t f)_u² ≤ G(f, f)` for `u` in the shell. -/
theorem mul_penRow_sq_le (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 < c) (f : V → ℝ)
    {u : V} (hu : u ∈ U) (huS : u ∈ S) :
    c * penRow K Λ U S c f u ^ 2 ≤ pairForm K Λ U f := by
  have h1 := penForm_eq K Λ U S hc.le f
  have h2 := penForm_le_pairForm K Λ U S hc f
  have h3 := pairForm_nonneg K Λ U (residual K Λ U S c f)
  have h4 : penRow K Λ U S c f u ^ 2 ≤
      ∑ z ∈ U, (if z ∈ S then penRow K Λ U S c f z ^ 2 else 0) := by
    have h5 := Finset.single_le_sum
      (f := fun z => if z ∈ S then penRow K Λ U S c f z ^ 2 else 0)
      (fun z _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) hu
    rwa [ite_eq_left huS] at h5
  have h6 := mul_le_mul_of_nonneg_left h4 hc.le
  linarith

/-! ### The response to a bond against a test -/

/-- The response of the pair function to the bond `uv` through the fourth
cumulant: `M_e(a, z) = G(u,a) G(v,z) + G(u,z) G(v,a) − 2 J(u, v, a, z)`. -/
theorem pairResp_eq_J4 (K : Sym2 V → ℝ) {Λ : Finset V} {u v a z : V} (huv : u ≠ v) (hu : u ∈ Λ)
    (hv : v ∈ Λ) (ha : a ∈ Λ) (hz : z ∈ Λ) :
    pairResp K Λ s(u, v) a z =
      pair K Λ u a * pair K Λ v z + pair K Λ u z * pair K Λ v a - 2 * J4 K Λ u v a z := by
  have e : ({a} ∆ {z}) ∆ ({u} ∆ {v}) = ({u} : Finset V) ∆ {v} ∆ {a} ∆ {z} := by
    rw [symmDiff_comm, ← symmDiff_assoc]
  rw [pairResp_mk K huv hu hv ha hz, e, ← four_of_mem K hu hv ha hz]
  unfold J4
  ring

/-- **The response against a test**: for every real `W` on the box,
`M_e(W, W) = 2 G(u, W) G(v, W) − 2 J(u, v, W, W)`. This is the identity of
the proof of Proposition 7.1. -/
theorem sum_mul_pairResp (K : Sym2 V → ℝ) {Λ U : Finset V} (hU : U ⊆ Λ) {u v : V} (huv : u ≠ v)
    (hu : u ∈ Λ) (hv : v ∈ Λ) (W : V → ℝ) :
    ∑ a ∈ U, ∑ z ∈ U, W a * W z * pairResp K Λ s(u, v) a z =
      2 * ((∑ a ∈ U, pair K Λ u a * W a) * ∑ z ∈ U, pair K Λ v z * W z) -
        2 * ∑ a ∈ U, ∑ z ∈ U, W a * W z * J4 K Λ u v a z := by
  have e1 : (∑ a ∈ U, pair K Λ u a * W a) * ∑ z ∈ U, pair K Λ v z * W z =
      ∑ a ∈ U, ∑ z ∈ U, W a * W z * (pair K Λ u a * pair K Λ v z) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  have e2 : (∑ a ∈ U, pair K Λ u a * W a) * ∑ z ∈ U, pair K Λ v z * W z =
      ∑ a ∈ U, ∑ z ∈ U, W a * W z * (pair K Λ u z * pair K Λ v a) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  calc ∑ a ∈ U, ∑ z ∈ U, W a * W z * pairResp K Λ s(u, v) a z
      = ∑ a ∈ U, ∑ z ∈ U, (W a * W z * (pair K Λ u a * pair K Λ v z) +
          W a * W z * (pair K Λ u z * pair K Λ v a) - 2 * (W a * W z * J4 K Λ u v a z)) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun z hz => by
          rw [pairResp_eq_J4 K huv hu hv (hU ha) (hU hz)]
          ring
    _ = ∑ a ∈ U, ∑ z ∈ U, W a * W z * (pair K Λ u a * pair K Λ v z) +
          ∑ a ∈ U, ∑ z ∈ U, W a * W z * (pair K Λ u z * pair K Λ v a) -
          2 * ∑ a ∈ U, ∑ z ∈ U, W a * W z * J4 K Λ u v a z := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by
        rw [← e1, ← e2]
        ring

/-- **The right side of (hard)**: with the input `FieldCovarianceBound`, for
a real `W` on the box that is orthogonal to the spin at `u`, `G(u, W) = 0`,
`M_e(W, W) = −2 J(u, v, W, W) ≤ 0`. -/
theorem sum_mul_pairResp_nonpos (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {Λ U : Finset Site} (hU : U ⊆ Λ) {u v : Site} (huv : u ≠ v)
    (hu : u ∈ Λ) (hv : v ∈ Λ) (W : Site → ℝ) (hWu : ∑ a ∈ U, pair K Λ u a * W a = 0) :
    ∑ a ∈ U, ∑ z ∈ U, W a * W z * pairResp K Λ s(u, v) a z =
        -(2 * ∑ a ∈ U, ∑ z ∈ U, W a * W z * J4 K Λ u v a z) ∧
      ∑ a ∈ U, ∑ z ∈ U, W a * W z * pairResp K Λ s(u, v) a z ≤ 0 := by
  have h := sum_mul_pairResp K hU huv hu hv W
  rw [hWu, zero_mul, mul_zero, zero_sub] at h
  have hs := sum_mul_J4_nonneg hD hK hu hv hU W
  exact ⟨h, by linarith⟩

/-! ### The comparison -/

/-- The derivative of `P_t(f, f)` along bonds of the shell is at most
`C / c`: the fourth cumulant enters with a favourable sign and the rows of
`P_t f` on the shell are small. -/
theorem sum_residual_pairResp_le (hD : FieldCovarianceBound) {K dK : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e) {Λ U S : Finset Site} (hU : U ⊆ Λ)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → dK s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {c : ℝ} (hc : 0 < c) (f : Site → ℝ) :
    ∑ a ∈ U, ∑ z ∈ U, residual K Λ U S c f a * residual K Λ U S c f z *
        ∑ e ∈ edges Λ, dK e * pairResp K Λ e a z ≤
      (∑ e ∈ edges Λ, dK e) * (2 * (pairForm K Λ U f / c)) := by
  obtain ⟨W, hW⟩ : ∃ W : Site → ℝ, W = residual K Λ U S c f := ⟨_, rfl⟩
  rw [← hW]
  have hrow : ∀ w ∈ U, ∑ z ∈ U, pair K Λ w z * W z = penRow K Λ U S c f w := fun w hw => by
    rw [hW]
    exact sum_pair_mul_residual K Λ U S hc.le f hw
  have hswap : ∑ a ∈ U, ∑ z ∈ U, W a * W z * ∑ e ∈ edges Λ, dK e * pairResp K Λ e a z =
      ∑ e ∈ edges Λ, dK e * ∑ a ∈ U, ∑ z ∈ U, W a * W z * pairResp K Λ e a z := by
    calc ∑ a ∈ U, ∑ z ∈ U, W a * W z * ∑ e ∈ edges Λ, dK e * pairResp K Λ e a z
        = ∑ a ∈ U, ∑ z ∈ U, ∑ e ∈ edges Λ, dK e * (W a * W z * pairResp K Λ e a z) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ a ∈ U, ∑ e ∈ edges Λ, ∑ z ∈ U, dK e * (W a * W z * pairResp K Λ e a z) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ e ∈ edges Λ, ∑ a ∈ U, ∑ z ∈ U, dK e * (W a * W z * pairResp K Λ e a z) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  induction e using Sym2.ind with
  | _ u v =>
    by_cases hne : dK s(u, v) = 0
    · simp only [hne, zero_mul, le_refl]
    · obtain ⟨⟨huU, huS⟩, hvU, hvS⟩ := hcut u v he hne
      obtain ⟨huΛ, hvΛ, huv⟩ := mk_mem_edges.mp he
      refine mul_le_mul_of_nonneg_left ?_ (hdK _)
      have hT := sum_mul_pairResp K hU huv huΛ hvΛ W
      rw [hrow u huU, hrow v hvU] at hT
      have hsign := sum_mul_J4_nonneg hD hK huΛ hvΛ hU W
      have hpu := mul_penRow_sq_le K Λ U S hc f huU huS
      have hpv := mul_penRow_sq_le K Λ U S hc f hvU hvS
      have hQ : penRow K Λ U S c f u ^ 2 + penRow K Λ U S c f v ^ 2 ≤
          2 * (pairForm K Λ U f / c) := by
        rw [← mul_div_assoc, le_div_iff₀ hc]
        linarith
      rw [hT]
      nlinarith [sq_nonneg (penRow K Λ U S c f u - penRow K Λ U S c f v)]

/-- **The comparison of the penalized forms on the shell**: with the input
`FieldCovarianceBound`, if the couplings increase from `K₀` to `K₁` only on
bonds with both ends in the shell `S` and in the box `U`, then
`P_t¹(f, f) − P_t⁰(f, f) ≤ C / c` with `C = 2 (∑_e (K₁ − K₀)_e) (∑_a |f_a|)²`
and `c = t / X`. -/
theorem penForm_sub_le_of_shell (hD : FieldCovarianceBound) {K₀ K₁ : Sym2 Site → ℝ}
    (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U S : Finset Site} (hU : U ⊆ Λ)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 →
      (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {c : ℝ} (hc : 0 < c) (f : Site → ℝ) :
    penForm K₁ Λ U S c f - penForm K₀ Λ U S c f ≤
      (∑ e ∈ edges Λ, (K₁ e - K₀ e)) * (2 * ((∑ a ∈ U, |f a|) ^ 2 / c)) := by
  have hder : ∀ s : ℝ, HasDerivAt (fun t => penForm (linePath K₀ K₁ t) Λ U S c f)
      (∑ a ∈ U, ∑ z ∈ U, residual (linePath K₀ K₁ s) Λ U S c f a *
        residual (linePath K₀ K₁ s) Λ U S c f z *
          ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e a z) s :=
    fun s => hasDerivAt_penForm K₀ K₁ Λ U S hc.le f s
  have hsum0 : 0 ≤ ∑ e ∈ edges Λ, (K₁ e - K₀ e) :=
    Finset.sum_nonneg fun e _ => sub_nonneg.mpr (h₁ e)
  have hbound : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
      deriv (fun t => penForm (linePath K₀ K₁ t) Λ U S c f) s ≤
        (∑ e ∈ edges Λ, (K₁ e - K₀ e)) * (2 * ((∑ a ∈ U, |f a|) ^ 2 / c)) := by
    intro s hs
    rw [interior_Icc] at hs
    rw [(hder s).deriv]
    have hKs : ∀ e, 0 ≤ linePath K₀ K₁ s e := linePath_nonneg h₀ h₁ hs.1.le
    have h1 := sum_residual_pairResp_le hD (dK := fun e => K₁ e - K₀ e) hKs
      (fun e => sub_nonneg.mpr (h₁ e)) hU hcut hc f
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hsum0)
    have h2 := div_le_div_of_nonneg_right (pairForm_le_sq hKs Λ U f) hc.le
    linarith
  have hmv := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun s _ => (hder s).continuousAt.continuousWithinAt)
    (fun s _ => (hder s).differentiableAt.differentiableWithinAt) hbound 0
    (Set.left_mem_Icc.mpr zero_le_one) 1 (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [sub_zero, mul_one, linePath_one, linePath_zero] at hmv
  exact hmv

/-- **The exact comparison** (Proposition 7.1, first sentence): with the
input `FieldCovarianceBound`, increasing bonds with both ends in the shell
`S` decreases `P_∞` in positive semidefinite order,
`P_∞¹(f, f) ≤ P_∞⁰(f, f)` for every real `f`. -/
theorem exactForm_anti (hD : FieldCovarianceBound) {K₀ K₁ : Sym2 Site → ℝ}
    (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U S : Finset Site} (hU : U ⊆ Λ)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 →
      (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    (f : Site → ℝ) : exactForm K₁ Λ U S f ≤ exactForm K₀ Λ U S f := by
  refine le_ciInf fun x => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ, Dn = ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) +
      (∑ e ∈ edges Λ, (K₁ e - K₀ e)) * (2 * (∑ a ∈ U, |f a|) ^ 2) := ⟨_, rfl⟩
  have hDn0 : 0 ≤ Dn := by
    rw [hDn]
    exact add_nonneg (Finset.sum_nonneg fun z _ => by split_ifs; exacts [sq_nonneg _, le_rfl])
      (mul_nonneg (Finset.sum_nonneg fun e _ => sub_nonneg.mpr (h₁ e))
        (mul_nonneg zero_le_two (sq_nonneg _)))
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Dn + 1) / ε := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    exact div_pos (by linarith) hε
  have hcε : c * ε = Dn + 1 := by rw [hcdef, div_mul_cancel₀ _ hε.ne']
  have h1 := exactForm_le_penForm K₁ Λ U S hc.le f
  have h2 := penForm_sub_le_of_shell hD h₀ h₁ hU hcut hc f
  have h3 := penForm_le_add K₀ Λ U S hc f x
  have h4 : c⁻¹ * ∑ z ∈ U, (if z ∈ S then x z ^ 2 else 0) +
      (∑ e ∈ edges Λ, (K₁ e - K₀ e)) * (2 * ((∑ a ∈ U, |f a|) ^ 2 / c)) = Dn / c := by
    rw [hDn]
    ring
  have h5 : Dn / c ≤ ε := by
    rw [div_le_iff₀ hc]
    linarith
  linarith

end HigherVoa.Ising
