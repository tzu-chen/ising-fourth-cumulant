module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix

/-!
# The penalized residual matrix

This is the linear algebra of Section 7 of the manuscript for the matrix
`P_t = (G⁻¹ + t E / X)⁻¹`, in the form `P_t = (1 + c G E)⁻¹ G` that the
manuscript uses for graphs with deleted vertices; `c = t / X` and `E` is a
nonnegative diagonal matrix. Nothing here refers to the Ising model.

## Main statements

* `det_one_add_ne_zero`: `1 + c G E` is invertible when `G` is positive
  semidefinite, `E` is a nonnegative diagonal matrix and `c ≥ 0`.
* `pen_left`, `pen_right`: `P + c G E P = G` and `P + c P E G = G`.
* `pen_sub_pen`: the resolvent identity
  `P − P' = (1 − c P' E)(G − G')(1 − c E P)` of Section 10.
* `pen_transpose`: `P` is symmetric when `G` and `E` are.
* `mulVec_resid`: `G W = P f` for `W = f − c E P f`.
* `quad_sub`: `P(f,f) − P'(f,f) = (G − G')(W', W)`.
* `abs_resid_sub_le`: the entrywise bound on `W − W'` used when the graph
  is changed for the second row.
* `hasDerivAt_quad`: formula (soft), `d/ds P(f,f) = (dG/ds)(W, W)`.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology

namespace HigherVoa.Ising

section Penalized

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `P = (1 + c G E)⁻¹ G`. With `c = t / X` and `E` the diagonal indicator
of the shell this is the matrix `P_t` of Section 7 of the manuscript. -/
def pen (c : ℝ) (G E : Matrix n n ℝ) : Matrix n n ℝ := (1 + c • (G * E))⁻¹ * G

/-- `W = f − c E P f`: the test less its penalized predictor. -/
def resid (c : ℝ) (G E : Matrix n n ℝ) (f : n → ℝ) : n → ℝ :=
  f - c • (E *ᵥ (pen c G E *ᵥ f))

/-- `1 + c G E` is invertible when `G` is positive semidefinite, `E` is a
nonnegative diagonal matrix and `c ≥ 0`. -/
theorem det_one_add_ne_zero {c : ℝ} (hc : 0 ≤ c) {G : Matrix n n ℝ}
    (hG : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (1 + c • (G * diagonal d)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv
  have hexp : (1 + c • (G * diagonal d)) *ᵥ v = v + c • (G *ᵥ (diagonal d *ᵥ v)) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  rw [hexp] at hmv
  have hy : ∀ i, (diagonal d *ᵥ v) i = d i * v i := fun i => Matrix.mulVec_diagonal d v i
  have hdot : (diagonal d *ᵥ v) ⬝ᵥ v +
      c * ((diagonal d *ᵥ v) ⬝ᵥ G *ᵥ (diagonal d *ᵥ v)) = 0 := by
    have h := congrArg (fun w => (diagonal d *ᵥ v) ⬝ᵥ w) hmv
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] using h
  have hterm : ∀ i, 0 ≤ (diagonal d *ᵥ v) i * v i := fun i => by
    rw [hy i, mul_assoc]
    exact mul_nonneg (hd i) (mul_self_nonneg (v i))
  have h1 : 0 ≤ (diagonal d *ᵥ v) ⬝ᵥ v := Finset.sum_nonneg fun i _ => hterm i
  have h2 : 0 ≤ c * ((diagonal d *ᵥ v) ⬝ᵥ G *ᵥ (diagonal d *ᵥ v)) := mul_nonneg hc (hG _)
  have h3' : (diagonal d *ᵥ v) ⬝ᵥ v = 0 := le_antisymm (by linarith) h1
  have h3 : ∑ i, (diagonal d *ᵥ v) i * v i = 0 := h3'
  have h4 : ∀ i, (diagonal d *ᵥ v) i = 0 := by
    intro i
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp h3 i (Finset.mem_univ i)
    rw [hy i] at h ⊢
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · rw [h, mul_zero]
  have h5 : diagonal d *ᵥ v = 0 := funext h4
  rw [h5, Matrix.mulVec_zero, smul_zero, add_zero] at hmv
  exact hmv

/-- The Weinstein–Aronszajn identity for `1 + c E G` and `1 + c G E`. -/
theorem det_one_add_swap (c : ℝ) (G E : Matrix n n ℝ) :
    (1 + c • (E * G)).det = (1 + c • (G * E)).det := by
  have h1 : (1 : Matrix n n ℝ) + c • (E * G) = 1 + E * (c • G) := by rw [Matrix.mul_smul]
  have h2 : (1 : Matrix n n ℝ) + c • (G * E) = 1 + (c • G) * E := by rw [Matrix.smul_mul]
  rw [h1, h2, Matrix.det_one_add_mul_comm]

theorem one_add_mul_pen {c : ℝ} {G E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0) :
    (1 + c • (G * E)) * pen c G E = G := by
  rw [pen, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mul]

/-- `P + c G E P = G`. -/
theorem pen_left {c : ℝ} {G E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0) :
    pen c G E + c • (G * E * pen c G E) = G := by
  have h1 := one_add_mul_pen h
  rwa [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul] at h1

theorem pen_mul_one_add {c : ℝ} {G E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0) :
    pen c G E * (1 + c • (E * G)) = G := by
  have hcomm : G * (1 + c • (E * G)) = (1 + c • (G * E)) * G := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  rw [pen, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]

/-- `P + c P E G = G`. -/
theorem pen_right {c : ℝ} {G E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0) :
    pen c G E + c • (pen c G E * E * G) = G := by
  have h1 := pen_mul_one_add h
  rwa [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc] at h1

omit [Fintype n] [DecidableEq n] in
/-- Bookkeeping for the resolvent identity in a ring. -/
theorem resolvent_aux {R : Type*} [Ring R] (X Y G G' P P' : R) (e2 : G * Y = P)
    (e1 : X * G' = P') : X * (G - G') * Y = X * P - P' * Y := by
  rw [mul_sub, sub_mul, mul_assoc X G Y, e2, e1]

/-- **The resolvent identity**: `P − P' = (1 − c P' E)(G − G')(1 − c E P)`. -/
theorem pen_sub_pen {c : ℝ} {G G' E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0)
    (h' : (1 + c • (G' * E)).det ≠ 0) :
    pen c G E - pen c G' E =
      (1 - c • (pen c G' E * E)) * (G - G') * (1 - c • (E * pen c G E)) := by
  have e2 : G * (1 - c • (E * pen c G E)) = pen c G E := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc]
    exact sub_eq_of_eq_add (pen_left h).symm
  have e1 : (1 - c • (pen c G' E * E)) * G' = pen c G' E := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    exact sub_eq_of_eq_add (pen_right h').symm
  have a1 : (1 - c • (pen c G' E * E)) * pen c G E =
      pen c G E - c • (pen c G' E * E * pen c G E) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have a2 : pen c G' E * (1 - c • (E * pen c G E)) =
      pen c G' E - c • (pen c G' E * E * pen c G E) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
  rw [resolvent_aux _ _ G G' _ _ e2 e1, a1, a2]
  abel

/-- `P` is symmetric when `G` and `E` are. -/
theorem pen_transpose {c : ℝ} {G E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0)
    (hG : Gᵀ = G) (hE : Eᵀ = E) : (pen c G E)ᵀ = pen c G E := by
  have h2 : (1 + c • (E * G)).det ≠ 0 := by
    rw [det_one_add_swap]
    exact h
  have hP : pen c G E = G * (1 + c • (E * G))⁻¹ := by
    calc pen c G E = pen c G E * ((1 + c • (E * G)) * (1 + c • (E * G))⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h2), Matrix.mul_one]
      _ = G * (1 + c • (E * G))⁻¹ := by rw [← Matrix.mul_assoc, pen_mul_one_add h]
  calc (pen c G E)ᵀ = Gᵀ * ((1 + c • (G * E))⁻¹)ᵀ := by rw [pen, Matrix.transpose_mul]
    _ = G * (1 + c • (E * G))⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_smul, Matrix.transpose_mul, hG, hE]
    _ = pen c G E := hP.symm

theorem resid_eq (c : ℝ) (G E : Matrix n n ℝ) (f : n → ℝ) :
    resid c G E f = (1 - c • (E * pen c G E)) *ᵥ f := by
  rw [resid, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- `G W = P f`: the pair function applied to the residual test is the
penalized residual of `f`. -/
theorem mulVec_resid {c : ℝ} {G E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0)
    (f : n → ℝ) : G *ᵥ resid c G E f = pen c G E *ᵥ f := by
  have h1 : G * (1 - c • (E * pen c G E)) = pen c G E := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc]
    exact sub_eq_of_eq_add (pen_left h).symm
  rw [resid_eq, Matrix.mulVec_mulVec, h1]

/-- `P(f,f) − P'(f,f) = (G − G')(W', W)`. -/
theorem quad_sub {c : ℝ} {G G' E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0)
    (h' : (1 + c • (G' * E)).det ≠ 0) (hG' : G'ᵀ = G') (hE : Eᵀ = E) (f : n → ℝ) :
    f ⬝ᵥ pen c G E *ᵥ f - f ⬝ᵥ pen c G' E *ᵥ f =
      resid c G' E f ⬝ᵥ (G - G') *ᵥ resid c G E f := by
  have hT : (1 - c • (pen c G' E * E))ᵀ = 1 - c • (E * pen c G' E) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_mul, pen_transpose h' hG' hE, hE]
  calc f ⬝ᵥ pen c G E *ᵥ f - f ⬝ᵥ pen c G' E *ᵥ f
      = f ⬝ᵥ (pen c G E - pen c G' E) *ᵥ f := by rw [Matrix.sub_mulVec, dotProduct_sub]
    _ = f ⬝ᵥ (1 - c • (pen c G' E * E)) *ᵥ
          ((G - G') *ᵥ ((1 - c • (E * pen c G E)) *ᵥ f)) := by
        rw [pen_sub_pen h h', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (1 - c • (pen c G' E * E))ᵀ *ᵥ f ⬝ᵥ
          (G - G') *ᵥ ((1 - c • (E * pen c G E)) *ᵥ f) := by
        rw [Matrix.dotProduct_mulVec f (1 - c • (pen c G' E * E)), Matrix.mulVec_transpose]
    _ = resid c G' E f ⬝ᵥ (G - G') *ᵥ resid c G E f := by
        rw [hT, ← resid_eq, ← resid_eq]

/-- The change of the residual test when the matrix changes. -/
theorem resid_sub_resid {c : ℝ} {G G' E : Matrix n n ℝ} (h : (1 + c • (G * E)).det ≠ 0)
    (h' : (1 + c • (G' * E)).det ≠ 0) (f : n → ℝ) :
    resid c G E f - resid c G' E f =
      -(c • (E *ᵥ ((1 - c • (pen c G' E * E)) *ᵥ ((G - G') *ᵥ resid c G E f)))) := by
  have h1 : (pen c G E - pen c G' E) *ᵥ f =
      (1 - c • (pen c G' E * E)) *ᵥ ((G - G') *ᵥ resid c G E f) := by
    rw [pen_sub_pen h h', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← resid_eq]
  rw [← h1, resid, resid, Matrix.sub_mulVec, Matrix.mulVec_sub, smul_sub]
  abel

/-- The entrywise bound on the change of the residual test: with `E` a
diagonal matrix with entries in `[0, 1]`, `G' ≤ G` entrywise and `|W| ≤ m`,
`|W − W'|_z ≤ c m (d_z ℓ_z + c d_z ∑_w |P'(z,w)| ℓ_w)`, where `ℓ` is the
row sum of `G − G'`. -/
theorem abs_resid_sub_le {c : ℝ} (hc : 0 ≤ c) {G G' : Matrix n n ℝ} {d : n → ℝ}
    (h : (1 + c • (G * diagonal d)).det ≠ 0) (h' : (1 + c • (G' * diagonal d)).det ≠ 0)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (hD : ∀ i j, G' i j ≤ G i j) (f : n → ℝ)
    {m : ℝ} (hW : ∀ j, |resid c G (diagonal d) f j| ≤ m) (z : n) :
    |resid c G (diagonal d) f z - resid c G' (diagonal d) f z| ≤
      c * m * (d z * ∑ b, (G z b - G' z b) +
        c * (d z * ∑ w, |pen c G' (diagonal d) z w| * ∑ b, (G w b - G' w b))) := by
  have hxb : ∀ w, |((G - G') *ᵥ resid c G (diagonal d) f) w| ≤ m * ∑ b, (G w b - G' w b) := by
    intro w
    have e : ((G - G') *ᵥ resid c G (diagonal d) f) w =
        ∑ b, (G w b - G' w b) * resid c G (diagonal d) f b := rfl
    rw [e, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hD w b)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hW b) (sub_nonneg.mpr (hD w b))
  have e1 : (1 - c • (pen c G' (diagonal d) * diagonal d)) *ᵥ
      ((G - G') *ᵥ resid c G (diagonal d) f) =
      (G - G') *ᵥ resid c G (diagonal d) f - c • (pen c G' (diagonal d) *ᵥ
        (diagonal d *ᵥ ((G - G') *ᵥ resid c G (diagonal d) f))) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have e2 : (pen c G' (diagonal d) *ᵥ
      (diagonal d *ᵥ ((G - G') *ᵥ resid c G (diagonal d) f))) z =
      ∑ w, pen c G' (diagonal d) z w *
        (d w * ((G - G') *ᵥ resid c G (diagonal d) f) w) := by
    change ∑ w, pen c G' (diagonal d) z w *
      (diagonal d *ᵥ ((G - G') *ᵥ resid c G (diagonal d) f)) w = _
    exact Finset.sum_congr rfl fun w _ => by rw [Matrix.mulVec_diagonal]
  have hentry : resid c G (diagonal d) f z - resid c G' (diagonal d) f z =
      -(c * (d z * (((G - G') *ᵥ resid c G (diagonal d) f) z -
        c * ∑ w, pen c G' (diagonal d) z w *
          (d w * ((G - G') *ᵥ resid c G (diagonal d) f) w)))) := by
    have h0 := congrFun (resid_sub_resid h h' f) z
    rw [Pi.sub_apply] at h0
    rw [h0, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, e1, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, e2]
  have hsum : |∑ w, pen c G' (diagonal d) z w *
      (d w * ((G - G') *ᵥ resid c G (diagonal d) f) w)| ≤
      ∑ w, |pen c G' (diagonal d) z w| * (m * ∑ b, (G w b - G' w b)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (hd0 w)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc d w * |((G - G') *ᵥ resid c G (diagonal d) f) w|
        ≤ 1 * |((G - G') *ᵥ resid c G (diagonal d) f) w| :=
          mul_le_mul_of_nonneg_right (hd1 w) (abs_nonneg _)
      _ = |((G - G') *ᵥ resid c G (diagonal d) f) w| := one_mul _
      _ ≤ m * ∑ b, (G w b - G' w b) := hxb w
  have htri : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
    rw [abs_le]
    constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]
  have hmain : |((G - G') *ᵥ resid c G (diagonal d) f) z -
      c * ∑ w, pen c G' (diagonal d) z w *
        (d w * ((G - G') *ᵥ resid c G (diagonal d) f) w)| ≤
      m * ∑ b, (G z b - G' z b) +
        c * ∑ w, |pen c G' (diagonal d) z w| * (m * ∑ b, (G w b - G' w b)) := by
    refine (htri _ _).trans (add_le_add (hxb z) ?_)
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hsum hc
  have hfac : ∑ w, |pen c G' (diagonal d) z w| * (m * ∑ b, (G w b - G' w b)) =
      m * ∑ w, |pen c G' (diagonal d) z w| * ∑ b, (G w b - G' w b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hentry, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (hd0 z)]
  calc c * (d z * |((G - G') *ᵥ resid c G (diagonal d) f) z -
        c * ∑ w, pen c G' (diagonal d) z w *
          (d w * ((G - G') *ᵥ resid c G (diagonal d) f) w)|)
      ≤ c * (d z * (m * ∑ b, (G z b - G' z b) +
          c * ∑ w, |pen c G' (diagonal d) z w| * (m * ∑ b, (G w b - G' w b)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (hd0 z)) hc
    _ = c * m * (d z * ∑ b, (G z b - G' z b) +
          c * (d z * ∑ w, |pen c G' (diagonal d) z w| * ∑ b, (G w b - G' w b))) := by
        rw [hfac]
        ring

/-- `P` depends continuously on `G`. -/
theorem continuous_pen {ι : Type*} [TopologicalSpace ι] {G : ι → Matrix n n ℝ}
    (hG : Continuous G) (c : ℝ) (E : Matrix n n ℝ) (h : ∀ s, (1 + c • (G s * E)).det ≠ 0) :
    Continuous fun s => pen c (G s) E := by
  have hA : Continuous fun s => (1 : Matrix n n ℝ) + c • (G s * E) :=
    continuous_const.add ((hG.matrix_mul continuous_const).const_smul c)
  have hinv : Continuous fun s => (1 + c • (G s * E))⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    have hring : ContinuousAt Ring.inverse (1 + c • (G s * E)).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (h s)
    exact ContinuousAt.comp (f := fun s => (1 : Matrix n n ℝ) + c • (G s * E))
      (continuousAt_matrix_inv _ hring) hA.continuousAt
  exact hinv.matrix_mul hG

theorem continuous_resid {ι : Type*} [TopologicalSpace ι] {G : ι → Matrix n n ℝ}
    (hG : Continuous G) (c : ℝ) (E : Matrix n n ℝ) (h : ∀ s, (1 + c • (G s * E)).det ≠ 0)
    (f : n → ℝ) : Continuous fun s => resid c (G s) E f := by
  have hP := continuous_pen hG c E h
  unfold resid
  exact continuous_const.sub
    ((continuous_const.matrix_mulVec (hP.matrix_mulVec continuous_const)).const_smul c)

omit [Fintype n] [DecidableEq n] in
/-- The derivative of a product one of whose factors vanishes at the point
needs only continuity of the other factor. -/
theorem hasDerivAt_mul_of_eq_zero {a b : ℝ → ℝ} {a' s₀ : ℝ} (ha : HasDerivAt a a' s₀)
    (ha0 : a s₀ = 0) (hb : ContinuousAt b s₀) :
    HasDerivAt (fun s => a s * b s) (a' * b s₀) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at ha ⊢
  have hb' : Tendsto b (𝓝[≠] s₀) (𝓝 (b s₀)) := hb.tendsto.mono_left nhdsWithin_le_nhds
  refine (ha.mul hb').congr fun s => ?_
  simp only [slope_def_field, ha0, zero_mul, sub_zero]
  ring

/-- **Formula (soft)** of Proposition 7.1: along a path of symmetric
matrices, `d/ds P(f,f) = (dG/ds)(W, W)` with `W = f − c E P f`. -/
theorem hasDerivAt_quad {G : ℝ → Matrix n n ℝ} {G' E : Matrix n n ℝ} {c s₀ : ℝ}
    (hG : ∀ i j, HasDerivAt (fun s => G s i j) (G' i j) s₀) (hcont : Continuous G)
    (h : ∀ s, (1 + c • (G s * E)).det ≠ 0) (hsym : (G s₀)ᵀ = G s₀) (hE : Eᵀ = E)
    (f : n → ℝ) :
    HasDerivAt (fun s => f ⬝ᵥ pen c (G s) E *ᵥ f)
      (resid c (G s₀) E f ⬝ᵥ G' *ᵥ resid c (G s₀) E f) s₀ := by
  have hWc : ∀ j, ContinuousAt (fun s => resid c (G s) E f j) s₀ := fun j =>
    ((continuous_apply j).comp (continuous_resid hcont c E h f)).continuousAt
  have hq : ∀ s, f ⬝ᵥ pen c (G s) E *ᵥ f = f ⬝ᵥ pen c (G s₀) E *ᵥ f +
      ∑ i, resid c (G s₀) E f i * ∑ j, (G s i j - G s₀ i j) * resid c (G s) E f j := by
    intro s
    have h1 := quad_sub (h s) (h s₀) hsym hE f
    have e : resid c (G s₀) E f ⬝ᵥ (G s - G s₀) *ᵥ resid c (G s) E f =
        ∑ i, resid c (G s₀) E f i * ∑ j, (G s i j - G s₀ i j) * resid c (G s) E f j := rfl
    rw [← e, ← h1]
    ring
  have hd : HasDerivAt (fun s => ∑ i, resid c (G s₀) E f i *
      ∑ j, (G s i j - G s₀ i j) * resid c (G s) E f j)
      (∑ i, resid c (G s₀) E f i * ∑ j, G' i j * resid c (G s₀) E f j) s₀ :=
    HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
      hasDerivAt_mul_of_eq_zero ((hG i j).sub_const (G s₀ i j)) (sub_self _)
        (hWc j)).const_mul (resid c (G s₀) E f i)
  have hfun : (fun s => f ⬝ᵥ pen c (G s) E *ᵥ f) = fun s => f ⬝ᵥ pen c (G s₀) E *ᵥ f +
      ∑ i, resid c (G s₀) E f i * ∑ j, (G s i j - G s₀ i j) * resid c (G s) E f j :=
    funext hq
  rw [hfun]
  exact hd.const_add _

end Penalized

end HigherVoa.Ising
