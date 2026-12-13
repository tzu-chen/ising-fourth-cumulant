module

public import HigherVoa.Ising.Clock
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The deterministic estimate (tail) of Lemma 9.1

The first step of Lemma 9.1 bounds the rows of `P_t` and establishes the
estimate (tail) on its entries for every depleted graph.

The first section is about real matrices. `G` is symmetric, positive
semidefinite, with nonnegative entries and rows at most `m`; `d` has values
in `[0, 1]`; `P = (1 + c G E)⁻¹ G` with `E = diagonal d`. Then
`0 ≼ P ≼ G`, so `P` is bounded on `ℓ²` by `m`. For a split `G = Gn + Gf`
into a near part with rows at most `ζ`, `c ζ ≤ 1/2`, and a far part with
entries at most `φ`, the rows of `P` have absolute sum at most
`2 m (1 + c N φ)`, where `N` is the number of indices. For a second split
the entries of `P` are at most a remainder with small rows plus a constant.

## Main statements

* `quad_le_of_rows`: Schur's test.
* `pen_quad_nonneg`, `pen_quad_le`: `0 ≼ P ≼ G`.
* `sum_sq_mulVec_le`: the `ℓ²` bound for a matrix between `0` and `G`.
* `sum_abs_pen_le`: the bound on the rows of `P`.
* `abs_pen_le_split`, `sum_near_le`: the entries of `P`.
* `sum_abs_penEntry_le`, `abs_penEntry_le_tailRem`, `sum_tailRem_le`: the
  same for the pair function of a finite region.
* `abs_penForm_sub_le_of_split`: Theorem 10.1 on a finite region with no
  hypothesis left from Lemma 9.1.
-/

@[expose] public section

noncomputable section

open Matrix

namespace HigherVoa.Ising

section MatrixTail

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- **Schur's test** for a symmetric matrix with nonnegative entries whose
rows sum to at most `m`. -/
theorem quad_le_of_rows {G : Matrix n n ℝ} (hG0 : ∀ i j, 0 ≤ G i j) (hGs : Gᵀ = G) {m : ℝ}
    (hm : ∀ i, ∑ j, G i j ≤ m) (w : n → ℝ) : w ⬝ᵥ G *ᵥ w ≤ m * ∑ i, w i ^ 2 := by
  have hsym : ∀ i j, G j i = G i j := fun i j => congrFun (congrFun hGs i) j
  have e : w ⬝ᵥ G *ᵥ w = ∑ i, ∑ j, G i j * (w i * w j) := by
    change ∑ i, w i * ∑ j, G i j * w j = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∑ i, ∑ j, G i j * w j ^ 2 = ∑ i, ∑ j, G i j * w i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]
  have hB : ∑ i, ∑ j, G i j * w i ^ 2 ≤ m * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hm i) (sq_nonneg _)
  have hC : 2 * ∑ i, ∑ j, G i j * (w i * w j) ≤
      ∑ i, ∑ j, G i j * w i ^ 2 + ∑ i, ∑ j, G i j * w j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [mul_nonneg (hG0 i j) (sq_nonneg (w i - w j))]
  rw [e]
  linarith

omit [DecidableEq n] in
/-- A symmetric matrix between `0` and a matrix that passes Schur's test with
constant `m` is bounded by `m` on `ℓ²`. -/
theorem sum_sq_mulVec_le {Q G : Matrix n n ℝ} (hQs : Qᵀ = Q)
    (hQ0 : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ Q *ᵥ x) (hQG : ∀ x : n → ℝ, x ⬝ᵥ Q *ᵥ x ≤ x ⬝ᵥ G *ᵥ x)
    (hG0 : ∀ i j, 0 ≤ G i j) (hGs : Gᵀ = G) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ i, ∑ j, G i j ≤ m)
    (v : n → ℝ) : ∑ i, (Q *ᵥ v) i ^ 2 ≤ m ^ 2 * ∑ i, v i ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = Q *ᵥ v := ⟨_, rfl⟩
  rw [← hw]
  have hsym : v ⬝ᵥ Q *ᵥ w = w ⬝ᵥ Q *ᵥ v := by
    rw [Matrix.dotProduct_mulVec v Q w, ← Matrix.mulVec_transpose, hQs]
    exact dotProduct_comm _ _
  have e2 : w ⬝ᵥ Q *ᵥ v = ∑ i, w i ^ 2 := by
    rw [← hw]
    exact Finset.sum_congr rfl fun i _ => (sq (w i)).symm
  have h1 : w ⬝ᵥ Q *ᵥ w ≤ m * ∑ i, w i ^ 2 := (hQG w).trans (quad_le_of_rows hG0 hGs hm w)
  have h2 : v ⬝ᵥ Q *ᵥ v ≤ m * ∑ i, v i ^ 2 := (hQG v).trans (quad_le_of_rows hG0 hGs hm v)
  have key : ∀ s : ℝ,
      2 * s * ∑ i, w i ^ 2 ≤ m * ∑ i, w i ^ 2 + s ^ 2 * (m * ∑ i, v i ^ 2) := by
    intro s
    have h0 := hQ0 (w - s • v)
    have e : (w - s • v) ⬝ᵥ Q *ᵥ (w - s • v) =
        w ⬝ᵥ Q *ᵥ w - 2 * s * (w ⬝ᵥ Q *ᵥ v) + s ^ 2 * (v ⬝ᵥ Q *ᵥ v) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
      ring
    rw [e, e2] at h0
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]
  rcases hm0.eq_or_lt with hm' | hm'
  · have h := key 1
    rw [← hm'] at h ⊢
    linarith
  · have h := key m
    have h3 : m * ∑ i, w i ^ 2 ≤ m * (m ^ 2 * ∑ i, v i ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h3 hm'

omit [DecidableEq n] in
/-- The image of a vector with small entries, in absolute sum. -/
theorem sum_abs_mulVec_le {Q G : Matrix n n ℝ} (hQs : Qᵀ = Q)
    (hQ0 : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ Q *ᵥ x) (hQG : ∀ x : n → ℝ, x ⬝ᵥ Q *ᵥ x ≤ x ⬝ᵥ G *ᵥ x)
    (hG0 : ∀ i j, 0 ≤ G i j) (hGs : Gᵀ = G) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ i, ∑ j, G i j ≤ m)
    {v : n → ℝ} {φ : ℝ} (hφ0 : 0 ≤ φ) (hv : ∀ k, |v k| ≤ φ) :
    ∑ i, |(Q *ᵥ v) i| ≤ (Fintype.card n : ℝ) * m * φ := by
  have h1 := sum_sq_mulVec_le hQs hQ0 hQG hG0 hGs hm0 hm v
  have hN : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have h2 : ∑ i, v i ^ 2 ≤ (Fintype.card n : ℝ) * φ ^ 2 := by
    have h : ∑ i, v i ^ 2 ≤ ∑ _i : n, φ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    rwa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h
  have h3 : (∑ i, |(Q *ᵥ v) i|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i, |(Q *ᵥ v) i| ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(Q *ᵥ v) i|)
    rwa [Finset.card_univ] at h
  have h4 : ∑ i, |(Q *ᵥ v) i| ^ 2 = ∑ i, (Q *ᵥ v) i ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs _
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hN hm0) hφ0)
  calc (∑ i, |(Q *ᵥ v) i|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i, (Q *ᵥ v) i ^ 2 := by
        rw [← h4]
        exact h3
    _ ≤ (Fintype.card n : ℝ) * (m ^ 2 * ((Fintype.card n : ℝ) * φ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg m))) hN
    _ = ((Fintype.card n : ℝ) * m * φ) ^ 2 := by ring

/-- `P ≽ 0`. -/
theorem pen_quad_nonneg {c : ℝ} (hc : 0 ≤ c) {G : Matrix n n ℝ}
    (hG : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (f : n → ℝ) :
    0 ≤ f ⬝ᵥ pen c G (diagonal d) *ᵥ f := by
  have h := det_one_add_ne_zero hc hG hd
  have hGW := mulVec_resid h f
  obtain ⟨u, hu⟩ : ∃ u, u = pen c G (diagonal d) *ᵥ f := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = resid c G (diagonal d) f := ⟨_, rfl⟩
  have hf : f = W + c • (diagonal d *ᵥ u) := by
    rw [hW, hu, resid]
    exact (sub_add_cancel _ _).symm
  rw [← hW, ← hu] at hGW
  rw [← hu]
  have e1 : W ⬝ᵥ u = W ⬝ᵥ G *ᵥ W := by rw [hGW]
  have e2 : (diagonal d *ᵥ u) ⬝ᵥ u = ∑ i, d i * u i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mulVec_diagonal]
      ring
  have e : f ⬝ᵥ u = W ⬝ᵥ G *ᵥ W + c * ∑ i, d i * u i ^ 2 := by
    rw [← e1, ← e2]
    conv_lhs => rw [hf]
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [e]
  exact add_nonneg (hG W) (mul_nonneg hc
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)))

/-- `P ≼ G`. -/
theorem pen_quad_le {c : ℝ} (hc : 0 ≤ c) {G : Matrix n n ℝ} (hGs : Gᵀ = G)
    (hG : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (f : n → ℝ) :
    f ⬝ᵥ pen c G (diagonal d) *ᵥ f ≤ f ⬝ᵥ G *ᵥ f := by
  have h := det_one_add_ne_zero hc hG hd
  have hGW := mulVec_resid h f
  obtain ⟨u, hu⟩ : ∃ u, u = pen c G (diagonal d) *ᵥ f := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = resid c G (diagonal d) f := ⟨_, rfl⟩
  have hf : f = W + c • (diagonal d *ᵥ u) := by
    rw [hW, hu, resid]
    exact (sub_add_cancel _ _).symm
  rw [← hW, ← hu] at hGW
  rw [← hu]
  obtain ⟨y, hy⟩ : ∃ y, y = diagonal d *ᵥ u := ⟨_, rfl⟩
  rw [← hy] at hf
  have hGf : G *ᵥ f = u + c • (G *ᵥ y) := by
    conv_lhs => rw [hf]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hGW]
  have hsym : f ⬝ᵥ G *ᵥ y = (G *ᵥ f) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec f G y, ← Matrix.mulVec_transpose, hGs]
  have e3 : u ⬝ᵥ y = ∑ i, d i * u i ^ 2 := by
    rw [hy]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.mulVec_diagonal]
      ring
  have e : f ⬝ᵥ G *ᵥ f = f ⬝ᵥ u + c * (u ⬝ᵥ y + c * (y ⬝ᵥ G *ᵥ y)) := by
    calc f ⬝ᵥ G *ᵥ f = f ⬝ᵥ (u + c • (G *ᵥ y)) := by rw [hGf]
      _ = f ⬝ᵥ u + c * (f ⬝ᵥ G *ᵥ y) := by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = f ⬝ᵥ u + c * ((u + c • (G *ᵥ y)) ⬝ᵥ y) := by rw [hsym, hGf]
      _ = f ⬝ᵥ u + c * (u ⬝ᵥ y + c * (y ⬝ᵥ G *ᵥ y)) := by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (G *ᵥ y) y]
  rw [e, e3]
  have h2 : 0 ≤ ∑ i, d i * u i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)
  have h3 := mul_nonneg hc (add_nonneg h2 (mul_nonneg hc (hG y)))
  linarith

/-- The entries of the resolvent equation `P = G − c G E P`. -/
theorem pen_apply {c : ℝ} {G : Matrix n n ℝ} {d : n → ℝ}
    (h : (1 + c • (G * diagonal d)).det ≠ 0) (i l : n) :
    pen c G (diagonal d) i l = G i l - c * ∑ k, G i k * d k * pen c G (diagonal d) k l := by
  have h1 := congrFun (congrFun (pen_left h) i) l
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h1
  have h2 : ∑ k, (G * diagonal d) i k * pen c G (diagonal d) k l =
      ∑ k, G i k * d k * pen c G (diagonal d) k l :=
    Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]
  rw [h2] at h1
  linarith

theorem pen_symm {c : ℝ} {G : Matrix n n ℝ} {d : n → ℝ}
    (h : (1 + c • (G * diagonal d)).det ≠ 0) (hGs : Gᵀ = G) (k l : n) :
    pen c G (diagonal d) k l = pen c G (diagonal d) l k :=
  congrFun (congrFun (pen_transpose h hGs (Matrix.diagonal_transpose d)) l) k

omit [DecidableEq n] in
/-- The near part against the rows of a matrix. -/
theorem sum_sum_near_le {Gn P : Matrix n n ℝ} {d : n → ℝ} (hGn0 : ∀ i k, 0 ≤ Gn i k)
    (hd1 : ∀ i, d i ≤ 1) {ζ A : ℝ} (hnear : ∀ i, ∑ k, Gn i k ≤ ζ)
    (hA : ∀ k, ∑ l, |P k l| ≤ A) (hA0 : 0 ≤ A) (j : n) :
    ∑ l, ∑ k, Gn j k * d k * |P k l| ≤ ζ * A := by
  rw [Finset.sum_comm]
  calc ∑ k, ∑ l, Gn j k * d k * |P k l| = ∑ k, Gn j k * d k * ∑ l, |P k l| :=
        Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k, Gn j k * A := Finset.sum_le_sum fun k _ =>
        mul_le_mul ((mul_le_mul_of_nonneg_left (hd1 k) (hGn0 j k)).trans (mul_one _).le)
          (hA k) (Finset.sum_nonneg fun l _ => abs_nonneg _) (hGn0 j k)
    _ = (∑ k, Gn j k) * A := (Finset.sum_mul _ _ _).symm
    _ ≤ ζ * A := mul_le_mul_of_nonneg_right (hnear j) hA0

/-- **The rows of `P`.** If `G = Gn + Gf` with the rows of `Gn` at most `ζ`,
`c ζ ≤ 1/2`, and the entries of `Gf` at most `φ`, then every row of `P` has
absolute sum at most `2 m (1 + c N φ)`. The far part is bounded in `ℓ²`
through `0 ≼ P ≼ G`; the near part is absorbed. -/
theorem sum_abs_pen_le {c : ℝ} (hc : 0 ≤ c) {G : Matrix n n ℝ} (hGs : Gᵀ = G)
    (hG : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x) (hG0 : ∀ i j, 0 ≤ G i j) {d : n → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) {m : ℝ} (hm : ∀ i, ∑ j, G i j ≤ m)
    {Gn Gf : Matrix n n ℝ} (hsplit : ∀ i k, G i k = Gn i k + Gf i k)
    (hGn0 : ∀ i k, 0 ≤ Gn i k) (hGf0 : ∀ i k, 0 ≤ Gf i k) {ζ φ : ℝ}
    (hnear : ∀ i, ∑ k, Gn i k ≤ ζ) (hfar : ∀ i k, Gf i k ≤ φ) (hφ0 : 0 ≤ φ)
    (hζ : c * ζ ≤ 1 / 2) (i : n) :
    ∑ l, |pen c G (diagonal d) i l| ≤ 2 * m * (1 + c * (Fintype.card n : ℝ) * φ) := by
  have h := det_one_add_ne_zero hc hG hd0
  have hm0 : 0 ≤ m := (Finset.sum_nonneg fun j _ => hG0 i j).trans (hm i)
  have hPe := pen_apply h (c := c) (G := G) (d := d)
  have hPs := pen_symm h hGs
  have hPT := pen_transpose h hGs (Matrix.diagonal_transpose d)
  have hP0 := pen_quad_nonneg hc hG hd0
  have hPG := pen_quad_le hc hGs hG hd0
  obtain ⟨P, hP⟩ : ∃ P, P = pen c G (diagonal d) := ⟨_, rfl⟩
  rw [← hP] at hPe hPs hPT hP0 hPG ⊢
  -- the far part, by the `ℓ²` bound
  have hfarrow : ∀ j, ∑ l, |∑ k, Gf j k * d k * P k l| ≤ (Fintype.card n : ℝ) * m * φ := by
    intro j
    have hv : ∀ k, |Gf j k * d k| ≤ φ := fun k => by
      rw [abs_of_nonneg (mul_nonneg (hGf0 j k) (hd0 k))]
      exact (mul_le_mul (hfar j k) (hd1 k) (hd0 k) hφ0).trans (mul_one φ).le
    have h3 := sum_abs_mulVec_le hPT hP0 hPG hG0 hGs hm0 hm hφ0 hv
    have e : ∀ l, (P *ᵥ fun k => Gf j k * d k) l = ∑ k, Gf j k * d k * P k l := fun l => by
      change ∑ k, P l k * (Gf j k * d k) = _
      exact Finset.sum_congr rfl fun k _ => by
        rw [hPs l k]
        ring
    simpa only [e] using h3
  -- a row from a bound on all rows
  have hrow : ∀ A : ℝ, (∀ k, ∑ l, |P k l| ≤ A) → ∀ j,
      ∑ l, |P j l| ≤ m + c * (ζ * A) + c * ((Fintype.card n : ℝ) * m * φ) := by
    intro A hA j
    have hA0 : 0 ≤ A := (Finset.sum_nonneg fun l _ => abs_nonneg _).trans (hA j)
    have h1 : ∀ l, |P j l| ≤ G j l + c * (∑ k, Gn j k * d k * |P k l|) +
        c * |∑ k, Gf j k * d k * P k l| := by
      intro l
      obtain ⟨X, hX⟩ : ∃ X, X = ∑ k, Gn j k * d k * P k l := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ k, Gf j k * d k * P k l := ⟨_, rfl⟩
      have e : ∑ k, G j k * d k * P k l = X + Y := by
        rw [hX, hY, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          rw [hsplit j k]
          ring
      have h2 : |X| ≤ ∑ k, Gn j k * d k * |P k l| := by
        rw [hX]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hGn0 j k) (hd0 k))]))
      rw [← hY]
      calc |P j l| = |G j l - c * (X + Y)| := by rw [hPe j l, e]
        _ ≤ |G j l| + |c * (X + Y)| := abs_sub_le_add _ _
        _ ≤ G j l + c * (∑ k, Gn j k * d k * |P k l|) + c * |Y| := by
            rw [abs_of_nonneg (hG0 j l), abs_mul, abs_of_nonneg hc]
            have h3 := mul_le_mul_of_nonneg_left ((abs_add_le X Y).trans
              (add_le_add h2 le_rfl)) hc
            linarith
    have h4 := sum_sum_near_le hGn0 hd1 hnear hA hA0 j
    calc ∑ l, |P j l| ≤ ∑ l, (G j l + c * (∑ k, Gn j k * d k * |P k l|) +
          c * |∑ k, Gf j k * d k * P k l|) := Finset.sum_le_sum fun l _ => h1 l
      _ = ∑ l, G j l + c * ∑ l, ∑ k, Gn j k * d k * |P k l| +
          c * ∑ l, |∑ k, Gf j k * d k * P k l| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ m + c * (ζ * A) + c * ((Fintype.card n : ℝ) * m * φ) :=
          add_le_add (add_le_add (hm j) (mul_le_mul_of_nonneg_left h4 hc))
            (mul_le_mul_of_nonneg_left (hfarrow j) hc)
  -- the largest row
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => ∑ l, |P k l|)
    ⟨i, Finset.mem_univ i⟩
  have hA : ∀ k, ∑ l, |P k l| ≤ ∑ l, |P i₀ l| := fun k => hmax k (Finset.mem_univ k)
  have h6 := hrow _ hA i₀
  have ha0 : 0 ≤ ∑ l, |P i₀ l| := Finset.sum_nonneg fun l _ => abs_nonneg _
  have h7 : c * (ζ * ∑ l, |P i₀ l|) ≤ 1 / 2 * ∑ l, |P i₀ l| := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hζ ha0
  have h8 : ∑ l, |P i₀ l| ≤ 2 * m * (1 + c * (Fintype.card n : ℝ) * φ) := by linarith
  exact (hA i).trans h8

/-- **The entries of `P`.** For a split `G = Gn + Gf` with the entries of
`Gf` at most `φ`, and rows of `P` of absolute sum at most `a`, an entry of
`P` is at most the near remainder plus `φ (1 + c a)`. -/
theorem abs_pen_le_split {c : ℝ} (hc : 0 ≤ c) {G : Matrix n n ℝ} (hGs : Gᵀ = G)
    (hG : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ G *ᵥ x) (hG0 : ∀ i j, 0 ≤ G i j) {d : n → ℝ}
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) {Gn Gf : Matrix n n ℝ}
    (hsplit : ∀ i k, G i k = Gn i k + Gf i k) {φ a : ℝ} (hfar : ∀ i k, Gf i k ≤ φ)
    (hφ0 : 0 ≤ φ) (ha : ∀ k, ∑ l, |pen c G (diagonal d) k l| ≤ a) (i l : n) :
    |pen c G (diagonal d) i l| ≤
      Gn i l + c * ∑ k, Gn i k * d k * |pen c G (diagonal d) k l| + φ * (1 + c * a) := by
  have h := det_one_add_ne_zero hc hG hd0
  have hPe := pen_apply h (c := c) (G := G) (d := d)
  have hPs := pen_symm h hGs
  obtain ⟨P, hP⟩ : ∃ P, P = pen c G (diagonal d) := ⟨_, rfl⟩
  rw [← hP] at hPe hPs ha ⊢
  have hcol : ∑ k, |P k l| ≤ a := by
    have e : ∑ k, |P k l| = ∑ k, |P l k| := Finset.sum_congr rfl fun k _ => by rw [hPs k l]
    rw [e]
    exact ha l
  have h1 : |∑ k, G i k * d k * P k l| ≤ ∑ k, G i k * d k * |P k l| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hG0 i k) (hd0 k))]))
  have h2 : ∑ k, G i k * d k * |P k l| =
      ∑ k, Gn i k * d k * |P k l| + ∑ k, Gf i k * d k * |P k l| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hsplit i k]
      ring
  have h3 : ∑ k, Gf i k * d k * |P k l| ≤ φ * a := by
    calc ∑ k, Gf i k * d k * |P k l| ≤ ∑ k, φ * |P k l| := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right
            ((mul_le_mul (hfar i k) (hd1 k) (hd0 k) hφ0).trans (mul_one φ).le) (abs_nonneg _)
      _ = φ * ∑ k, |P k l| := (Finset.mul_sum _ _ _).symm
      _ ≤ φ * a := mul_le_mul_of_nonneg_left hcol hφ0
  have h4 : |P i l| ≤ |G i l| + |c * ∑ k, G i k * d k * P k l| := by
    rw [hPe i l]
    exact abs_sub_le_add _ _
  rw [abs_of_nonneg (hG0 i l), abs_mul, abs_of_nonneg hc, hsplit i l] at h4
  have h5 := mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans (add_le_add le_rfl h3))) hc
  have h6 := hfar i l
  linarith

omit [DecidableEq n] in
/-- The rows of the near remainder. -/
theorem sum_near_le {c : ℝ} (hc : 0 ≤ c) {Gn P : Matrix n n ℝ} {d : n → ℝ}
    (hGn0 : ∀ i k, 0 ≤ Gn i k) (hd1 : ∀ i, d i ≤ 1) {ζ a : ℝ}
    (hnear : ∀ i, ∑ k, Gn i k ≤ ζ) (ha : ∀ k, ∑ l, |P k l| ≤ a) (ha0 : 0 ≤ a) (i : n) :
    ∑ l, (Gn i l + c * ∑ k, Gn i k * d k * |P k l|) ≤ ζ * (1 + c * a) := by
  have h4 := sum_sum_near_le hGn0 hd1 hnear ha ha0 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_left h4 hc
  have h6 := hnear i
  linarith

end MatrixTail

section ModelTail

variable {V : Type*} [DecidableEq V]

/-- The pair function of a depleted region at a smaller coupling is below
the pair function of the full region. -/
theorem pair_depleted_le {K K₁ : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hKK₁ : ∀ e, K e ≤ K₁ e)
    (Λ C : Finset V) (x y : V) : pair K (Λ \ C) x y ≤ pair K₁ Λ x y :=
  (pair_outside_le hK Λ C x y).trans (pair_mono_coupling hK hKK₁ Λ x y)

/-- The remainder of (tail) for a relation `near` on the sites: the near part
of the pair function, and its product through the shell with the absolute
values of `P_t`. -/
def tailRem (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (near : V → V → Prop)
    [DecidableRel near] (z w : V) : ℝ :=
  (if near z w then pair K Λ z w else 0) +
    c * ∑ k ∈ U, (if near z k then pair K Λ z k else 0) * (if k ∈ S then 1 else 0) *
      |penEntry K Λ U S c k w|

theorem tailRem_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U S : Finset V) {c : ℝ}
    (hc : 0 ≤ c) (near : V → V → Prop) [DecidableRel near] (z w : V) :
    0 ≤ tailRem K Λ U S c near z w := by
  have h0 : ∀ k, 0 ≤ (if near z k then pair K Λ z k else 0) := fun k => by
    split_ifs
    · exact pair_nonneg hK Λ z k
    · exact le_rfl
  have h1 : ∀ k, (0 : ℝ) ≤ (if k ∈ S then 1 else 0) := fun k => by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  exact add_nonneg (h0 w) (mul_nonneg hc (Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (h0 k) (h1 k)) (abs_nonneg _)))

/-- The remainder with the sum over the box as a sum over its subtype. -/
theorem tailRem_eq (K : Sym2 V → ℝ) (Λ : Finset V) {U : Finset V} (S : Finset V) (c : ℝ)
    (near : V → V → Prop) [DecidableRel near] (z : V) {w : V} (hw : w ∈ U) :
    tailRem K Λ U S c near z w =
      (if near z w then pair K Λ z w else 0) +
        c * ∑ k : U, (if near z k then pair K Λ z k else 0) * shellVec U S k *
          |pen c (pairMat K Λ U) (diagonal (shellVec U S)) k ⟨w, hw⟩| := by
  unfold tailRem
  rw [← Finset.sum_coe_sort U (fun k => (if near z k then pair K Λ z k else 0) *
    (if k ∈ S then 1 else 0) * |penEntry K Λ U S c k w|)]
  refine congrArg (fun x => (if near z w then pair K Λ z w else 0) + c * x)
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [penEntry_of_mem K Λ U S c k.2 hw]
  rfl

/-- The rows of `P_t` over the box as rows of the matrix. -/
theorem sum_abs_penEntry_eq (K : Sym2 V → ℝ) (Λ : Finset V) {U : Finset V} (S : Finset V)
    (c : ℝ) {z : V} (hz : z ∈ U) :
    ∑ w ∈ U, |penEntry K Λ U S c z w| =
      ∑ w : U, |pen c (pairMat K Λ U) (diagonal (shellVec U S)) ⟨z, hz⟩ w| := by
  rw [← Finset.sum_coe_sort U (fun w => |penEntry K Λ U S c z w|)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [penEntry_of_mem K Λ U S c hz w.2]
  rfl

/-- **The rows of `P_t` on a finite region.** If the rows of the pair
function over the box are at most `M`, its near part has rows at most `ζ`
with `c ζ ≤ 1/2`, and its far entries are at most `φ`, then every row of
`P_t` has absolute sum at most `2 M (1 + c N φ)`, `N` the number of sites of
the box. This is `‖Q_t‖ ≤ C_T` of Lemma 9.1. -/
theorem sum_abs_penEntry_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {U : Finset V} (S : Finset V) {c : ℝ} (hc : 0 ≤ c) {M : ℝ}
    (hM : ∀ i ∈ U, ∑ b ∈ U, pair K Λ i b ≤ M) (near : V → V → Prop) [DecidableRel near]
    {ζ φ : ℝ} (hφ0 : 0 ≤ φ)
    (hnear : ∀ i ∈ U, ∑ k ∈ U, (if near i k then pair K Λ i k else 0) ≤ ζ)
    (hfar : ∀ i ∈ U, ∀ k ∈ U, ¬near i k → pair K Λ i k ≤ φ) (hζ : c * ζ ≤ 1 / 2) {z : V}
    (hz : z ∈ U) :
    ∑ w ∈ U, |penEntry K Λ U S c z w| ≤ 2 * M * (1 + c * (U.card : ℝ) * φ) := by
  have h := sum_abs_pen_le hc (pairMat_transpose K Λ U) (pairMat_psd K Λ U)
    (fun i j : U => pair_nonneg hK Λ i j) (shellVec_nonneg U S) (shellVec_le_one U S)
    (m := M) (fun i : U => (Finset.sum_coe_sort U (fun b => pair K Λ i b)).le.trans (hM i i.2))
    (Gn := fun i k : U => if near i k then pair K Λ i k else 0)
    (Gf := fun i k : U => if near i k then 0 else pair K Λ i k)
    (fun i k => by
      change pair K Λ i k = (if near i k then pair K Λ i k else 0) +
        (if near i k then 0 else pair K Λ i k)
      split_ifs
      · exact (add_zero _).symm
      · exact (zero_add _).symm)
    (fun i k => by
      split_ifs
      · exact pair_nonneg hK Λ i k
      · exact le_rfl)
    (fun i k => by
      split_ifs
      · exact le_rfl
      · exact pair_nonneg hK Λ i k)
    (ζ := ζ) (φ := φ)
    (fun i : U => (Finset.sum_coe_sort U
      (fun k => if near i k then pair K Λ i k else 0)).le.trans (hnear i i.2))
    (fun i k => by
      split_ifs with hn
      · exact hφ0
      · exact hfar i i.2 k k.2 hn)
    hφ0 hζ ⟨z, hz⟩
  rw [Fintype.card_coe] at h
  rw [sum_abs_penEntry_eq K Λ S c hz]
  exact h

/-- **(tail) on a finite region: the entries.** With the rows of `P_t` at
most `a` in absolute sum and the far entries of the pair function at most
`φ`, an entry of `P_t` is at most the remainder plus `φ (1 + c a)`. -/
theorem abs_penEntry_le_tailRem {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {U : Finset V} (S : Finset V) {c : ℝ} (hc : 0 ≤ c) (near : V → V → Prop)
    [DecidableRel near] {φ a : ℝ} (hφ0 : 0 ≤ φ)
    (hfar : ∀ i ∈ U, ∀ k ∈ U, ¬near i k → pair K Λ i k ≤ φ)
    (ha : ∀ k ∈ U, ∑ l ∈ U, |penEntry K Λ U S c k l| ≤ a) {z w : V} (hz : z ∈ U)
    (hw : w ∈ U) :
    |penEntry K Λ U S c z w| ≤ tailRem K Λ U S c near z w + φ * (1 + c * a) := by
  have h := abs_pen_le_split hc (pairMat_transpose K Λ U) (pairMat_psd K Λ U)
    (fun i j : U => pair_nonneg hK Λ i j) (shellVec_nonneg U S) (shellVec_le_one U S)
    (Gn := fun i k : U => if near i k then pair K Λ i k else 0)
    (Gf := fun i k : U => if near i k then 0 else pair K Λ i k)
    (fun i k => by
      change pair K Λ i k = (if near i k then pair K Λ i k else 0) +
        (if near i k then 0 else pair K Λ i k)
      split_ifs
      · exact (add_zero _).symm
      · exact (zero_add _).symm)
    (φ := φ) (a := a)
    (fun i k => by
      split_ifs with hn
      · exact hφ0
      · exact hfar i i.2 k k.2 hn)
    hφ0
    (fun k : U => by
      rw [← sum_abs_penEntry_eq K Λ S c k.2]
      exact ha k k.2)
    ⟨z, hz⟩ ⟨w, hw⟩
  rw [tailRem_eq K Λ S c near z hw, penEntry_of_mem K Λ U S c hz hw]
  exact h

/-- **(tail) on a finite region: the rows of the remainder.** -/
theorem sum_tailRem_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) {U : Finset V}
    (S : Finset V) {c : ℝ} (hc : 0 ≤ c) (near : V → V → Prop) [DecidableRel near] {ζ a : ℝ}
    (ha0 : 0 ≤ a) (hnear : ∀ i ∈ U, ∑ k ∈ U, (if near i k then pair K Λ i k else 0) ≤ ζ)
    (ha : ∀ k ∈ U, ∑ l ∈ U, |penEntry K Λ U S c k l| ≤ a) {z : V} (hz : z ∈ U) :
    ∑ w ∈ U, tailRem K Λ U S c near z w ≤ ζ * (1 + c * a) := by
  have h := sum_near_le hc
    (Gn := fun i k : U => if near i k then pair K Λ i k else 0)
    (P := pen c (pairMat K Λ U) (diagonal (shellVec U S))) (d := shellVec U S)
    (fun i k => by
      split_ifs
      · exact pair_nonneg hK Λ i k
      · exact le_rfl)
    (shellVec_le_one U S) (ζ := ζ) (a := a)
    (fun i : U => (Finset.sum_coe_sort U
      (fun k => if near i k then pair K Λ i k else 0)).le.trans (hnear i i.2))
    (fun k : U => by
      rw [← sum_abs_penEntry_eq K Λ S c k.2]
      exact ha k k.2)
    ha0 ⟨z, hz⟩
  rw [← Finset.sum_coe_sort U (fun w => tailRem K Λ U S c near z w)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) h
  exact tailRem_eq K Λ S c near z w.2

/-- **Theorem 10.1 on a finite region, with Lemma 9.1 discharged.** The
inequality of `abs_penForm_sub_le_of_rows` with its two deterministic
hypotheses proved from two splits of the pair function of the full region at
`K₁` into a near and a far part. The first split, with `t r ζ₁ ≤ 1/2`, gives
the bound `p = 2 M (1 + t r N φ₁)` on the rows of `P_t` on every depleted
graph. The second gives (tail) with `ρ = ζ₂ W_m` and `κ = φ₂ W_m`. What
remains are sizes: `M`, the two splits, and `Ξ`. -/
theorem abs_penForm_sub_le_of_split {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U S : Finset V} (hU : U ⊆ Λ) (hSU : S ⊆ U)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ U ∧ v ∈ U)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) (near₁ : V → V → Prop)
    [DecidableRel near₁] {ζ₁ φ₁ : ℝ} (hφ₁ : 0 ≤ φ₁)
    (hn₁ : ∀ i ∈ U, ∑ k ∈ U, (if near₁ i k then pair K₁ Λ i k else 0) ≤ ζ₁)
    (hf₁ : ∀ i ∈ U, ∀ k ∈ U, ¬near₁ i k → pair K₁ Λ i k ≤ φ₁) (hζ₁ : t * r * ζ₁ ≤ 1 / 2)
    (near₂ : V → V → Prop) [DecidableRel near₂] {ζ₂ φ₂ : ℝ} (hζ₂ : 0 ≤ ζ₂) (hφ₂ : 0 ≤ φ₂)
    (hn₂ : ∀ i ∈ U, ∑ k ∈ U, (if near₂ i k then pair K₁ Λ i k else 0) ≤ ζ₂)
    (hf₂ : ∀ i ∈ U, ∀ k ∈ U, ¬near₂ i k → pair K₁ Λ i k ≤ φ₂) {Ξ : ℝ}
    (hΞ : ∀ i ∈ U, ∑ l ∈ S, pair K₁ Λ i l * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b i l ≤ Ξ)
    {p Wm ε : ℝ} (hp : p = 2 * M * (1 + t * r * (U.card : ℝ) * φ₁))
    (hWm : Wm = 1 + t * r * p)
    (hε : ε = t * r * Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t))) :
    |penForm K₁ Λ U S (t * r) f - penForm K₀ Λ U S (t * r) f -
        cutInt K₀ K₁ Λ U (fun _ _ _ a z C C' =>
          f a * f z * (shellExp (t * r) S C * shellExp (t * r) S C'))| ≤
      (Wm + 1) * (t * r * Wm) * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (t * r * Wm * (t * r * (ζ₂ * Wm * M)) + ε) *
          ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) +
        (Wm + 1) * (t * r * Wm * (t * r * (φ₂ * Wm))) *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, J4 K₁ Λ a z w b := by
  have hc : 0 ≤ t * r := mul_nonneg ht hr
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact mul_nonneg (mul_nonneg zero_le_two hM0)
      (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) hφ₁))
  have hWm0 : 0 ≤ Wm := by
    rw [hWm]
    exact add_nonneg zero_le_one (mul_nonneg hc hp0)
  -- the pair function of every depleted graph along the path is below that of `K₁`
  have hK : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e, 0 ≤ linePath K₀ K₁ s e := fun s hs =>
    linePath_nonneg h₀ h₁ hs.1
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C x y,
      pair (linePath K₀ K₁ s) (Λ \ C) x y ≤ pair K₁ Λ x y := fun s hs C x y =>
    pair_depleted_le (hK s hs) (linePath_le h₁ hs.2) Λ C x y
  have hnear : ∀ (near : V → V → Prop) [DecidableRel near] (ζ : ℝ),
      (∀ i ∈ U, ∑ k ∈ U, (if near i k then pair K₁ Λ i k else 0) ≤ ζ) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ i ∈ U,
        ∑ k ∈ U, (if near i k then pair (linePath K₀ K₁ s) (Λ \ C) i k else 0) ≤ ζ := by
    intro near _ ζ hn s hs C i hi
    refine (Finset.sum_le_sum fun k _ => ?_).trans (hn i hi)
    split_ifs
    · exact hle s hs C i k
    · exact le_rfl
  have hrows : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ U,
      ∑ w ∈ U, |penEntry (linePath K₀ K₁ s) (Λ \ C) U S (t * r) z w| ≤ p := by
    intro s hs C z hz
    rw [hp]
    exact sum_abs_penEntry_le (hK s hs) (Λ \ C) S hc
      (fun i hi => (Finset.sum_le_sum fun b _ => hle s hs C i b).trans (hM i hi)) near₁ hφ₁
      (hnear near₁ ζ₁ hn₁ s hs C)
      (fun i hi k hk hn => (hle s hs C i k).trans (hf₁ i hi k hk hn)) hζ₁ hz
  have hpS : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S,
      |penRow (linePath K₀ K₁ s) (Λ \ C) U S (t * r) f z| ≤ p := by
    intro s hs C z hz
    rw [penRow_eq_sum (linePath K₀ K₁ s) (Λ \ C) U S (t * r) f (hSU hz)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun w hw => ?_).trans (hrows s hs C z (hSU hz)))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf w hw) (abs_nonneg _)).trans (mul_one _).le
  have hRrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S,
      ∑ w ∈ U, |tailRem (linePath K₀ K₁ s) (Λ \ C) U S (t * r) near₂ z w| ≤ ζ₂ * Wm := by
    intro s hs C z hz
    have e : ∀ w ∈ U, |tailRem (linePath K₀ K₁ s) (Λ \ C) U S (t * r) near₂ z w| =
        tailRem (linePath K₀ K₁ s) (Λ \ C) U S (t * r) near₂ z w := fun w _ =>
      abs_of_nonneg (tailRem_nonneg (hK s hs) (Λ \ C) U S hc near₂ z w)
    rw [Finset.sum_congr rfl e, hWm]
    exact sum_tailRem_le (hK s hs) (Λ \ C) S hc near₂ hp0 (hnear near₂ ζ₂ hn₂ s hs C)
      (hrows s hs C) (hSU hz)
  have hRent : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∀ w ∈ U,
      |penEntry (linePath K₀ K₁ s) (Λ \ C) U S (t * r) z w| ≤
        |tailRem (linePath K₀ K₁ s) (Λ \ C) U S (t * r) near₂ z w| + φ₂ * Wm := by
    intro s hs C z hz w hw
    rw [abs_of_nonneg (tailRem_nonneg (hK s hs) (Λ \ C) U S hc near₂ z w), hWm]
    exact abs_penEntry_le_tailRem (hK s hs) (Λ \ C) S hc near₂ hφ₂
      (fun i hi k hk hn => (hle s hs C i k).trans (hf₂ i hi k hk hn)) (hrows s hs C)
      (hSU hz) hw
  exact abs_penForm_sub_le_of_rows h₀ h₁ hU hSU hcut hr ht hf hM0 hM hp0 hpS
    (mul_nonneg hζ₂ hWm0) (mul_nonneg hφ₂ hWm0)
    (Rem := fun s C z w => |tailRem (linePath K₀ K₁ s) (Λ \ C) U S (t * r) near₂ z w|)
    (fun _ _ _ _ => abs_nonneg _) hRrow hRent hΞ hWm hε

end ModelTail

end HigherVoa.Ising
