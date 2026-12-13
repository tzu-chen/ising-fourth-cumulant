module

public import HigherVoa.Ising.Axial

/-!
# From four sites to a whole block: the bound (18)

This file derives (18) from the estimates on rows in a fixed box in Section 5.

The scale radii (20) are the case of Theorem 1.2 that is still open in this
library. Its argument starts from four sites with a small normalized fourth
cumulant and passes to a whole block of spins: with `Y` the indicator of a
cube of radius of order `R`,

  `J_c(Y, Y, Y, Y) ≤ C (N X)² d_R(K)^{1/4}`,                      (18)

where `d_R(K) = g⁻² min J_c(x₁, x₂, x₃, x₄)` over four sites of diameter at
most `K R`, `g = X / N`, `N = R³` and `X = X_R`. This file proves (18) with
its constant, at every scale radius.

## The argument

* `transport_rows` is one use of the two-site inequality (13)
  (`transport_inf`) with the weight `b ≡ 1` on a finite set `W`: if the rows
  of the two outside spin sums are at least `m` on `W`, the four rows are at
  most `A₁, …, A₄` there and the pair function sums to at most `T` over
  `W × W`, then

    `(m² ∑_{u,v ∈ W} J(A₂, u, A₃, v))² ≤ 8 A₁A₂A₃A₄ T² · J(A₁, A₂, A₃, A₄)`.

* `block_of_rows` uses it twice, as the manuscript does. First the sites
  `x₁, x₄` are outside and `x₂, x₃` inside. Then `x₂, x₃` are outside and
  both inner slots are the block. With `m ≤ G(x_a, ·) ≤ M` on `W` and rows
  of the block at most `X_r`:

    `m¹² J(Y, Y, Y, Y)⁴ ≤ 512 M⁸ X_r¹⁰ |W|⁶ · J(x₁, x₂, x₃, x₄)`.

* `floor_scale` is the floor (17) at a radius `R = 2^j` that satisfies (20):
  `a_n ≥ c_k X_R / R³` for `n ≤ (k + 2) R / 2`. The second half of (20)
  gives `X_{4R} ≥ 2 X_R`, so the shell between the cubes of radii `R` and
  `4R` carries at least `X_R`; log convexity continues the secant through
  the values at `R/2` and `R`.

* `block_scale` places the cube at distance between `R` and a multiple of
  `R` from the four sites and reads the three sizes: `m = c_k g` from the
  floor, `M = 27 g` from the last bound of (16), and the rows of the block
  from `X_{2h}`. `block_scale_of_inputs` bounds `X_{2h}` by the sliding
  bound (I3) and states (18) from the three inputs.

## Departures from the text

The text averages over the block with `U = 1_{V'} / |V'|` and tracks powers
of `g`. Here the weight is `b ≡ 1` and the sums are not normalized, so no
division occurs before the last step. The text cites (16) for the upper
bound on the block rows; that is the sliding bound (I3), which enters only
in `block_scale_of_inputs`. The statement is an inequality at each radius,
with no limit: the bound is useful along a sequence on which the normalized
fourth cumulant of some quartet tends to zero, and no such sequence is
assumed here.
-/

@[expose] public section

noncomputable section

open Finset

namespace HigherVoa.Ising

/-- The weighted sum with all weights one. -/
theorem wsum_one {ι : Type*} (X : Finset ι) (f : ι → ℝ) :
    wsum X (fun _ => 1) f = ∑ x ∈ X, f x := by
  unfold wsum
  exact Finset.sum_congr rfl fun x _ => one_mul _

section Abstract

variable {V : Type*} [DecidableEq V]

/-! ### The diagram of (13) for a flat weight -/

omit [DecidableEq V] in
/-- The sum over `W × W` of the bound (10) on two visits, for two rows
bounded on `W`. -/
theorem sum_visitBound_le {W : Finset V} {G : V → V → ℝ} (hG : ∀ u w, 0 ≤ G u w)
    {a a' : V → ℝ} {A A' T : ℝ} (ha'0 : ∀ u, 0 ≤ a' u) (hA0 : 0 ≤ A) (hA'0 : 0 ≤ A')
    (ha : ∀ u ∈ W, a u ≤ A) (ha' : ∀ u ∈ W, a' u ≤ A')
    (hT : ∑ u ∈ W, ∑ w ∈ W, G u w ≤ T) :
    ∑ u ∈ W, ∑ w ∈ W, visitBound G a a' u w ≤ 2 * (A * A') * T := by
  calc ∑ u ∈ W, ∑ w ∈ W, visitBound G a a' u w
      ≤ ∑ u ∈ W, ∑ w ∈ W, G u w * (2 * (A * A')) := by
        refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => ?_
        unfold visitBound
        refine mul_le_mul_of_nonneg_left ?_ (hG u w)
        have h1 := mul_le_mul (ha u hu) (ha' w hw) (ha'0 w) hA0
        have h2 := mul_le_mul (ha w hw) (ha' u hu) (ha'0 u) hA0
        linarith
    _ = (∑ u ∈ W, ∑ w ∈ W, G u w) * (2 * (A * A')) := by
        simp only [Finset.sum_mul]
    _ ≤ T * (2 * (A * A')) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = 2 * (A * A') * T := by ring

omit [DecidableEq V] in
/-- With the weight `b ≡ 1` the diagram of (13) is a product of two sums
over `W × W`. For rows bounded by `A₁, …, A₄` on `W` and a pair function
whose sum over `W × W` is at most `T`, it is at most `4 A₁A₂A₃A₄ T²`. -/
theorem diagram_one_le {W : Finset V} {G : V → V → ℝ} (hG : ∀ u w, 0 ≤ G u w)
    {a₁ a₂ a₃ a₄ : V → ℝ} {A₁ A₂ A₃ A₄ T : ℝ} (h₁ : ∀ u, 0 ≤ a₁ u) (h₂ : ∀ u, 0 ≤ a₂ u)
    (h₃ : ∀ u, 0 ≤ a₃ u) (h₄ : ∀ u, 0 ≤ a₄ u) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hA₄ : 0 ≤ A₄) (hb₁ : ∀ u ∈ W, a₁ u ≤ A₁) (hb₂ : ∀ u ∈ W, a₂ u ≤ A₂)
    (hb₃ : ∀ u ∈ W, a₃ u ≤ A₃) (hb₄ : ∀ u ∈ W, a₄ u ≤ A₄)
    (hT : ∑ u ∈ W, ∑ w ∈ W, G u w ≤ T) :
    diagram W (fun _ _ => 1) G a₁ a₂ a₃ a₄ ≤ 4 * (A₁ * A₂) * (A₃ * A₄) * T ^ 2 := by
  have e : (∑ u ∈ W, ∑ w ∈ W, visitBound G a₁ a₂ u w) *
      (∑ v ∈ W, ∑ z ∈ W, visitBound G a₃ a₄ v z) =
        diagram W (fun _ _ => 1) G a₁ a₂ a₃ a₄ := by
    unfold diagram
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [one_mul]
  rw [← e]
  have hP₁ := sum_visitBound_le hG h₂ hA₁ hA₂ hb₁ hb₂ hT
  have hP₂ := sum_visitBound_le hG h₄ hA₃ hA₄ hb₃ hb₄ hT
  have h0₁ : 0 ≤ ∑ u ∈ W, ∑ w ∈ W, visitBound G a₁ a₂ u w :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => visitBound_nonneg hG h₁ h₂ u w
  have h0₂ : 0 ≤ ∑ v ∈ W, ∑ z ∈ W, visitBound G a₃ a₄ v z :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => visitBound_nonneg hG h₃ h₄ v z
  calc (∑ u ∈ W, ∑ w ∈ W, visitBound G a₁ a₂ u w) *
        ∑ v ∈ W, ∑ z ∈ W, visitBound G a₃ a₄ v z
      ≤ 2 * (A₁ * A₂) * T * (2 * (A₃ * A₄) * T) := mul_le_mul hP₁ hP₂ h0₂ (h0₁.trans hP₁)
    _ = 4 * (A₁ * A₂) * (A₃ * A₄) * T ^ 2 := by ring

/-! ### One use of the two-site inequality -/

/-- **One use of (13) with a flat weight.** Four spin sums with nonnegative
coefficients and a finite set `W`. If the rows of the first and the fourth
are at least `m ≥ 0` on `W`, the four rows are at most `A₁, …, A₄` on `W`,
and the pair function sums to at most `T` over `W × W`, then

  `(m² ∑_{u,v ∈ W} J(A₂, u, A₃, v))² ≤ J(A₁, A₂, A₃, A₄) · 8 A₁A₂A₃A₄ T²`. -/
theorem transport_rows {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {X₁ X₂ X₃ X₄ : Finset V}
    {α₁ α₂ α₃ α₄ : V → ℝ} (hα₁ : ∀ x ∈ X₁, 0 ≤ α₁ x) (hα₂ : ∀ x ∈ X₂, 0 ≤ α₂ x)
    (hα₃ : ∀ x ∈ X₃, 0 ≤ α₃ x) (hα₄ : ∀ x ∈ X₄, 0 ≤ α₄ x) (W : Finset V)
    {m A₁ A₂ A₃ A₄ T : ℝ} (hm : 0 ≤ m)
    (hlow₁ : ∀ u ∈ W, m ≤ row (pairInf K) X₁ α₁ u)
    (hlow₄ : ∀ u ∈ W, m ≤ row (pairInf K) X₄ α₄ u)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄)
    (hup₁ : ∀ u ∈ W, row (pairInf K) X₁ α₁ u ≤ A₁)
    (hup₂ : ∀ u ∈ W, row (pairInf K) X₂ α₂ u ≤ A₂)
    (hup₃ : ∀ u ∈ W, row (pairInf K) X₃ α₃ u ≤ A₃)
    (hup₄ : ∀ u ∈ W, row (pairInf K) X₄ α₄ u ≤ A₄)
    (hT : ∑ u ∈ W, ∑ w ∈ W, pairInf K u w ≤ T) :
    (m ^ 2 * ∑ u ∈ W, ∑ v ∈ W,
        wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v) ^ 2 ≤
      (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
          wsum X₄ α₄ fun x₄ => J4Inf K x₁ x₂ x₃ x₄) *
        (8 * (A₁ * A₂ * A₃ * A₄) * T ^ 2) := by
  have hG : ∀ u w, 0 ≤ pairInf K u w := pairInf_nonneg hK
  have hr₁ := row_nonneg hG hα₁
  have hr₂ := row_nonneg hG hα₂
  have hr₃ := row_nonneg hG hα₃
  have hr₄ := row_nonneg hG hα₄
  have hin : ∀ u v, 0 ≤ wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v :=
    fun u v => wsum_nonneg hα₂ fun x₂ _ => wsum_nonneg hα₃ fun x₃ _ =>
      J4Inf_nonneg hK x₂ u x₃ v
  have hJ0 : 0 ≤ wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
      wsum X₄ α₄ fun x₄ => J4Inf K x₁ x₂ x₃ x₄ :=
    wsum_nonneg hα₁ fun x₁ _ => wsum_nonneg hα₂ fun x₂ _ => wsum_nonneg hα₃ fun x₃ _ =>
      wsum_nonneg hα₄ fun x₄ _ => J4Inf_nonneg hK x₁ x₂ x₃ x₄
  have hS0 : 0 ≤ ∑ u ∈ W, ∑ v ∈ W,
      wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hin u v
  have ht : (∑ u ∈ W, ∑ v ∈ W, 1 *
        (row (pairInf K) X₁ α₁ u * row (pairInf K) X₄ α₄ v *
          wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v)) ^ 2 ≤
      (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
          wsum X₄ α₄ fun x₄ => J4Inf K x₁ x₂ x₃ x₄) *
        (diagram W (fun _ _ => 1) (pairInf K) (row (pairInf K) X₁ α₁)
            (row (pairInf K) X₂ α₂) (row (pairInf K) X₃ α₃) (row (pairInf K) X₄ α₄) +
          diagram W (fun _ _ => 1) (pairInf K) (row (pairInf K) X₁ α₁)
            (row (pairInf K) X₃ α₃) (row (pairInf K) X₂ α₂) (row (pairInf K) X₄ α₄)) :=
    transport_inf hK hα₁ hα₂ hα₃ hα₄ W (b := fun _ _ => 1) fun _ _ => zero_le_one
  have hleft : m ^ 2 * (∑ u ∈ W, ∑ v ∈ W,
        wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v) ≤
      ∑ u ∈ W, ∑ v ∈ W, 1 *
        (row (pairInf K) X₁ α₁ u * row (pairInf K) X₄ α₄ v *
          wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hin u v)
    calc m ^ 2 = m * m := sq m
      _ ≤ row (pairInf K) X₁ α₁ u * row (pairInf K) X₄ α₄ v :=
          mul_le_mul (hlow₁ u hu) (hlow₄ v hv) hm (hr₁ u)
  have hD₁ := diagram_one_le (W := W) hG hr₁ hr₂ hr₃ hr₄ hA₁ hA₂ hA₃ hA₄ hup₁ hup₂ hup₃
    hup₄ hT
  have hD₂ := diagram_one_le (W := W) hG hr₁ hr₃ hr₂ hr₄ hA₁ hA₃ hA₂ hA₄ hup₁ hup₃ hup₂
    hup₄ hT
  calc (m ^ 2 * ∑ u ∈ W, ∑ v ∈ W,
          wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v) ^ 2
      ≤ (∑ u ∈ W, ∑ v ∈ W, 1 *
          (row (pairInf K) X₁ α₁ u * row (pairInf K) X₄ α₄ v *
            wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sq_nonneg m) hS0) hleft 2
    _ ≤ _ := ht
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hJ0

/-! ### The block from four rows -/

/-- `J(Y, Y, Y, Y)` in the free state, for `Y` the indicator of a finite
set `W`: the sum of the fourth function over four copies of `W`. -/
def blockJ (K : Sym2 V → ℝ) (W : Finset V) : ℝ :=
  ∑ a ∈ W, ∑ b ∈ W, ∑ c ∈ W, ∑ d ∈ W, J4Inf K a b c d

theorem blockJ_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (W : Finset V) :
    0 ≤ blockJ K W :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun d _ => J4Inf_nonneg hK a b c d

/-- **From four sites to a block** (the step behind (18)). Four sites and a
finite set `W`. If each row `G(x_a, ·)` lies between `m ≥ 0` and `M` on `W`
and the rows of the block are at most `X_r` on `W`, then

  `m¹² J(Y, Y, Y, Y)⁴ ≤ 512 M⁸ X_r¹⁰ |W|⁶ · J(x₁, x₂, x₃, x₄)`.

The two-site inequality is used twice: with `x₁, x₄` outside and `x₂, x₃`
inside, then with `x₂, x₃` outside and the block in both inner slots. -/
theorem block_of_rows {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {W : Finset V} {x : Fin 4 → V}
    {m M Xr : ℝ} (hm : 0 ≤ m) (hlow : ∀ a, ∀ u ∈ W, m ≤ pairInf K (x a) u)
    (hup : ∀ a, ∀ u ∈ W, pairInf K (x a) u ≤ M)
    (hrow : ∀ u ∈ W, ∑ w ∈ W, pairInf K w u ≤ Xr) :
    m ^ 12 * blockJ K W ^ 4 ≤
      512 * M ^ 8 * Xr ^ 10 * (W.card : ℝ) ^ 6 * J4Inf K (x 0) (x 1) (x 2) (x 3) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp [blockJ]
  have hG : ∀ u w, 0 ≤ pairInf K u w := pairInf_nonneg hK
  have hM : 0 ≤ M := (hG (x 0) u₀).trans (hup 0 u₀ hu₀)
  have hXr : 0 ≤ Xr := (Finset.sum_nonneg fun w _ => hG w u₀).trans (hrow u₀ hu₀)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (W.card : ℝ) * Xr := ⟨_, rfl⟩
  have hsum : ∑ u ∈ W, ∑ w ∈ W, pairInf K u w ≤ T := by
    rw [hT]
    calc ∑ u ∈ W, ∑ w ∈ W, pairInf K u w ≤ ∑ _u ∈ W, Xr :=
          Finset.sum_le_sum fun u hu => by
            have e : ∑ w ∈ W, pairInf K u w = ∑ w ∈ W, pairInf K w u :=
              Finset.sum_congr rfl fun w _ => pairInf_comm K u w
            rw [e]
            exact hrow u hu
      _ = (W.card : ℝ) * Xr := by rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ u ∈ W, ∑ v ∈ W, J4Inf K (x 1) u (x 2) v := ⟨_, rfl⟩
  -- first use: the sites `x 0` and `x 3` outside
  have h1 : (m ^ 2 * S) ^ 2 ≤
      J4Inf K (x 0) (x 1) (x 2) (x 3) * (8 * (M * M * M * M) * T ^ 2) := by
    have h := transport_rows hK (X₁ := {x 0}) (X₂ := {x 1}) (X₃ := {x 2}) (X₄ := {x 3})
      (α₁ := fun _ => 1) (α₂ := fun _ => 1) (α₃ := fun _ => 1) (α₄ := fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
      (fun _ _ => zero_le_one) W hm
      (fun u hu => by rw [row_singleton]; exact hlow 0 u hu)
      (fun u hu => by rw [row_singleton]; exact hlow 3 u hu) hM hM hM hM
      (fun u hu => by rw [row_singleton]; exact hup 0 u hu)
      (fun u hu => by rw [row_singleton]; exact hup 1 u hu)
      (fun u hu => by rw [row_singleton]; exact hup 2 u hu)
      (fun u hu => by rw [row_singleton]; exact hup 3 u hu) hsum
    simp only [wsum_singleton] at h
    rw [hS]
    exact h
  -- second use: the sites `x 1` and `x 2` outside, the block in both inner slots
  have h2 : (m ^ 2 * blockJ K W) ^ 2 ≤ S * (8 * (M * Xr * Xr * M) * T ^ 2) := by
    have hrowW : ∀ u ∈ W, row (pairInf K) W (fun _ => 1) u ≤ Xr := fun u hu => by
      unfold row
      rw [wsum_one]
      exact hrow u hu
    have h := transport_rows hK (X₁ := {x 1}) (X₂ := W) (X₃ := W) (X₄ := {x 2})
      (α₁ := fun _ => 1) (α₂ := fun _ => 1) (α₃ := fun _ => 1) (α₄ := fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
      (fun _ _ => zero_le_one) W hm
      (fun u hu => by rw [row_singleton]; exact hlow 1 u hu)
      (fun u hu => by rw [row_singleton]; exact hlow 2 u hu) hM hXr hXr hM
      (fun u hu => by rw [row_singleton]; exact hup 1 u hu) hrowW hrowW
      (fun u hu => by rw [row_singleton]; exact hup 2 u hu) hsum
    simp only [wsum_one, Finset.sum_singleton] at h
    have e1 : ∑ u ∈ W, ∑ v ∈ W, ∑ a ∈ W, ∑ b ∈ W, J4Inf K a u b v = blockJ K W := by
      unfold blockJ
      calc ∑ u ∈ W, ∑ v ∈ W, ∑ a ∈ W, ∑ b ∈ W, J4Inf K a u b v
          = ∑ u ∈ W, ∑ a ∈ W, ∑ b ∈ W, ∑ v ∈ W, J4Inf K a u b v := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
        _ = ∑ a ∈ W, ∑ u ∈ W, ∑ b ∈ W, ∑ v ∈ W, J4Inf K a u b v := Finset.sum_comm
    have e2 : ∑ a ∈ W, ∑ b ∈ W, J4Inf K (x 1) a b (x 2) = S := by
      rw [hS]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        J4Inf_swap_last K (x 1) a b (x 2)
    rw [e1, e2] at h
    exact h
  have h3 : ((m ^ 2 * blockJ K W) ^ 2) ^ 2 ≤ (S * (8 * (M * Xr * Xr * M) * T ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h2 2
  calc m ^ 12 * blockJ K W ^ 4 = m ^ 4 * ((m ^ 2 * blockJ K W) ^ 2) ^ 2 := by ring
    _ ≤ m ^ 4 * (S * (8 * (M * Xr * Xr * M) * T ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (m ^ 2 * S) ^ 2 * (8 * (M * Xr * Xr * M) * T ^ 2) ^ 2 := by ring
    _ ≤ J4Inf K (x 0) (x 1) (x 2) (x 3) * (8 * (M * M * M * M) * T ^ 2) *
          (8 * (M * Xr * Xr * M) * T ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = 512 * M ^ 8 * Xr ^ 10 * (W.card : ℝ) ^ 6 * J4Inf K (x 0) (x 1) (x 2) (x 3) := by
        rw [hT]
        ring

end Abstract

/-! ### The floor (17) on a scale radius -/

/-- On a radius `R = 2^j` that satisfies (20): `a_R ≥ X_R / (729 R³)`. The
second half of (20) gives `X_{4R} ≥ 2 X_R`, so the shell between the cubes
of radii `R` and `4R` carries at least `X_R`. -/
theorem ax_scale_lower {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hsc : IsScale β j) : X β (2 ^ j) ≤ 729 * 8 ^ j * ax β (2 ^ j) := by
  have h2 := hsc.2 2
  have e : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [e, Real.rpow_one] at h2
  have h3 := X_le_add hβ hS hA
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_add_right j 2))
  have h4 : (((2 * 2 ^ (j + 2) + 1) ^ 3 : ℕ) : ℝ) ≤ 729 * 8 ^ j := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have e8 : (8 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e8]
    push_cast
    calc (2 * (2 : ℝ) ^ (j + 2) + 1) ^ 3 ≤ (9 * 2 ^ j) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by rw [pow_add]; linarith) 3
      _ = 729 * ((2 : ℝ) ^ j) ^ 3 := by ring
  have h5 := mul_le_mul_of_nonneg_right h4 (ax_nonneg hβ (2 ^ j))
  linarith

/-- For `j ≥ 1`: `a_{R/2} ≤ 216 X_R / R³` at `R = 2^j`. -/
theorem ax_half_le {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hj : 1 ≤ j) : ax β (2 ^ (j - 1)) * 8 ^ j ≤ 216 * X β (2 ^ j) := by
  have h := ax_two_pow_le hβ hS hA (j - 1)
  have e : (8 : ℝ) ^ j = 8 ^ (j - 1) * 8 := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  have hX := X_mono hβ (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.sub_le j 1))
  rw [e]
  linarith

/-- **The floor (17) on a scale radius.** At `R = 2^j`, `j ≥ 1`, satisfying
(20): `a_n ≥ c_k X_R / R³` for every `n ≤ (k + 2) R / 2`, with
`c_k = (1/729)^{k+1} / 216^k`. Up to `R` this is monotonicity. Beyond it,
log convexity continues the secant through the values at `R/2` and `R`. -/
theorem floor_scale {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {j : ℕ} (hj : 1 ≤ j) (hsc : IsScale β j) (k : ℕ) {n : ℕ}
    (hn : n ≤ (k + 2) * 2 ^ (j - 1)) :
    (1 / 729) ^ (k + 1) / 216 ^ k * (X β (2 ^ j) / 8 ^ j) ≤ ax β n := by
  have h8 : (0 : ℝ) < 8 ^ j := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = X β (2 ^ j) / 8 ^ j := ⟨_, rfl⟩
  rw [← hg]
  have hgpos : 0 < g := by
    rw [hg]
    exact div_pos (X_pos hβ _) h8
  have hXg : X β (2 ^ j) = g * 8 ^ j := by rw [hg, div_mul_cancel₀ _ h8.ne']
  have h2d : 2 * 2 ^ (j - 1) = 2 ^ j := by
    rw [← pow_succ', Nat.sub_add_cancel hj]
  have hL : 1 / 729 * g ≤ ax β (2 * 2 ^ (j - 1)) := by
    rw [h2d]
    have h := ax_scale_lower hβ hS hA hsc
    rw [hXg] at h
    have h' : 1 / 729 * g * 8 ^ j ≤ ax β (2 ^ j) * 8 ^ j := by linarith
    exact le_of_mul_le_mul_right h' h8
  have hU : ax β (2 ^ (j - 1)) ≤ 216 * g := by
    have h := ax_half_le hβ hS hA hj
    rw [hXg] at h
    have h' : ax β (2 ^ (j - 1)) * 8 ^ j ≤ 216 * g * 8 ^ j := by linarith
    exact le_of_mul_le_mul_right h' h8
  have hpos2d : 0 < ax β (2 * 2 ^ (j - 1)) := lt_of_lt_of_le (by positivity) hL
  have h1 : 0 < ax β 1 := by
    refine lt_of_lt_of_le hpos2d (hA.antitone ?_)
    have := Nat.one_le_two_pow (n := j - 1)
    omega
  have hpos : ∀ n, 0 < ax β n :=
    pos_of_logConvex (by rw [ax_zero]; exact one_pos) h1 hA.2
  have hlow := logConvex_lower hpos hA.2 (2 ^ (j - 1)) k (by positivity) hL hU
  have hmono : ax β ((k + 2) * 2 ^ (j - 1)) ≤ ax β n := hA.antitone hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hgpos k)
  calc (1 / 729) ^ (k + 1) * g * g ^ k = (1 / 729 * g) ^ (k + 1) := by ring
    _ ≤ ax β ((k + 2) * 2 ^ (j - 1)) * (216 * g) ^ k := hlow
    _ ≤ ax β n * (216 * g) ^ k := mul_le_mul_of_nonneg_right hmono (by positivity)
    _ = ax β n * 216 ^ k * g ^ k := by ring

/-! ### The block at a scale radius -/

/-- The pair function from the cube of radius `h` to one of its sites sums
to at most `X_{2h}`. -/
theorem sum_row_le {β : ℝ} (hβ : 0 ≤ β) (h : ℕ) {u : Site} (hu : u ∈ box h) :
    ∑ w ∈ box h, G β w u ≤ X β (2 * h) := by
  have e : ∑ w ∈ box h, G β w u = ∑ y ∈ (box h).image (fun w => w - u), G β 0 y := by
    rw [Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
    exact Finset.sum_congr rfl fun w _ => by rw [G_comm, G_eq_zero_sub]
  rw [e]
  unfold X
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => G_nonneg hβ _ _
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_box] at hu hw ⊢
  intro i
  have h1 := hu i
  have h2 := hw i
  rw [Pi.sub_apply]
  rw [abs_le] at h1 h2 ⊢
  refine ⟨by omega, by omega⟩

/-- A site `u + z + t e₁` with `|u_i| ≤ q`, `|z_i| ≤ 2m` and `t = q + 2m + 2d`
has maximum norm at least `2d` and `ℓ¹` norm at most `4q + 8m + 2d`. -/
theorem geom_block {q m d t : ℕ} (ht : t = q + 2 * m + 2 * d) {u z : Site}
    (hu : ∀ i, (u i).natAbs ≤ q) (hz : ∀ i, (z i).natAbs ≤ 2 * m) :
    2 * d ≤ nrm (u + z + axis t) ∧ norm1 (u + z + axis t) ≤ 4 * q + 8 * m + 2 * d := by
  constructor
  · refine le_trans ?_ (le_nrm _ 0)
    have h1 := hu 0
    have h2 := hz 0
    simp only [Pi.add_apply, axis_apply_zero]
    omega
  · unfold norm1
    rw [Fin.sum_univ_three]
    have h0 := hu 0
    have h0' := hz 0
    have h1 := hu 1
    have h1' := hz 1
    have h2 := hu 2
    have h2' := hz 2
    simp only [Pi.add_apply, axis_apply_zero, axis_apply_one, axis_apply_two]
    omega

/-- **The block bound (18) at a scale radius**, with its constant. Let
`R = 2^j`, `j ≥ 1`, satisfy (20), let `h ≤ l₀ R / 2` and let
`X_{2h} ≤ C_x X_R`. For four sites of diameter at most `κ R`, `κ ≤ k₀`, and
`Y` the indicator of the cube of radius `h`,

  `c¹² J(Y, Y, Y, Y)⁴ g² ≤ 512 · 27⁸ C_x¹⁰ (l₀ + 1)¹⁸ (N X)⁸ J(x₁, x₂, x₃, x₄)`

with `g = X / N`, `N = R³`, `X = X_R` and `c = (1/729)^{k+1} / 216^k`,
`k = 4 l₀ + 8 k₀`. This is `J(Y,Y,Y,Y) ≤ C (N X)² (J(x)/g²)^{1/4}`. -/
theorem block_scale {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {κ : ℝ} {k₀ : ℕ} (hk₀ : κ ≤ k₀) {l₀ : ℕ} {j : ℕ} (hj : 1 ≤ j) (hsc : IsScale β j)
    {h : ℕ} (hh : h ≤ l₀ * 2 ^ (j - 1)) {Cx : ℝ} (hCx : X β (2 * h) ≤ Cx * X β (2 ^ j))
    (x : Fin 4 → Site) (hx : ∀ a b i, |((x a i - x b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j) :
    ((1 / 729) ^ (4 * l₀ + 8 * k₀ + 1) / 216 ^ (4 * l₀ + 8 * k₀)) ^ 12 *
        blockJ (nnCoupling β) (box h) ^ 4 * (X β (2 ^ j) / 8 ^ j) ^ 2 ≤
      512 * 27 ^ 8 * Cx ^ 10 * ((l₀ : ℝ) + 1) ^ 18 * (8 ^ j * X β (2 ^ j)) ^ 8 *
        J β (x 0) (x 1) (x 2) (x 3) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 4 * l₀ + 8 * k₀ := ⟨_, rfl⟩
  rw [← hk]
  obtain ⟨cfl, hcfl⟩ : ∃ c : ℝ, c = (1 / 729) ^ (k + 1) / 216 ^ k := ⟨_, rfl⟩
  rw [← hcfl]
  have hcfl0 : 0 < cfl := by
    rw [hcfl]
    positivity
  have h8 : (0 : ℝ) < 8 ^ j := by positivity
  have e8 : ((2 : ℝ) ^ j) ^ 3 = 8 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = X β (2 ^ j) / 8 ^ j := ⟨_, rfl⟩
  rw [← hg]
  have hgpos : 0 < g := by
    rw [hg]
    exact div_pos (X_pos hβ _) h8
  have hXg : X β (2 ^ j) = g * 8 ^ j := by rw [hg, div_mul_cancel₀ _ h8.ne']
  -- the scale `d = R/2`
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2 ^ (j - 1) := ⟨_, rfl⟩
  have hR : 2 ^ j = 2 * d := by
    rw [hd, ← pow_succ', Nat.sub_add_cancel hj]
  have hd1 : 1 ≤ d := by
    rw [hd]
    exact Nat.one_le_two_pow
  -- the position of the cube and the shifted sites
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = k₀ * d := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = l₀ * d := ⟨_, rfl⟩
  have hhq : h ≤ q := by
    rw [hq, hd]
    exact hh
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = q + 2 * m + 2 * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin 4 → Site, ∀ a, y a = x a - (x 0 + axis t) :=
    ⟨fun a => x a - (x 0 + axis t), fun _ => rfl⟩
  have hJ : J β (x 0) (x 1) (x 2) (x 3) = J β (y 0) (y 1) (y 2) (y 3) := by
    have h' := J_add_right β (y 0) (y 1) (y 2) (y 3) (x 0 + axis t)
    simp only [hy, sub_add_cancel] at h'
    rw [h']
    simp only [hy]
  have hz : ∀ a i, (x 0 i - x a i).natAbs ≤ 2 * m := by
    intro a i
    have h1 := hx 0 a i
    have h2 : κ * (2 : ℝ) ^ j ≤ k₀ * (2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_right hk₀ (by positivity)
    have h3 : (((x 0 i - x a i).natAbs : ℕ) : ℝ) = |((x 0 i - x a i : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h4 : (((x 0 i - x a i).natAbs : ℕ) : ℝ) ≤ ((k₀ * 2 ^ j : ℕ) : ℝ) := by
      have e : ((k₀ * 2 ^ j : ℕ) : ℝ) = (k₀ : ℝ) * (2 : ℝ) ^ j := by norm_cast
      rw [h3, e]
      exact h1.trans h2
    have h5 : (x 0 i - x a i).natAbs ≤ k₀ * 2 ^ j := by exact_mod_cast h4
    have h6 : k₀ * 2 ^ j = 2 * m := by
      rw [hR, hm]
      ring
    omega
  have hgeo : ∀ a, ∀ u ∈ box h,
      2 ^ j ≤ nrm (u - y a) ∧ norm1 (u - y a) ≤ (k + 2) * 2 ^ (j - 1) := by
    intro a u hu
    rw [mem_box_iff_nrm, nrm_le] at hu
    have hv : u - y a = u + (x 0 - x a) + axis t := by
      rw [hy]
      abel
    have hb := geom_block ht (u := u) (z := x 0 - x a) (fun i => (hu i).trans hhq)
      fun i => by
        rw [Pi.sub_apply]
        exact hz a i
    rw [hv, hR, ← hd]
    have e : (k + 2) * d = 4 * q + 8 * m + 2 * d := by
      rw [hk, hm, hq]
      ring
    rw [e]
    exact hb
  have hrow_low : ∀ a, ∀ u ∈ box h, cfl * g ≤ G β (y a) u := by
    intro a u hu
    have h' := floor_scale hβ hS hA hj hsc k (hgeo a u hu).2
    rw [← hcfl, ← hg] at h'
    rw [G_eq_zero_sub]
    exact h'.trans (hS (u - y a)).1
  have hrow_up : ∀ a, ∀ u ∈ box h, G β (y a) u ≤ 27 * g := by
    intro a u hu
    rw [G_eq_zero_sub]
    refine (G_le_ax hS hA (hgeo a u hu).1).trans ?_
    have h' := ax_two_pow_le hβ hS hA j
    rw [hXg] at h'
    have h'' : ax β (2 ^ j) * 8 ^ j ≤ 27 * g * 8 ^ j := by linarith
    exact le_of_mul_le_mul_right h'' h8
  have hrowX : ∀ u ∈ box h, ∑ w ∈ box h, G β w u ≤ Cx * (g * 8 ^ j) := fun u hu => by
    rw [← hXg]
    exact (sum_row_le hβ h hu).trans hCx
  have hmain := block_of_rows (nnCoupling_nonneg hβ) (W := box h) (x := y) (m := cfl * g)
    (M := 27 * g) (Xr := Cx * (g * 8 ^ j)) (by positivity) hrow_low hrow_up hrowX
  have hN : ((box h).card : ℝ) ≤ ((l₀ : ℝ) + 1) ^ 3 * 8 ^ j := by
    rw [card_box, ← e8]
    have h1 : 2 * h + 1 ≤ (l₀ + 1) * 2 ^ j := by
      have e : (l₀ + 1) * 2 ^ j = 2 * q + 2 * d := by
        rw [hR, hq]
        ring
      omega
    have h2 : 2 * (h : ℝ) + 1 ≤ ((l₀ : ℝ) + 1) * 2 ^ j := by exact_mod_cast h1
    push_cast
    calc (2 * (h : ℝ) + 1) ^ 3 ≤ (((l₀ : ℝ) + 1) * 2 ^ j) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h2 3
      _ = ((l₀ : ℝ) + 1) ^ 3 * ((2 : ℝ) ^ j) ^ 3 := by ring
  have hJ0 : 0 ≤ J β (x 0) (x 1) (x 2) (x 3) := J_nonneg hβ _ _ _ _
  have hN6 : ((box h).card : ℝ) ^ 6 ≤ (((l₀ : ℝ) + 1) ^ 3 * 8 ^ j) ^ 6 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN 6
  rw [hXg]
  refine le_of_mul_le_mul_right ?_ (pow_pos hgpos 10)
  calc cfl ^ 12 * blockJ (nnCoupling β) (box h) ^ 4 * g ^ 2 * g ^ 10
      = (cfl * g) ^ 12 * blockJ (nnCoupling β) (box h) ^ 4 := by ring
    _ ≤ 512 * (27 * g) ^ 8 * (Cx * (g * 8 ^ j)) ^ 10 * ((box h).card : ℝ) ^ 6 *
          J β (y 0) (y 1) (y 2) (y 3) := hmain
    _ = 512 * (27 * g) ^ 8 * (Cx * (g * 8 ^ j)) ^ 10 * J β (x 0) (x 1) (x 2) (x 3) *
          ((box h).card : ℝ) ^ 6 := by
        rw [hJ]
        ring
    _ ≤ 512 * (27 * g) ^ 8 * (Cx * (g * 8 ^ j)) ^ 10 * J β (x 0) (x 1) (x 2) (x 3) *
          (((l₀ : ℝ) + 1) ^ 3 * 8 ^ j) ^ 6 :=
        mul_le_mul_of_nonneg_left hN6 (mul_nonneg (by positivity) hJ0)
    _ = 512 * 27 ^ 8 * Cx ^ 10 * ((l₀ : ℝ) + 1) ^ 18 * (8 ^ j * (g * 8 ^ j)) ^ 8 *
          J β (x 0) (x 1) (x 2) (x 3) * g ^ 10 := by ring

/-- **The block bound (18) on the scale radii**, from the three inputs. At a
coupling `β > 0` where the spatial comparison (I1) and the sliding bound
(I3) hold and below which the transfer moments (I2) hold: for every `κ` and
every `l₀ ≥ 1` there is a constant `C` such that, at every radius `R = 2^j`,
`j ≥ 1`, that satisfies (20), for the cube of every radius `h ≤ l₀ R / 2`
and four sites of diameter at most `κ R`,

  `J(Y, Y, Y, Y)⁴ g² ≤ C (N X)⁸ J(x₁, x₂, x₃, x₄)`,

that is, `J(Y,Y,Y,Y) ≤ C^{1/4} (N X)² (J(x)/g²)^{1/4}`. -/
theorem block_scale_of_inputs {β : ℝ} (hβ : 0 < β) (hS : SpatialComparison β)
    (hT : ∀ β', 0 ≤ β' → β' < β → TransferMoments β') (hSl : SlidingBound β) (κ : ℝ)
    {l₀ : ℕ} (hl₀ : 1 ≤ l₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, 1 ≤ j → IsScale β j → ∀ h, h ≤ l₀ * 2 ^ (j - 1) →
      ∀ x : Fin 4 → Site, (∀ a b i, |((x a i - x b i : ℤ) : ℝ)| ≤ κ * (2 : ℝ) ^ j) →
        blockJ (nnCoupling β) (box h) ^ 4 * (X β (2 ^ j) / 8 ^ j) ^ 2 ≤
          C * (8 ^ j * X β (2 ^ j)) ^ 8 * J β (x 0) (x 1) (x 2) (x 3) := by
  have hA := AxialRegular.of_transferMoments_below hβ hT
  obtain ⟨Cs, hCs⟩ := hSl
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, κ ≤ k₀ := ⟨⌈κ⌉₊, Nat.le_ceil κ⟩
  obtain ⟨cfl, hcfl⟩ : ∃ c : ℝ,
      c = (1 / 729) ^ (4 * l₀ + 8 * k₀ + 1) / 216 ^ (4 * l₀ + 8 * k₀) := ⟨_, rfl⟩
  have hcfl0 : 0 < cfl := by
    rw [hcfl]
    positivity
  refine ⟨512 * 27 ^ 8 * (Cs * (l₀ : ℝ) ^ 2) ^ 10 * ((l₀ : ℝ) + 1) ^ 18 / cfl ^ 12,
    by positivity, ?_⟩
  intro j hj hsc h hh x hx
  have hCx : X β (2 * h) ≤ Cs * (l₀ : ℝ) ^ 2 * X β (2 ^ j) := by
    have h1 : 2 * h ≤ l₀ * 2 ^ j := by
      have e : l₀ * 2 ^ j = 2 * (l₀ * 2 ^ (j - 1)) := by
        have e' : 2 ^ j = 2 * 2 ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
        rw [e']
        ring
      omega
    have h2 := X_mono hβ.le h1
    have h3 := hCs (2 ^ j) (l₀ * 2 ^ j) Nat.one_le_two_pow (Nat.le_mul_of_pos_left _ hl₀)
    have h3' : X β (l₀ * 2 ^ j) * ((2 : ℝ) ^ j) ^ 2 ≤
        Cs * X β (2 ^ j) * ((l₀ : ℝ) * 2 ^ j) ^ 2 := by exact_mod_cast h3
    have hp : (0 : ℝ) < ((2 : ℝ) ^ j) ^ 2 := by positivity
    have h4 : X β (l₀ * 2 ^ j) * ((2 : ℝ) ^ j) ^ 2 ≤
        Cs * (l₀ : ℝ) ^ 2 * X β (2 ^ j) * ((2 : ℝ) ^ j) ^ 2 := by
      calc X β (l₀ * 2 ^ j) * ((2 : ℝ) ^ j) ^ 2
          ≤ Cs * X β (2 ^ j) * ((l₀ : ℝ) * 2 ^ j) ^ 2 := h3'
        _ = Cs * (l₀ : ℝ) ^ 2 * X β (2 ^ j) * ((2 : ℝ) ^ j) ^ 2 := by ring
    exact h2.trans (le_of_mul_le_mul_right h4 hp)
  have hmain := block_scale hβ.le hS hA hk₀ hj hsc hh hCx x hx
  rw [← hcfl] at hmain
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hcfl0 12)]
  calc blockJ (nnCoupling β) (box h) ^ 4 * (X β (2 ^ j) / 8 ^ j) ^ 2 * cfl ^ 12
      = cfl ^ 12 * blockJ (nnCoupling β) (box h) ^ 4 * (X β (2 ^ j) / 8 ^ j) ^ 2 := by ring
    _ ≤ _ := hmain

end HigherVoa.Ising
