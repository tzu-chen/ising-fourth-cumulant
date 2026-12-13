module

public import HigherVoa.Ising.Block
public import HigherVoa.Ising.Tail

/-!
# The estimate (noise) and the sizes of Theorem 10.1 in the bulk

Section 8.2 of the manuscript, the paragraph after (diag).

The manuscript uses the uniform estimate

  `ξ_R = sup_{i ∈ V} X⁻³ ∑_{l ∈ V} G_c(i, l) J_c(i, l, Y, Y) → 0`.        (noise)

Its proof has three steps. For `|l - i| > ρ R` the pair function is at most
`C_ρ X / N`. For the other `l` the meeting formula gives
`J_c(i, l, Y, Y) ≤ G_c(i, Y) G_c(l, Y)`, and the near rows are small by
(tight). The sum `∑_l J_c(i, l, Y, Y)` is controlled by translating `i` to
each of `N` or more sites inside a larger box and using the block bound
(18). This file proves the three steps as inequalities.

* `noise_of_split`: on a finite region, for a split of the pair function
  into a near part with row at most `ζ` and a far part with entries at most
  `φ`,

    `∑_{l ∈ S} G(i, l) J(Y, Y, i, l) ≤ ζ M² + φ B`

  where `M` bounds the rows of `G` over the box and `B` bounds
  `∑_l J(Y, Y, i, l)`.

* `abs_penForm_sub_le_of_block`: Theorem 10.1 on a finite region with the
  hypothesis on `Ξ` of `abs_penForm_sub_le_of_split` replaced by the bound
  `B`.

* `card_mul_rowJ_le_blockJ`: the translation step in the free state on
  `ℤ³`. For a site `i` of the cube of radius `h`,
  `|Λ_q| ∑_{l, a, b ∈ Λ_h} J(a, b, i, l) ≤ J(Y', Y', Y', Y')` with `Y'` the
  indicator of the cube of radius `h + q`.

* `abs_penForm_sub_le_of_bulk`: Theorem 10.1 for couplings on `ℤ³` that are
  at most the nearest-neighbour couplings at `β`, with every size read from
  the free state at `β`: the rows from `X_{2h}`, the near rows from `X_ρ`,
  the far entries from the axial pair function `a_ρ`, and the fourth
  functions from the block sums. This is the bulk domination that the text
  uses throughout Sections 8–10.

What the text adds, and this file does not: that `X_ρ / X_R` is small for
`ρ` a small multiple of `R` (this is (tight), Corollary 7.2), that the block
sums are small (this is (18) on a sequence along which the pointwise bound
fails), and the limits.
-/

@[expose] public section

noncomputable section

open Finset

namespace HigherVoa.Ising

section Region

variable {V : Type*} [DecidableEq V]

/-! ### The pairing of the first with the third argument -/

theorem four_swap_mid (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) :
    four K Λ x y z w = four K Λ x z y w := by
  unfold four
  rw [symmDiff_right_comm ({x} : Finset V) {y} {z}]
  by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ <;> by_cases hz : z ∈ Λ <;>
    by_cases hw : w ∈ Λ <;> simp [hx, hy, hz, hw]

/-- `J` is symmetric in its two middle arguments. -/
theorem J4_swap_mid (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) :
    J4 K Λ x y z w = J4 K Λ x z y w := by
  unfold J4
  rw [four_swap_mid K Λ x y z w, pair_comm K Λ y z]
  ring

/-- The bound of the meeting formula for the pairing `13|24`:
`J(a, b, i, l) ≤ G(a, i) G(b, l)`. -/
theorem J4_le_cross {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (a b i l : V) :
    J4 K Λ a b i l ≤ pair K Λ a i * pair K Λ b l := by
  rw [J4_swap_mid]
  exact J4_le hK Λ a i b l

/-! ### (noise) from a split of the pair function -/

/-- **The estimate (noise) on a finite region.** Let the rows of the pair
function over `U` be at most `M`. For a site `i` of `U`, split its row into
the part at the sites `near` to `i`, with sum at most `ζ`, and the rest, with
entries at most `φ`. If `∑_{l ∈ U} J(Y, Y, i, l) ≤ B` for `Y` the indicator
of `U`, then for every `S ⊆ U`

  `∑_{l ∈ S} G(i, l) J(Y, Y, i, l) ≤ ζ M² + φ B`. -/
theorem noise_of_split {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) {U S : Finset V}
    (hSU : S ⊆ U) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w ∈ U, ∑ b ∈ U, pair K Λ w b ≤ M)
    (near : V → V → Prop) [DecidableRel near] {ζ φ B : ℝ} (hφ : 0 ≤ φ) {i : V} (hi : i ∈ U)
    (hn : ∑ k ∈ U, (if near i k then pair K Λ i k else 0) ≤ ζ)
    (hf : ∀ k ∈ U, ¬near i k → pair K Λ i k ≤ φ)
    (hB : ∑ l ∈ U, ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l ≤ B) :
    ∑ l ∈ S, pair K Λ i l * ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l ≤ ζ * M ^ 2 + φ * B := by
  have hG : ∀ x y, 0 ≤ pair K Λ x y := fun x y => pair_nonneg hK Λ x y
  have hR0 : ∀ l, 0 ≤ ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l := fun l =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => J4_nonneg hK Λ a b i l
  have hcol : ∀ w ∈ U, ∑ a ∈ U, pair K Λ a w ≤ M := fun w hw => by
    have e : ∑ a ∈ U, pair K Λ a w = ∑ a ∈ U, pair K Λ w a :=
      Finset.sum_congr rfl fun a _ => pair_comm K Λ a w
    rw [e]
    exact hM w hw
  have hRM : ∀ l ∈ U, ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l ≤ M ^ 2 := by
    intro l hl
    calc ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l
        ≤ ∑ a ∈ U, ∑ b ∈ U, pair K Λ a i * pair K Λ b l :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => J4_le_cross hK Λ a b i l
      _ = (∑ a ∈ U, pair K Λ a i) * ∑ b ∈ U, pair K Λ b l := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      _ ≤ M * M := mul_le_mul (hcol i hi) (hcol l hl)
          (Finset.sum_nonneg fun b _ => hG b l) hM0
      _ = M ^ 2 := (sq M).symm
  calc ∑ l ∈ S, pair K Λ i l * ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l
      ≤ ∑ l ∈ U, pair K Λ i l * ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l :=
        Finset.sum_le_sum_of_subset_of_nonneg hSU fun l _ _ => mul_nonneg (hG i l) (hR0 l)
    _ ≤ ∑ l ∈ U, ((if near i l then pair K Λ i l else 0) * M ^ 2 +
          φ * ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l) := by
        refine Finset.sum_le_sum fun l hl => ?_
        split_ifs with hnl
        · have h1 := mul_le_mul_of_nonneg_left (hRM l hl) (hG i l)
          have h2 := mul_nonneg hφ (hR0 l)
          linarith
        · rw [zero_mul, zero_add]
          exact mul_le_mul_of_nonneg_right (hf l hl hnl) (hR0 l)
    _ = (∑ l ∈ U, (if near i l then pair K Λ i l else 0)) * M ^ 2 +
          φ * ∑ l ∈ U, ∑ a ∈ U, ∑ b ∈ U, J4 K Λ a b i l := by
        rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ ≤ ζ * M ^ 2 + φ * B :=
        add_le_add (mul_le_mul_of_nonneg_right hn (sq_nonneg M))
          (mul_le_mul_of_nonneg_left hB hφ)

/-- **Theorem 10.1 on a finite region, from a split and block sums.** The
statement of `abs_penForm_sub_le_of_split` with its hypothesis on `Ξ`
replaced by a bound `B` on `∑_l J(Y, Y, i, l)`: by `noise_of_split` with the
second split, `Ξ = ζ₂ M² + φ₂ B`. -/
theorem abs_penForm_sub_le_of_block {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U S : Finset V} (hU : U ⊆ Λ) (hSU : S ⊆ U)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ U ∧ v ∈ U)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) (near₁ : V → V → Prop)
    [DecidableRel near₁] {ζ₁ φ₁ : ℝ} (hφ₁ : 0 ≤ φ₁)
    (hn₁ : ∀ i ∈ U, ∑ k ∈ U, (if near₁ i k then pair K₁ Λ i k else 0) ≤ ζ₁)
    (hf₁ : ∀ i ∈ U, ∀ k ∈ U, ¬near₁ i k → pair K₁ Λ i k ≤ φ₁) (hζ₁ : t * r * ζ₁ ≤ 1 / 2)
    (near₂ : V → V → Prop) [DecidableRel near₂] {ζ₂ φ₂ : ℝ} (hζ₂ : 0 ≤ ζ₂) (hφ₂ : 0 ≤ φ₂)
    (hn₂ : ∀ i ∈ U, ∑ k ∈ U, (if near₂ i k then pair K₁ Λ i k else 0) ≤ ζ₂)
    (hf₂ : ∀ i ∈ U, ∀ k ∈ U, ¬near₂ i k → pair K₁ Λ i k ≤ φ₂) {B : ℝ}
    (hB : ∀ i ∈ U, ∑ l ∈ U, ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b i l ≤ B)
    {p Wm ε : ℝ} (hp : p = 2 * M * (1 + t * r * (U.card : ℝ) * φ₁))
    (hWm : Wm = 1 + t * r * p)
    (hε : ε = t * r * Real.sqrt (r * Wm ^ 2 * (ζ₂ * M ^ 2 + φ₂ * B) * t *
      Real.exp (2 * r * M * t))) :
    |penForm K₁ Λ U S (t * r) f - penForm K₀ Λ U S (t * r) f -
        cutInt K₀ K₁ Λ U (fun _ _ _ a z C C' =>
          f a * f z * (shellExp (t * r) S C * shellExp (t * r) S C'))| ≤
      (Wm + 1) * (t * r * Wm) * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (t * r * Wm * (t * r * (ζ₂ * Wm * M)) + ε) *
          ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) +
        (Wm + 1) * (t * r * Wm * (t * r * (φ₂ * Wm))) *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, J4 K₁ Λ a z w b :=
  abs_penForm_sub_le_of_split h₀ h₁ hU hSU hcut hr ht hf hM0 hM near₁ hφ₁ hn₁ hf₁ hζ₁ near₂
    hζ₂ hφ₂ hn₂ hf₂
    (fun i hi => noise_of_split (fun e => (h₀ e).trans (h₁ e)) Λ hSU hM0 hM near₂ hφ₂ hi
      (hn₂ i hi) (hf₂ i hi) (hB i hi)) hp hWm hε

end Region

/-! ### The translation step on `ℤ³` -/

/-- Four sums over one finite set, the last two moved to the front. -/
theorem sum_reorder4 {ι : Type*} (W : Finset ι) (f : ι → ι → ι → ι → ℝ) :
    ∑ i ∈ W, ∑ l ∈ W, ∑ a ∈ W, ∑ b ∈ W, f a b i l =
      ∑ a ∈ W, ∑ b ∈ W, ∑ i ∈ W, ∑ l ∈ W, f a b i l := by
  calc ∑ i ∈ W, ∑ l ∈ W, ∑ a ∈ W, ∑ b ∈ W, f a b i l
      = ∑ i ∈ W, ∑ a ∈ W, ∑ b ∈ W, ∑ l ∈ W, f a b i l := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a ∈ W, ∑ i ∈ W, ∑ b ∈ W, ∑ l ∈ W, f a b i l := Finset.sum_comm
    _ = ∑ a ∈ W, ∑ b ∈ W, ∑ i ∈ W, ∑ l ∈ W, f a b i l := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]

/-- A nonnegative function summed over a cube translated by a site of the
cube of radius `r` is at most its sum over the cube enlarged by `r`. -/
theorem sum_shift_le {h r : ℕ} {τ : Site} (hτ : τ ∈ box r) {f : Site → ℝ}
    (hf : ∀ y, 0 ≤ f y) : ∑ l ∈ box h, f (l + τ) ≤ ∑ l ∈ box (h + r), f l := by
  have e : ∑ l ∈ box h, f (l + τ) = ∑ y ∈ (box h).image (fun l => l + τ), f y := by
    rw [Finset.sum_image fun a _ b _ hab => add_left_injective τ hab]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hf y
  intro y hy
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_box] at hτ hl ⊢
  intro i
  have h1 := hτ i
  have h2 := hl i
  rw [Pi.add_apply]
  rw [abs_le] at h1 h2 ⊢
  refine ⟨by omega, by omega⟩

/-- **The translation step of (noise).** For a site `i` of the cube of
radius `h` and `Y` its indicator, `∑_l J(Y, Y, i, l)` times the number of
sites of the cube of radius `q` is at most the block sum over the cube of
radius `h + q`: translate `i` to each site `i + τ`, `τ ∈ Λ_q`, and include
every translated label in the larger cube. -/
theorem card_mul_rowJ_le_blockJ {β : ℝ} (hβ : 0 ≤ β) (h q : ℕ) {i : Site} (hi : i ∈ box h) :
    ((box q).card : ℝ) * ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l ≤
      blockJ (nnCoupling β) (box (h + q)) := by
  have hJ0 : ∀ a b c d, 0 ≤ J β a b c d := J_nonneg hβ
  obtain ⟨F, hF⟩ : ∃ F : Site → ℝ, ∀ i', F i' =
      ∑ l ∈ box (h + q), ∑ a ∈ box (h + q), ∑ b ∈ box (h + q), J β a b i' l :=
    ⟨_, fun _ => rfl⟩
  have hF0 : ∀ i', 0 ≤ F i' := fun i' => by
    rw [hF]
    exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => hJ0 a b i' l
  have h1 : ∀ τ ∈ box q,
      ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l ≤ F (i + τ) := by
    intro τ hτ
    rw [hF]
    calc ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l
        = ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β (a + τ) (b + τ) (i + τ) (l + τ) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => (J_add_right β a b i l τ).symm
      _ ≤ ∑ l ∈ box (h + q), ∑ a ∈ box h, ∑ b ∈ box h, J β (a + τ) (b + τ) (i + τ) l :=
          sum_shift_le hτ
            (f := fun l => ∑ a ∈ box h, ∑ b ∈ box h, J β (a + τ) (b + τ) (i + τ) l)
            fun l => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hJ0 _ _ _ _
      _ ≤ ∑ l ∈ box (h + q), ∑ a ∈ box (h + q), ∑ b ∈ box h, J β a (b + τ) (i + τ) l :=
          Finset.sum_le_sum fun l _ =>
            sum_shift_le hτ (f := fun a => ∑ b ∈ box h, J β a (b + τ) (i + τ) l)
              fun a => Finset.sum_nonneg fun b _ => hJ0 _ _ _ _
      _ ≤ ∑ l ∈ box (h + q), ∑ a ∈ box (h + q), ∑ b ∈ box (h + q), J β a b (i + τ) l :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ =>
            sum_shift_le hτ (f := fun b => J β a b (i + τ) l) fun b => hJ0 _ _ _ _
  have h2 : ∑ τ ∈ box q, F (i + τ) ≤ ∑ i' ∈ box (h + q), F i' := by
    have e : ∑ τ ∈ box q, F (i + τ) = ∑ τ ∈ box q, F (τ + i) :=
      Finset.sum_congr rfl fun τ _ => by rw [add_comm]
    rw [e, Nat.add_comm h q]
    exact sum_shift_le hi hF0
  calc ((box q).card : ℝ) * ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l
      = ∑ _τ ∈ box q, ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ τ ∈ box q, F (i + τ) := Finset.sum_le_sum h1
    _ ≤ ∑ i' ∈ box (h + q), F i' := h2
    _ = blockJ (nnCoupling β) (box (h + q)) := by
        unfold blockJ
        simp only [hF]
        exact sum_reorder4 (box (h + q)) fun a b i' l => J β a b i' l

/-! ### The sizes of Theorem 10.1 in the bulk -/

/-- The pair function of a region, at couplings at most the nearest-neighbour
couplings at `β`, is at most the pair function of the free state at `β`. -/
theorem pair_le_G {β : ℝ} (hβ : 0 ≤ β) {K : Sym2 Site → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKβ : ∀ e, K e ≤ nnCoupling β e) (Λ : Finset Site) (x y : Site) :
    pair K Λ x y ≤ G β x y :=
  (pair_mono_coupling hK hKβ Λ x y).trans (pair_le_pairInf (nnCoupling_nonneg hβ) Λ x y)

/-- The rows over a cube: at most `X_{2h}`. -/
theorem sum_pair_le_X {β : ℝ} (hβ : 0 ≤ β) {K : Sym2 Site → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKβ : ∀ e, K e ≤ nnCoupling β e) (Λ : Finset Site) (h : ℕ) {w : Site} (hw : w ∈ box h) :
    ∑ b ∈ box h, pair K Λ w b ≤ X β (2 * h) := by
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_row_le hβ h hw)
  rw [G_comm]
  exact pair_le_G hβ hK hKβ Λ w b

/-- The near part of a row: the sites within maximum distance `ρ` of `i`
carry at most `X_ρ`. -/
theorem sum_near_le_X {β : ℝ} (hβ : 0 ≤ β) {K : Sym2 Site → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKβ : ∀ e, K e ≤ nnCoupling β e) (Λ U : Finset Site) (ρ : ℕ) (i : Site) :
    ∑ k ∈ U, (if nrm (k - i) ≤ ρ then pair K Λ i k else 0) ≤ X β ρ := by
  have hle : ∀ k, pair K Λ i k ≤ G β 0 (k - i) := fun k => by
    rw [← G_eq_zero_sub]
    exact pair_le_G hβ hK hKβ Λ i k
  calc ∑ k ∈ U, (if nrm (k - i) ≤ ρ then pair K Λ i k else 0)
      ≤ ∑ k ∈ U, (if nrm (k - i) ≤ ρ then G β 0 (k - i) else 0) :=
        Finset.sum_le_sum fun k _ => by
          split_ifs
          · exact hle k
          · exact le_rfl
    _ = ∑ k ∈ U with nrm (k - i) ≤ ρ, G β 0 (k - i) := (Finset.sum_filter _ _).symm
    _ = ∑ y ∈ ({k ∈ U | nrm (k - i) ≤ ρ} : Finset Site).image (fun k => k - i), G β 0 y := by
        rw [Finset.sum_image fun a _ b _ hab => sub_left_injective hab]
    _ ≤ X β ρ := by
        unfold X
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => G_nonneg hβ _ _
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        rw [mem_box_iff_nrm]
        exact (Finset.mem_filter.mp hk).2

/-- The far part of a row: beyond maximum distance `ρ` the pair function is
at most the axial pair function `a_ρ`. -/
theorem pair_far_le_ax {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β) (hA : AxialRegular β)
    {K : Sym2 Site → ℝ} (hK : ∀ e, 0 ≤ K e) (hKβ : ∀ e, K e ≤ nnCoupling β e)
    (Λ : Finset Site) {ρ : ℕ} {i k : Site} (hfar : ¬nrm (k - i) ≤ ρ) :
    pair K Λ i k ≤ ax β ρ := by
  have h1 := pair_le_G hβ hK hKβ Λ i k
  rw [G_eq_zero_sub] at h1
  exact h1.trans (G_le_ax hS hA (not_le.mp hfar).le)

/-- **Theorem 10.1 in the bulk.** Couplings `K₀ ≤ K₁` on `ℤ³`, at most the
nearest-neighbour couplings at `β`, that differ only on bonds of the cube
`V = Λ_h` inside a finite region. With `M = X_{2h}`, two distances `ρ₁, ρ₂`
with `t r X_{ρ₁} ≤ 1/2`, and

  `p = 2M (1 + t r |V| a_{ρ₁})`,  `W = 1 + t r p`,
  `Ξ = X_{ρ₂} M² + a_{ρ₂} J(Y', Y', Y', Y') / |Λ_q|`,
  `ε = t r √(r W² Ξ t e^{2 r M t})`,

where `Y'` is the indicator of the cube of radius `h + q`, the difference
of the penalized forms less the cut integral is at most

  `(W+1) t r W ∫ (loss row at the endpoint) dν`
  `+ (W+1) (t r W · t r X_{ρ₂} W M + ε) |V| M`
  `+ (W+1) t r W · t r a_{ρ₂} W · J(Y, Y, Y, Y)`.

Every size on the right, except the first integral, is a quantity of the
free state at `β`. -/
theorem abs_penForm_sub_le_of_bulk {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) {K₀ K₁ : Sym2 Site → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) (hKβ : ∀ e, K₁ e ≤ nnCoupling β e) {Λ S : Finset Site} {h : ℕ}
    (hU : box h ⊆ Λ) (hSU : S ⊆ box h)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ box h ∧ v ∈ box h)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {f : Site → ℝ} (hf : ∀ a ∈ box h, |f a| ≤ 1)
    (ρ₁ ρ₂ q : ℕ) (hζ₁ : t * r * X β ρ₁ ≤ 1 / 2) {M p Wm Ξ ε : ℝ} (hM : M = X β (2 * h))
    (hp : p = 2 * M * (1 + t * r * ((box h).card : ℝ) * ax β ρ₁))
    (hWm : Wm = 1 + t * r * p)
    (hΞ : Ξ = X β ρ₂ * M ^ 2 +
      ax β ρ₂ * (blockJ (nnCoupling β) (box (h + q)) / ((box q).card : ℝ)))
    (hε : ε = t * r * Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t))) :
    |penForm K₁ Λ (box h) S (t * r) f - penForm K₀ Λ (box h) S (t * r) f -
        cutInt K₀ K₁ Λ (box h) (fun _ _ _ a z C C' =>
          f a * f z * (shellExp (t * r) S C * shellExp (t * r) S C'))| ≤
      (Wm + 1) * (t * r * Wm) * cutInt K₀ K₁ Λ (box h) (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ (box h) C z else 0) +
        (Wm + 1) * (t * r * Wm * (t * r * (X β ρ₂ * Wm * M)) + ε) *
          (((box h).card : ℝ) * M) +
        (Wm + 1) * (t * r * Wm * (t * r * (ax β ρ₂ * Wm))) *
          blockJ (nnCoupling β) (box h) := by
  have hK₁ : ∀ e, 0 ≤ K₁ e := fun e => (h₀ e).trans (h₁ e)
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact (X_pos hβ _).le
  have hφ₁ : 0 ≤ ax β ρ₁ := ax_nonneg hβ ρ₁
  have hφ₂ : 0 ≤ ax β ρ₂ := ax_nonneg hβ ρ₂
  have hζ₂ : 0 ≤ X β ρ₂ := (X_pos hβ _).le
  have hN0 : (0 : ℝ) < (box q).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_box q⟩
  have hrowM : ∀ w ∈ box h, ∑ b ∈ box h, pair K₁ Λ w b ≤ M := fun w hw => by
    rw [hM]
    exact sum_pair_le_X hβ hK₁ hKβ Λ h hw
  have hB : ∀ i ∈ box h, ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J4 K₁ Λ a b i l ≤
      blockJ (nnCoupling β) (box (h + q)) / ((box q).card : ℝ) := by
    intro i hi
    rw [le_div_iff₀ hN0]
    have h2 : ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J4 K₁ Λ a b i l ≤
        ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l :=
      Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        J4_le_J4Inf_of_le hK₁ hKβ Λ a b i l
    calc (∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J4 K₁ Λ a b i l) * ((box q).card : ℝ)
        ≤ (∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l) * ((box q).card : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hN0.le
      _ = ((box q).card : ℝ) * ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l :=
          mul_comm _ _
      _ ≤ blockJ (nnCoupling β) (box (h + q)) := card_mul_rowJ_le_blockJ hβ h q hi
  have hmain := abs_penForm_sub_le_of_block h₀ h₁ hU hSU hcut hr ht hf hM0 hrowM
    (fun i k => nrm (k - i) ≤ ρ₁) hφ₁
    (fun i _ => sum_near_le_X hβ hK₁ hKβ Λ (box h) ρ₁ i)
    (fun i _ k _ hfar => pair_far_le_ax hβ hS hA hK₁ hKβ Λ hfar) hζ₁
    (fun i k => nrm (k - i) ≤ ρ₂) hζ₂ hφ₂
    (fun i _ => sum_near_le_X hβ hK₁ hKβ Λ (box h) ρ₂ i)
    (fun i _ k _ hfar => pair_far_le_ax hβ hS hA hK₁ hKβ Λ hfar) hB hp hWm (ε := ε)
    (by rw [hε, hΞ])
  have hWm0 : 0 ≤ Wm := by
    rw [hWm, hp]
    positivity
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact mul_nonneg (mul_nonneg ht hr) (Real.sqrt_nonneg _)
  have hΔ : ∑ a ∈ box h, ∑ z ∈ box h, (pair K₁ Λ a z - pair K₀ Λ a z) ≤
      ((box h).card : ℝ) * M := by
    calc ∑ a ∈ box h, ∑ z ∈ box h, (pair K₁ Λ a z - pair K₀ Λ a z)
        ≤ ∑ a ∈ box h, ∑ z ∈ box h, pair K₁ Λ a z :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ =>
            sub_le_self _ (pair_nonneg h₀ Λ a z)
      _ ≤ ∑ _a ∈ box h, M := Finset.sum_le_sum fun a ha => hrowM a ha
      _ = ((box h).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hJb : ∑ a ∈ box h, ∑ z ∈ box h, ∑ w ∈ box h, ∑ b ∈ box h, J4 K₁ Λ a z w b ≤
      blockJ (nnCoupling β) (box h) := by
    unfold blockJ
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ =>
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun b _ =>
        J4_le_J4Inf_of_le hK₁ hKβ Λ a z w b
  have hc₂ : 0 ≤ (Wm + 1) * (t * r * Wm * (t * r * (X β ρ₂ * Wm * M)) + ε) := by positivity
  have hc₃ : 0 ≤ (Wm + 1) * (t * r * Wm * (t * r * (ax β ρ₂ * Wm))) := by positivity
  exact hmain.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΔ hc₂))
    (mul_le_mul_of_nonneg_left hJb hc₃))

end HigherVoa.Ising
