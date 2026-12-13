module

public import HigherVoa.Ising.Noise
public import HigherVoa.Ising.Local

/-!
# Lemma 8.3 and Proposition 8.5 in the bulk

The estimates of Sections 8.2 and 8.3 control the endpoint error in Theorem
10.1.

The setting is that of `abs_penForm_sub_le_of_bulk`: couplings `K₀ ≤ K₁` on
`ℤ³`, at most the nearest-neighbour couplings at `β`, a finite region `Λ`
that contains the cube `V = Λ_h`, and `M = X_{2h}`. The integrals are against
the measure `ν` of Section 8.2 before its normalization by `(N X)⁻¹`.

* `cutInt_loss_surv_sq_le_of_bulk`: Lemma 8.3. With
  `Ξ = X_ρ M² + a_ρ J(Y', Y', Y', Y') / |Λ_q|`, the bound of (noise),

    `(∫ D_C(z, Y) B(z, Y) dν)² ≤ |V| M · 2 M² |V| Ξ`.

* `cutInt_endpoint_le_of_intact`: the main step of Proposition 8.5. Let `T`
  be a set of sites of `V` such that, for every `z ∈ T`, the cube of radius
  `m` about `z` lies in `Λ` and `K₀` equals the nearest-neighbour coupling
  on its bonds, and the cube of radius `s` about `z` lies in `V`, where
  `2 s ≤ m + 1`. With `err = 324 C_s X_{m+1} / (m+1)³`, the bound of
  Lemma 8.4,

    `(X_s - |Λ_s| err) ∫ 1{z ∈ T} D_C(z, Y) dν`
    `    ≤ ∫ D_C(z, Y) B(z, Y) dν + M² |T| |Λ_s| err`.

* `cutInt_loss_le_card`: the discarded endpoints. For `S' ⊆ V`,
  `∫ 1{z ∈ S'} D_C(z, Y) dν ≤ M² |S'|`, by the endpoint marginal.

* `cutInt_loss_le_of_intact`: Proposition 8.5. For `S ⊆ V` and `T` as above,
  if `lo = X_s - |Λ_s| err > 0` then

    `∫ 1{z ∈ S} D_C(z, Y) dν`
    `    ≤ (√(|V| M · 2 M² |V| Ξ) + M² |T| |Λ_s| err) / lo + M² |S \ T|`.

* `abs_penForm_sub_le_of_intact`: Theorem 10.1 in the bulk with this bound
  in place of the integral of the loss at the endpoint. Every term on the
  right is then a quantity of the free state at `β` or a number of sites.

With `h`, `m`, `q` of order `R`, `s = ⌊ρ R⌋` and `T` the sites of `S` at
distance at least `κ R` from the cut, division by `N X²` gives the bound of
the text, `Ω_R ≤ C (κ + 1/R) + C ρ⁻² ∫ ℓ p dν + C_κ ρ`.

What the text adds, and this file does not: the count of the sites within
`κ R` of the six faces; that `X_s ≥ c ρ² X` while `|Λ_s| err ≤ C_κ ρ³ X`,
from the sliding bound; that `Ξ / X³` is small, which is (tight) of
Corollary 7.2 and the block bound (18) on a sequence along which the
pointwise bound fails; and the limits in `R`, `ρ` and `κ`. So the statements
of the text, with `o(1)`, are not in this file.
-/

@[expose] public section

noncomputable section

open Finset

namespace HigherVoa.Ising

section Region

variable {V : Type*} [DecidableEq V]

/-! ### The symmetry of `J` in its last two arguments -/

theorem four_swap_last (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) :
    four K Λ x y z w = four K Λ x y w z := by
  unfold four
  rw [symmDiff_right_comm (symmDiff ({x} : Finset V) {y}) {z} {w}]
  by_cases hx : x ∈ Λ <;> by_cases hy : y ∈ Λ <;> by_cases hz : z ∈ Λ <;>
    by_cases hw : w ∈ Λ <;> simp [hx, hy, hz, hw]

/-- `J` is symmetric in its last two arguments. -/
theorem J4_swap_last (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) :
    J4 K Λ x y z w = J4 K Λ x y w z := by
  unfold J4
  rw [four_swap_last K Λ x y z w, pair_comm K Λ z w]
  ring

/-! ### Lemma 8.3 from a split of the pair function -/

/-- **Lemma 8.3 on a finite region, from a split and block sums.** Let the
rows of the pair function at the upper couplings be at most `M` over the box
`U`. Split each row into the part at the sites `near` to its site, with sum
at most `ζ`, and the rest, with entries at most `φ`, and let
`∑_{l ∈ U} J(Y, Y, i, l) ≤ B` for every site `i` of `U`. Then the square of
the integral of `D_C(z, Y) B(z, Y)` is at most the mass of the measure times
`2 M² |U| (ζ M² + φ B)`. This is `cutInt_loss_surv_sq_le` with the estimate
(noise), `noise_of_split`, applied at each site `z`. -/
theorem cutInt_loss_surv_sq_le_of_split {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U : Finset V} (hU : U ⊆ Λ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) (near : V → V → Prop) [DecidableRel near]
    {ζ φ B : ℝ} (hφ : 0 ≤ φ)
    (hn : ∀ i ∈ U, ∑ k ∈ U, (if near i k then pair K₁ Λ i k else 0) ≤ ζ)
    (hf : ∀ i ∈ U, ∀ k ∈ U, ¬near i k → pair K₁ Λ i k ≤ φ)
    (hB : ∀ i ∈ U, ∑ l ∈ U, ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b i l ≤ B) :
    cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ U C z *
        survRow (linePath K₀ K₁ s) Λ U C z) ^ 2 ≤
      (∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z)) *
        (2 * M ^ 2 * ((U.card : ℝ) * (ζ * M ^ 2 + φ * B))) := by
  have hK₁ : ∀ e, 0 ≤ K₁ e := fun e => (h₀ e).trans (h₁ e)
  have hΔ0 : 0 ≤ ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun z _ =>
      sub_nonneg.mpr (pair_mono_coupling h₀ h₁ Λ a z)
  have hre : ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U,
        2 * M ^ 2 * pair K₁ Λ z w * J4 K₁ Λ a z w b =
      2 * M ^ 2 * ∑ z ∈ U, ∑ w ∈ U, pair K₁ Λ z w * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b z w := by
    calc ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, 2 * M ^ 2 * pair K₁ Λ z w * J4 K₁ Λ a z w b
        = ∑ z ∈ U, ∑ a ∈ U, ∑ w ∈ U, ∑ b ∈ U,
            2 * M ^ 2 * pair K₁ Λ z w * J4 K₁ Λ a z w b := Finset.sum_comm
      _ = ∑ z ∈ U, ∑ w ∈ U, ∑ a ∈ U, ∑ b ∈ U,
            2 * M ^ 2 * pair K₁ Λ z w * J4 K₁ Λ a z w b :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ z ∈ U, ∑ w ∈ U,
            2 * M ^ 2 * (pair K₁ Λ z w * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b z w) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
          have e : ∀ a ∈ U, ∑ b ∈ U, 2 * M ^ 2 * pair K₁ Λ z w * J4 K₁ Λ a z w b =
              2 * M ^ 2 * pair K₁ Λ z w * ∑ b ∈ U, J4 K₁ Λ a b z w := fun a _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by
              rw [J4_swap_last K₁ Λ a z w b, J4_swap_mid K₁ Λ a z b w]
          rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
          ring
      _ = 2 * M ^ 2 * ∑ z ∈ U, ∑ w ∈ U,
            pair K₁ Λ z w * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b z w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  refine (cutInt_loss_surv_sq_le h₀ h₁ hU hM).trans (mul_le_mul_of_nonneg_left ?_ hΔ0)
  rw [hre]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ z ∈ U, ∑ w ∈ U, pair K₁ Λ z w * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b z w
      ≤ ∑ _z ∈ U, (ζ * M ^ 2 + φ * B) := Finset.sum_le_sum fun z hz =>
        noise_of_split hK₁ Λ (Finset.Subset.refl U) hM0 hM near hφ hz (hn z hz) (hf z hz)
          (hB z hz)
    _ = (U.card : ℝ) * (ζ * M ^ 2 + φ * B) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The endpoints that are discarded -/

/-- **The loss at a set of endpoints is at most its share of the endpoint
marginal.** If the rows of the pair function at the upper couplings are at
most `M` over the box `U`, then for `S ⊆ U` the integral of
`1{z ∈ S} D_C(z, Y)` is at most `M² |S|`: the lost row is at most `M`, and
the marginal of the measure at `z` has mass `∑_a Δ(a, z) ≤ M`. The text uses
this for the sites within `κ R` of the cut. -/
theorem cutInt_loss_le_card {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U : Finset V} (hU : U ⊆ Λ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) {S : Finset V} (hS : S ⊆ U) :
    cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
        if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) ≤ M ^ 2 * (S.card : ℝ) := by
  have hF : CutCont (fun (s : ℝ) (_ _ _ z : V) (C _ : Finset V) =>
      if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) := fun _ _ _ z C _ =>
    continuous_if_const _ (fun _ => continuous_lossRow (continuous_linePath K₀ K₁) Λ U C z)
      fun _ => continuous_const
  have hG : CutCont (fun (_ : ℝ) (_ _ _ z : V) (_ _ : Finset V) =>
      M * (if z ∈ S then (1 : ℝ) else 0)) := fun _ _ _ _ _ _ => continuous_const
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (_ _ _ z : V) (C _ : Finset V),
      (if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) ≤
        M * (if z ∈ S then (1 : ℝ) else 0) := by
    intro s hs _ _ _ z C _
    have hKs : ∀ e, 0 ≤ linePath K₀ K₁ s e := fun e => linePath_nonneg h₀ h₁ hs.1 e
    have hKs1 : ∀ e, linePath K₀ K₁ s e ≤ K₁ e := fun e => linePath_le h₁ hs.2 e
    split_ifs with hz
    · rw [mul_one]
      exact (lossRow_le hKs Λ U C z).trans
        ((Finset.sum_le_sum fun b _ => pair_mono_coupling hKs hKs1 Λ z b).trans
          (hM z (hS hz)))
    · exact (mul_zero M).ge
  have h1 := cutInt_mono h₀ h₁ Λ U hF hG hpt
  have e1 := cutInt_const_mul K₀ K₁ Λ U M
    (fun (_ : ℝ) (_ _ _ z : V) (_ _ : Finset V) => if z ∈ S then (1 : ℝ) else 0)
  have e2 := cutInt_marginal K₀ K₁ hU (fun (_ z : V) => if z ∈ S then (1 : ℝ) else 0)
  rw [e1, e2] at h1
  have h3 : ∑ a ∈ U, ∑ z ∈ U,
      (if z ∈ S then (1 : ℝ) else 0) * (pair K₁ Λ a z - pair K₀ Λ a z) ≤
      (S.card : ℝ) * M := by
    calc ∑ a ∈ U, ∑ z ∈ U, (if z ∈ S then (1 : ℝ) else 0) * (pair K₁ Λ a z - pair K₀ Λ a z)
        = ∑ z ∈ U, ∑ a ∈ U,
            (if z ∈ S then (1 : ℝ) else 0) * (pair K₁ Λ a z - pair K₀ Λ a z) :=
          Finset.sum_comm
      _ ≤ ∑ z ∈ U, (if z ∈ S then M else 0) := Finset.sum_le_sum fun z hz => by
          split_ifs with hzS
          · calc ∑ a ∈ U, 1 * (pair K₁ Λ a z - pair K₀ Λ a z)
                ≤ ∑ a ∈ U, pair K₁ Λ a z := Finset.sum_le_sum fun a _ => by
                  rw [one_mul]
                  exact sub_le_self _ (pair_nonneg h₀ Λ a z)
              _ = ∑ a ∈ U, pair K₁ Λ z a :=
                  Finset.sum_congr rfl fun a _ => pair_comm K₁ Λ a z
              _ ≤ M := hM z hz
          · simp
      _ = ∑ z ∈ U with z ∈ S, M := (Finset.sum_filter _ _).symm
      _ = (({z ∈ U | z ∈ S} : Finset V).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * M :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2))
            hM0
  calc cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
        if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0)
      ≤ M * ∑ a ∈ U, ∑ z ∈ U,
          (if z ∈ S then (1 : ℝ) else 0) * (pair K₁ Λ a z - pair K₀ Λ a z) := h1
    _ ≤ M * ((S.card : ℝ) * M) := mul_le_mul_of_nonneg_left h3 hM0
    _ = M ^ 2 * (S.card : ℝ) := by ring

/-- The loss at the endpoints of `S` is at most the loss at those of `T`
plus the loss at those of `S \ T`. -/
theorem cutInt_loss_split_le {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) (Λ U S T : Finset V) :
    cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
        if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) ≤
      cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ T then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S \ T then lossRow (linePath K₀ K₁ s) Λ U C z else 0) := by
  have hc : ∀ A : Finset V, CutCont (fun (s : ℝ) (_ _ _ z : V) (C _ : Finset V) =>
      if z ∈ A then lossRow (linePath K₀ K₁ s) Λ U C z else 0) := fun A _ _ _ z C _ =>
    continuous_if_const _ (fun _ => continuous_lossRow (continuous_linePath K₀ K₁) Λ U C z)
      fun _ => continuous_const
  have hsum : CutCont (fun (s : ℝ) (_ _ _ z : V) (C _ : Finset V) =>
      (if z ∈ T then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (if z ∈ S \ T then lossRow (linePath K₀ K₁ s) Λ U C z else 0)) :=
    fun u v a z C C' => (hc T u v a z C C').add (hc (S \ T) u v a z C C')
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (_ _ _ z : V) (C _ : Finset V),
      (if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) ≤
        (if z ∈ T then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
          (if z ∈ S \ T then lossRow (linePath K₀ K₁ s) Λ U C z else 0) := by
    intro s hs _ _ _ z C _
    have hL := lossRow_nonneg (fun e => linePath_nonneg h₀ h₁ hs.1 e) Λ U C z
    simp only [Finset.mem_sdiff]
    by_cases hzS : z ∈ S <;> by_cases hzT : z ∈ T <;> simp [hzS, hzT, hL]
  have h1 := cutInt_mono h₀ h₁ Λ U (hc S) hsum hpt
  rwa [cutInt_add K₀ K₁ Λ U (hc T) (hc (S \ T))] at h1

end Region

/-! ### The sizes in the bulk -/

/-- The block bound for a row of `J`: for a site `i` of the cube of radius
`h`, `∑_l J(Y, Y, i, l)` in a region, at couplings at most the
nearest-neighbour couplings at `β`, is at most the block sum of the free
state over the cube of radius `h + q` divided by `|Λ_q|`. -/
theorem sum_J4_le_blockJ_div {β : ℝ} (hβ : 0 ≤ β) {K : Sym2 Site → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKβ : ∀ e, K e ≤ nnCoupling β e) (Λ : Finset Site) (h q : ℕ) {i : Site}
    (hi : i ∈ box h) :
    ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J4 K Λ a b i l ≤
      blockJ (nnCoupling β) (box (h + q)) / ((box q).card : ℝ) := by
  have hN0 : (0 : ℝ) < (box q).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_box q⟩
  rw [le_div_iff₀ hN0]
  have h2 : ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J4 K Λ a b i l ≤
      ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l :=
    Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      J4_le_J4Inf_of_le hK hKβ Λ a b i l
  calc (∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J4 K Λ a b i l) * ((box q).card : ℝ)
      ≤ (∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l) * ((box q).card : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hN0.le
    _ = ((box q).card : ℝ) * ∑ l ∈ box h, ∑ a ∈ box h, ∑ b ∈ box h, J β a b i l :=
        mul_comm _ _
    _ ≤ blockJ (nnCoupling β) (box (h + q)) := card_mul_rowJ_le_blockJ hβ h q hi

/-- The mass of the endpoint marginal over the cube of radius `h` is at
most `|Λ_h| X_{2h}`. -/
theorem sum_pair_sub_le {β : ℝ} (hβ : 0 ≤ β) {K₀ K₁ : Sym2 Site → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) (hKβ : ∀ e, K₁ e ≤ nnCoupling β e) (Λ : Finset Site) (h : ℕ) :
    ∑ a ∈ box h, ∑ z ∈ box h, (pair K₁ Λ a z - pair K₀ Λ a z) ≤
      ((box h).card : ℝ) * X β (2 * h) := by
  have hK₁ : ∀ e, 0 ≤ K₁ e := fun e => (h₀ e).trans (h₁ e)
  calc ∑ a ∈ box h, ∑ z ∈ box h, (pair K₁ Λ a z - pair K₀ Λ a z)
      ≤ ∑ a ∈ box h, ∑ z ∈ box h, pair K₁ Λ a z :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ =>
          sub_le_self _ (pair_nonneg h₀ Λ a z)
    _ ≤ ∑ _a ∈ box h, X β (2 * h) := Finset.sum_le_sum fun a ha =>
        sum_pair_le_X hβ hK₁ hKβ Λ h ha
    _ = ((box h).card : ℝ) * X β (2 * h) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Lemma 8.3 in the bulk -/

/-- **Lemma 8.3 in the bulk.** Couplings `K₀ ≤ K₁` on `ℤ³`, at most the
nearest-neighbour couplings at `β`, on a finite region that contains the
cube `V = Λ_h`. With `M = X_{2h}` and two natural numbers `ρ`, `q`,

  `(∫ D_C(z, Y) B(z, Y) dν)² ≤ |V| M · 2 M² |V| (X_ρ M² + a_ρ J(Y', Y', Y', Y') / |Λ_q|)`,

where `Y'` is the indicator of the cube of radius `h + q` and `ν` is taken
before its normalization. The right side is a quantity of the free state at
`β`. After division by `(N X³)²` it is `C (X_ρ / X + a_ρ J(Y', Y', Y', Y') / (|Λ_q| X³))`,
the bound `C ξ_R` of the text. -/
theorem cutInt_loss_surv_sq_le_of_bulk {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) {K₀ K₁ : Sym2 Site → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) (hKβ : ∀ e, K₁ e ≤ nnCoupling β e) {Λ : Finset Site} {h : ℕ}
    (hU : box h ⊆ Λ) (ρ q : ℕ) :
    cutInt K₀ K₁ Λ (box h) (fun s _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ (box h) C z *
        survRow (linePath K₀ K₁ s) Λ (box h) C z) ^ 2 ≤
      ((box h).card : ℝ) * X β (2 * h) * (2 * X β (2 * h) ^ 2 * (((box h).card : ℝ) *
        (X β ρ * X β (2 * h) ^ 2 +
          ax β ρ * (blockJ (nnCoupling β) (box (h + q)) / ((box q).card : ℝ))))) := by
  have hK₁ : ∀ e, 0 ≤ K₁ e := fun e => (h₀ e).trans (h₁ e)
  have hM0 : 0 ≤ X β (2 * h) := (X_pos hβ _).le
  have hmain := cutInt_loss_surv_sq_le_of_split h₀ h₁ hU hM0
    (fun w hw => sum_pair_le_X hβ hK₁ hKβ Λ h hw) (fun i k => nrm (k - i) ≤ ρ)
    (ax_nonneg hβ ρ) (fun i _ => sum_near_le_X hβ hK₁ hKβ Λ (box h) ρ i)
    (fun i _ k _ hfar => pair_far_le_ax hβ hS hA hK₁ hKβ Λ hfar)
    (fun i hi => sum_J4_le_blockJ_div hβ hK₁ hKβ Λ h q hi)
  refine hmain.trans (mul_le_mul_of_nonneg_right (sum_pair_sub_le hβ h₀ h₁ hKβ Λ h) ?_)
  have hJ0 : 0 ≤ blockJ (nnCoupling β) (box (h + q)) :=
    blockJ_nonneg (nnCoupling_nonneg hβ) _
  have hX : 0 ≤ X β ρ := (X_pos hβ _).le
  have ha : 0 ≤ ax β ρ := ax_nonneg hβ ρ
  positivity

/-! ### Proposition 8.5 in the bulk -/

/-- **The main step of Proposition 8.5, at endpoints with an intact
neighbourhood.** Couplings `K₀ ≤ K₁` on `ℤ³`, at most the nearest-neighbour
couplings at `β`, on a finite region `Λ` that contains the cube `V = Λ_h`.
Let `T ⊆ V` be such that for every `z ∈ T` the cube of radius `m` about `z`
lies in `Λ` with `K₀` equal to the nearest-neighbour coupling on its bonds,
and the cube of radius `s` about `z` lies in `V`, where `2 s ≤ m + 1`. Put
`err = 324 C_s X_{m+1} / (m+1)³`, the bound of Lemma 8.4. Then

  `(X_s - |Λ_s| err) ∫ 1{z ∈ T} D_C(z, Y) dν`
  `    ≤ ∫ D_C(z, Y) B(z, Y) dν + X_{2h}² |T| |Λ_s| err`.

Here the row of the pair function of the interpolating graph over the cube
of radius `s` about `z` is at least `X_s - |Λ_s| err`, by Lemma 8.4 at the
lower couplings and monotonicity, and the increment `Δ(z, w)` on this cube
is at most `err`. -/
theorem cutInt_endpoint_le_of_intact {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {K₀ K₁ : Sym2 Site → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    (hKβ : ∀ e, K₁ e ≤ nnCoupling β e) {Λ T : Finset Site} {h m s : ℕ} (hU : box h ⊆ Λ)
    (hT : T ⊆ box h) (hs : 2 * s ≤ m + 1)
    (hball : ∀ z ∈ T, (box s).map (Equiv.addRight z).toEmbedding ⊆ box h)
    (hcube : ∀ z ∈ T, (box m).map (Equiv.addRight z).toEmbedding ⊆ Λ)
    (hint : ∀ z ∈ T, ∀ e ∈ edges ((box m).map (Equiv.addRight z).toEmbedding),
      K₀ e = nnCoupling β e) {err : ℝ}
    (herr : err = 324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3) :
    (X β s - ((box s).card : ℝ) * err) *
        cutInt K₀ K₁ Λ (box h) (fun σ _ _ _ z C _ =>
          if z ∈ T then lossRow (linePath K₀ K₁ σ) Λ (box h) C z else 0) ≤
      cutInt K₀ K₁ Λ (box h) (fun σ _ _ _ z C _ =>
          lossRow (linePath K₀ K₁ σ) Λ (box h) C z *
            survRow (linePath K₀ K₁ σ) Λ (box h) C z) +
        X β (2 * h) ^ 2 * ((T.card : ℝ) * (((box s).card : ℝ) * err)) := by
  have hK₁ : ∀ e, 0 ≤ K₁ e := fun e => (h₀ e).trans (h₁ e)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = X β (2 * h) := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact (X_pos hβ _).le
  have hrowM : ∀ w ∈ box h, ∑ b ∈ box h, pair K₁ Λ w b ≤ M := fun w hw => by
    rw [hM]
    exact sum_pair_le_X hβ hK₁ hKβ Λ h hw
  have hcol : ∀ z₀ ∈ box h, ∑ a ∈ box h, pair K₁ Λ a z₀ ≤ M := fun z₀ hz₀ => by
    have e : ∑ a ∈ box h, pair K₁ Λ a z₀ = ∑ a ∈ box h, pair K₁ Λ z₀ a :=
      Finset.sum_congr rfl fun a _ => pair_comm K₁ Λ a z₀
    rw [e]
    exact hrowM z₀ hz₀
  -- Lemma 8.4 at the sites of `T`, for the lower couplings
  have hloc : ∀ z ∈ T, ∀ y ∈ box s, G β z (y + z) ≤ pair K₀ Λ z (y + z) + err := by
    intro z hz y hy
    rw [herr]
    refine G_le_pair_of_intact hβ hS hA hD hCs h₀ hs (hcube z hz) (hint z hz) ?_
    rwa [add_sub_cancel_right]
  have hsum : ∀ z : Site, ∑ y ∈ box s, G β z (y + z) = X β s := fun z => by
    unfold X
    exact Finset.sum_congr rfl fun y _ => by
      have h1 := G_add_right β 0 y z
      rwa [zero_add] at h1
  -- the row of the interpolating graph over the small cube
  have hm : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ T, X β s - ((box s).card : ℝ) * err ≤
      ∑ w ∈ (box s).map (Equiv.addRight z).toEmbedding, pair (linePath K₀ K₁ σ) Λ z w := by
    intro σ hσ z hz
    have hK₀σ : ∀ e, K₀ e ≤ linePath K₀ K₁ σ e := fun e => by
      unfold linePath
      have h2 := mul_nonneg hσ.1 (sub_nonneg.mpr (h₁ e))
      linarith
    rw [Finset.sum_map]
    calc X β s - ((box s).card : ℝ) * err
        = ∑ y ∈ box s, (G β z (y + z) - err) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum z]
      _ ≤ ∑ y ∈ box s, pair (linePath K₀ K₁ σ) Λ z ((Equiv.addRight z).toEmbedding y) :=
          Finset.sum_le_sum fun y hy => by
            have h2 := hloc z hz y hy
            have h3 := pair_mono_coupling h₀ hK₀σ Λ z (y + z)
            show G β z (y + z) - err ≤ pair (linePath K₀ K₁ σ) Λ z (y + z)
            linarith
  -- the increment on the small cube
  have hrow : ∀ z₀ ∈ T, ∑ w ∈ (box s).map (Equiv.addRight z₀).toEmbedding,
      (∑ a ∈ box h, pair K₁ Λ a z₀) * (pair K₁ Λ z₀ w - pair K₀ Λ z₀ w) ≤
      ((box s).card : ℝ) * (M * err) := by
    intro z₀ hz₀
    rw [Finset.sum_map]
    calc ∑ y ∈ box s, (∑ a ∈ box h, pair K₁ Λ a z₀) *
          (pair K₁ Λ z₀ ((Equiv.addRight z₀).toEmbedding y) -
            pair K₀ Λ z₀ ((Equiv.addRight z₀).toEmbedding y))
        ≤ ∑ _y ∈ box s, M * err := Finset.sum_le_sum fun y hy => by
          refine mul_le_mul (hcol z₀ (hT hz₀)) ?_ ?_ hM0
          · have h2 := hloc z₀ hz₀ y hy
            have h3 := pair_le_G hβ hK₁ hKβ Λ z₀ (y + z₀)
            show pair K₁ Λ z₀ (y + z₀) - pair K₀ Λ z₀ (y + z₀) ≤ err
            linarith
          · exact sub_nonneg.mpr (pair_mono_coupling h₀ h₁ Λ z₀ _)
      _ = ((box s).card : ℝ) * (M * err) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlast : M * ∑ z₀ ∈ T, ∑ w ∈ (box s).map (Equiv.addRight z₀).toEmbedding,
      (∑ a ∈ box h, pair K₁ Λ a z₀) * (pair K₁ Λ z₀ w - pair K₀ Λ z₀ w) ≤
      M ^ 2 * ((T.card : ℝ) * (((box s).card : ℝ) * err)) := by
    calc M * ∑ z₀ ∈ T, ∑ w ∈ (box s).map (Equiv.addRight z₀).toEmbedding,
          (∑ a ∈ box h, pair K₁ Λ a z₀) * (pair K₁ Λ z₀ w - pair K₀ Λ z₀ w)
        ≤ M * ∑ _z₀ ∈ T, ((box s).card : ℝ) * (M * err) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) hM0
      _ = M ^ 2 * ((T.card : ℝ) * (((box s).card : ℝ) * err)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  exact (cutInt_endpoint_le h₀ h₁ hU hM0 hrowM hT
    (N := fun z => (box s).map (Equiv.addRight z).toEmbedding) hball hm).trans
    (add_le_add le_rfl hlast)

/-- **Proposition 8.5 in the bulk.** In the setting of
`cutInt_endpoint_le_of_intact`, let `S ⊆ V`, `M = X_{2h}`,
`lo = X_s - |Λ_s| err > 0` and `Ξ = X_ρ M² + a_ρ J(Y', Y', Y', Y') / |Λ_q|`
with `Y'` the indicator of the cube of radius `h + q`. Then

  `∫ 1{z ∈ S} D_C(z, Y) dν`
  `    ≤ (√(|V| M · 2 M² |V| Ξ) + M² |T| |Λ_s| err) / lo + M² |S \ T|`.

The endpoints of `S \ T` are discarded through the endpoint marginal
(`cutInt_loss_le_card`); at those of `T` the product of the lost and the
surviving row is small by Lemma 8.3 (`cutInt_loss_surv_sq_le_of_bulk`).
Every term on the right is a quantity of the free state at `β` or a number
of sites. -/
theorem cutInt_loss_le_of_intact {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {K₀ K₁ : Sym2 Site → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    (hKβ : ∀ e, K₁ e ≤ nnCoupling β e) {Λ S T : Finset Site} {h m s : ℕ} (hU : box h ⊆ Λ)
    (hSU : S ⊆ box h) (hT : T ⊆ box h) (hs : 2 * s ≤ m + 1)
    (hball : ∀ z ∈ T, (box s).map (Equiv.addRight z).toEmbedding ⊆ box h)
    (hcube : ∀ z ∈ T, (box m).map (Equiv.addRight z).toEmbedding ⊆ Λ)
    (hint : ∀ z ∈ T, ∀ e ∈ edges ((box m).map (Equiv.addRight z).toEmbedding),
      K₀ e = nnCoupling β e)
    (ρ q : ℕ) {M err lo Ξ : ℝ} (hM : M = X β (2 * h))
    (herr : err = 324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3)
    (hlo : lo = X β s - ((box s).card : ℝ) * err) (hlo0 : 0 < lo)
    (hΞ : Ξ = X β ρ * M ^ 2 +
      ax β ρ * (blockJ (nnCoupling β) (box (h + q)) / ((box q).card : ℝ))) :
    cutInt K₀ K₁ Λ (box h) (fun σ _ _ _ z C _ =>
        if z ∈ S then lossRow (linePath K₀ K₁ σ) Λ (box h) C z else 0) ≤
      (Real.sqrt (((box h).card : ℝ) * M * (2 * M ^ 2 * (((box h).card : ℝ) * Ξ))) +
          M ^ 2 * ((T.card : ℝ) * (((box s).card : ℝ) * err))) / lo +
        M ^ 2 * ((S \ T).card : ℝ) := by
  have hK₁ : ∀ e, 0 ≤ K₁ e := fun e => (h₀ e).trans (h₁ e)
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact (X_pos hβ _).le
  have hrowM : ∀ w ∈ box h, ∑ b ∈ box h, pair K₁ Λ w b ≤ M := fun w hw => by
    rw [hM]
    exact sum_pair_le_X hβ hK₁ hKβ Λ h hw
  have hsmall := cutInt_loss_surv_sq_le_of_bulk hβ hS hA h₀ h₁ hKβ hU ρ q
  rw [← hM, ← hΞ] at hsmall
  have hmainT := cutInt_endpoint_le_of_intact hβ hS hA hD hCs h₀ h₁ hKβ hU hT hs hball hcube
    hint herr
  rw [← hM, ← hlo] at hmainT
  have hnear := cutInt_loss_le_card h₀ h₁ hU hM0 hrowM (Finset.sdiff_subset.trans hSU)
    (S := S \ T)
  have hsplit := cutInt_loss_split_le h₀ h₁ Λ (box h) S T
  have hsq := (le_abs_self _).trans (Real.abs_le_sqrt hsmall)
  have hTle : cutInt K₀ K₁ Λ (box h) (fun σ _ _ _ z C _ =>
      if z ∈ T then lossRow (linePath K₀ K₁ σ) Λ (box h) C z else 0) ≤
      (Real.sqrt (((box h).card : ℝ) * M * (2 * M ^ 2 * (((box h).card : ℝ) * Ξ))) +
        M ^ 2 * ((T.card : ℝ) * (((box s).card : ℝ) * err))) / lo := by
    rw [le_div_iff₀ hlo0]
    linarith
  linarith

/-! ### Theorem 10.1 in the bulk, with the loss at the endpoint bounded -/

/-- **Theorem 10.1 in the bulk, with every term from the free state.** The
statement of `abs_penForm_sub_le_of_bulk` with the integral of the loss at
the endpoint replaced by the bound `Ω` of Proposition 8.5
(`cutInt_loss_le_of_intact`): for `T ⊆ V` a set of endpoints with intact
cubes of radius `m`, `2 s ≤ m + 1`, `err = 324 C_s X_{m+1} / (m+1)³` and
`lo = X_s - |Λ_s| err > 0`,

  `Ω = (√(|V| M · 2 M² |V| Ξ) + M² |T| |Λ_s| err) / lo + M² |S \ T|`,

and the difference of the penalized forms less the cut integral is at most

  `(W+1) t r W Ω + (W+1) (t r W · t r X_{ρ₂} W M + ε) |V| M`
  `+ (W+1) t r W · t r a_{ρ₂} W · J(Y, Y, Y, Y)`. -/
theorem abs_penForm_sub_le_of_intact {β : ℝ} (hβ : 0 ≤ β) (hS : SpatialComparison β)
    (hA : AxialRegular β) (hD : FieldCovarianceBound) {Cs : ℝ}
    (hCs : ∀ s t : ℕ, 1 ≤ s → s ≤ t → X β t * (s : ℝ) ^ 2 ≤ Cs * X β s * (t : ℝ) ^ 2)
    {K₀ K₁ : Sym2 Site → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    (hKβ : ∀ e, K₁ e ≤ nnCoupling β e) {Λ S T : Finset Site} {h m s : ℕ} (hU : box h ⊆ Λ)
    (hSU : S ⊆ box h)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ box h ∧ v ∈ box h)
    (hT : T ⊆ box h) (hs : 2 * s ≤ m + 1)
    (hball : ∀ z ∈ T, (box s).map (Equiv.addRight z).toEmbedding ⊆ box h)
    (hcube : ∀ z ∈ T, (box m).map (Equiv.addRight z).toEmbedding ⊆ Λ)
    (hint : ∀ z ∈ T, ∀ e ∈ edges ((box m).map (Equiv.addRight z).toEmbedding),
      K₀ e = nnCoupling β e)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {f : Site → ℝ} (hf : ∀ a ∈ box h, |f a| ≤ 1)
    (ρ₁ ρ₂ q : ℕ) (hζ₁ : t * r * X β ρ₁ ≤ 1 / 2) {M p Wm Ξ ε err lo Ω : ℝ}
    (hM : M = X β (2 * h))
    (hp : p = 2 * M * (1 + t * r * ((box h).card : ℝ) * ax β ρ₁))
    (hWm : Wm = 1 + t * r * p)
    (hΞ : Ξ = X β ρ₂ * M ^ 2 +
      ax β ρ₂ * (blockJ (nnCoupling β) (box (h + q)) / ((box q).card : ℝ)))
    (hε : ε = t * r * Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t)))
    (herr : err = 324 * Cs * X β (m + 1) / ((m + 1 : ℕ) : ℝ) ^ 3)
    (hlo : lo = X β s - ((box s).card : ℝ) * err) (hlo0 : 0 < lo)
    (hΩ : Ω = (Real.sqrt (((box h).card : ℝ) * M * (2 * M ^ 2 * (((box h).card : ℝ) * Ξ))) +
        M ^ 2 * ((T.card : ℝ) * (((box s).card : ℝ) * err))) / lo +
      M ^ 2 * ((S \ T).card : ℝ)) :
    |penForm K₁ Λ (box h) S (t * r) f - penForm K₀ Λ (box h) S (t * r) f -
        cutInt K₀ K₁ Λ (box h) (fun _ _ _ a z C C' =>
          f a * f z * (shellExp (t * r) S C * shellExp (t * r) S C'))| ≤
      (Wm + 1) * (t * r * Wm) * Ω +
        (Wm + 1) * (t * r * Wm * (t * r * (X β ρ₂ * Wm * M)) + ε) *
          (((box h).card : ℝ) * M) +
        (Wm + 1) * (t * r * Wm * (t * r * (ax β ρ₂ * Wm))) *
          blockJ (nnCoupling β) (box h) := by
  have hmain := abs_penForm_sub_le_of_bulk hβ hS hA h₀ h₁ hKβ hU hSU hcut hr ht hf ρ₁ ρ₂ q
    hζ₁ hM hp hWm hΞ hε
  have hloss := cutInt_loss_le_of_intact hβ hS hA hD hCs h₀ h₁ hKβ hU hSU hT hs hball hcube
    hint ρ₂ q hM herr hlo hlo0 hΞ
  rw [← hΩ] at hloss
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact (X_pos hβ _).le
  have hφ₁ : 0 ≤ ax β ρ₁ := ax_nonneg hβ ρ₁
  have hWm0 : 0 ≤ Wm := by
    rw [hWm, hp]
    positivity
  have hc : 0 ≤ (Wm + 1) * (t * r * Wm) := by positivity
  exact hmain.trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hloss hc) le_rfl) le_rfl)

end HigherVoa.Ising
