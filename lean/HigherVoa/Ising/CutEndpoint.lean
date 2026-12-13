module

public import HigherVoa.Ising.CutMeasure

/-!
# The loss of a row at the endpoint of the second component

Lemma 8.3 and Proposition 8.5 give explicit inequalities on finite regions.
`LossBulk.lean` bounds the terms using the free state. `Variance.lean` derives
the asymptotic comparison assuming tightness and small block sums.

Notation: `lossRow K Λ U C w` is `D_C(w, Y)` and `survRow K Λ U C w` is
`B(w, Y)`, so `ℓ_C = lossRow / X` and `p_C = survRow / X`; `cutInt` is the
integral against `ν` before the factor `(N X)⁻¹`.

## Main statements

* `Ising.cutInt_loss_surv_sq_le`: Lemma 8.3. With `M` a bound for the rows
  of the full pair function over the box,
  `(∫ D_C(z,Y) B(z,Y) dν)² ≤ (∫ 1 dν) · 2 M² ∑ G₁(z,w) J₁(a,z,w,b)`.
* `Ising.cutInt_endpoint_le`: Proposition 8.5. For endpoints `z` in a set
  `S` with neighbourhoods `N z` on which the rows of the interpolating pair
  function have mass at least `m`,
  `m ∫ 1_{z ∈ S} D_C(z,Y) dν ≤ ∫ D_C(z,Y) B(z,Y) dν
     + M ∑_{z ∈ S} G₁(z,Y) ∑_{w ∈ N z} Δ(z,w)`.
  The loss is taken at the endpoint `z` itself, through (diag).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### The lost rows met by the second component -/

/-- The sum of the lost rows `D_C(w, Y)` over the sites `w` of the box in
the second component `C'`. Divided by `X²` it is the variable `Z` in the
proof of Lemma 8.3. -/
def visitLoss (K : Sym2 V → ℝ) (Λ U C C' : Finset V) : ℝ :=
  ∑ w ∈ U, (if w ∈ C' then 1 else 0) * lossRow K Λ U C w

/-- One visit: the mean of `visitLoss` over the second endpoint and the
second component is the mean of `D_C(z, Y) B(z, Y)`. -/
theorem cutDensity_visitLoss (K dK : Sym2 V → ℝ) (Λ U : Finset V) :
    cutDensity K dK Λ U (fun _ _ _ _ C C' => visitLoss K Λ U C C') =
      cutDensity K dK Λ U (fun _ _ _ z C _ => lossRow K Λ U C z * survRow K Λ U C z) := by
  refine cutDensity_congr_inner K dK Λ U fun u v a C => ?_
  have hL : ∀ z, markMean K (Λ \ C) (fun H' => visitLoss K Λ U C (cluster H' v)) v z =
      ∑ w ∈ U, pair K (Λ \ C) v w * pair K (Λ \ C) w z * lossRow K Λ U C w := by
    intro z
    simp only [visitLoss, markMean_sum, markMean_mul_const, markMean_visit]
  have hR : ∀ z, markMean K (Λ \ C) (fun _ => lossRow K Λ U C z * survRow K Λ U C z) v z =
      lossRow K Λ U C z * survRow K Λ U C z * pair K (Λ \ C) v z :=
    fun z => markMean_const K _ _ v z
  calc ∑ z ∈ U, markMean K (Λ \ C) (fun H' => visitLoss K Λ U C (cluster H' v)) v z
      = ∑ z ∈ U, ∑ w ∈ U, pair K (Λ \ C) v w * pair K (Λ \ C) w z * lossRow K Λ U C w :=
        Finset.sum_congr rfl fun z _ => hL z
    _ = ∑ w ∈ U, ∑ z ∈ U, pair K (Λ \ C) v w * pair K (Λ \ C) w z * lossRow K Λ U C w :=
        Finset.sum_comm
    _ = ∑ w ∈ U, lossRow K Λ U C w * survRow K Λ U C w * pair K (Λ \ C) v w :=
        Finset.sum_congr rfl fun w _ => by
          rw [survRow, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ z ∈ U, markMean K (Λ \ C) (fun _ => lossRow K Λ U C z * survRow K Λ U C z) v z :=
        Finset.sum_congr rfl fun z _ => (hR z).symm

/-- A product of three bounded factors. -/
theorem mul_bound_aux {b g p l M x : ℝ} (hb0 : 0 ≤ b) (hbg : b ≤ g) (hp0 : 0 ≤ p) (hpM : p ≤ M)
    (hl0 : 0 ≤ l) (hlM : l ≤ M) (hx : 0 ≤ x) : b * p * l * x ≤ M ^ 2 * (g * x) := by
  have hM0 : 0 ≤ M := hl0.trans hlM
  have hg0 : 0 ≤ g := hb0.trans hbg
  have h := mul_le_mul (mul_le_mul hbg hpM hp0 hg0) hlM hl0 (mul_nonneg hg0 hM0)
  calc b * p * l * x ≤ g * M * M * x := mul_le_mul_of_nonneg_right h hx
    _ = M ^ 2 * (g * x) := by ring

omit [DecidableEq V] in
/-- The second moment in the proof of Lemma 8.3, as an inequality between
finite sums: `t` is bounded by the two orders of two visits, `B ≤ G`, and
the rows of `B` and the weights `ℓ` are at most `M`. -/
theorem visit_sq_sum_le {U : Finset V} {B G : V → V → ℝ} {ℓ : V → ℝ} {t : V → V → V → ℝ}
    {M : ℝ} {v : V} (hB0 : ∀ x y, 0 ≤ B x y) (hBG : ∀ x y, B x y ≤ G x y)
    (hGs : ∀ x y, G x y = G y x) (hℓ0 : ∀ w, 0 ≤ ℓ w) (hℓM : ∀ w ∈ U, ℓ w ≤ M)
    (hp : ∀ y ∈ U, ∑ z ∈ U, B z y ≤ M)
    (ht : ∀ z w y, t z w y ≤ B w y * (B v w * B z y + B v y * B z w)) :
    ∑ z ∈ U, ∑ w ∈ U, ∑ y ∈ U, t z w y * (ℓ w * ℓ y) ≤
      ∑ z ∈ U, (∑ y ∈ U, 2 * M ^ 2 * G z y * ℓ y) * B v z := by
  calc ∑ z ∈ U, ∑ w ∈ U, ∑ y ∈ U, t z w y * (ℓ w * ℓ y)
      ≤ ∑ z ∈ U, ∑ w ∈ U, ∑ y ∈ U,
          B w y * (B v w * B z y + B v y * B z w) * (ℓ w * ℓ y) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (ht z w y) (mul_nonneg (hℓ0 w) (hℓ0 y))
    _ = ∑ w ∈ U, ∑ y ∈ U, ∑ z ∈ U,
          B w y * (B v w * B z y + B v y * B z w) * (ℓ w * ℓ y) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ ≤ ∑ w ∈ U, ∑ y ∈ U,
          (M ^ 2 * (B v w * G w y * ℓ y) + M ^ 2 * (B v y * G y w * ℓ w)) := by
        refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun y hy => ?_
        have e1 : ∑ z ∈ U, B w y * B z y * ℓ w * (B v w * ℓ y) =
            B w y * (∑ z ∈ U, B z y) * ℓ w * (B v w * ℓ y) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        have e2 : ∑ z ∈ U, B w y * B z w * ℓ y * (B v y * ℓ w) =
            B w y * (∑ z ∈ U, B z w) * ℓ y * (B v y * ℓ w) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
        have e : ∑ z ∈ U, B w y * (B v w * B z y + B v y * B z w) * (ℓ w * ℓ y) =
            B w y * (∑ z ∈ U, B z y) * ℓ w * (B v w * ℓ y) +
              B w y * (∑ z ∈ U, B z w) * ℓ y * (B v y * ℓ w) := by
          rw [← e1, ← e2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [e]
        refine add_le_add ?_ ?_
        · exact (mul_bound_aux (hB0 w y) (hBG w y) (Finset.sum_nonneg fun z _ => hB0 z y)
            (hp y hy) (hℓ0 w) (hℓM w hw) (mul_nonneg (hB0 v w) (hℓ0 y))).trans
            (le_of_eq (by ring))
        · exact (mul_bound_aux (hB0 w y) (hBG w y) (Finset.sum_nonneg fun z _ => hB0 z w)
            (hp w hw) (hℓ0 y) (hℓM y hy) (mul_nonneg (hB0 v y) (hℓ0 w))).trans
            (le_of_eq (by rw [hGs y w]; ring))
    _ = ∑ z ∈ U, (∑ y ∈ U, 2 * M ^ 2 * G z y * ℓ y) * B v z := by
        have hA : ∑ w ∈ U, ∑ y ∈ U,
            (M ^ 2 * (B v w * G w y * ℓ y) + M ^ 2 * (B v y * G y w * ℓ w)) =
            ∑ w ∈ U, ∑ y ∈ U, M ^ 2 * (B v w * G w y * ℓ y) +
              ∑ w ∈ U, ∑ y ∈ U, M ^ 2 * (B v y * G y w * ℓ w) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib
        have hB : ∑ w ∈ U, ∑ y ∈ U, M ^ 2 * (B v y * G y w * ℓ w) =
            ∑ w ∈ U, ∑ y ∈ U, M ^ 2 * (B v w * G w y * ℓ y) := Finset.sum_comm
        rw [hA, hB, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring

/-- Two visits: the second moment of `visitLoss` is bounded by the mean of
the lost rows weighted by the kernel `2 M² G₁(z, y)`. -/
theorem cutDensity_visitLoss_sq_le {K K₁ dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKK₁ : ∀ e, K e ≤ K₁ e) (hdK : ∀ e, 0 ≤ dK e) (Λ U : Finset V) {M : ℝ}
    (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) :
    cutDensity K dK Λ U (fun _ _ _ _ C C' => visitLoss K Λ U C C' ^ 2) ≤
      cutDensity K dK Λ U (fun _ _ _ z C _ =>
        ∑ y ∈ U, 2 * M ^ 2 * pair K₁ Λ z y * lossRow K Λ U C y) := by
  refine cutDensity_le_inner hK hdK Λ U fun u v a C => ?_
  have hBG : ∀ x y, pair K (Λ \ C) x y ≤ pair K₁ Λ x y := fun x y =>
    (pair_outside_le hK Λ C x y).trans (pair_mono_coupling hK hKK₁ Λ x y)
  have hsq : ∀ z, markMean K (Λ \ C) (fun H' => visitLoss K Λ U C (cluster H' v) ^ 2) v z =
      ∑ w ∈ U, ∑ y ∈ U, markMean K (Λ \ C) (fun H' => (if w ∈ cluster H' v then 1 else 0) *
        (if y ∈ cluster H' v then 1 else 0)) v z * (lossRow K Λ U C w * lossRow K Λ U C y) := by
    intro z
    have hfun : (fun H' => visitLoss K Λ U C (cluster H' v) ^ 2) = fun H' => ∑ w ∈ U, ∑ y ∈ U,
        ((if w ∈ cluster H' v then 1 else 0) * (if y ∈ cluster H' v then 1 else 0)) *
          (lossRow K Λ U C w * lossRow K Λ U C y) := by
      funext H'
      rw [visitLoss, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hfun, markMean_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [markMean_sum]
    exact Finset.sum_congr rfl fun y _ => markMean_mul_const K _ _ _ v z
  have hrhs : ∀ z, markMean K (Λ \ C)
      (fun _ => ∑ y ∈ U, 2 * M ^ 2 * pair K₁ Λ z y * lossRow K Λ U C y) v z =
      (∑ y ∈ U, 2 * M ^ 2 * pair K₁ Λ z y * lossRow K Λ U C y) * pair K (Λ \ C) v z :=
    fun z => markMean_const K _ _ v z
  calc ∑ z ∈ U, markMean K (Λ \ C) (fun H' => visitLoss K Λ U C (cluster H' v) ^ 2) v z
      = ∑ z ∈ U, ∑ w ∈ U, ∑ y ∈ U,
          markMean K (Λ \ C) (fun H' => (if w ∈ cluster H' v then 1 else 0) *
            (if y ∈ cluster H' v then 1 else 0)) v z *
            (lossRow K Λ U C w * lossRow K Λ U C y) :=
        Finset.sum_congr rfl fun z _ => hsq z
    _ ≤ ∑ z ∈ U, (∑ y ∈ U, 2 * M ^ 2 * pair K₁ Λ z y * lossRow K Λ U C y) *
          pair K (Λ \ C) v z :=
        visit_sq_sum_le (B := pair K (Λ \ C)) (G := pair K₁ Λ) (ℓ := lossRow K Λ U C)
          (t := fun z w y => markMean K (Λ \ C) (fun H' => (if w ∈ cluster H' v then 1 else 0) *
            (if y ∈ cluster H' v then 1 else 0)) v z)
          (fun x y => pair_nonneg hK (Λ \ C) x y) hBG (fun x y => pair_comm K₁ Λ x y)
          (fun w => lossRow_nonneg hK Λ U C w)
          (fun w hw => (lossRow_le hK Λ U C w).trans
            ((Finset.sum_le_sum fun b _ => pair_mono_coupling hK hKK₁ Λ w b).trans (hM w hw)))
          (fun y hy => (Finset.sum_le_sum fun z _ =>
            (pair_comm K (Λ \ C) z y).le.trans (hBG y z)).trans (hM y hy))
          (fun z w y => markMean_twoVisit_le hK (Λ \ C) v z w y)
    _ = ∑ z ∈ U, markMean K (Λ \ C)
          (fun _ => ∑ y ∈ U, 2 * M ^ 2 * pair K₁ Λ z y * lossRow K Λ U C y) v z :=
        Finset.sum_congr rfl fun z _ => (hrhs z).symm

/-! ### Lemma 8.3 -/

/-- **Lemma 8.3 on a finite region.** With `M` a bound for the rows of the
pair function of the full graph over the box,
`(∫ D_C(z,Y) B(z,Y) dν)² ≤ (∫ 1 dν) · ∑ 2 M² G₁(z,w) J₁(a,z,w,b)`,
the sums over the box. After division by `(N X · X²)²` this is
`(∫ ℓ_C(z) p_C(z) dν)² ≤ C ξ` of the manuscript. -/
theorem cutInt_loss_surv_sq_le {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U : Finset V} (hU : U ⊆ Λ) {M : ℝ}
    (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) :
    cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ U C z *
        survRow (linePath K₀ K₁ s) Λ U C z) ^ 2 ≤
      (∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z)) *
        ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, 2 * M ^ 2 * pair K₁ Λ z w * J4 K₁ Λ a z w b := by
  have hK₁ : ∀ e, 0 ≤ K₁ e := fun e => (h₀ e).trans (h₁ e)
  have hvis : cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ U C z *
      survRow (linePath K₀ K₁ s) Λ U C z) =
      cutInt K₀ K₁ Λ U (fun s _ _ _ _ C C' => visitLoss (linePath K₀ K₁ s) Λ U C C') := by
    unfold cutInt
    simp only [cutDensity_visitLoss]
  have hZ : CutCont fun s (_ _ _ _ : V) C C' => visitLoss (linePath K₀ K₁ s) Λ U C C' :=
    fun _ _ _ _ C C' => by
      unfold visitLoss
      exact continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_lossRow (continuous_linePath K₀ K₁) Λ U C w)
  have hZ2 : CutCont fun s (_ _ _ _ : V) C C' => visitLoss (linePath K₀ K₁ s) Λ U C C' ^ 2 :=
    fun u v a z C C' => (hZ u v a z C C').pow 2
  have hW : CutCont fun s (_ _ _ : V) z C (_ : Finset V) =>
      ∑ y ∈ U, 2 * M ^ 2 * pair K₁ Λ z y * lossRow (linePath K₀ K₁ s) Λ U C y :=
    fun _ _ _ z C _ => continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_lossRow (continuous_linePath K₀ K₁) Λ U C y)
  have hcs := cutInt_sq_le h₀ h₁ Λ U hZ
  have hsecond : cutInt K₀ K₁ Λ U
      (fun s _ _ _ _ C C' => visitLoss (linePath K₀ K₁ s) Λ U C C' ^ 2) ≤
      cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
        ∑ y ∈ U, 2 * M ^ 2 * pair K₁ Λ z y * lossRow (linePath K₀ K₁ s) Λ U C y) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((hZ2.continuous_density K₀ K₁ Λ U).intervalIntegrable 0 1)
      ((hW.continuous_density K₀ K₁ Λ U).intervalIntegrable 0 1) fun s hs =>
        cutDensity_visitLoss_sq_le (fun e => linePath_nonneg h₀ h₁ hs.1 e)
          (fun e => linePath_le h₁ hs.2 e) (fun e => sub_nonneg.mpr (h₁ e)) Λ U hM
  have hoff := cutInt_off h₀ h₁ hU (r := fun z y => 2 * M ^ 2 * pair K₁ Λ z y)
    (fun z y => mul_nonneg (mul_nonneg zero_le_two (sq_nonneg M)) (pair_nonneg hK₁ Λ z y))
  rw [hvis]
  calc cutInt K₀ K₁ Λ U (fun s _ _ _ _ C C' => visitLoss (linePath K₀ K₁ s) Λ U C C') ^ 2
      ≤ cutInt K₀ K₁ Λ U (fun _ _ _ _ _ _ _ => 1) * cutInt K₀ K₁ Λ U
          (fun s _ _ _ _ C C' => visitLoss (linePath K₀ K₁ s) Λ U C C' ^ 2) := hcs
    _ ≤ cutInt K₀ K₁ Λ U (fun _ _ _ _ _ _ _ => 1) *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, 2 * M ^ 2 * pair K₁ Λ z w * J4 K₁ Λ a z w b :=
        mul_le_mul_of_nonneg_left (hsecond.trans hoff)
          (cutInt_nonneg h₀ h₁ Λ U fun _ _ _ _ _ _ _ _ => zero_le_one)
    _ = _ := by rw [cutInt_one K₀ K₁ hU]

/-! ### Proposition 8.5 -/

/-- Proposition 8.5 at fixed couplings: the loss at the endpoint `z ∈ S`
is split over a neighbourhood `N z` of `z` into the surviving part, which
is bounded by the product `D_C(z,Y) B(z,Y)`, and the lost part, which is
bounded through (diag). -/
theorem cutDensity_endpoint_le {K dK : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (hdK : ∀ e, 0 ≤ dK e)
    {Λ U : Finset V} (hU : U ⊆ Λ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ U, ∑ b ∈ U, pair K Λ w b ≤ M) {S : Finset V} (hS : S ⊆ U) {N : V → Finset V}
    (hN : ∀ z ∈ S, N z ⊆ U) {m : ℝ} (hm : ∀ z ∈ S, m ≤ ∑ w ∈ N z, pair K Λ z w) :
    m * cutDensity K dK Λ U (fun _ _ _ z C _ => if z ∈ S then lossRow K Λ U C z else 0) ≤
      cutDensity K dK Λ U (fun _ _ _ z C _ => lossRow K Λ U C z * survRow K Λ U C z) +
        M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
          (∑ a ∈ U, pair K Λ a z₀) * ∑ e ∈ edges Λ, dK e * pairResp K Λ e z₀ w := by
  have hpt : ∀ (z : V) (C : Finset V), m * (if z ∈ S then lossRow K Λ U C z else 0) ≤
      lossRow K Λ U C z * survRow K Λ U C z + M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
        (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0) := by
    intro z C
    by_cases hz : z ∈ S
    · have hsum : ∑ z₀ ∈ S, ∑ w ∈ N z₀,
          (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0) =
          ∑ w ∈ N z, (pair K Λ z w - pair K (Λ \ C) z w) := by
        rw [Finset.sum_eq_single_of_mem z hz fun z₀ _ hne =>
          Finset.sum_eq_zero fun w _ => ite_eq_right (Ne.symm hne)]
        exact Finset.sum_congr rfl fun w _ => ite_eq_left rfl
      rw [ite_eq_left hz, hsum]
      have hℓ0 := lossRow_nonneg hK Λ U C z
      have hℓM : lossRow K Λ U C z ≤ M := (lossRow_le hK Λ U C z).trans (hM z (hS hz))
      have hBs : ∑ w ∈ N z, pair K (Λ \ C) z w ≤ survRow K Λ U C z :=
        Finset.sum_le_sum_of_subset_of_nonneg (hN z hz) fun b _ _ => pair_nonneg hK _ z b
      have hD0 : 0 ≤ ∑ w ∈ N z, (pair K Λ z w - pair K (Λ \ C) z w) :=
        Finset.sum_nonneg fun w _ => sub_nonneg.mpr (pair_outside_le hK Λ C z w)
      have hsplit : ∑ w ∈ N z, pair K Λ z w = ∑ w ∈ N z, pair K (Λ \ C) z w +
          ∑ w ∈ N z, (pair K Λ z w - pair K (Λ \ C) z w) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => by ring
      have h1 := mul_le_mul_of_nonneg_right (hm z hz) hℓ0
      have h2 := mul_le_mul_of_nonneg_right hBs hℓ0
      have h3 := mul_le_mul_of_nonneg_right hℓM hD0
      rw [hsplit] at h1
      nlinarith [h1, h2, h3]
    · have hsum : ∑ z₀ ∈ S, ∑ w ∈ N z₀,
          (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0) = 0 :=
        Finset.sum_eq_zero fun z₀ hz₀ => Finset.sum_eq_zero fun w _ =>
          ite_eq_right fun (h : z = z₀) => hz (h.symm ▸ hz₀)
      rw [ite_eq_right hz, mul_zero, hsum, mul_zero, add_zero]
      exact mul_nonneg (lossRow_nonneg hK Λ U C z) (survRow_nonneg hK Λ U C z)
  have h1 : m * cutDensity K dK Λ U
      (fun _ _ _ z C _ => if z ∈ S then lossRow K Λ U C z else 0) =
      cutDensity K dK Λ U
        (fun _ _ _ z C _ => m * (if z ∈ S then lossRow K Λ U C z else 0)) :=
    (cutDensity_const_mul K dK Λ U m _).symm
  have h2 : cutDensity K dK Λ U
      (fun _ _ _ z C _ => m * (if z ∈ S then lossRow K Λ U C z else 0)) ≤
      cutDensity K dK Λ U (fun _ _ _ z C _ => lossRow K Λ U C z * survRow K Λ U C z +
        M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
          (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0)) :=
    cutDensity_mono hK hdK Λ U fun _ _ _ z C _ => hpt z C
  have h3 : cutDensity K dK Λ U (fun _ _ _ z C _ => lossRow K Λ U C z * survRow K Λ U C z +
      M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
        (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0)) =
      cutDensity K dK Λ U (fun _ _ _ z C _ => lossRow K Λ U C z * survRow K Λ U C z) +
        M * ∑ z₀ ∈ S, ∑ w ∈ N z₀, cutDensity K dK Λ U
          (fun _ _ _ z C _ => if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0) := by
    rw [cutDensity_add K dK Λ U (fun _ _ _ z C _ => lossRow K Λ U C z * survRow K Λ U C z)
        (fun _ _ _ z C _ => M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
          (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0)),
      cutDensity_const_mul K dK Λ U M (fun _ _ _ z C _ => ∑ z₀ ∈ S, ∑ w ∈ N z₀,
        (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0)),
      cutDensity_sum K dK Λ U S (fun z₀ _ _ _ z C _ => ∑ w ∈ N z₀,
        (if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0))]
    congr 2
    exact Finset.sum_congr rfl fun z₀ _ => cutDensity_sum K dK Λ U (N z₀)
      (fun w _ _ _ z C _ => if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0)
  have h4 : ∑ z₀ ∈ S, ∑ w ∈ N z₀, cutDensity K dK Λ U
      (fun _ _ _ z C _ => if z = z₀ then pair K Λ z₀ w - pair K (Λ \ C) z₀ w else 0) ≤
      ∑ z₀ ∈ S, ∑ w ∈ N z₀,
        (∑ a ∈ U, pair K Λ a z₀) * ∑ e ∈ edges Λ, dK e * pairResp K Λ e z₀ w :=
    Finset.sum_le_sum fun z₀ hz₀ => Finset.sum_le_sum fun w hw =>
      cutDensity_diag hK hdK hU (hS hz₀) (hU (hN z₀ hz₀ hw))
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 hM0)

/-- **Proposition 8.5 on a finite region.** Let `S` be a set of endpoints in
the box and `N z ⊆ U` a neighbourhood of each `z ∈ S` on which the row of
the pair function has mass at least `m` at every point of the path. Then
`m ∫ 1_{z ∈ S} D_C(z,Y) dν ≤ ∫ D_C(z,Y) B(z,Y) dν
   + M ∑_{z ∈ S} G₁(z,Y) ∑_{w ∈ N z} Δ(z,w)`,
with `M` a bound for the rows of the full pair function. The second term
is the loss at the endpoint itself, by (diag). -/
theorem cutInt_endpoint_le {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e) (h₁ : ∀ e, K₀ e ≤ K₁ e)
    {Λ U : Finset V} (hU : U ⊆ Λ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) {S : Finset V} (hS : S ⊆ U) {N : V → Finset V}
    (hN : ∀ z ∈ S, N z ⊆ U) {m : ℝ}
    (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ S, m ≤ ∑ w ∈ N z, pair (linePath K₀ K₁ s) Λ z w) :
    m * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
        if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) ≤
      cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ U C z *
          survRow (linePath K₀ K₁ s) Λ U C z) +
        M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
          (∑ a ∈ U, pair K₁ Λ a z₀) * (pair K₁ Λ z₀ w - pair K₀ Λ z₀ w) := by
  have hF₁ : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ z C _ => if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) :=
    continuous_cutDensity (continuous_linePath K₀ K₁) _ Λ U fun _ _ _ z C _ =>
      continuous_if_const _ (fun _ => continuous_lossRow (continuous_linePath K₀ K₁) Λ U C z)
        fun _ => continuous_const
  have hL : Continuous fun s => m * cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ z C _ => if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) :=
    continuous_const.mul hF₁
  have hF₂ : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ U C z *
        survRow (linePath K₀ K₁ s) Λ U C z) :=
    continuous_cutDensity (continuous_linePath K₀ K₁) _ Λ U fun _ _ _ z C _ =>
      (continuous_lossRow (continuous_linePath K₀ K₁) Λ U C z).mul
        (continuous_survRow (continuous_linePath K₀ K₁) Λ U C z)
  have hd : ∀ s : ℝ, HasDerivAt
      (fun s => M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
        (∑ a ∈ U, pair K₁ Λ a z₀) * pair (linePath K₀ K₁ s) Λ z₀ w)
      (M * ∑ z₀ ∈ S, ∑ w ∈ N z₀, (∑ a ∈ U, pair K₁ Λ a z₀) *
        ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e z₀ w) s := fun s =>
    (HasDerivAt.fun_sum fun z₀ _ => HasDerivAt.fun_sum fun w _ =>
      (hasDerivAt_pair Λ (fun e _ => hasDerivAt_linePath K₀ K₁ e s) z₀ w).const_mul
        (∑ a ∈ U, pair K₁ Λ a z₀)).const_mul M
  have hΨ : Continuous fun s => M * ∑ z₀ ∈ S, ∑ w ∈ N z₀, (∑ a ∈ U, pair K₁ Λ a z₀) *
      ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e z₀ w :=
    continuous_const.mul (continuous_finsetSum _ fun z₀ _ => continuous_finsetSum _ fun w _ =>
      continuous_const.mul (continuous_finsetSum _ fun e _ =>
        continuous_const.mul (continuous_pairResp (continuous_linePath K₀ K₁) Λ e z₀ w)))
  have hR : Continuous fun s => cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
      (fun _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ U C z *
        survRow (linePath K₀ K₁ s) Λ U C z) +
      M * ∑ z₀ ∈ S, ∑ w ∈ N z₀, (∑ a ∈ U, pair K₁ Λ a z₀) *
        ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e z₀ w := hF₂.add hΨ
  have hint := integral_deriv_unit hd hΨ
  simp only [linePath_one, linePath_zero] at hint
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      m * cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
        (fun _ _ _ z C _ => if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) ≤
      cutDensity (linePath K₀ K₁ s) (fun e => K₁ e - K₀ e) Λ U
        (fun _ _ _ z C _ => lossRow (linePath K₀ K₁ s) Λ U C z *
          survRow (linePath K₀ K₁ s) Λ U C z) +
      M * ∑ z₀ ∈ S, ∑ w ∈ N z₀, (∑ a ∈ U, pair K₁ Λ a z₀) *
        ∑ e ∈ edges Λ, (K₁ e - K₀ e) * pairResp (linePath K₀ K₁ s) Λ e z₀ w := by
    intro s hs
    have hKs : ∀ e, 0 ≤ linePath K₀ K₁ s e := fun e => linePath_nonneg h₀ h₁ hs.1 e
    have hKs1 : ∀ e, linePath K₀ K₁ s e ≤ K₁ e := fun e => linePath_le h₁ hs.2 e
    have hdK : ∀ e, 0 ≤ K₁ e - K₀ e := fun e => sub_nonneg.mpr (h₁ e)
    have hMs : ∀ w ∈ U, ∑ b ∈ U, pair (linePath K₀ K₁ s) Λ w b ≤ M := fun w hw =>
      (Finset.sum_le_sum fun b _ => pair_mono_coupling hKs hKs1 Λ w b).trans (hM w hw)
    refine (cutDensity_endpoint_le hKs hdK hU hM0 hMs hS hN (hm s hs)).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hM0)
    refine Finset.sum_le_sum fun z₀ _ => Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_right ?_ ?_
    · exact Finset.sum_le_sum fun a _ => pair_mono_coupling hKs hKs1 Λ a z₀
    · exact Finset.sum_nonneg fun e _ => mul_nonneg (hdK e) (pairResp_nonneg hKs Λ e z₀ w)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hL.intervalIntegrable 0 1) (hR.intervalIntegrable 0 1) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hF₂.intervalIntegrable 0 1) (hΨ.intervalIntegrable 0 1),
    hint] at hmono
  have hfin : (M * ∑ z₀ ∈ S, ∑ w ∈ N z₀, (∑ a ∈ U, pair K₁ Λ a z₀) * pair K₁ Λ z₀ w) -
      (M * ∑ z₀ ∈ S, ∑ w ∈ N z₀, (∑ a ∈ U, pair K₁ Λ a z₀) * pair K₀ Λ z₀ w) =
      M * ∑ z₀ ∈ S, ∑ w ∈ N z₀,
        (∑ a ∈ U, pair K₁ Λ a z₀) * (pair K₁ Λ z₀ w - pair K₀ Λ z₀ w) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z₀ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hfin] at hmono
  exact hmono

end HigherVoa.Ising
