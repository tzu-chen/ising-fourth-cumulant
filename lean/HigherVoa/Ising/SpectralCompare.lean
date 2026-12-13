module

public import HigherVoa.Ising.BoxAverage
public import HigherVoa.Ising.Inputs
public import HigherVoa.Ising.Local
public import HigherVoa.Ising.PoissonMoment

/-!
# The Fourier transform of the pair function below the critical coupling

This is the bound (compare) in the proof of Lemma 6.1 of the manuscript, in
the form `∏ᵢ s(pᵢ) · Ĝ(p) ≤ ∏ᵢ (s(pᵢ) + s(θᵢ)) · Ĝ(θ)` with `s = sin² (·/2)`,
for all frequencies `p` and `θ`.

The coupling `β` is one at which the pair function from the origin is
summable. Its transform `Ĝ θ = ∑_x G(0, x) cos (θ · x)` is then defined, and
it is nonnegative because the pair form is.

The comparison in the first coordinate uses the published input
`TransferMoments` (arXiv:1912.07973, Proposition 5.3, (5.16)-(5.17)): for a
finitely supported transverse test `b`, the sums
`∑_{x, y} b_x b_y G(0, (n, x - y))` are the moments of a finite measure on
`[0, 1]`. The text quotes the consequence (5.18), that the transform is in
each coordinate a positive mixture of Poisson kernels. Here that step is
derived: `moment_compare` compares the cosine series of the moments at two
frequencies, which makes a difference of two partial transforms a kernel
with a nonnegative form on the transverse lattice, and
`cosTr_le_of_kerForm_le` turns this into the comparison of the transforms.
The other two coordinates follow from the symmetry of the lattice.

## Main definitions

* `Ising.gK β`: the pair function from the origin, as a kernel.
* `Ising.siteSplit`: a site from its transverse coordinates and its first.
* `Ising.transKer β s`: the partial cosine transform in the first coordinate.
* `Ising.lagForm β S b n`: the pair form of a transverse test at the lag `n`.

## Main statements

* `summable_gK_of_chi_lt_top`: a finite susceptibility is the summability.
* `cosTr_gK_nonneg`: the transform is nonnegative.
* `cosTr_gK_compare_axis`: the comparison in one coordinate.
* `cosTr_gK_compare`: **the comparison (compare) of two frequencies.**
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory

namespace HigherVoa.Ising

/-! ### The pair function as a kernel -/

/-- The pair function from the origin, as a kernel on the lattice. -/
def gK (β : ℝ) : Site → ℝ := fun x => G β 0 x

theorem gK_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : Site) : 0 ≤ gK β x := G_nonneg hβ 0 x

theorem gK_neg (β : ℝ) (x : Site) : gK β (-x) = gK β x := by
  unfold gK
  rw [← zero_sub, ← G_eq_zero_sub, G_comm]

theorem kerForm_gK (β : ℝ) (S : Finset Site) (b : Site → ℝ) :
    kerForm (gK β) S b = gCross β S b b := by
  unfold kerForm gCross gK
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← G_eq_zero_sub]

/-- At a coupling of finite susceptibility the pair function is summable. -/
theorem summable_gK_of_chi_lt_top {β : ℝ} (hβ : 0 ≤ β) (hχ : chi β < ⊤) : Summable (gK β) := by
  have h1 : (∑' x : Site, ((G β 0 x).toNNReal : ENNReal)) ≠ ⊤ := hχ.ne
  have h2 := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp h1)
  exact h2.congr fun x => Real.coe_toNNReal _ (G_nonneg hβ 0 x)

/-- The transform of the pair function is nonnegative. -/
theorem cosTr_gK_nonneg {β : ℝ} (hβ : 0 ≤ β) (hs : Summable (gK β)) (θ : Fin 3 → ℝ) :
    0 ≤ cosTr (gK β) θ :=
  cosTr_nonneg_of_kerForm_nonneg hs
    (fun S b => by rw [kerForm_gK]; exact gCross_nonneg hβ S b) θ

/-! ### The first coordinate and the transverse plane -/

/-- A site from its two transverse coordinates and its first coordinate. -/
def siteSplit : (Fin 2 → ℤ) × ℤ ≃ Site where
  toFun q := ![q.2, q.1 0, q.1 1]
  invFun x := (![x 1, x 2], x 0)
  left_inv q := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  right_inv x := by
    funext i
    fin_cases i <;> rfl

theorem siteSplit_apply (z : Fin 2 → ℤ) (n : ℤ) : siteSplit (z, n) = ![n, z 0, z 1] := rfl

theorem dotZ_siteSplit (s : ℝ) (θ' : Fin 2 → ℝ) (z : Fin 2 → ℤ) (n : ℤ) :
    dotZ ![s, θ' 0, θ' 1] (siteSplit (z, n)) = (n : ℝ) * s + dotZ θ' z := by
  simp only [dotZ]
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  change s * (n : ℝ) + θ' 0 * (z 0 : ℝ) + θ' 1 * (z 1 : ℝ) =
    (n : ℝ) * s + (θ' 0 * (z 0 : ℝ) + θ' 1 * (z 1 : ℝ))
  ring

/-- The pair function is even in the first coordinate. -/
theorem gK_siteSplit_neg (β : ℝ) (z : Fin 2 → ℤ) (n : ℤ) :
    gK β (siteSplit (z, -n)) = gK β (siteSplit (z, n)) := by
  have h := G_map β (reflect 0 0) (dist1_reflect 0 0) 0 (siteSplit (z, n))
  have e0 : reflect 0 0 (0 : Site) = 0 := by
    funext i
    by_cases hi : i = 0
    · subst hi
      rw [reflect_apply_self]
      simp
    · rw [reflect_apply_ne 0 0 hi]
  have e1 : reflect 0 0 (siteSplit (z, n)) = siteSplit (z, -n) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      rw [reflect_apply_self]
      simp [siteSplit_apply]
    · rw [reflect_apply_ne 0 _ hi]
      fin_cases i
      · exact absurd rfl hi
      · rfl
      · rfl
  rw [e0, e1] at h
  exact h

theorem summable_gK_split {β : ℝ} (hs : Summable (gK β)) :
    Summable fun q : (Fin 2 → ℤ) × ℤ => gK β (siteSplit q) :=
  siteSplit.summable_iff.mpr hs

/-- The partial cosine transform of the pair function in the first coordinate. -/
def transKer (β s : ℝ) (z : Fin 2 → ℤ) : ℝ :=
  ∑' n : ℤ, gK β (siteSplit (z, n)) * Real.cos (n * s)

theorem summable_transKer {β : ℝ} (hs : Summable (gK β)) (s : ℝ) : Summable (transKer β s) :=
  (summable_mul_of_abs_le_one (summable_gK_split hs)
    fun q : (Fin 2 → ℤ) × ℤ => Real.abs_cos_le_one (q.2 * s)).prod

/-- The transform of the pair function is the transverse transform of the partial one. -/
theorem cosTr_gK_split {β : ℝ} (hs : Summable (gK β)) (s : ℝ) (θ' : Fin 2 → ℝ) :
    cosTr (gK β) ![s, θ' 0, θ' 1] = cosTr (transKer β s) θ' := by
  have hF := summable_gK_split hs
  have hsum2 : Summable fun q : (Fin 2 → ℤ) × ℤ =>
      gK β (siteSplit q) * Real.cos (dotZ ![s, θ' 0, θ' 1] (siteSplit q)) :=
    summable_mul_of_abs_le_one hF fun _ => Real.abs_cos_le_one _
  unfold cosTr
  rw [← siteSplit.tsum_eq fun x => gK β x * Real.cos (dotZ ![s, θ' 0, θ' 1] x),
    hsum2.tsum_prod' fun z => hsum2.prod_factor z]
  refine tsum_congr fun z => ?_
  have hz : Summable fun n : ℤ => gK β (siteSplit (z, n)) := hF.prod_factor z
  have hodd : ∑' n : ℤ, gK β (siteSplit (z, n)) * Real.sin (n * s) = 0 := by
    have h := (Equiv.neg ℤ).tsum_eq fun n : ℤ => gK β (siteSplit (z, n)) * Real.sin (n * s)
    simp only [Equiv.neg_apply, gK_siteSplit_neg, Int.cast_neg, neg_mul, Real.sin_neg,
      mul_neg] at h
    rw [tsum_neg] at h
    linarith
  have e : ∀ n : ℤ,
      gK β (siteSplit (z, n)) * Real.cos (dotZ ![s, θ' 0, θ' 1] (siteSplit (z, n))) =
        Real.cos (dotZ θ' z) * (gK β (siteSplit (z, n)) * Real.cos (n * s)) -
          Real.sin (dotZ θ' z) * (gK β (siteSplit (z, n)) * Real.sin (n * s)) := by
    intro n
    rw [dotZ_siteSplit, Real.cos_add]
    ring
  unfold transKer
  rw [tsum_congr e, Summable.tsum_sub
    ((summable_mul_of_abs_le_one hz fun n : ℤ => Real.abs_cos_le_one (n * s)).mul_left _)
    ((summable_mul_of_abs_le_one hz fun n : ℤ => Real.abs_sin_le_one (n * s)).mul_left _),
    tsum_mul_left, tsum_mul_left, hodd, mul_zero, sub_zero, mul_comm (Real.cos (dotZ θ' z))]

/-! ### The form of the partial transform -/

/-- The pair form of a transverse test at the lag `n` in the first coordinate. -/
def lagForm (β : ℝ) (S : Finset (Fin 2 → ℤ)) (b : (Fin 2 → ℤ) → ℝ) (n : ℤ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, b x * b y * gK β (siteSplit (x - y, n))

theorem lagForm_neg (β : ℝ) (S : Finset (Fin 2 → ℤ)) (b : (Fin 2 → ℤ) → ℝ) (n : ℤ) :
    lagForm β S b (-n) = lagForm β S b n := by
  unfold lagForm
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [gK_siteSplit_neg]

theorem summable_lagForm {β : ℝ} (hs : Summable (gK β)) (S : Finset (Fin 2 → ℤ))
    (b : (Fin 2 → ℤ) → ℝ) : Summable (lagForm β S b) := by
  unfold lagForm
  exact summable_sum fun x _ => summable_sum fun y _ =>
    ((summable_gK_split hs).prod_factor (x - y)).mul_left _

/-- The sum over the integers of an even summable function. -/
theorem tsum_int_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n, f (-n) = f n) :
    ∑' n : ℤ, f n = 2 * ∑' n : ℕ, f n - f 0 := by
  have h := tsum_nat_add_neg hf
  have h2 : ∑' n : ℕ, (f n + f (-(n : ℤ))) = 2 * ∑' n : ℕ, f n := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [heven, two_mul]
  linarith

/-- The form of the partial transform is the cosine series of the lag forms. -/
theorem kerForm_transKer {β : ℝ} (hs : Summable (gK β)) (s : ℝ) (S : Finset (Fin 2 → ℤ))
    (b : (Fin 2 → ℤ) → ℝ) :
    kerForm (transKer β s) S b =
      2 * ∑' n : ℕ, lagForm β S b (n : ℤ) * Real.cos ((n : ℝ) * s) -
        lagForm β S b ((0 : ℕ) : ℤ) := by
  have hF := summable_gK_split hs
  have hterm : ∀ x y : Fin 2 → ℤ, Summable fun n : ℤ =>
      b x * b y * (gK β (siteSplit (x - y, n)) * Real.cos (n * s)) := fun x y =>
    (summable_mul_of_abs_le_one (hF.prod_factor (x - y)) fun n : ℤ =>
      Real.abs_cos_le_one (n * s)).mul_left _
  have h1 : kerForm (transKer β s) S b = ∑' n : ℤ, lagForm β S b n * Real.cos (n * s) := by
    rw [kerForm_eq_swap]
    have e : ∀ x ∈ S, ∀ y ∈ S, b x * b y * transKer β s (x - y) =
        ∑' n : ℤ, b x * b y * (gK β (siteSplit (x - y, n)) * Real.cos (n * s)) := by
      intro x _ y _
      unfold transKer
      rw [tsum_mul_left]
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => e x hx y hy,
      Finset.sum_congr rfl fun x _ =>
        (Summable.tsum_finsetSum (s := S) fun y _ => hterm x y).symm,
      ← Summable.tsum_finsetSum fun x _ => summable_sum fun y _ => hterm x y]
    refine tsum_congr fun n => ?_
    unfold lagForm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  have hsumf : Summable fun n : ℤ => lagForm β S b n * Real.cos (n * s) :=
    summable_mul_of_abs_le_one (summable_lagForm hs S b) fun n : ℤ =>
      Real.abs_cos_le_one (n * s)
  have heven : ∀ n : ℤ, lagForm β S b (-n) * Real.cos ((-n : ℤ) * s) =
      lagForm β S b n * Real.cos (n * s) := by
    intro n
    rw [lagForm_neg, Int.cast_neg, neg_mul, Real.cos_neg]
  rw [h1, tsum_int_even hsumf heven]
  simp only [Int.cast_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]

/-- The comparison of the forms of the partial transforms at two frequencies, from
the transfer moments. -/
theorem transKer_compare {β : ℝ} (hs : Summable (gK β)) (hT : TransferMoments β) (p t : ℝ)
    (S : Finset (Fin 2 → ℤ)) (b : (Fin 2 → ℤ) → ℝ) :
    hsin p * kerForm (transKer β p) S b ≤
      (hsin p + hsin t) * kerForm (transKer β t) S b := by
  obtain ⟨μ, hfin, h01, hmom⟩ := hT S b
  have := hfin
  rw [kerForm_transKer hs, kerForm_transKer hs]
  exact moment_compare h01 (u := fun n : ℕ => lagForm β S b (n : ℤ)) (fun n => hmom n)
    ((summable_lagForm hs S b).comp_injective Nat.cast_injective) p t

/-- The comparison in the first coordinate. -/
theorem cosTr_gK_compare_first {β : ℝ} (hs : Summable (gK β)) (hT : TransferMoments β)
    (p t : ℝ) (θ' : Fin 2 → ℝ) :
    hsin p * cosTr (gK β) ![p, θ' 0, θ' 1] ≤
      (hsin p + hsin t) * cosTr (gK β) ![t, θ' 0, θ' 1] := by
  rw [cosTr_gK_split hs, cosTr_gK_split hs]
  have h := cosTr_le_of_kerForm_le ((summable_transKer hs p).mul_left (hsin p))
    ((summable_transKer hs t).mul_left (hsin p + hsin t))
    (fun S b => by
      rw [kerForm_const_mul, kerForm_const_mul]
      exact transKer_compare hs hT p t S b) θ'
  rwa [cosTr_const_mul, cosTr_const_mul] at h

/-! ### The other coordinates -/

/-- The permutation of the coordinates of a site. -/
def sitePerm (σ : Equiv.Perm (Fin 3)) : Site ≃ Site where
  toFun x := fun i => x (σ i)
  invFun x := fun i => x (σ.symm i)
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp

theorem dist1_sitePerm (σ : Equiv.Perm (Fin 3)) (x y : Site) :
    dist1 (sitePerm σ x) (sitePerm σ y) = dist1 x y := by
  unfold dist1
  exact Equiv.sum_comp σ fun i => |x i - y i|

theorem gK_sitePerm (β : ℝ) (σ : Equiv.Perm (Fin 3)) (x : Site) :
    gK β (sitePerm σ x) = gK β x := by
  have h := G_map β (sitePerm σ) (dist1_sitePerm σ) 0 x
  have e0 : sitePerm σ (0 : Site) = 0 := funext fun _ => rfl
  rw [e0] at h
  exact h

/-- The transform of the pair function is invariant under the permutations of the
coordinates. -/
theorem cosTr_gK_perm (β : ℝ) (σ : Equiv.Perm (Fin 3)) (θ : Fin 3 → ℝ) :
    cosTr (gK β) (fun i => θ (σ i)) = cosTr (gK β) θ := by
  unfold cosTr
  rw [← (sitePerm σ).tsum_eq fun x => gK β x * Real.cos (dotZ (fun i => θ (σ i)) x)]
  refine tsum_congr fun y => ?_
  have e : dotZ (fun i => θ (σ i)) (sitePerm σ y) = dotZ θ y :=
    Equiv.sum_comp σ fun i => θ i * (y i : ℝ)
  rw [gK_sitePerm, e]

/-- **The comparison in one coordinate.** -/
theorem cosTr_gK_compare_axis {β : ℝ} (hs : Summable (gK β)) (hT : TransferMoments β)
    (i : Fin 3) (p : ℝ) (θ : Fin 3 → ℝ) :
    hsin p * cosTr (gK β) (Function.update θ i p) ≤
      (hsin p + hsin (θ i)) * cosTr (gK β) θ := by
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i with hσ
  have h := cosTr_gK_compare_first hs hT p (θ (σ 0)) ![θ (σ 1), θ (σ 2)]
  have e1 : (![θ (σ 0), θ (σ 1), θ (σ 2)] : Fin 3 → ℝ) = fun j => θ (σ j) := by
    funext j
    fin_cases j <;> rfl
  have e2 : (![p, θ (σ 1), θ (σ 2)] : Fin 3 → ℝ) = fun j => Function.update θ i p (σ j) := by
    funext j
    by_cases hj : j = 0
    · subst hj
      rw [hσ, Equiv.swap_apply_left, Function.update_self]
      rfl
    · have hne : σ j ≠ i := by
        intro h2
        have h3 := congrArg (Equiv.swap 0 i) h2
        rw [hσ, Equiv.swap_apply_self, Equiv.swap_apply_right] at h3
        exact hj h3
      rw [Function.update_of_ne hne]
      fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  have e3 : θ (σ 0) = θ i := by rw [hσ, Equiv.swap_apply_left]
  have h' : hsin p * cosTr (gK β) ![p, θ (σ 1), θ (σ 2)] ≤
      (hsin p + hsin (θ (σ 0))) * cosTr (gK β) ![θ (σ 0), θ (σ 1), θ (σ 2)] := h
  rw [e1, e2, cosTr_gK_perm, cosTr_gK_perm, e3] at h'
  exact h'

/-- **The comparison (compare) of the transform at two frequencies.** -/
theorem cosTr_gK_compare {β : ℝ} (hs : Summable (gK β)) (hT : TransferMoments β)
    (p θ : Fin 3 → ℝ) :
    (∏ i, hsin (p i)) * cosTr (gK β) p ≤
      (∏ i, (hsin (p i) + hsin (θ i))) * cosTr (gK β) θ := by
  set θ1 := Function.update θ 0 (p 0) with hθ1
  set θ2 := Function.update θ1 1 (p 1) with hθ2
  have h0 := cosTr_gK_compare_axis hs hT 0 (p 0) θ
  have h1 := cosTr_gK_compare_axis hs hT 1 (p 1) θ1
  have h2 := cosTr_gK_compare_axis hs hT 2 (p 2) θ2
  have e1 : θ1 1 = θ 1 := Function.update_of_ne (by decide) _ _
  have e2 : θ2 2 = θ 2 := by
    rw [hθ2, Function.update_of_ne (by decide), hθ1, Function.update_of_ne (by decide)]
  have e3 : Function.update θ2 2 (p 2) = p := by
    funext j
    fin_cases j <;> simp [hθ2, hθ1, Function.update]
  rw [e1] at h1
  rw [e2, e3] at h2
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have ha0 := hsin_nonneg (p 0)
  have ha1 := hsin_nonneg (p 1)
  have hc1 : 0 ≤ hsin (p 1) + hsin (θ 1) := add_nonneg (hsin_nonneg _) (hsin_nonneg _)
  have hc2 : 0 ≤ hsin (p 2) + hsin (θ 2) := add_nonneg (hsin_nonneg _) (hsin_nonneg _)
  have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg ha0 ha1)
  have k1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hc2)
  have k0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg hc1 hc2)
  nlinarith [k0, k1, k2]

end HigherVoa.Ising
