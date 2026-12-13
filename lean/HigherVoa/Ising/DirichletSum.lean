module

public import HigherVoa.Ising.PoissonMoment

/-!
# Dirichlet sums and a comparison of forms across frequencies

This file serves Lemma 6.1 of the manuscript. It is stated on the lattice
`ι → ℤ` of any finite rank and does not mention the Ising model.

The proof of Lemma 6.1 tests the transform of the pair function with a
function whose frequencies stay away from the coordinate planes, and then
averages the bound (compare) over those frequencies. Here the same step is
carried out for forms. Write `s = sin² (·/2)`. Let `g` be a summable even
kernel with a nonnegative transform `ĝ`, and suppose that
`∏ᵢ s(pᵢ) · ĝ(p) ≤ ∏ᵢ (s(pᵢ) + s(θᵢ)) · ĝ(θ)` for all frequencies. Then for
every `M`, every frequency `θ` and every finitely supported `u`,

`⟨u, g u⟩ - 2 ∑ᵢ ⟨u, gᵢ u⟩ ≤ ∏ᵢ (1 + 8 M² s(θᵢ)) · ĝ(θ) · ∑ u²`,

where `gᵢ` is `g` averaged over the differences of the segment of half-length
`M` along the axis `i`. The transform of the left side is
`ĝ(p) (1 - 2 ∑ᵢ Fᵢ(p))` with the normalized Dirichlet weights `Fᵢ`. Where
some `pᵢ` is within `1/M` of zero the bracket is nonpositive, and elsewhere
the comparison bounds `ĝ(p)` by the constant on the right.

## Main definitions

* `Ising.dirSq m t`: the square modulus of `∑_{|a| ≤ m} e^{ita}`.
* `Ising.segZ i M`: the segment of half-length `M` along the axis `i`.

## Main statements

* `hsin_int_mul_le`: `sin² (jt/2) ≤ j² sin² (t/2)`.
* `dirSq_le`, `dirSq_mul_hsin_le`, `dirSq_ge`: the size of the Dirichlet sum.
* `specW_cubeZ`, `specW_segZ`: the weight of a cube and of a segment.
* `kerForm_sub_segments_le`: **the comparison of forms** displayed above.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace HigherVoa.Ising

/-! ### The function `sin² (t/2)` at integer multiples -/

theorem hsin_eq (t : ℝ) : hsin t = Real.sin (t / 2) ^ 2 := by
  rw [hsin, Real.sin_sq_eq_half_sub]
  have h : 2 * (t / 2) = t := by ring
  rw [h]
  ring

theorem hsin_neg (t : ℝ) : hsin (-t) = hsin t := by rw [hsin, hsin, Real.cos_neg]

theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |Real.sin (n * x)| ≤ n * |Real.sin x| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) * x = k * x + x := by push_cast; ring
    rw [h1, Real.sin_add]
    have h2 : |Real.sin (k * x) * Real.cos x + Real.cos (k * x) * Real.sin x| ≤
        |Real.sin (k * x)| * 1 + 1 * |Real.sin x| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
    push_cast
    linarith

theorem hsin_nat_mul_le (n : ℕ) (t : ℝ) : hsin (n * t) ≤ (n : ℝ) ^ 2 * hsin t := by
  rw [hsin_eq, hsin_eq]
  have h1 : (n : ℝ) * t / 2 = n * (t / 2) := by ring
  have h2 := abs_sin_nat_mul_le n (t / 2)
  have h3 : Real.sin (n * (t / 2)) ^ 2 ≤ ((n : ℝ) * |Real.sin (t / 2)|) ^ 2 := by
    rw [← sq_abs (Real.sin (n * (t / 2)))]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [h1]
  calc Real.sin (n * (t / 2)) ^ 2 ≤ ((n : ℝ) * |Real.sin (t / 2)|) ^ 2 := h3
    _ = (n : ℝ) ^ 2 * Real.sin (t / 2) ^ 2 := by rw [mul_pow, sq_abs]

/-- `sin² (jt/2) ≤ j² sin² (t/2)` for an integer `j`. -/
theorem hsin_int_mul_le (j : ℤ) (t : ℝ) : hsin (j * t) ≤ (j : ℝ) ^ 2 * hsin t := by
  have h := hsin_nat_mul_le j.natAbs t
  have hc : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hc, sq_abs] at h
  rcases abs_choice (j : ℝ) with h1 | h1
  · rw [h1] at h
    exact h
  · rw [h1, neg_mul, hsin_neg] at h
    exact h

/-! ### Dirichlet sums -/

theorem card_Icc_neg (m : ℕ) : (Finset.Icc (-(m : ℤ)) m).card = 2 * m + 1 := by
  rw [Int.card_Icc]
  omega

theorem sum_Icc_neg {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℤ → A) :
    ∑ a ∈ Finset.Icc (-(m : ℤ)) m, f a =
      ∑ j ∈ Finset.range (2 * m + 1), f ((j : ℤ) - m) := by
  have himg : Finset.Icc (-(m : ℤ)) m =
      (Finset.range (2 * m + 1)).image fun j : ℕ => (j : ℤ) - m := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(a + m).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      constructor <;> omega
  rw [himg, Finset.sum_image]
  intro x _ y _ h
  have h' : (x : ℤ) - m = (y : ℤ) - m := h
  omega

/-- The square modulus of the Dirichlet sum `∑_{|a| ≤ m} e^{ita}`. -/
def dirSq (m : ℕ) (t : ℝ) : ℝ :=
  ‖∑ a ∈ Finset.Icc (-(m : ℤ)) m, Complex.exp (((t * (a : ℝ) : ℝ) : ℂ) * Complex.I)‖ ^ 2

theorem dirSq_nonneg (m : ℕ) (t : ℝ) : 0 ≤ dirSq m t := sq_nonneg _

theorem dirSq_eq (m : ℕ) (t : ℝ) :
    dirSq m t =
      ‖∑ j ∈ Finset.range (2 * m + 1), Complex.exp ((t : ℂ) * Complex.I) ^ j‖ ^ 2 := by
  have hterm : ∀ j : ℕ,
      Complex.exp (((t * (((j : ℤ) - m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(t * m) : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * Complex.I) ^ j := by
    intro j
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [dirSq, sum_Icc_neg, Finset.sum_congr rfl fun (j : ℕ) _ => hterm j, ← Finset.mul_sum,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The Dirichlet sum is at most its number of terms. -/
theorem dirSq_le (m : ℕ) (t : ℝ) : dirSq m t ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
  have h1 : ‖∑ a ∈ Finset.Icc (-(m : ℤ)) m,
      Complex.exp (((t * (a : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ a ∈ Finset.Icc (-(m : ℤ)) m,
        ‖Complex.exp (((t * (a : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 := fun a _ =>
      Complex.norm_exp_ofReal_mul_I _
    rw [Finset.sum_congr rfl h2, Finset.sum_const, card_Icc_neg, nsmul_eq_mul, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

theorem norm_exp_sub_one_sq (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = 4 * hsin t := by
  rw [mul_comm (t : ℂ) Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    sq_abs, hsin_eq]
  ring

/-- The Dirichlet sum decays: `|D_m(t)|² sin² (t/2) ≤ 1`. -/
theorem dirSq_mul_hsin_le (m : ℕ) (t : ℝ) : dirSq m t * hsin t ≤ 1 := by
  have hz1 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have h1 : ‖(∑ j ∈ Finset.range (2 * m + 1), Complex.exp ((t : ℂ) * Complex.I) ^ j) *
      (Complex.exp ((t : ℂ) * Complex.I) - 1)‖ ≤ 2 := by
    rw [geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz1, one_pow, norm_one]
    norm_num
  have h2 : dirSq m t * (4 * hsin t) ≤ 4 := by
    rw [dirSq_eq, ← norm_exp_sub_one_sq, ← mul_pow, ← norm_mul]
    calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 := by norm_num
  linarith

/-- Near zero the Dirichlet sum is at least `1/√2` times its number of terms. -/
theorem dirSq_ge {m : ℕ} {t : ℝ} (h : 8 * (m : ℝ) ^ 2 * hsin t ≤ 1) :
    ((2 * m + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ dirSq m t := by
  have hcos : ∀ a ∈ Finset.Icc (-(m : ℤ)) m, (3 / 4 : ℝ) ≤ Real.cos (t * (a : ℝ)) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have h1 : hsin ((a : ℝ) * t) ≤ (a : ℝ) ^ 2 * hsin t := hsin_int_mul_le a t
    have h2 : (a : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have h3 : |(a : ℝ)| ≤ (m : ℝ) := by
        rw [abs_le]
        constructor
        · have h4 : (-(m : ℤ) : ℤ) ≤ a := ha.1
          exact_mod_cast h4
        · exact_mod_cast ha.2
      rw [← sq_abs (a : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h5 := mul_le_mul_of_nonneg_right h2 (hsin_nonneg t)
    rw [mul_comm t (a : ℝ), cos_eq_hsin]
    linarith
  have hre : (∑ a ∈ Finset.Icc (-(m : ℤ)) m,
      Complex.exp (((t * (a : ℝ) : ℝ) : ℂ) * Complex.I)).re =
        ∑ a ∈ Finset.Icc (-(m : ℤ)) m, Real.cos (t * (a : ℝ)) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => Complex.exp_ofReal_mul_I_re _
  have h1 : (Finset.Icc (-(m : ℤ)) m).card • (3 / 4 : ℝ) ≤
      ∑ a ∈ Finset.Icc (-(m : ℤ)) m, Real.cos (t * (a : ℝ)) :=
    Finset.card_nsmul_le_sum _ _ _ hcos
  rw [card_Icc_neg, nsmul_eq_mul, ← hre] at h1
  have hnorm : ((2 * m + 1 : ℕ) : ℝ) * (3 / 4) ≤
      ‖∑ a ∈ Finset.Icc (-(m : ℤ)) m,
        Complex.exp (((t * (a : ℝ) : ℝ) : ℂ) * Complex.I)‖ :=
    h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hpos : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (3 / 4) := by positivity
  have hsq := pow_le_pow_left₀ hpos hnorm 2
  have hexp : (((2 * m + 1 : ℕ) : ℝ) * (3 / 4)) ^ 2 =
      9 / 16 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by ring
  rw [dirSq]
  linarith [sq_nonneg (((2 * m + 1 : ℕ) : ℝ))]

/-! ### The weight of a cube and of a segment -/

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem kerForm_sum {κ : Type*} (s : Finset κ) (F : κ → (ι → ℤ) → ℝ) (S : Finset (ι → ℤ))
    (b : (ι → ℤ) → ℝ) :
    kerForm (fun x => ∑ i ∈ s, F i x) S b = ∑ i ∈ s, kerForm (F i) S b := by
  simp only [kerForm, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

/-- The weight of the constant function on a finite set. -/
theorem specW_one_eq (S : Finset (ι → ℤ)) (θ : ι → ℝ) :
    specW S (fun _ => 1) θ =
      ‖∑ x ∈ S, Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
  have h1 : ∀ x ∈ S, (Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I)).re =
      1 * Real.cos (dotZ θ x) := fun x _ => by rw [Complex.exp_ofReal_mul_I_re, one_mul]
  have h2 : ∀ x ∈ S, (Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I)).im =
      1 * Real.sin (dotZ θ x) := fun x _ => by rw [Complex.exp_ofReal_mul_I_im, one_mul]
  rw [specW_eq, Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  ring

/-- The weight of a cube is the product of the Dirichlet sums of its sides. -/
theorem specW_cubeZ [DecidableEq ι] (m : ℕ) (θ : ι → ℝ) :
    specW (cubeZ m) (fun _ => 1) θ = ∏ i, dirSq m (θ i) := by
  have hprod := Finset.prod_univ_sum (fun _ : ι => Finset.Icc (-(m : ℤ)) m)
    (fun (i : ι) (a : ℤ) => Complex.exp (((θ i * (a : ℝ) : ℝ) : ℂ) * Complex.I))
  beta_reduce at hprod
  have hexp : ∀ x : ι → ℤ, Complex.exp (((dotZ θ x : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp (((θ i * (x i : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum, dotZ, Complex.ofReal_sum, Finset.sum_mul]
  rw [specW_one_eq, cubeZ, Finset.sum_congr rfl fun x _ => hexp x, ← hprod, norm_prod,
    ← Finset.prod_pow]
  rfl

/-- The segment of half-length `M` along the axis `i`. -/
def segZ [DecidableEq ι] (i : ι) (M : ℕ) : Finset (ι → ℤ) :=
  (Finset.Icc (-(M : ℤ)) M).image fun a => Pi.single i a

theorem card_segZ [DecidableEq ι] (i : ι) (M : ℕ) : (segZ i M).card = 2 * M + 1 := by
  rw [segZ, Finset.card_image_of_injective _ (Pi.single_injective i), card_Icc_neg]

/-- A sum over a segment is a sum over the interval of its coordinates. -/
theorem sum_segZ [DecidableEq ι] {A : Type*} [AddCommMonoid A] (i : ι) (M : ℕ)
    (F : (ι → ℤ) → A) :
    ∑ p ∈ segZ i M, F p = ∑ a ∈ Finset.Icc (-(M : ℤ)) M, F (Pi.single i a) := by
  rw [segZ, Finset.sum_image fun x _ y _ h => Pi.single_injective i h]

theorem cast_two_mul_add_one (m : ℕ) : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

theorem dotZ_single [DecidableEq ι] (θ : ι → ℝ) (i : ι) (a : ℤ) :
    dotZ θ (Pi.single i a) = θ i * (a : ℝ) := by
  rw [dotZ, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Int.cast_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The weight of a segment is the Dirichlet sum in its coordinate. -/
theorem specW_segZ [DecidableEq ι] (i : ι) (M : ℕ) (θ : ι → ℝ) :
    specW (segZ i M) (fun _ => 1) θ = dirSq M (θ i) := by
  have h1 : ∀ a ∈ Finset.Icc (-(M : ℤ)) M,
      Complex.exp (((dotZ θ (Pi.single i a) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ i * (a : ℝ) : ℝ) : ℂ) * Complex.I) := fun a _ => by
    rw [dotZ_single]
  rw [specW_one_eq, segZ, Finset.sum_image fun x _ y _ h => Pi.single_injective i h,
    Finset.sum_congr rfl h1, dirSq]

/-! ### The comparison of forms -/

/-- **The comparison of forms across frequencies.** A summable even kernel
whose transform is nonnegative and obeys the comparison (compare) has, after
the subtraction of its averages over the segments along the axes, a form
bounded by its transform at any frequency `θ` times `∏ᵢ (1 + 8 M² s(θᵢ))`. -/
theorem kerForm_sub_segments_le [DecidableEq ι] {g : (ι → ℤ) → ℝ} (hg : Summable g)
    (heven : ∀ x, g (-x) = g x) (hpos : ∀ θ, 0 ≤ cosTr g θ)
    (hcmp : ∀ p θ : ι → ℝ, (∏ i, hsin (p i)) * cosTr g p ≤
      (∏ i, (hsin (p i) + hsin (θ i))) * cosTr g θ)
    (M : ℕ) (θ : ι → ℝ) (S : Finset (ι → ℤ)) (u : (ι → ℤ) → ℝ) :
    kerForm g S u - 2 * ∑ i, kerForm (avgKer (segZ i M) g) S u ≤
      (∏ i, (1 + 8 * (M : ℝ) ^ 2 * hsin (θ i))) * cosTr g θ * ∑ x ∈ S, u x ^ 2 := by
  set c : ℝ := (∏ i, (1 + 8 * (M : ℝ) ^ 2 * hsin (θ i))) * cosTr g θ with hc
  have hsA : ∀ i, Summable (avgKer (segZ i M) g) := fun i => summable_avgKer _ hg
  have hsS : Summable fun x => ∑ i, avgKer (segZ i M) g x := summable_sum fun i _ => hsA i
  have hsf : Summable fun x => g x - 2 * ∑ i, avgKer (segZ i M) g x :=
    hg.sub (hsS.mul_left 2)
  have hsh : Summable fun x : ι → ℤ => c * deltaKer x := summable_deltaKer.mul_left c
  have hN : (0 : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by positivity
  have hF : ∀ (p : ι → ℝ) (i : ι), 0 ≤ (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p i) :=
    fun p i => mul_nonneg (sq_nonneg _) (dirSq_nonneg _ _)
  -- the transform of the kernel on the left
  have htr : ∀ p : ι → ℝ, cosTr (fun x => g x - 2 * ∑ i, avgKer (segZ i M) g x) p =
      cosTr g p * (1 - 2 * ∑ i, (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p i)) := by
    intro p
    have e1 := cosTr_sub hg (hsS.mul_left 2) p
    have e2 := cosTr_const_mul 2 (fun x => ∑ i, avgKer (segZ i M) g x) p
    have e3 := cosTr_sum Finset.univ (F := fun i => avgKer (segZ i M) g) (fun i _ => hsA i) p
    have e4 : ∀ i ∈ (Finset.univ : Finset ι), cosTr (avgKer (segZ i M) g) p =
        (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p i) * cosTr g p := fun i _ => by
      rw [cosTr_avgKer _ hg heven, card_segZ, specW_segZ]
    rw [e1, e2, e3, Finset.sum_congr rfl e4, ← Finset.sum_mul]
    ring
  have hle : ∀ p : ι → ℝ, cosTr (fun x => g x - 2 * ∑ i, avgKer (segZ i M) g x) p ≤
      cosTr (fun x : ι → ℤ => c * deltaKer x) p := by
    intro p
    have e5 := cosTr_const_mul c (deltaKer (ι := ι)) p
    rw [htr, e5, cosTr_deltaKer, mul_one]
    by_cases hA : ∀ i, 1 ≤ 8 * (M : ℝ) ^ 2 * hsin (p i)
    · -- every coordinate of `p` is away from zero
      have hsp : ∀ i, 0 < hsin (p i) := by
        intro i
        by_contra hneg
        have h0 : hsin (p i) = 0 := le_antisymm (not_lt.mp hneg) (hsin_nonneg _)
        have h1 := hA i
        rw [h0, mul_zero] at h1
        linarith
      have hP : 0 < ∏ i, hsin (p i) := Finset.prod_pos fun i _ => hsp i
      have h1 : ∏ i, (hsin (p i) + hsin (θ i)) ≤
          ∏ i, hsin (p i) * (1 + 8 * (M : ℝ) ^ 2 * hsin (θ i)) := by
        refine Finset.prod_le_prod₀ (fun i _ => add_nonneg (hsin_nonneg _) (hsin_nonneg _))
          fun i _ => ?_
        have h2 := mul_le_mul_of_nonneg_right (hA i) (hsin_nonneg (θ i))
        nlinarith [h2]
      rw [Finset.prod_mul_distrib] at h1
      have h3 : (∏ i, hsin (p i)) * cosTr g p ≤ (∏ i, hsin (p i)) * c := by
        calc (∏ i, hsin (p i)) * cosTr g p
            ≤ (∏ i, (hsin (p i) + hsin (θ i))) * cosTr g θ := hcmp p θ
          _ ≤ ((∏ i, hsin (p i)) * ∏ i, (1 + 8 * (M : ℝ) ^ 2 * hsin (θ i))) * cosTr g θ :=
              mul_le_mul_of_nonneg_right h1 (hpos θ)
          _ = (∏ i, hsin (p i)) * c := by rw [hc]; ring
      have h4 : cosTr g p ≤ c := le_of_mul_le_mul_left h3 hP
      have h5 : cosTr g p * (1 - 2 * ∑ i, (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p i)) ≤
          cosTr g p * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (hpos p)
        have h6 := Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset ι)) => hF p i
        linarith
      linarith
    · -- one coordinate of `p` is near zero
      obtain ⟨i, hi⟩ := not_forall.mp hA
      have h1 : ((2 * M + 1 : ℕ) : ℝ) ^ 2 / 2 ≤ dirSq M (p i) := dirSq_ge (not_le.mp hi).le
      have h2 : 1 / 2 ≤ (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p i) := by
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (((2 * M + 1 : ℕ) : ℝ)⁻¹))
        have h4 : (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * (((2 * M + 1 : ℕ) : ℝ) ^ 2 / 2) = 1 / 2 := by
          rw [inv_pow, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hN.ne')]
        linarith
      have h5 : (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p i) ≤
          ∑ j, (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p j) :=
        Finset.single_le_sum (fun j _ => hF p j) (Finset.mem_univ i)
      have h6 : cosTr g p * (1 - 2 * ∑ j, (((2 * M + 1 : ℕ) : ℝ)⁻¹) ^ 2 * dirSq M (p j)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hpos p) (by linarith)
      have hc0 : 0 ≤ c :=
        mul_nonneg (Finset.prod_nonneg fun j _ =>
          add_nonneg zero_le_one (mul_nonneg (by positivity) (hsin_nonneg _))) (hpos θ)
      linarith
  have hmain := kerForm_le_of_cosTr_le hsf hsh hle S u
  have e1 := kerForm_sub g (fun x => 2 * ∑ i, avgKer (segZ i M) g x) S u
  have e2 := kerForm_const_mul 2 (fun x => ∑ i, avgKer (segZ i M) g x) S u
  have e3 := kerForm_sum Finset.univ (fun i => avgKer (segZ i M) g) S u
  have e4 := kerForm_const_mul c (deltaKer (ι := ι)) S u
  rw [e1, e2, e3, e4, kerForm_deltaKer] at hmain
  exact hmain

end HigherVoa.Ising
