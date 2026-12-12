module

public import HigherVoa.Ising.Colourings
public import Mathlib.Data.ZMod.Basic

/-!
# Sixteen local variables with nonnegative mixed moments

The single-vertex argument of Proposition 3.1.

The four colours are the points of the plane `F2` over the field with two
elements. A local configuration is a pair of sign vectors `s, t` on `F2`,
each written as `(-1)^(a q(p) + u·p + c)` with `q(p) = p₁ p₂`. The sixteen
variables are

`ψ_{h,i} = (-1)^{q(i)} ∑_p (-1)^{i·p} s_p t_{p+h}`,

twice the variables `φ_{h,i}` of the manuscript, so that all values are
integers.

## Main statements

* `Ising.sum_psi_mul_psi`: `∑_{h,i} ψ_{h,i}(ℓ) ψ_{h,i}(ℓ') = 4 (s·s') (t·t')`.
* `Ising.sum_prod_sv_pow`: a monomial in the signs of one vector has sum
  `16` over the vector when all exponents are even, and `0` otherwise.
* `Ising.sum_prod_psi_nonneg`: every monomial in the sixteen variables has
  a nonnegative sum over the local configurations.
-/

@[expose] public section

open Finset

namespace HigherVoa.Ising

/-! ### Signs on the plane over two elements -/

/-- The plane over the field with two elements. Its points label the four
colours. -/
abbrev F2 : Type := ZMod 2 × ZMod 2

/-- The sign `(-1)^x`. -/
def sg (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem sg_add : ∀ x y : ZMod 2, sg (x + y) = sg x * sg y := by decide

theorem sg_mul_self : ∀ x : ZMod 2, sg x * sg x = 1 := by decide

@[simp] theorem sg_zero : sg 0 = 1 := by decide

@[simp] theorem sg_one : sg 1 = -1 := by decide

/-- The bilinear form `i·p`. -/
def dot (i p : F2) : ZMod 2 := i.1 * p.1 + i.2 * p.2

/-- The quadratic form `q(p) = p₁ p₂`. -/
def qf (p : F2) : ZMod 2 := p.1 * p.2

/-- The exchange of the two coordinates. -/
def J0 (p : F2) : F2 := (p.2, p.1)

/-- The multiple `b p` of a point. -/
def bm (b : ZMod 2) (p : F2) : F2 := (b * p.1, b * p.2)

theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) : ∑ x, g x = g 0 + g 1 :=
  Fin.sum_univ_two g

theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two, ← add_assoc]

/-! ### Sums of multiplicative functions -/

theorem mul_sum_eq_of_mul {G : Type*} [Fintype G] [AddGroup G] (θ : G → ℤ)
    (hθ : ∀ x y, θ (x + y) = θ x * θ y) (g₀ : G) : θ g₀ * ∑ g, θ g = ∑ g, θ g := by
  rw [Finset.mul_sum]
  simp_rw [← hθ]
  exact Equiv.sum_comp (Equiv.addLeft g₀) θ

/-- A multiplicative function on a finite group that is not identically one
has sum zero. -/
theorem sum_eq_zero_of_mul {G : Type*} [Fintype G] [AddGroup G] (θ : G → ℤ)
    (hθ : ∀ x y, θ (x + y) = θ x * θ y) (g₀ : G) (h : θ g₀ ≠ 1) : ∑ g, θ g = 0 := by
  have h1 := mul_sum_eq_of_mul θ hθ g₀
  have h2 : (θ g₀ - 1) * ∑ g, θ g = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) h
  · exact h3

/-- A multiplicative function on a finite group has a nonnegative sum. -/
theorem sum_nonneg_of_mul {G : Type*} [Fintype G] [AddGroup G] (θ : G → ℤ)
    (hθ : ∀ x y, θ (x + y) = θ x * θ y) : 0 ≤ ∑ g, θ g := by
  by_cases h : ∀ g, θ g = 1
  · simp [h]
  · push Not at h
    obtain ⟨g₀, hg₀⟩ := h
    rw [sum_eq_zero_of_mul θ hθ g₀ hg₀]

/-! ### Sign vectors -/

/-- The parameters `(a, u, c)` of a sign vector. -/
abbrev Par : Type := ZMod 2 × F2 × ZMod 2

/-- The sign vector `p ↦ (-1)^(a q(p) + u·p + c)`. -/
def sv (π : Par) (p : F2) : ℤ := sg (π.1 * qf p + dot π.2.1 p + π.2.2)

theorem sv_add (π π' : Par) (p : F2) : sv (π + π') p = sv π p * sv π' p := by
  rw [sv, sv, sv, ← sg_add]
  congr 1
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem sv_mul_self (π : Par) (p : F2) : sv π p * sv π p = 1 := sg_mul_self _

/-- The parameters of the sign vector that is `-1` at `p₀` and `1` elsewhere. -/
def deltaPar (p₀ : F2) : Par := (1, (p₀.2 + 1, p₀.1 + 1), (p₀.1 + 1) * (p₀.2 + 1))

theorem sv_deltaPar : ∀ p₀ p : F2, sv (deltaPar p₀) p = if p = p₀ then -1 else 1 := by decide

theorem card_par : Fintype.card Par = 16 := by decide

/-- A monomial in the four signs of a vector sums to `16` over the vectors
when every exponent is even, and to `0` otherwise. So the four signs are
independent and fair. -/
theorem sum_prod_sv_pow (n : F2 → ℕ) :
    ∑ π : Par, ∏ p, sv π p ^ n p = if ∀ p, Even (n p) then 16 else 0 := by
  have hmul : ∀ π π' : Par,
      ∏ p, sv (π + π') p ^ n p = (∏ p, sv π p ^ n p) * ∏ p, sv π' p ^ n p := by
    intro π π'
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [sv_add, mul_pow]
  split_ifs with h
  · have h1 : ∀ π : Par, ∏ p, sv π p ^ n p = 1 := fun π =>
      Finset.prod_eq_one fun p _ => by
        obtain ⟨k, hk⟩ := h p
        rw [hk, ← two_mul, pow_mul, pow_two, sv_mul_self, one_pow]
    simp only [h1, Finset.sum_const, Finset.card_univ, card_par]
    rfl
  · push Not at h
    obtain ⟨p₀, hp₀⟩ := h
    refine sum_eq_zero_of_mul _ hmul (deltaPar p₀) ?_
    have hval : ∏ p, sv (deltaPar p₀) p ^ n p = (-1) ^ n p₀ := by
      rw [Finset.prod_eq_single p₀]
      · simp [sv_deltaPar]
      · intro p _ hp
        simp [sv_deltaPar, hp]
      · intro h
        exact absurd (mem_univ _) h
    rw [hval, (Nat.not_even_iff_odd.mp hp₀).neg_one_pow]
    decide

/-! ### The sixteen variables -/

/-- A local configuration: the parameters of the two sign vectors `s`, `t`. -/
abbrev Loc : Type := Par × Par

/-- One term of `ψ_{h,i}`. -/
def wt (ℓ : Loc) (h i p : F2) : ℤ := sg (dot i p) * sv ℓ.1 p * sv ℓ.2 (p + h)

/-- The variable `ψ_{h,i} = (-1)^{q(i)} ∑_p (-1)^{i·p} s_p t_{p+h}` at the
index `k = (h, i)`. -/
def psi (ℓ : Loc) (k : F2 × F2) : ℤ :=
  sg (qf k.2) *
    (wt ℓ k.1 k.2 (0, 0) + wt ℓ k.1 k.2 (0, 1) + wt ℓ k.1 k.2 (1, 0) + wt ℓ k.1 k.2 (1, 1))

theorem one_add_one_zmod : (1 : ZMod 2) + 1 = 0 := by decide

/-- The scalar product of the sixteen variables at two configurations:
orthogonality of the signed Walsh matrix. -/
theorem sum_psi_mul_psi (ℓ ℓ' : Loc) :
    ∑ k : F2 × F2, psi ℓ k * psi ℓ' k =
      4 * ((∑ p, sv ℓ.1 p * sv ℓ'.1 p) * ∑ p, sv ℓ.2 p * sv ℓ'.2 p) := by
  simp only [Fintype.sum_prod_type, sum_zmod_two, psi, wt, dot, qf, Prod.mk_add_mk, mul_zero,
    mul_one, add_zero, zero_add, sg_zero, sg_one, one_add_one_zmod, one_mul]
  ring

/-- The variables with `h = 0` in terms of the two sign vectors. -/
theorem psi_zero (ℓ : Loc) (a : F2) :
    psi ℓ (0, a) = ∑ p, sg (qf a + dot a p) * (sv ℓ.1 p * sv ℓ.2 p) := by
  simp only [sum_F2, psi, wt, sg_add, add_zero]
  ring

/-! ### Coordinates adapted to the sixteen variables -/

/-- The coordinates `(δ, d, (b, λ), (w, r))` of a local configuration. -/
abbrev Coord : Type := ZMod 2 × ZMod 2 × (ZMod 2 × F2) × (F2 × ZMod 2)

/-- The configuration with `a = b + δ`, `v = w + b λ`, `u = λ + v` and
`c = r + d + q(λ)`. -/
def toLoc (x : Coord) : Loc :=
  ((x.2.2.1.1 + x.1, x.2.2.1.2 + (x.2.2.2.1 + bm x.2.2.1.1 x.2.2.1.2),
      x.2.2.2.2 + x.2.1 + qf x.2.2.1.2),
    (x.2.2.1.1, x.2.2.2.1 + bm x.2.2.1.1 x.2.2.1.2, x.2.1))

/-- The inverse of `toLoc`: `δ = a + b`, `λ = u + v`, `w = v + b λ` and
`r = c + d + q(λ)`. -/
def ofLoc (ℓ : Loc) : Coord :=
  (ℓ.1.1 + ℓ.2.1, ℓ.2.2.2, (ℓ.2.1, ℓ.1.2.1 + ℓ.2.2.1),
    (ℓ.2.2.1 + bm ℓ.2.1 (ℓ.1.2.1 + ℓ.2.2.1), ℓ.1.2.2 + ℓ.2.2.2 + qf (ℓ.1.2.1 + ℓ.2.2.1)))

set_option synthInstance.maxSize 1024 in
theorem ofLoc_toLoc_aux : ∀ (δ d b : ZMod 2) (lam w : F2) (r : ZMod 2),
    ofLoc (toLoc (δ, d, (b, lam), (w, r))) = (δ, d, (b, lam), (w, r)) := by
  decide +kernel

theorem toLoc_ofLoc_aux : ∀ (a : ZMod 2) (u : F2) (c b : ZMod 2) (v : F2) (d : ZMod 2),
    toLoc (ofLoc ((a, u, c), (b, v, d))) = ((a, u, c), (b, v, d)) := by
  decide +kernel

theorem ofLoc_toLoc (x : Coord) : ofLoc (toLoc x) = x := by
  obtain ⟨δ, d, ⟨b, lam⟩, ⟨w, r⟩⟩ := x
  exact ofLoc_toLoc_aux δ d b lam w r

theorem toLoc_ofLoc (ℓ : Loc) : toLoc (ofLoc ℓ) = ℓ := by
  obtain ⟨⟨a, u, c⟩, ⟨b, v, d⟩⟩ := ℓ
  exact toLoc_ofLoc_aux a u c b v d

/-- The change of coordinates on the local configurations. -/
def coordEquiv : Coord ≃ Loc := ⟨toLoc, ofLoc, ofLoc_toLoc, toLoc_ofLoc⟩

/-- When the two sign vectors have the same quadratic part, each row
`h` has one nonzero variable, and its sign is an affine character of `h`. -/
theorem psi_toLoc_zero : ∀ (d b : ZMod 2) (lam w : F2) (r : ZMod 2) (h i : F2),
    psi (toLoc (0, d, (b, lam), (w, r))) (h, i) =
      if i = lam + bm b (J0 h) then 4 * sg (dot w h + r) else 0 := by
  decide +kernel

/-- When the two sign vectors have different quadratic parts, all sixteen
variables are `±2`, with an exponent that is linear in `(b, λ, w, r)`. -/
theorem psi_toLoc_one : ∀ (d b : ZMod 2) (lam w : F2) (r : ZMod 2) (h i : F2),
    psi (toLoc (1, d, (b, lam), (w, r))) (h, i) =
      2 * sg (dot (J0 lam) i + dot w h + r + b * dot i h) := by
  decide +kernel

/-- **Nonnegative mixed moments.** Every monomial in the sixteen variables
has a nonnegative sum over the local configurations. -/
theorem sum_prod_psi_nonneg (m : Multiset (F2 × F2)) :
    0 ≤ ∑ ℓ : Loc, (m.map (psi ℓ)).prod := by
  rw [← Equiv.sum_comp coordEquiv, Fintype.sum_prod_type, sum_zmod_two]
  refine add_nonneg ?_ ?_
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun d _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun bl _ => ?_
    obtain ⟨b, lam⟩ := bl
    have hform : ∀ wr : F2 × ZMod 2,
        (m.map (psi (coordEquiv (0, d, (b, lam), wr)))).prod =
          (m.map fun k : F2 × F2 => if k.2 = lam + bm b (J0 k.1) then (4 : ℤ) else 0).prod *
            (m.map fun k : F2 × F2 => sg (dot wr.1 k.1 + wr.2)).prod := by
      intro wr
      obtain ⟨w, r⟩ := wr
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      obtain ⟨h, i⟩ := k
      change psi (toLoc (0, d, (b, lam), (w, r))) (h, i) = _
      rw [psi_toLoc_zero]
      split_ifs <;> simp
    simp_rw [hform]
    rw [← Finset.mul_sum]
    refine mul_nonneg (Multiset.prod_nonneg ?_) (sum_nonneg_of_mul _ ?_)
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hz
      split_ifs <;> norm_num
    · intro y y'
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      rw [← sg_add]
      congr 1
      simp only [dot, Prod.fst_add, Prod.snd_add]
      ring
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun d _ => ?_
    have hform : ∀ y : (ZMod 2 × F2) × (F2 × ZMod 2),
        (m.map (psi (coordEquiv (1, d, y)))).prod =
          (m.map fun _ : F2 × F2 => (2 : ℤ)).prod *
            (m.map fun k : F2 × F2 =>
              sg (dot (J0 y.1.2) k.2 + dot y.2.1 k.1 + y.2.2 + y.1.1 * dot k.2 k.1)).prod := by
      intro y
      obtain ⟨⟨b, lam⟩, ⟨w, r⟩⟩ := y
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      obtain ⟨h, i⟩ := k
      change psi (toLoc (1, d, (b, lam), (w, r))) (h, i) = _
      rw [psi_toLoc_one]
    simp_rw [hform]
    rw [← Finset.mul_sum]
    refine mul_nonneg (Multiset.prod_nonneg ?_) (sum_nonneg_of_mul _ ?_)
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hz
      norm_num
    · intro y y'
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      rw [← sg_add]
      congr 1
      simp only [dot, J0, Prod.fst_add, Prod.snd_add]
      ring

end HigherVoa.Ising
