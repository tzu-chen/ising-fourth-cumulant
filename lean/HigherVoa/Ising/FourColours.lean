module

public import HigherVoa.Ising.Walsh

/-!
# The inequality at a fixed total

Proposition 3.1 of the manuscript, equations (11) and (12).

A total is a family of edge copies `ends : ι → Sym2 V` without loops. The
four colours are the points of the plane `F2`, and the four marks are `x a`
for `a : F2`, repeated or not. A pattern `P : F2 → F2` gives the mark `a`
the colour `P a`. The colourings counted for `P` are those in which the
copies of each colour have as odd sites the sites that carry an odd number
of marks of that colour.

The proof follows the manuscript. Every vertex carries two sign vectors on
`F2`. The sum `Xi`, over these, of the product over the edge copies of the
scalar products of the sixteen variables of `Walsh.lean` at the two ends,
with the insertions `ψ_{0,a}` at the marks, is computed twice. In the
sixteen variables it is a sum of products over the vertices of the
nonnegative sums of `Ising.sum_prod_psi_nonneg`. In the sign vectors it is a
positive multiple of the sum over the patterns of the weight of the pattern
times the square of its number of colourings. A pattern with an odd number
of marks in some colour has no colouring, the four constant patterns have
total weight `-4`, and the patterns of each pairing have total weight `4`.

The marks may coincide. The manuscript takes four distinct marks and treats
coincidences afterwards by leaves; with the statements below that step is
not needed.

## Main statements

* `Ising.sum_ow_ncol_nonneg`: the weighted sum of the squares of the numbers
  of colourings over the patterns is nonnegative.
* `Ising.sum_ow_ncol`: this sum is four times the squares for the three
  pairings less the square for all four marks in one colour.
* `Ising.sq_lineCount_le`: `L² ≤ ∑_π R_π²`, the first part of (11).
* `Ising.meetCount_swap`, `Ising.meetCount_rotate`: the meeting count `T` is
  the same for the three pairings.
* `Ising.pairCount_sum_sub`: `∑_π R_π - L = 2 T`.
* `Ising.sum_pairCount_sub_mul_le`: the second part of (11).
* `Ising.pairCount_mul_le`: `R_π R_π' ≤ T (R_π + R_π')`, equation (12).
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### The four points of the plane -/

theorem F2_cases : ∀ a : F2, a = (0, 0) ∨ a = (0, 1) ∨ a = (1, 0) ∨ a = (1, 1) := by decide

theorem funext_F2 {α : Type*} {f g : F2 → α} (h₀₀ : f (0, 0) = g (0, 0))
    (h₀₁ : f (0, 1) = g (0, 1)) (h₁₀ : f (1, 0) = g (1, 0)) (h₁₁ : f (1, 1) = g (1, 1)) :
    f = g := by
  funext a
  rcases F2_cases a with rfl | rfl | rfl | rfl <;> assumption

theorem prod_zmod_two {M : Type*} [CommMonoid M] (g : ZMod 2 → M) : ∏ x, g x = g 0 * g 1 :=
  Fin.prod_univ_two g

theorem prod_F2 {M : Type*} [CommMonoid M] (f : F2 → M) :
    ∏ p, f p = f (0, 0) * f (0, 1) * f (1, 0) * f (1, 1) := by
  rw [Fintype.prod_prod_type, prod_zmod_two, prod_zmod_two, prod_zmod_two, ← mul_assoc]

/-- Two distinct points can be moved to two given distinct points. -/
theorem exists_perm_two {α : Type*} [DecidableEq α] {p p' a b : α} (hp : p ≠ p')
    (hab : a ≠ b) : ∃ e : α ≃ α, e p = a ∧ e p' = b := by
  refine ⟨(Equiv.swap p a).trans (Equiv.swap (Equiv.swap p a p') b), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hab
    intro h
    exact hp ((Equiv.swap p a).injective ((Equiv.swap_apply_left p a).trans h))
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-- The parity of a sum of four bits. -/
theorem odd_bits_iff (A₁ A₂ A₃ A₄ : Prop) [Decidable A₁] [Decidable A₂] [Decidable A₃]
    [Decidable A₄] :
    Odd ((if A₁ then (1 : ℕ) else 0) + (if A₂ then 1 else 0) + (if A₃ then 1 else 0) +
        (if A₄ then 1 else 0)) ↔ Xor (Xor (Xor A₁ A₂) A₃) A₄ := by
  by_cases h₁ : A₁ <;> by_cases h₂ : A₂ <;> by_cases h₃ : A₃ <;> by_cases h₄ : A₄ <;>
    simp +decide [h₁, h₂, h₃, h₄, Xor]

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem mem_ite_singleton {c : Prop} [Decidable c] {y z : V} :
    z ∈ (if c then ({y} : Finset V) else ∅) ↔ (c ∧ y = z) := by
  split_ifs with h <;> simp [h, eq_comm]

theorem symmDiff_empty_right (X : Finset V) : X ∆ ∅ = X := by
  ext z; simp [mem_symmDiff]

theorem symmDiff_empty_left (X : Finset V) : (∅ : Finset V) ∆ X = X := by
  ext z; simp [mem_symmDiff]

/-! ### Patterns of the four marks -/

/-- The number of the marks of the colour `q` at the site `z`, when the mark
`a` is at `x a` and has the colour `P a`. -/
def mcount (x : F2 → V) (P : F2 → F2) (q : F2) (z : V) : ℕ := #{a | P a = q ∧ x a = z}

/-- The sites that carry an odd number of marks of the colour `q`. -/
def srcPat (x : F2 → V) (P : F2 → F2) (q : F2) : Finset V :=
  {z ∈ univ.image x | Odd (mcount x P q z)}

theorem mem_srcPat {x : F2 → V} {P : F2 → F2} {q : F2} {z : V} :
    z ∈ srcPat x P q ↔ Odd (mcount x P q z) := by
  rw [srcPat, mem_filter, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < mcount x P q z := h.pos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at ha
  exact mem_image.mpr ⟨a, mem_univ _, ha.2.2⟩

/-- The number of odd sites of a colour has the parity of the number of its
marks. -/
theorem odd_card_srcPat (x : F2 → V) (P : F2 → F2) (q : F2) :
    Odd #(srcPat x P q) ↔ Odd #{a | P a = q} := by
  have h1 : #{a | P a = q} = ∑ z ∈ univ.image x, mcount x P q z := by
    rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := univ.image x)
      (fun a _ => mem_coe.mpr (mem_image_of_mem x (mem_univ a)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mcount, Finset.filter_filter]
  rw [h1, Finset.odd_sum_iff_odd_card_odd]
  rfl

/-- The odd sites of a colour as a symmetric difference over the four
marks. -/
theorem srcPat_eq (x : F2 → V) (P : F2 → F2) (q : F2) :
    srcPat x P q =
      (if P (0, 0) = q then {x (0, 0)} else ∅) ∆ (if P (0, 1) = q then {x (0, 1)} else ∅) ∆
        (if P (1, 0) = q then {x (1, 0)} else ∅) ∆ (if P (1, 1) = q then {x (1, 1)} else ∅) := by
  ext z
  rw [mem_srcPat, mcount, Finset.card_filter, sum_F2]
  simp only [mem_symmDiff, mem_ite_singleton]
  exact odd_bits_iff _ _ _ _

/-- All four marks in the colour `(0, 1)`. -/
def patL : F2 → F2 := fun _ => (0, 1)

/-- The marks `(0, 0), (0, 1)` in the colour `(0, 0)` and the marks
`(1, 0), (1, 1)` in the colour `(0, 1)`. -/
def pat₁ : F2 → F2 := fun a => (0, a.1)

/-- The marks `(0, 0), (1, 0)` in the colour `(0, 0)` and the marks
`(0, 1), (1, 1)` in the colour `(0, 1)`. -/
def pat₂ : F2 → F2 := fun a => (0, a.2)

/-- The marks `(0, 0), (1, 1)` in the colour `(0, 0)` and the marks
`(0, 1), (1, 0)` in the colour `(0, 1)`. -/
def pat₃ : F2 → F2 := fun a => (0, a.1 + a.2)

theorem srcPat_patL (x : F2 → V) :
    srcPat x patL = pairSrc (0, 0) (0, 1) ∅
      ({x (0, 0)} ∆ {x (0, 1)} ∆ {x (1, 0)} ∆ {x (1, 1)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc]

theorem srcPat_pat₁ (x : F2 → V) :
    srcPat x pat₁ = pairSrc (0, 0) (0, 1) ({x (0, 0)} ∆ {x (0, 1)})
      ({x (1, 0)} ∆ {x (1, 1)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc, symmDiff_empty_left, symmDiff_empty_right]

theorem srcPat_pat₂ (x : F2 → V) :
    srcPat x pat₂ = pairSrc (0, 0) (0, 1) ({x (0, 0)} ∆ {x (1, 0)})
      ({x (0, 1)} ∆ {x (1, 1)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc, symmDiff_empty_left, symmDiff_empty_right]

theorem srcPat_pat₃ (x : F2 → V) :
    srcPat x pat₃ = pairSrc (0, 0) (0, 1) ({x (0, 0)} ∆ {x (1, 1)})
      ({x (0, 1)} ∆ {x (1, 0)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc, symmDiff_empty_left, symmDiff_empty_right]

/-- Four marks as a function on the plane. -/
def marks (i j k l : V) : F2 → V := fun a =>
  if a = (0, 0) then i else if a = (0, 1) then j else if a = (1, 0) then k else l

omit [DecidableEq V] in
theorem marks_zero_zero (i j k l : V) : marks i j k l (0, 0) = i := rfl

omit [DecidableEq V] in
theorem marks_zero_one (i j k l : V) : marks i j k l (0, 1) = j := rfl

omit [DecidableEq V] in
theorem marks_one_zero (i j k l : V) : marks i j k l (1, 0) = k := rfl

omit [DecidableEq V] in
theorem marks_one_one (i j k l : V) : marks i j k l (1, 1) = l := rfl

/-! ### Numbers of colourings -/

section Counts

variable {ι : Type*} [DecidableEq ι]

/-- The number of odd sites of a set of copies is even. -/
theorem even_card_src {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (I : Finset ι) :
    Even #(src ends I) := by
  obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends I
  rw [← hb]
  have hF' : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.mp (hF he)
    exact hnd i
  have h := even_card_bdry_inter hF' (C := F.biUnion Sym2.toFinset) (by
    intro a b hab
    have ha : a ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨s(a, b), hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)⟩
    have hb' : b ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨s(a, b), hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)⟩
    exact ⟨fun _ => hb', fun _ => ha⟩)
  have hsub : bdry F ⊆ F.biUnion Sym2.toFinset := Finset.filter_subset _ _
  rwa [Finset.inter_eq_left.mpr hsub] at h

variable [Fintype ι]

/-- The number of colourings for the pattern `P` of the marks. -/
def ncol (ends : ι → Sym2 V) (x : F2 → V) (P : F2 → F2) : ℕ := #(colourings ends (srcPat x P))

/-- The number of colourings does not see a relabelling of the colours. -/
theorem ncol_comp (ends : ι → Sym2 V) (x : F2 → V) (e : F2 ≃ F2) (P : F2 → F2) :
    ncol ends x (fun a => e (P a)) = ncol ends x P := by
  have h := sum_colourings_comp ends e (srcPat x fun a => e (P a)) (fun _ => (1 : ℝ))
  have hs : (fun q => srcPat x (fun a => e (P a)) (e q)) = srcPat x P := by
    funext q
    ext z
    simp [mem_srcPat, mcount]
  rw [hs] at h
  have h' : (#(colourings ends (srcPat x P)) : ℝ) =
      #(colourings ends (srcPat x fun a => e (P a))) := by
    simpa using h
  unfold ncol
  exact_mod_cast h'.symm

/-- A pattern with an odd number of marks in some colour has no colouring. -/
theorem ncol_eq_zero {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V)
    {P : F2 → F2} {q : F2} (h : Odd #{a | P a = q}) : ncol ends x P = 0 := by
  unfold ncol
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  have h1 := mem_colourings.mp hc q
  have h2 := even_card_src hnd (cls c q)
  rw [h1] at h2
  exact Nat.not_even_iff_odd.mpr ((odd_card_srcPat x P q).mpr h) h2

theorem ncol_const (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (0, 1))
    (h₂ : P (0, 0) = P (1, 0)) (h₃ : P (0, 0) = P (1, 1)) : ncol ends x P = ncol ends x patL := by
  rw [← ncol_comp ends x (Equiv.swap (P (0, 0)) (0, 1)) P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact Equiv.swap_apply_left _ _
  · rw [← h₁]; exact Equiv.swap_apply_left _ _
  · rw [← h₂]; exact Equiv.swap_apply_left _ _
  · rw [← h₃]; exact Equiv.swap_apply_left _ _

theorem ncol_pair₁ (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (0, 1))
    (h₂ : P (1, 0) = P (1, 1)) (h₃ : P (0, 0) ≠ P (1, 0)) : ncol ends x P = ncol ends x pat₁ := by
  obtain ⟨e, he, he'⟩ := exists_perm_two h₃ (show ((0, 0) : F2) ≠ (0, 1) by decide)
  rw [← ncol_comp ends x e P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact he
  · rw [← h₁]; exact he
  · exact he'
  · rw [← h₂]; exact he'

theorem ncol_pair₂ (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (1, 0))
    (h₂ : P (0, 1) = P (1, 1)) (h₃ : P (0, 0) ≠ P (0, 1)) : ncol ends x P = ncol ends x pat₂ := by
  obtain ⟨e, he, he'⟩ := exists_perm_two h₃ (show ((0, 0) : F2) ≠ (0, 1) by decide)
  rw [← ncol_comp ends x e P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact he
  · exact he'
  · rw [← h₁]; exact he
  · rw [← h₂]; exact he'

theorem ncol_pair₃ (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (1, 1))
    (h₂ : P (0, 1) = P (1, 0)) (h₃ : P (0, 0) ≠ P (0, 1)) : ncol ends x P = ncol ends x pat₃ := by
  obtain ⟨e, he, he'⟩ := exists_perm_two h₃ (show ((0, 0) : F2) ≠ (0, 1) by decide)
  rw [← ncol_comp ends x e P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact he
  · exact he'
  · rw [← h₂]; exact he'
  · rw [← h₁]; exact he

end Counts

/-! ### The sum over the sign vectors, in the sixteen variables -/

section Vertex

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The scalar product of the sixteen variables at the two ends of an edge. -/
theorem sum_prod_psi_edge (ω : V → Loc) {e : Sym2 V} (he : ¬ e.IsDiag) :
    ∑ k, ∏ y ∈ e.toFinset, psi (ω y) k =
      4 * ((∑ p, ∏ y ∈ e.toFinset, sv (ω y).1 p) * ∑ p, ∏ y ∈ e.toFinset, sv (ω y).2 p) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
    simp only [Sym2.toFinset_mk_eq, Finset.prod_pair hab]
    exact sum_psi_mul_psi (ω a) (ω b)

/-- The product over the edge copies, expanded in the two sign vectors: each
copy chooses a colour for the first vector and a colour for the second. -/
theorem prod_edges_psi (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (ω : V → Loc) :
    ∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k =
      4 ^ Fintype.card ι *
        ((∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).1 (c i)) *
          ∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).2 (c i)) := by
  have h : ∀ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k =
      4 * ((∑ p, ∏ y ∈ (ends i).toFinset, sv (ω y).1 p) *
        ∑ p, ∏ y ∈ (ends i).toFinset, sv (ω y).2 p) := fun i => sum_prod_psi_edge ω (hnd i)
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq V] in
/-- The insertions at the marks, expanded in the two sign vectors: each mark
chooses one colour, the same for both vectors. -/
theorem prod_marks_psi (x : F2 → V) (ω : V → Loc) :
    ∏ a, psi (ω (x a)) (0, a) =
      ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) *
        ((∏ a, sv (ω (x a)).1 (P a)) * ∏ a, sv (ω (x a)).2 (P a)) := by
  simp_rw [psi_zero]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- Evenness of all the degrees is the condition on the odd sites of the
colours. -/
theorem even_iff_mem_colourings (ends : ι → Sym2 V) (x : F2 → V) (c : ι → F2) (P : F2 → F2) :
    (∀ y p, Even (cdeg ends (cls c p) y + mcount x P p y)) ↔
      c ∈ colourings ends (srcPat x P) := by
  rw [mem_colourings]
  constructor
  · intro h q
    ext y
    rw [mem_src, mem_srcPat, ← Nat.even_add']
    exact h y q
  · intro h y q
    rw [Nat.even_add', ← mem_src, ← mem_srcPat, h q]

variable [Fintype V]

omit [DecidableEq ι] [Fintype ι] in
/-- A sum over the configurations of a product of local terms is the product
of the local sums. -/
theorem sum_pi_prod {R : Type*} [CommSemiring R] {S : Type*} [Fintype S] (g : V → S → R) :
    ∑ ω : V → S, ∏ y, g y (ω y) = ∏ y, ∑ ℓ, g y ℓ := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq ι] [Fintype ι] in
/-- A sum over pairs of configurations of a product of a term in each is the
product of the two sums. -/
theorem sum_arrow_prod {R : Type*} [CommSemiring R] {S T : Type*} [Fintype S] [Fintype T]
    (F : (V → S) → R) (G : (V → T) → R) :
    ∑ ω : V → S × T, F (fun y => (ω y).1) * G (fun y => (ω y).2) = (∑ σ, F σ) * ∑ τ, G τ := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => S) fun _ => T) _ _
    fun ω => rfl

omit [DecidableEq ι] in
/-- A product over the edge copies of terms at their ends, sorted by
vertex. -/
theorem prod_edges_eq_prod_vertices {R : Type*} [CommMonoid R] (ends : ι → Sym2 V)
    (f : ι → V → R) :
    ∏ i, ∏ y ∈ (ends i).toFinset, f i y = ∏ y, ∏ i with y ∈ ends i, f i y := by
  refine Finset.prod_comm' fun i y => ?_
  simp

/-- A product over the marks, sorted by vertex. -/
theorem prod_marks_eq_prod_vertices {R : Type*} [CommMonoid R] (x : F2 → V) (f : F2 → V → R) :
    ∏ a, f a (x a) = ∏ y, ∏ a with x a = y, f a y := by
  rw [← Finset.prod_fiberwise univ x fun a => f a (x a)]
  refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

/-- The sum, over two sign vectors at every vertex, of the product over the
edge copies of the scalar products of the sixteen variables at the two ends,
with the insertions `ψ_{0,a}` at the four marks. -/
def Xi (ends : ι → Sym2 V) (x : F2 → V) : ℤ :=
  ∑ ω : V → Loc, (∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k) * ∏ a, psi (ω (x a)) (0, a)

/-- Expanded in the sixteen variables, the sum is a sum of products over the
vertices of nonnegative local sums. -/
theorem Xi_nonneg (ends : ι → Sym2 V) (x : F2 → V) : 0 ≤ Xi ends x := by
  have h1 : ∀ ω : V → Loc,
      (∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k) * ∏ a, psi (ω (x a)) (0, a) =
        ∑ kk : ι → F2 × F2, ∏ y, ((∏ i with y ∈ ends i, psi (ω y) (kk i)) *
          ∏ a with x a = y, psi (ω y) (0, a)) := by
    intro ω
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [prod_edges_eq_prod_vertices ends fun i y => psi (ω y) (kk i),
      prod_marks_eq_prod_vertices x fun a y => psi (ω y) (0, a), ← Finset.prod_mul_distrib]
  unfold Xi
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun kk _ => ?_
  rw [sum_pi_prod fun y ℓ => (∏ i with y ∈ ends i, psi ℓ (kk i)) *
    ∏ a with x a = y, psi ℓ (0, a)]
  refine Finset.prod_nonneg fun y _ => ?_
  have h2 := sum_prod_psi_nonneg ((univ.filter fun i => y ∈ ends i).val.map kk +
    (univ.filter fun a => x a = y).val.map fun a => ((0 : F2), a))
  refine le_of_le_of_eq h2 (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
  rfl

/-! ### The same sum in the sign vectors -/

/-- The sum over one sign vector at every vertex of the product of its signs
along the copies, in the colours `c`, and at the marks, in the colours `P`. -/
def signSum (ends : ι → Sym2 V) (x : F2 → V) (c : ι → F2) (P : F2 → F2) : ℤ :=
  ∑ σ : V → Par, (∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) * ∏ a, sv (σ (x a)) (P a)

omit [DecidableEq ι] in
/-- The sum over the sign vectors keeps the colourings in which every site
has an even degree in every colour, the marks included. -/
theorem signSum_eq (ends : ι → Sym2 V) (x : F2 → V) (c : ι → F2) (P : F2 → F2) :
    signSum ends x c P =
      if ∀ y p, Even (cdeg ends (cls c p) y + mcount x P p y) then 16 ^ Fintype.card V
      else 0 := by
  have h : ∀ σ : V → Par,
      (∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) * ∏ a, sv (σ (x a)) (P a) =
        ∏ y, ∏ p, sv (σ y) p ^ (cdeg ends (cls c p) y + mcount x P p y) := by
    intro σ
    rw [prod_edges_eq_prod_vertices ends fun i y => sv (σ y) (c i),
      prod_marks_eq_prod_vertices x fun a y => sv (σ y) (P a), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [← Finset.prod_fiberwise' _ c fun p => sv (σ y) p,
      ← Finset.prod_fiberwise' _ P fun p => sv (σ y) p, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have e1 : #{i ∈ ({i | y ∈ ends i} : Finset ι) | c i = p} = cdeg ends (cls c p) y := by
      rw [cdeg, cls, Finset.filter_comm]
    have e2 : #{a ∈ ({a | x a = y} : Finset F2) | P a = p} = mcount x P p y := by
      rw [mcount, Finset.filter_comm, Finset.filter_filter]
    rw [Finset.prod_const, Finset.prod_const, ← pow_add, e1, e2]
  unfold signSum
  simp_rw [h]
  rw [sum_pi_prod fun y π => ∏ p, sv π p ^ (cdeg ends (cls c p) y + mcount x P p y)]
  simp_rw [sum_prod_sv_pow]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]

/-- Summed over the colours of the copies, the sign sums count the
colourings of the pattern. -/
theorem sum_signSum (ends : ι → Sym2 V) (x : F2 → V) (P : F2 → F2) :
    ∑ c : ι → F2, signSum ends x c P = 16 ^ Fintype.card V * (ncol ends x P : ℤ) := by
  simp_rw [signSum_eq, even_iff_mem_colourings]
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  exact mul_comm _ _

/-- Expanded in the sign vectors, the sum is a multiple of the sum over the
patterns of the weight of the pattern times the square of a sum of sign
sums. -/
theorem Xi_eq (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    Xi ends x = 4 ^ Fintype.card ι * ∑ P : F2 → F2,
      (∏ a, sg (qf a + dot a (P a))) * (∑ c : ι → F2, signSum ends x c P) ^ 2 := by
  have h : ∀ ω : V → Loc,
      (∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k) * ∏ a, psi (ω (x a)) (0, a) =
        4 ^ Fintype.card ι * ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) *
          (((∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).1 (c i)) *
              ∏ a, sv (ω (x a)).1 (P a)) *
            ((∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).2 (c i)) *
              ∏ a, sv (ω (x a)).2 (P a))) := by
    intro ω
    rw [prod_edges_psi ends hnd ω, prod_marks_psi x ω, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have hs : ∀ P : F2 → F2,
      ∑ σ : V → Par, (∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) *
        ∏ a, sv (σ (x a)) (P a) = ∑ c : ι → F2, signSum ends x c P := by
    intro P
    unfold signSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_mul _ _ _
  unfold Xi
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [sq, ← hs P]
  exact sum_arrow_prod
    (fun σ : V → Par => (∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) *
      ∏ a, sv (σ (x a)) (P a))
    (fun σ : V → Par => (∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) *
      ∏ a, sv (σ (x a)) (P a))

/-- The weighted sum of the squares of the numbers of colourings over the
patterns is nonnegative, on a finite vertex set. -/
theorem sum_ow_ncol_nonneg_of_fintype (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x : F2 → V) :
    0 ≤ ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 := by
  have h := Xi_nonneg ends x
  rw [Xi_eq ends hnd x] at h
  have h' : ∑ P : F2 → F2,
      (∏ a, sg (qf a + dot a (P a))) * (∑ c : ι → F2, signSum ends x c P) ^ 2 =
        (16 ^ Fintype.card V) ^ 2 *
          ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [sum_signSum]
    ring
  rw [h'] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (by positivity))
    (by positivity)

end Vertex

/-! ### From a finite vertex type to any vertex type -/

section Transfer

variable {ι : Type*} [DecidableEq ι] {V' : Type*} [DecidableEq V']

omit [DecidableEq ι] in
theorem cdeg_map {g : V' → V} (hg : Function.Injective g) (ends' : ι → Sym2 V')
    (I : Finset ι) (y : V') : cdeg (fun i => (ends' i).map g) I (g y) = cdeg ends' I y := by
  unfold cdeg
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, hga⟩
    rwa [← hg hga]
  · exact fun h => ⟨y, h, rfl⟩

omit [DecidableEq ι] [DecidableEq V'] in
theorem cdeg_map_of_forall_ne {g : V' → V} (ends' : ι → Sym2 V') (I : Finset ι) {z : V}
    (hz : ∀ y, g y ≠ z) : cdeg (fun i => (ends' i).map g) I z = 0 := by
  unfold cdeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  obtain ⟨a, -, ha⟩ := Sym2.mem_map.mp h
  exact hz a ha

omit [DecidableEq ι] in
/-- The odd sites of copies carried along an injection. -/
theorem src_map {g : V' → V} (hg : Function.Injective g) (ends' : ι → Sym2 V')
    (I : Finset ι) : src (fun i => (ends' i).map g) I = (src ends' I).image g := by
  ext z
  rw [mem_src, mem_image]
  constructor
  · intro h
    by_cases hz : ∃ y, g y = z
    · obtain ⟨y, rfl⟩ := hz
      rw [cdeg_map hg] at h
      exact ⟨y, mem_src.mpr h, rfl⟩
    · push Not at hz
      rw [cdeg_map_of_forall_ne ends' I hz] at h
      exact absurd h (by decide)
  · rintro ⟨y, hy, rfl⟩
    rw [cdeg_map hg]
    exact mem_src.mp hy

theorem mcount_map {g : V' → V} (hg : Function.Injective g) (x' : F2 → V') (P : F2 → F2)
    (q : F2) (y : V') : mcount (fun a => g (x' a)) P q (g y) = mcount x' P q y := by
  unfold mcount
  congr 1
  exact Finset.filter_congr fun a _ => and_congr_right fun _ => hg.eq_iff

/-- The odd sites of a pattern carried along an injection. -/
theorem srcPat_map {g : V' → V} (hg : Function.Injective g) (x' : F2 → V') (P : F2 → F2)
    (q : F2) : srcPat (fun a => g (x' a)) P q = (srcPat x' P q).image g := by
  ext z
  rw [mem_srcPat, mem_image]
  constructor
  · intro h
    have hpos : 0 < mcount (fun a => g (x' a)) P q z := h.pos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    rw [mem_filter] at ha
    obtain ⟨-, -, rfl⟩ := ha
    rw [mcount_map hg] at h
    exact ⟨x' a, mem_srcPat.mpr h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mcount_map hg]
    exact mem_srcPat.mp hy

variable [Fintype ι]

/-- The number of colourings is the same after an injection of the vertices. -/
theorem ncol_map {g : V' → V} (hg : Function.Injective g) (ends' : ι → Sym2 V')
    (x' : F2 → V') (P : F2 → F2) :
    ncol (fun i => (ends' i).map g) (fun a => g (x' a)) P = ncol ends' x' P := by
  unfold ncol
  congr 1
  ext c
  rw [mem_colourings, mem_colourings]
  refine forall_congr' fun q => ?_
  rw [src_map hg, srcPat_map hg]
  exact (Finset.image_injective hg).eq_iff

end Transfer

section Square

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem sum_ow_ncol_nonneg_of_subset (Λ : Finset V) (ends : ι → Sym2 V)
    (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) (hΛ : ∀ i, ∀ a ∈ ends i, a ∈ Λ)
    (hx : ∀ a, x a ∈ Λ) :
    0 ≤ ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 := by
  obtain ⟨ends', rfl⟩ : ∃ ends' : ι → Sym2 {a // a ∈ Λ},
      (fun i => (ends' i).map Subtype.val) = ends :=
    ⟨fun i => (ends i).attachWith (hΛ i), funext fun i => Sym2.attachWith_map_subtypeVal (hΛ i)⟩
  obtain ⟨x', rfl⟩ : ∃ x' : F2 → {a // a ∈ Λ}, (fun a => (x' a : V)) = x :=
    ⟨fun a => ⟨x a, hx a⟩, rfl⟩
  simp_rw [ncol_map Subtype.val_injective]
  exact sum_ow_ncol_nonneg_of_fintype ends' (fun i h => hnd i h.map) x'

/-- **The sign of the sum over the patterns.** The sum over the patterns of
the weight of the pattern times the square of its number of colourings is
nonnegative. -/
theorem sum_ow_ncol_nonneg (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    0 ≤ ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 :=
  sum_ow_ncol_nonneg_of_subset ((univ.biUnion fun i => (ends i).toFinset) ∪ univ.image x)
    ends hnd x
    (fun i _ ha =>
      mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, Sym2.mem_toFinset.mpr ha⟩))
    (fun a => mem_union_right _ (mem_image_of_mem x (mem_univ a)))

end Square

/-! ### The patterns sorted by type -/

/-- The colours of the four marks, in the order `(0, 0), (0, 1), (1, 0),
(1, 1)` of the marks. -/
abbrev Tup : Type := F2 × F2 × F2 × F2

/-- The colours of the marks as a function. -/
def tupInv (t : Tup) : F2 → F2 := fun a =>
  if a = (0, 0) then t.1 else if a = (0, 1) then t.2.1 else if a = (1, 0) then t.2.2.1
  else t.2.2.2

/-- A pattern is its four values. -/
def tupEquiv : (F2 → F2) ≃ Tup where
  toFun P := (P (0, 0), P (0, 1), P (1, 0), P (1, 1))
  invFun := tupInv
  left_inv _ := funext_F2 rfl rfl rfl rfl
  right_inv _ := rfl

theorem sum_patterns {M : Type*} [AddCommMonoid M] (g : Tup → M) :
    ∑ P : F2 → F2, g (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) = ∑ t, g t :=
  Fintype.sum_equiv tupEquiv _ _ fun _ => rfl

/-- All four marks have the same colour. -/
abbrev Dg (t : Tup) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2.1 ∧ t.1 = t.2.2.2

/-- The first two marks share a colour and the last two share another. -/
abbrev Pr₁ (t : Tup) : Prop := t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2 ∧ t.1 ≠ t.2.2.1

/-- The first and third marks share a colour and the other two share
another. -/
abbrev Pr₂ (t : Tup) : Prop := t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2 ∧ t.1 ≠ t.2.1

/-- The first and fourth marks share a colour and the other two share
another. -/
abbrev Pr₃ (t : Tup) : Prop := t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1 ∧ t.1 ≠ t.2.1

/-- Some colour has an odd number of marks. -/
abbrev OddF (t : Tup) : Prop :=
  ∃ q : F2, ((if t.1 = q then (1 : ℕ) else 0) + (if t.2.1 = q then 1 else 0) +
    (if t.2.2.1 = q then 1 else 0) + (if t.2.2.2 = q then 1 else 0)) % 2 = 1

/-- The weight of a pattern: the product of the Walsh signs of the marks. -/
def ow (t : Tup) : ℤ :=
  sg (qf (0, 0) + dot (0, 0) t.1) * sg (qf (0, 1) + dot (0, 1) t.2.1) *
    sg (qf (1, 0) + dot (1, 0) t.2.2.1) * sg (qf (1, 1) + dot (1, 1) t.2.2.2)

set_option synthInstance.maxSize 4096 in
/-- Every pattern is of exactly one of five types. -/
theorem classify : ∀ p₁ p₂ p₃ p₄ : F2,
    (Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄) ∧ OddF (p₁, p₂, p₃, p₄)) := by
  decide +kernel

/-- The four constant patterns have total weight `-4`. -/
theorem sum_ow_Dg : ∑ t : Tup, (if Dg t then ow t else 0) = -4 := by decide +kernel

/-- The patterns of each pairing have total weight `4`. -/
theorem sum_ow_Pr₁ : ∑ t : Tup, (if Pr₁ t then ow t else 0) = 4 := by decide +kernel

theorem sum_ow_Pr₂ : ∑ t : Tup, (if Pr₂ t then ow t else 0) = 4 := by decide +kernel

theorem sum_ow_Pr₃ : ∑ t : Tup, (if Pr₃ t then ow t else 0) = 4 := by decide +kernel

section Sorted

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The sum over the patterns.** The weighted sum of the squares of the
numbers of colourings is four times the squares for the three pairings less
the square for all four marks in one colour. -/
theorem sum_ow_ncol (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 =
      4 * ((ncol ends x pat₁ : ℤ) ^ 2 + (ncol ends x pat₂ : ℤ) ^ 2 +
        (ncol ends x pat₃ : ℤ) ^ 2 - (ncol ends x patL : ℤ) ^ 2) := by
  have hpt : ∀ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 =
      (if Dg (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x patL : ℤ) ^ 2 +
        (if Pr₁ (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x pat₁ : ℤ) ^ 2 +
        (if Pr₂ (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x pat₂ : ℤ) ^ 2 +
        (if Pr₃ (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x pat₃ : ℤ) ^ 2 := by
    intro P
    have how : ∏ a, sg (qf a + dot a (P a)) = ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) :=
      prod_F2 _
    rw [how]
    rcases classify (P (0, 0)) (P (0, 1)) (P (1, 0)) (P (1, 1)) with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3, q, hq⟩
    · rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        ncol_const ends x h0.1 h0.2.1 h0.2.2]
      ring
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
        ncol_pair₁ ends x h1.1 h1.2.1 h1.2.2]
      ring
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h3,
        ncol_pair₂ ends x h2.1 h2.2.1 h2.2.2]
      ring
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
        ncol_pair₃ ends x h3.1 h3.2.1 h3.2.2]
      ring
    · have hodd : Odd #{a | P a = q} := by
        rw [Finset.card_filter, sum_F2, Nat.odd_iff]
        exact hq
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
        ncol_eq_zero hnd x hodd]
      simp
  have hD := sum_patterns fun t => if Dg t then ow t else 0
  have h1 := sum_patterns fun t => if Pr₁ t then ow t else 0
  have h2 := sum_patterns fun t => if Pr₂ t then ow t else 0
  have h3 := sum_patterns fun t => if Pr₃ t then ow t else 0
  rw [Finset.sum_congr rfl fun P _ => hpt P, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hD, h1, h2, h3, sum_ow_Dg, sum_ow_Pr₁, sum_ow_Pr₂, sum_ow_Pr₃]
  ring

/-- The square inequality for the four canonical patterns. -/
theorem sq_ncol_patL_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    ncol ends x patL ^ 2 ≤ ncol ends x pat₁ ^ 2 + ncol ends x pat₂ ^ 2 + ncol ends x pat₃ ^ 2 := by
  have h := sum_ow_ncol_nonneg ends hnd x
  rw [sum_ow_ncol ends hnd x] at h
  have h' : (ncol ends x patL : ℤ) ^ 2 ≤
      (ncol ends x pat₁ : ℤ) ^ 2 + (ncol ends x pat₂ : ℤ) ^ 2 + (ncol ends x pat₃ : ℤ) ^ 2 := by
    linarith
  exact_mod_cast h'

end Sorted

/-! ### Proposition 3.1 -/

section Total

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- `R`: the number of colourings with the marks `i, j` as the odd sites of
the first colour, the marks `k, l` as those of the second, and no odd site in
the other two. -/
def pairCount (ends : ι → Sym2 V) (i j k l : V) : ℝ :=
  #(colourings ends (pairSrc ((0, 0) : F2) (0, 1) ({i} ∆ {j}) ({k} ∆ {l}) fun _ => ∅))

/-- `L`: the number of colourings with the four marks as the odd sites of
one colour and no odd site in the other three. -/
def lineCount (ends : ι → Sym2 V) (i j k l : V) : ℝ :=
  #(colourings ends (pairSrc ((0, 0) : F2) (0, 1) ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) fun _ => ∅))

/-- `T`: the number of the colourings counted by `pairCount` in which the
four marks are together in the edges of the two colours with sources. -/
def meetCount (ends : ι → Sym2 V) (i j k l : V) : ℝ :=
  ∑ c ∈ colourings ends (pairSrc ((0, 0) : F2) (0, 1) ({i} ∆ {j}) ({k} ∆ {l}) fun _ => ∅),
    meetInd (occ ends c {(0, 0), (0, 1)}) i j k l

theorem meetCount_nonneg (ends : ι → Sym2 V) (i j k l : V) : 0 ≤ meetCount ends i j k l :=
  Finset.sum_nonneg fun _ _ => meetInd_nonneg _ _ _ _ _

/-- `R_π ≥ T`, the third part of (11). -/
theorem meetCount_le_pairCount (ends : ι → Sym2 V) (i j k l : V) :
    meetCount ends i j k l ≤ pairCount ends i j k l := by
  unfold meetCount pairCount
  rw [card_colourings_eq_sum]
  exact Finset.sum_le_sum fun _ _ => meetInd_le_one _ _ _ _ _

/-- The meeting count, counted among the colourings with all four marks in
one colour. -/
theorem meetCount_eq (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    meetCount ends i j k l =
      ∑ c ∈ colourings ends
          (pairSrc ((0, 0) : F2) (0, 1) ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) fun _ => ∅),
        meetInd (occ ends c {(0, 0), (0, 1)}) i j k l := by
  have h := sum_colourings_meetInd hnd (show ((0, 0) : F2) ≠ (0, 1) by decide) i j k l
    (fun _ => ∅) (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  unfold meetCount
  simpa only [mul_one] using h

/-- **The meeting count is common to the pairings**: the pairing `ik|jl`. -/
theorem meetCount_swap (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    meetCount ends i k j l = meetCount ends i j k l := by
  rw [meetCount_eq ends hnd i k j l, meetCount_eq ends hnd i j k l,
    symmDiff_right_comm ({i} : Finset V) {k} {j}]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold meetInd
  ring

/-- **The meeting count is common to the pairings**: the pairing `il|jk`. -/
theorem meetCount_rotate (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    meetCount ends i l j k = meetCount ends i j k l := by
  rw [meetCount_eq ends hnd i l j k, meetCount_eq ends hnd i j k l,
    symmDiff_right_comm ({i} : Finset V) {l} {j},
    symmDiff_right_comm ({i} ∆ {j} : Finset V) {l} {k}]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold meetInd
  ring

/-- `L = ∑_π R_π - 2 T`. -/
theorem pairCount_sum_sub (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    pairCount ends i j k l + pairCount ends i k j l + pairCount ends i l j k -
      lineCount ends i j k l = 2 * meetCount ends i j k l := by
  have h := sum_colourings_meet hnd (show ((0, 0) : F2) ≠ (0, 1) by decide) i j k l
    (fun _ => ∅) (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [← card_colourings_eq_sum, mul_one] at h
  exact h

/-- **The square inequality at a fixed total**, the first part of (11):
`L² ≤ ∑_π R_π²`. The marks may coincide. -/
theorem sq_lineCount_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    lineCount ends i j k l ^ 2 ≤
      pairCount ends i j k l ^ 2 + pairCount ends i k j l ^ 2 + pairCount ends i l j k ^ 2 := by
  have h := sq_ncol_patL_le ends hnd (marks i j k l)
  simp only [ncol, srcPat_patL, srcPat_pat₁, srcPat_pat₂, srcPat_pat₃, marks_zero_zero,
    marks_zero_one, marks_one_zero, marks_one_one] at h
  unfold lineCount pairCount
  exact_mod_cast h

/-- The second part of (11): `∑_{π<ρ} (R_π - T) (R_ρ - T) ≤ T²`. -/
theorem sum_pairCount_sub_mul_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (i j k l : V) :
    (pairCount ends i j k l - meetCount ends i j k l) *
          (pairCount ends i k j l - meetCount ends i j k l) +
        (pairCount ends i j k l - meetCount ends i j k l) *
          (pairCount ends i l j k - meetCount ends i j k l) +
        (pairCount ends i k j l - meetCount ends i j k l) *
          (pairCount ends i l j k - meetCount ends i j k l) ≤
      meetCount ends i j k l ^ 2 := by
  have hL := pairCount_sum_sub ends hnd i j k l
  have hsq := sq_lineCount_le ends hnd i j k l
  have hL' : lineCount ends i j k l = pairCount ends i j k l + pairCount ends i k j l +
      pairCount ends i l j k - 2 * meetCount ends i j k l := by linarith
  rw [hL'] at hsq
  nlinarith [hsq]

/-- **Equation (12)**: `R_π R_π' ≤ T (R_π + R_π')` for the pairings `ij|kl`
and `ik|jl` of four marks, repeated or not. -/
theorem pairCount_mul_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    pairCount ends i j k l * pairCount ends i k j l ≤
      meetCount ends i j k l * (pairCount ends i j k l + pairCount ends i k j l) := by
  have h1 := meetCount_le_pairCount ends i j k l
  have h2 := meetCount_le_pairCount ends i k j l
  have h3 := meetCount_le_pairCount ends i l j k
  rw [meetCount_swap ends hnd] at h2
  rw [meetCount_rotate ends hnd] at h3
  have hsum := sum_pairCount_sub_mul_le ends hnd i j k l
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3),
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3), hsum]

end Total

end HigherVoa.Ising
