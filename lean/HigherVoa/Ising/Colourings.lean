module

public import HigherVoa.Ising.Meeting

/-!
# Colourings of the copies of a fixed total

Counting and switching on the labelled copies of a fixed total, as in
Sections 2.1 and 3.1.

A total is a family of labelled copies of edges, `ends : ι → Sym2 V`. A
colouring `c : ι → κ` allocates each copy to a colour. The copies of one
colour have a set of odd sites, and `colourings ends A` is the set of
colourings in which colour `q` has the odd sites `A q`. All statements are
sums over such colourings of a weight `Φ c`, so that a count is the case
`Φ = 1` and the count with a connection is the case of an indicator.

## Main statements

* `Ising.exists_src_eq_iff`: a set of sources is feasible among given copies
  exactly when it is feasible among the edges they occupy.
* `Ising.sum_colourings_switch`: switching two colours along copies that
  join `u` and `v` in their union moves `u, v` between the two sets of
  sources.
* `Ising.sum_colourings_pair`: a colour with sources `x, y` and a second
  colour, against the second colour alone with `x` joined to `y`.
* `Ising.sum_colourings_meetInd`: the weight of the colourings in which the
  four marks are together is the same for a pairing and for the colourings
  with all four marks in one colour.
* `Ising.sum_colourings_meet`: the three pairings less the four-source
  colourings are twice the colourings in which the four marks are together.
  Repeated marks are allowed.
* `Ising.sum_colourings_comp`: the colours may be relabelled.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V] {ι : Type*} [DecidableEq ι]

/-! ### Copies of edges and their odd sites -/

/-- The number of the copies in `I` that contain the site `x`. -/
def cdeg (ends : ι → Sym2 V) (I : Finset ι) (x : V) : ℕ := #{i ∈ I | x ∈ ends i}

/-- The sites that lie on an odd number of the copies in `I`. -/
def src (ends : ι → Sym2 V) (I : Finset ι) : Finset V :=
  {x ∈ I.biUnion fun i => (ends i).toFinset | Odd (cdeg ends I x)}

omit [DecidableEq ι] in
theorem mem_src {ends : ι → Sym2 V} {I : Finset ι} {x : V} :
    x ∈ src ends I ↔ Odd (cdeg ends I x) := by
  rw [src, mem_filter, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < cdeg ends I x := h.pos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at hi
  exact mem_biUnion.mpr ⟨i, hi.1, Sym2.mem_toFinset.mpr hi.2⟩

omit [DecidableEq ι] in
@[simp] theorem src_empty (ends : ι → Sym2 V) : src ends (∅ : Finset ι) = ∅ := by
  ext x; simp [mem_src, cdeg]

theorem cdeg_union {ends : ι → Sym2 V} {I I' : Finset ι} (h : Disjoint I I') (x : V) :
    cdeg ends (I ∪ I') x = cdeg ends I x + cdeg ends I' x := by
  unfold cdeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem cdeg_symmDiff_add (ends : ι → Sym2 V) (I I' : Finset ι) (x : V) :
    cdeg ends (I ∆ I') x + 2 * cdeg ends (I ∩ I') x = cdeg ends I x + cdeg ends I' x := by
  have h1 : cdeg ends I x = cdeg ends (I \ I') x + cdeg ends (I ∩ I') x := by
    rw [← cdeg_union (Finset.disjoint_sdiff_inter I I'), Finset.sdiff_union_inter]
  have h2 : cdeg ends I' x = cdeg ends (I' \ I) x + cdeg ends (I ∩ I') x := by
    rw [Finset.inter_comm, ← cdeg_union (Finset.disjoint_sdiff_inter I' I),
      Finset.sdiff_union_inter]
  have h3 : cdeg ends (I ∆ I') x = cdeg ends (I \ I') x + cdeg ends (I' \ I) x := by
    rw [Finset.symmDiff_def, cdeg_union disjoint_sdiff_sdiff]
  omega

/-- The odd sites of a symmetric difference of sets of copies. -/
theorem src_symmDiff (ends : ι → Sym2 V) (I I' : Finset ι) :
    src ends (I ∆ I') = src ends I ∆ src ends I' := by
  ext x
  have h := cdeg_symmDiff_add ends I I' x
  simp only [mem_src, mem_symmDiff, Nat.odd_iff]
  omega

omit [DecidableEq ι] in
/-- Copies of distinct edges have the odd sites of the set of their edges. -/
theorem src_of_injOn {ends : ι → Sym2 V} {I : Finset ι} (h : Set.InjOn ends I) :
    src ends I = bdry (I.image ends) := by
  ext x
  have hcard : deg (I.image ends) x = cdeg ends I x := by
    unfold deg cdeg
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (h.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  rw [mem_src, mem_bdry, hcard]

omit [DecidableEq ι] in
theorem src_singleton (ends : ι → Sym2 V) (i : ι) : src ends {i} = bdry {ends i} := by
  rw [src_of_injOn (by simp), Finset.image_singleton]

/-- The odd sites of a set of copies are the odd sites of a set of edges
among those that the copies occupy. -/
theorem exists_bdry_eq_src (ends : ι → Sym2 V) (I : Finset ι) :
    ∃ F ⊆ I.image ends, bdry F = src ends I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert i I hi ih =>
    obtain ⟨F, hF, hb⟩ := ih
    refine ⟨{ends i} ∆ F, ?_, ?_⟩
    · refine symmDiff_subset_union.trans (union_subset ?_ ?_)
      · exact singleton_subset_iff.mpr (mem_image_of_mem _ (mem_insert_self _ _))
      · exact hF.trans (image_subset_image (subset_insert _ _))
    · have hins : insert i I = {i} ∆ I := by
        rw [(disjoint_singleton_left.mpr hi).symmDiff_eq_sup]
        rfl
      rw [bdry_symmDiff, hb, hins, src_symmDiff, src_singleton]

/-- A set of sources is feasible among the copies in `J` exactly when it is
feasible among the edges that these copies occupy. -/
theorem exists_src_eq_iff (ends : ι → Sym2 V) (J : Finset ι) (A : Finset V) :
    (∃ I ⊆ J, src ends I = A) ↔ ∃ F ∈ (J.image ends).powerset, bdry F = A := by
  constructor
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends I
    exact ⟨F, mem_powerset.mpr (hF.trans (image_subset_image hI)), hb⟩
  · rintro ⟨F, hF, rfl⟩
    rw [mem_powerset] at hF
    have hsurj : Set.SurjOn ends (J : Set ι) (F : Set (Sym2 V)) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hF he)
      exact ⟨i, hi, rfl⟩
    obtain ⟨I, hIJ, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ F hsurj
    exact ⟨I, by exact_mod_cast hIJ, by rw [src_of_injOn hinj, himg]⟩

/-! ### Colourings -/

section Colour

variable [Fintype ι] {κ : Type*} [DecidableEq κ]

/-- The copies of colour `p`. -/
def cls (c : ι → κ) (p : κ) : Finset ι := {i | c i = p}

omit [DecidableEq ι] in
@[simp] theorem mem_cls {c : ι → κ} {p : κ} {i : ι} : i ∈ cls c p ↔ c i = p := by
  simp [cls]

/-- The edges that carry a copy with a colour in `P`. -/
def occ (ends : ι → Sym2 V) (c : ι → κ) (P : Finset κ) : Finset (Sym2 V) :=
  ({i | c i ∈ P} : Finset ι).image ends

omit [DecidableEq ι] in
theorem mem_occ {ends : ι → Sym2 V} {c : ι → κ} {P : Finset κ} {e : Sym2 V} :
    e ∈ occ ends c P ↔ ∃ i, c i ∈ P ∧ ends i = e := by
  simp [occ]

omit [DecidableEq ι] in
theorem image_cls_subset_occ (ends : ι → Sym2 V) (c : ι → κ) {p : κ} {P : Finset κ}
    (hp : p ∈ P) : (cls c p).image ends ⊆ occ ends c P := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he
  exact mem_occ.mpr ⟨i, by rw [mem_cls.mp hi]; exact hp, rfl⟩

omit [DecidableEq ι] in
theorem not_isDiag_of_mem_occ {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (c : ι → κ)
    (P : Finset κ) : ∀ e ∈ occ ends c P, ¬ e.IsDiag := by
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_occ.mp he
  exact hnd i

/-- The copies with one of the two colours `p`, `p'`. -/
def pairSet (c : ι → κ) (p p' : κ) : Finset ι := {i | c i = p ∨ c i = p'}

omit [DecidableEq ι] in
theorem occ_pair (ends : ι → Sym2 V) (c : ι → κ) (p p' : κ) :
    occ ends c {p, p'} = (pairSet c p p').image ends := by
  unfold occ pairSet
  congr 1
  ext i
  simp

/-! ### Exchanging two colours on a set of copies -/

/-- Exchange the colours `p` and `p'` on the copies in `I₀`. -/
def recolour (p p' : κ) (I₀ : Finset ι) (c : ι → κ) : ι → κ :=
  fun i => if i ∈ I₀ then Equiv.swap p p' (c i) else c i

omit [Fintype ι] in
theorem recolour_recolour (p p' : κ) (I₀ : Finset ι) (c : ι → κ) :
    recolour p p' I₀ (recolour p p' I₀ c) = c := by
  funext i
  unfold recolour
  split_ifs <;> simp

omit [Fintype ι] in
theorem recolour_comm (p p' : κ) (I₀ : Finset ι) (c : ι → κ) :
    recolour p p' I₀ c = recolour p' p I₀ c := by
  unfold recolour
  rw [Equiv.swap_comm]

omit [Fintype ι] in
theorem recolour_mem_iff {p p' : κ} {P : Finset κ} (hP : p ∈ P ↔ p' ∈ P) (I₀ : Finset ι)
    (c : ι → κ) (i : ι) : recolour p p' I₀ c i ∈ P ↔ c i ∈ P := by
  unfold recolour
  split_ifs
  · by_cases h1 : c i = p
    · rw [h1, Equiv.swap_apply_left]; exact hP.symm
    · by_cases h2 : c i = p'
      · rw [h2, Equiv.swap_apply_right]; exact hP
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl

/-- The edges occupied by a set of colours that contains both or neither of
the exchanged colours do not change. -/
theorem occ_recolour (ends : ι → Sym2 V) {p p' : κ} {P : Finset κ} (hP : p ∈ P ↔ p' ∈ P)
    (I₀ : Finset ι) (c : ι → κ) : occ ends (recolour p p' I₀ c) P = occ ends c P := by
  unfold occ
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact recolour_mem_iff hP I₀ c i

theorem pairSet_recolour (p p' : κ) (I₀ : Finset ι) (c : ι → κ) :
    pairSet (recolour p p' I₀ c) p p' = pairSet c p p' := by
  ext i
  have h := recolour_mem_iff (p := p) (p' := p') (P := {p, p'}) (by simp) I₀ c i
  simp only [mem_insert, mem_singleton] at h
  simp only [pairSet, mem_filter, mem_univ, true_and]
  exact h

theorem cls_recolour_of_ne {p p' q : κ} (hq : q ≠ p) (hq' : q ≠ p') (I₀ : Finset ι)
    (c : ι → κ) : cls (recolour p p' I₀ c) q = cls c q := by
  ext i
  simp only [mem_cls, recolour]
  split_ifs
  · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hq hq']
  · rfl

theorem cls_recolour_left {p p' : κ} (hpp : p ≠ p') {I₀ : Finset ι} {c : ι → κ}
    (h : I₀ ⊆ pairSet c p p') : cls (recolour p p' I₀ c) p = cls c p ∆ I₀ := by
  ext i
  simp only [mem_cls, mem_symmDiff, recolour]
  by_cases hi : i ∈ I₀
  · have hi' := h hi
    simp only [pairSet, mem_filter, mem_univ, true_and] at hi'
    rcases hi' with h1 | h1
    · simp [hi, h1, hpp.symm]
    · simp [hi, h1, hpp.symm]
  · simp [hi]

theorem cls_recolour_right {p p' : κ} (hpp : p ≠ p') {I₀ : Finset ι} {c : ι → κ}
    (h : I₀ ⊆ pairSet c p p') : cls (recolour p p' I₀ c) p' = cls c p' ∆ I₀ := by
  rw [recolour_comm]
  refine cls_recolour_left hpp.symm ?_
  intro i hi
  have hi' := h hi
  simp only [pairSet, mem_filter, mem_univ, true_and] at hi' ⊢
  exact hi'.symm

/-! ### Switching along copies that join two sites -/

open Classical in
/-- A set of copies inside `J` with odd sites `{u} ∆ {v}`, when there is
one. -/
def sel (ends : ι → Sym2 V) (u v : V) (J : Finset ι) : Finset ι :=
  if h : ∃ I ⊆ J, src ends I = {u} ∆ {v} then h.choose else ∅

omit [DecidableEq ι] [Fintype ι] in
theorem sel_subset (ends : ι → Sym2 V) (u v : V) (J : Finset ι) : sel ends u v J ⊆ J := by
  unfold sel
  split_ifs with h
  · exact h.choose_spec.1
  · exact empty_subset _

omit [DecidableEq ι] [Fintype ι] in
theorem src_sel {ends : ι → Sym2 V} {u v : V} {J : Finset ι}
    (h : ∃ I ⊆ J, src ends I = {u} ∆ {v}) : src ends (sel ends u v J) = {u} ∆ {v} := by
  unfold sel
  split_ifs
  exact h.choose_spec.2

/-- Exchange the colours `p` and `p'` on copies of these two colours that
join `u` and `v`, chosen as a function of the set of copies of the two
colours. -/
def switch (ends : ι → Sym2 V) (p p' : κ) (u v : V) (c : ι → κ) : ι → κ :=
  recolour p p' (sel ends u v (pairSet c p p')) c

theorem switch_switch (ends : ι → Sym2 V) (p p' : κ) (u v : V) (c : ι → κ) :
    switch ends p p' u v (switch ends p p' u v c) = c := by
  unfold switch
  rw [pairSet_recolour, recolour_recolour]

/-- The two sites are joined in the edges occupied by two colours exactly
when some copies of these colours have them as odd sites. -/
theorem exists_src_pair_iff {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (c : ι → κ)
    (p p' : κ) (u v : V) :
    (∃ I ⊆ pairSet c p p', src ends I = {u} ∆ {v}) ↔ Conn (occ ends c {p, p'}) u v := by
  rw [exists_src_eq_iff, ← occ_pair]
  exact exists_bdry_pair_iff (not_isDiag_of_mem_occ hnd c _)

variable [Fintype κ]

/-- The colourings in which the copies of each colour `q` have the odd
sites `A q`. -/
def colourings (ends : ι → Sym2 V) (A : κ → Finset V) : Finset (ι → κ) :=
  {c | ∀ q, src ends (cls c q) = A q}

theorem mem_colourings {ends : ι → Sym2 V} {A : κ → Finset V} {c : ι → κ} :
    c ∈ colourings ends A ↔ ∀ q, src ends (cls c q) = A q := by
  simp [colourings]

/-- In a colouring with sources `x, y` in the colour `p`, the two sites are
joined in the edges of every set of colours that contains `p`. -/
theorem conn_of_mem_colourings {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag)
    {A : κ → Finset V} {c : ι → κ} (hc : c ∈ colourings ends A) {p : κ} {x y : V}
    (hA : A p = {x} ∆ {y}) {P : Finset κ} (hp : p ∈ P) : Conn (occ ends c P) x y := by
  obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends (cls c p)
  refine conn_of_bdry_eq (not_isDiag_of_mem_occ hnd c P)
    (hF.trans (image_cls_subset_occ ends c hp)) ?_
  rw [hb, mem_colourings.mp hc p, hA]

/-- **Switching two colours.** Among the colourings in which `u` and `v` are
joined in the edges of the colours `p` and `p'`, those with sources `A` and
those with `u, v` added to the sources of both colours have the same total
weight, for every weight that does not see an exchange of the two colours. -/
theorem sum_colourings_switch {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (u v : V) {A A' : κ → Finset V} (hp : A' p = A p ∆ ({u} ∆ {v}))
    (hp' : A' p' = A p' ∆ ({u} ∆ {v})) (hq : ∀ q, q ≠ p → q ≠ p' → A' q = A q)
    (Φ : (ι → κ) → ℝ) (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends A, connInd (occ ends c {p, p'}) u v * Φ c =
      ∑ c ∈ colourings ends A', connInd (occ ends c {p, p'}) u v * Φ c := by
  classical
  have key : ∀ B B' : κ → Finset V, B' p = B p ∆ ({u} ∆ {v}) → B' p' = B p' ∆ ({u} ∆ {v}) →
      (∀ q, q ≠ p → q ≠ p' → B' q = B q) → ∀ c ∈ colourings ends B,
      Conn (occ ends c {p, p'}) u v → switch ends p p' u v c ∈ colourings ends B' := by
    intro B B' h1 h2 h3 c hc hconn
    rw [mem_colourings] at hc ⊢
    have hfeas := (exists_src_pair_iff hnd c p p' u v).mpr hconn
    intro q
    by_cases hqp : q = p
    · subst hqp
      rw [switch, cls_recolour_left hpp (sel_subset _ _ _ _), src_symmDiff, src_sel hfeas, hc,
        h1]
    · by_cases hqp' : q = p'
      · subst hqp'
        rw [switch, cls_recolour_right hpp (sel_subset _ _ _ _), src_symmDiff, src_sel hfeas,
          hc, h2]
      · rw [switch, cls_recolour_of_ne hqp hqp', hc, h3 q hqp hqp']
  have hres : ∀ B : κ → Finset V,
      ∑ c ∈ colourings ends B, connInd (occ ends c {p, p'}) u v * Φ c =
        ∑ c ∈ colourings ends B with Conn (occ ends c {p, p'}) u v, Φ c := by
    intro B
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold connInd
    split_ifs <;> simp
  have hocc : ∀ c, occ ends (switch ends p p' u v c) {p, p'} = occ ends c {p, p'} :=
    fun c => occ_recolour ends (p := p) (p' := p') (P := {p, p'}) (by simp) _ c
  rw [hres A, hres A']
  refine Finset.sum_nbij' (switch ends p p' u v) (switch ends p p' u v) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨key A A' hp hp' hq c hc.1 hc.2, by rw [hocc]; exact hc.2⟩
  · intro c hc
    rw [mem_filter] at hc ⊢
    refine ⟨key A' A ?_ ?_ (fun q h1 h2 => (hq q h1 h2).symm) c hc.1 hc.2,
      by rw [hocc]; exact hc.2⟩
    · rw [hp, symmDiff_symmDiff_cancel_right]
    · rw [hp', symmDiff_symmDiff_cancel_right]
  · intro c _; exact switch_switch ends p p' u v c
  · intro c _; exact switch_switch ends p p' u v c
  · intro c _; exact (hΦ c _).symm

/-- **A colour with two sources.** The colourings with sources `x, y` in the
colour `p` have the weight of the colourings with no source in `p`, the
sources `x, y` added to those of `p'`, and `x` joined to `y` in the edges of
the two colours. -/
theorem sum_colourings_pair {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (x y : V) {A A₀ : κ → Finset V} (hA : A p = {x} ∆ {y}) (h0 : A₀ p = ∅)
    (h0' : A₀ p' = A p' ∆ ({x} ∆ {y})) (hq : ∀ q, q ≠ p → q ≠ p' → A₀ q = A q)
    (Φ : (ι → κ) → ℝ) (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends A, Φ c =
      ∑ c ∈ colourings ends A₀, connInd (occ ends c {p, p'}) x y * Φ c := by
  have h1 : ∑ c ∈ colourings ends A, Φ c =
      ∑ c ∈ colourings ends A, connInd (occ ends c {p, p'}) x y * Φ c := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [connInd_of_conn (conn_of_mem_colourings hnd hc hA (by simp)), one_mul]
  rw [h1]
  refine sum_colourings_switch hnd hpp x y ?_ h0' hq Φ hΦ
  rw [h0, hA, symmDiff_self, Finset.bot_eq_empty]

/-! ### Four marks -/

/-- The sources `X` in the colour `p`, `Y` in the colour `p'` and `B q` in
every other colour `q`. -/
def pairSrc (p p' : κ) (X Y : Finset V) (B : κ → Finset V) : κ → Finset V :=
  fun q => if q = p then X else if q = p' then Y else B q

omit [DecidableEq V] [Fintype κ] in
theorem pairSrc_left (p p' : κ) (X Y : Finset V) (B : κ → Finset V) :
    pairSrc p p' X Y B p = X := by
  simp [pairSrc]

omit [DecidableEq V] [Fintype κ] in
theorem pairSrc_right {p p' : κ} (hpp : p ≠ p') (X Y : Finset V) (B : κ → Finset V) :
    pairSrc p p' X Y B p' = Y := by
  simp [pairSrc, hpp.symm]

omit [DecidableEq V] [Fintype κ] in
theorem pairSrc_of_ne {p p' q : κ} (hq : q ≠ p) (hq' : q ≠ p') (X Y : Finset V)
    (B : κ → Finset V) : pairSrc p p' X Y B q = B q := by
  simp [pairSrc, hq, hq']

/-- **The meeting weight seen from the vacuum.** For two colours `p ≠ p'` and
four marks: among the colourings in which the four marks are together in the
edges of the two colours, those with the pair `i, j` in `p` and the pair
`k, l` in `p'` have the weight of those with all four marks in `p'`. So the
meeting weight does not depend on the pairing. -/
theorem sum_colourings_meetInd {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (i j k l : V) (B : κ → Finset V) (Φ : (ι → κ) → ℝ)
    (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B),
        meetInd (occ ends c {p, p'}) i j k l * Φ c =
      ∑ c ∈ colourings ends (pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B),
        meetInd (occ ends c {p, p'}) i j k l * Φ c := by
  have s1 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({k} ∆ {l}) ∆ ({i} ∆ {j}) := by
    rw [symmDiff_comm ({k} ∆ {l} : Finset V), ← symmDiff_assoc]
  have e4 := sum_colourings_switch hnd hpp i j
    (A := pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B)
    (A' := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B)
    (by rw [pairSrc_left, pairSrc_left, symmDiff_self, Finset.bot_eq_empty])
    (by rw [pairSrc_right hpp, pairSrc_right hpp, s1])
    (fun q h1 h2 => by rw [pairSrc_of_ne h1 h2, pairSrc_of_ne h1 h2])
    (fun c => connInd (occ ends c {p, p'}) i k * connInd (occ ends c {p, p'}) i l * Φ c)
    (by
      intro c I₀
      rw [occ_recolour ends (p := p) (p' := p') (P := {p, p'}) (by simp) I₀ c, hΦ])
  simpa only [meetInd, mul_assoc] using e4

/-- **Four marks at a fixed total.** For two colours `p ≠ p'` and four marks
`i, j, k, l`, repeated or not: the colourings with one pair of marks in `p`
and the other in `p'`, summed over the three pairings, less the colourings
with all four marks in `p'`, are twice the colourings of the first pairing in
which the four marks are together in the edges of the two colours. -/
theorem sum_colourings_meet {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (i j k l : V) (B : κ → Finset V) (Φ : (ι → κ) → ℝ)
    (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B), Φ c +
        ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {k}) ({j} ∆ {l}) B), Φ c +
        ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {l}) ({j} ∆ {k}) B), Φ c -
        ∑ c ∈ colourings ends (pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B), Φ c =
      2 * ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B),
        meetInd (occ ends c {p, p'}) i j k l * Φ c := by
  have hother : ∀ (X Y X' Y' : Finset V) (q : κ), q ≠ p → q ≠ p' →
      pairSrc p p' X Y B q = pairSrc p p' X' Y' B q := by
    intro X Y X' Y' q h1 h2
    rw [pairSrc_of_ne h1 h2, pairSrc_of_ne h1 h2]
  have s1 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({k} ∆ {l}) ∆ ({i} ∆ {j}) := by
    rw [symmDiff_comm ({k} ∆ {l} : Finset V), ← symmDiff_assoc]
  have s2 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({j} ∆ {l}) ∆ ({i} ∆ {k}) := by
    rw [symmDiff_comm ({j} ∆ {l} : Finset V), symmDiff_four_swap]
  have s3 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({j} ∆ {k}) ∆ ({i} ∆ {l}) := by
    rw [symmDiff_comm ({j} ∆ {k} : Finset V), symmDiff_four_swap']
  have e1 := sum_colourings_pair hnd hpp i j
    (A := pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B)
    (A₀ := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B) (pairSrc_left _ _ _ _ _)
    (pairSrc_left _ _ _ _ _) (by rw [pairSrc_right hpp, pairSrc_right hpp, s1])
    (hother _ _ _ _) Φ hΦ
  have e2 := sum_colourings_pair hnd hpp i k
    (A := pairSrc p p' ({i} ∆ {k}) ({j} ∆ {l}) B)
    (A₀ := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B) (pairSrc_left _ _ _ _ _)
    (pairSrc_left _ _ _ _ _) (by rw [pairSrc_right hpp, pairSrc_right hpp, s2])
    (hother _ _ _ _) Φ hΦ
  have e3 := sum_colourings_pair hnd hpp i l
    (A := pairSrc p p' ({i} ∆ {l}) ({j} ∆ {k}) B)
    (A₀ := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B) (pairSrc_left _ _ _ _ _)
    (pairSrc_left _ _ _ _ _) (by rw [pairSrc_right hpp, pairSrc_right hpp, s3])
    (hother _ _ _ _) Φ hΦ
  have hR := sum_colourings_meetInd hnd hpp i j k l B Φ hΦ
  rw [e1, e2, e3, hR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hex : ∃ F ∈ (occ ends c {p, p'}).powerset,
      bdry F = ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) := by
    obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends (cls c p')
    refine ⟨F, mem_powerset.mpr (hF.trans (image_cls_subset_occ ends c (by simp))), ?_⟩
    rw [hb, mem_colourings.mp hc p', pairSrc_right hpp]
  have h := connInd_sum_eq_two_meetInd (not_isDiag_of_mem_occ hnd c _) hex
  linear_combination Φ c * h

/-! ### Relabelling the colours -/

/-- The colours may be relabelled by a bijection. -/
theorem sum_colourings_comp {κ' : Type*} [DecidableEq κ'] [Fintype κ'] (ends : ι → Sym2 V)
    (e : κ ≃ κ') (A : κ' → Finset V) (Φ : (ι → κ') → ℝ) :
    ∑ c ∈ colourings ends (fun q => A (e q)), Φ (fun i => e (c i)) =
      ∑ c ∈ colourings ends A, Φ c := by
  refine Finset.sum_nbij' (fun c i => e (c i)) (fun c i => e.symm (c i)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_colourings] at hc ⊢
    intro q
    have hcls : cls (fun i => e (c i)) q = cls c (e.symm q) := by
      ext i
      simp [Equiv.eq_symm_apply]
    rw [hcls, hc, Equiv.apply_symm_apply]
  · intro c hc
    rw [mem_colourings] at hc ⊢
    intro q
    have hcls : cls (fun i => e.symm (c i)) q = cls c (e q) := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hcls, hc]
  · intro c _; funext i; simp
  · intro c _; funext i; simp
  · intro c _; rfl

/-- The number of colourings as a sum. -/
theorem card_colourings_eq_sum (ends : ι → Sym2 V) (A : κ → Finset V) :
    (#(colourings ends A) : ℝ) = ∑ _c ∈ colourings ends A, (1 : ℝ) := by
  simp

end Colour

end HigherVoa.Ising
