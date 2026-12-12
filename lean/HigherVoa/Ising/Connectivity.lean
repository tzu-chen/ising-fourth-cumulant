module

public import HigherVoa.Ising.Switching
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Logic.Relation

/-!
# Connected sites and feasible sources

This is the feasibility statement of Section 2.1 for the visit and
meeting formulas.

A set `A` of sources is feasible in an edge set `H` when some `F ⊆ H` has
odd sites `A`. The manuscript says: `A` is feasible exactly when every
connected component of `H` contains an even number of elements of `A`.

## Main statements

* `Ising.exists_bdry_of_conn`: a chain of edges of `H` from `x` to `y`
  contains an edge set with odd sites `x` and `y`.
* `Ising.even_card_bdry_inter`: the degree sum formula on a union of
  components.
* `Ising.exists_conn_of_mem_bdry`: an odd site of `F ⊆ H` is joined in `H`
  to another odd site of `F`.
* `Ising.exists_bdry_pair_iff`: a pair is feasible in `H` exactly when its
  two sites are joined in `H`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

section Conn

variable {V : Type*}

/-- Two sites are joined in the edge set `H` when a chain of edges of `H`
leads from one to the other. Every site is joined to itself. -/
def Conn (H : Finset (Sym2 V)) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b => s(a, b) ∈ H) x y

theorem Conn.refl (H : Finset (Sym2 V)) (x : V) : Conn H x x :=
  Relation.ReflTransGen.refl

theorem Conn.trans {H : Finset (Sym2 V)} {x y z : V} (h₁ : Conn H x y) (h₂ : Conn H y z) :
    Conn H x z :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Conn.of_mem {H : Finset (Sym2 V)} {x y : V} (h : s(x, y) ∈ H) : Conn H x y :=
  Relation.ReflTransGen.single h

theorem Conn.symm {H : Finset (Sym2 V)} {x y : V} (h : Conn H x y) : Conn H y x := by
  unfold Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (by rwa [Sym2.eq_swap]) ih

theorem Conn.mono {H H' : Finset (Sym2 V)} (h : H ⊆ H') {x y : V} (hc : Conn H x y) :
    Conn H' x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => h hab) x y hc

end Conn

variable {V : Type*} [DecidableEq V]

/-! ### From a chain to an edge set -/

theorem bdry_singleton (x y : V) : bdry {s(x, y)} = {x, y} := by
  ext z
  simp only [mem_bdry, deg, Finset.filter_singleton, mem_insert, mem_singleton, ← Sym2.mem_iff]
  split_ifs with hz <;> simp [hz, Nat.odd_iff]

theorem pair_eq_symmDiff {b c : V} (h : b ≠ c) : ({b, c} : Finset V) = {b} ∆ {c} := by
  ext z
  simp only [mem_insert, mem_singleton, mem_symmDiff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, fun h' => h h'.symm⟩
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact Or.inl h1
    · exact Or.inr h1

/-- A chain of edges of `H` from `x` to `y` contains a set of edges whose
odd sites are `x` and `y`. -/
theorem exists_bdry_of_conn {H : Finset (Sym2 V)} {x y : V} (h : Conn H x y) :
    ∃ F ∈ H.powerset, bdry F = {x} ∆ {y} := by
  unfold Conn at h
  induction h with
  | refl => exact ⟨∅, empty_mem_powerset H, by rw [bdry_empty, symmDiff_self, Finset.bot_eq_empty]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨F, hF, hb⟩ := ih
    by_cases hbc' : b = c
    · subst hbc'
      exact ⟨F, hF, hb⟩
    · refine ⟨F ∆ {s(b, c)}, ?_, ?_⟩
      · rw [mem_powerset] at hF ⊢
        exact symmDiff_subset_union.trans (union_subset hF (singleton_subset_iff.mpr hbc))
      · rw [bdry_symmDiff, hb, bdry_singleton, pair_eq_symmDiff hbc', symmDiff_assoc,
          symmDiff_symmDiff_cancel_left]

/-! ### The degree sum formula -/

/-- If no edge of `F` leaves the set `C`, then `C` contains an even number
of odd sites of `F`. -/
theorem even_card_bdry_inter {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) {C : Finset V}
    (hC : ∀ x y, s(x, y) ∈ F → (x ∈ C ↔ y ∈ C)) : Even #(bdry F ∩ C) := by
  have h1 : bdry F ∩ C = {x ∈ C | Odd (deg F x)} := by
    ext x
    simp only [mem_inter, mem_bdry, mem_filter]
    tauto
  have h2 : ∑ x ∈ C, deg F x = ∑ e ∈ F, #{x ∈ C | x ∈ e} := by
    simp only [deg, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, ← Finset.even_sum_iff_even_card_odd, h2, even_iff_two_dvd]
  refine Finset.dvd_sum fun e he => ?_
  rw [← even_iff_two_dvd]
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hF _ he (Sym2.mk_isDiag_iff.mpr h)
    by_cases ha : a ∈ C
    · have hb : b ∈ C := (hC a b he).mp ha
      have hset : {x ∈ C | x ∈ s(a, b)} = {a, b} := by
        ext x
        simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨ha, Or.inl rfl⟩
          · exact ⟨hb, Or.inr rfl⟩
      rw [hset, Finset.card_pair_eq_two_iff.mpr hab]
      exact even_two
    · have hb : b ∉ C := fun hb => ha ((hC a b he).mpr hb)
      have hset : {x ∈ C | x ∈ s(a, b)} = ∅ := by
        ext x
        simp only [mem_filter, Sym2.mem_iff, notMem_empty, iff_false, not_and]
        rintro hx (rfl | rfl) <;> contradiction
      rw [hset, Finset.card_empty]
      exact Even.zero

/-- An odd site of `F ⊆ H` is joined in `H` to another odd site of `F`. -/
theorem exists_conn_of_mem_bdry {H F : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) (hF : F ⊆ H)
    {x : V} (hx : x ∈ bdry F) : ∃ y ∈ bdry F, y ≠ x ∧ Conn H x y := by
  classical
  by_contra hne
  simp only [not_exists, not_and] at hne
  obtain ⟨C, hmem⟩ : ∃ C : Finset V,
      ∀ z, z ∈ C ↔ z ∈ insert x (F.biUnion Sym2.toFinset) ∧ Conn H x z :=
    ⟨{z ∈ insert x (F.biUnion Sym2.toFinset) | Conn H x z}, fun z => mem_filter⟩
  have hC : ∀ a b, s(a, b) ∈ F → (a ∈ C ↔ b ∈ C) := by
    intro a b hab
    have ha' : a ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨_, hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)⟩
    have hb' : b ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨_, hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)⟩
    rw [hmem, hmem]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨mem_insert_of_mem hb', h.trans (Conn.of_mem (hF hab))⟩
    · rintro ⟨-, h⟩
      exact ⟨mem_insert_of_mem ha', h.trans (Conn.of_mem (hF hab)).symm⟩
  have heven := even_card_bdry_inter (fun e he => hH e (hF he)) hC
  have hone : bdry F ∩ C = {x} := by
    ext z
    rw [mem_inter, hmem, mem_singleton]
    constructor
    · rintro ⟨hz, -, hzc⟩
      by_contra hzx
      exact hne z hz hzx hzc
    · rintro rfl
      exact ⟨hx, mem_insert_self _ _, Conn.refl _ _⟩
  rw [hone, Finset.card_singleton] at heven
  exact Nat.not_even_one heven

/-- If the odd sites of `F ⊆ H` are `x` and `y`, then `x` and `y` are joined
in `H`. -/
theorem conn_of_bdry_eq {H F : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) (hF : F ⊆ H)
    {x y : V} (h : bdry F = {x} ∆ {y}) : Conn H x y := by
  by_cases hxy : x = y
  · subst hxy
    exact Conn.refl _ _
  · rw [← pair_eq_symmDiff hxy] at h
    have hx : x ∈ bdry F := by rw [h]; exact mem_insert_self _ _
    obtain ⟨z, hz, hzx, hc⟩ := exists_conn_of_mem_bdry hH hF hx
    rw [h, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact absurd rfl hzx
    · exact hc

/-- A pair of sources is feasible in `H` exactly when its two sites are
joined in `H`. -/
theorem exists_bdry_pair_iff {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) {x y : V} :
    (∃ F ∈ H.powerset, bdry F = {x} ∆ {y}) ↔ Conn H x y :=
  ⟨fun ⟨_, hF, h⟩ => conn_of_bdry_eq hH (mem_powerset.mp hF) h, exists_bdry_of_conn⟩

theorem not_isDiag_of_subset_edges {Λ : Finset V} {H : Finset (Sym2 V)} (hH : H ⊆ edges Λ) :
    ∀ e ∈ H, ¬ e.IsDiag :=
  fun _ he => (mem_filter.mp (hH he)).2

end HigherVoa.Ising
