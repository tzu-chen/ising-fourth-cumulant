module

public import HigherVoa.Ising.Exposure
public import HigherVoa.Ising.Monotone
public import Mathlib.Data.Fin.VecNotation

/-!
# The response of a pair and of a fourth cumulant to one coupling

Section 8.1 gives the identities (bond) and (four) in Lemma 8.1 and the
cancellation at a repeated label in Lemma 8.2.

For a bond `u v` of the region write `M(a, z)` for the response
`⟨σ_a σ_z σ_u σ_v⟩ - ⟨σ_a σ_z⟩ ⟨σ_u σ_v⟩` of the pair function to the
coupling of the bond (`Ising.pairResp`), and `J'` for the response of the
fourth cumulant `J` given by the product rule (`Ising.J4Resp`). That these
are the derivatives in the coupling is proved in
`HigherVoa.Ising.CouplingDeriv`. Under a current with sources `u, a` and a
current without sources let `C` be the component of `u`, let `B` be the pair
function of the region outside `C` and `D = G - B`. The statements are

* (bond) `M(a, z) = ∑ G(u, a) E^{ua,0} B(v, z)`,
* (four) `J'(a, z, w, b) = ∑ G(u, a) E^{ua,0} [J_H(v, z, w, b) +
  B(v, z) D(w, b) + B(v, w) D(b, z) + B(v, b) D(z, w)]`,
* (repeat) `∑ G(u, a) E^{ua,0} [B(v, z) D(z, w) + B(v, w) 1(z ∈ C)] =
  G(a, z) M(z, w)`,

where each sum is over the two orientations `(u, v)` of the bond.

The manuscript proves (bond) and (four) together by adjoining a ghost spin
and differentiating an identity between real-analytic functions of the
fields. This file takes another route, inside the two-current calculus of
`HigherVoa.Ising.Exposure`. (bond) is formula (9) of Section 2 for the two
orientations, with the definition of `J`. For (four), exposing the component
of `u` turns each product of two pair functions of the region outside, and
the four-point function outside, into the weight of an event of two currents
on the whole region with all six marks `u, a, v, z, w, b` as sources of the
first one (`Ising.dcSum_outside_products`). The response on the left is a
combination of products of spin sums, each of which is the weight of a
connection under the same sources. The two sides then agree occupied set by
occupied set: a polynomial identity between indicators of connections, valid
whenever every component contains an even number of the six marks
(`Ising.six_marks_identity`). It is checked by the kernel over the 720
restricted-growth labellings of six marks (`Ising.six_marks_nat`). No
distinctness of the six marks is assumed, so coincident labels are covered.

## Main statements

* `Ising.six_marks_identity`: the identity between indicators.
* `Ising.pairResp_eq_dcMean`: (bond).
* `Ising.J4Resp_eq`: (four).
* `Ising.J4Resp_nonneg`: with nonnegative couplings every term of (four) is
  nonnegative.
* `Ising.repeat_response`: (repeat), Lemma 8.2.
-/

@[expose] public section

noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### An identity for six marks, checked over all labellings -/

/-- `1` when two class labels agree and `0` otherwise. -/
def eqN (p q : ℕ) : ℕ := if p = q then 1 else 0

/-- `0` when two class labels agree and `1` otherwise. -/
def neN (p q : ℕ) : ℕ := if p = q then 0 else 1

/-- The statement of `six_marks_nat` at one labelling of the six marks
`u, a, v, z, w, b`. -/
def SixMarksAt (u a v z w b : ℕ) : Prop :=
  (eqN u u + eqN u a + eqN u v + eqN u z + eqN u w + eqN u b) % 2 = 0 →
  (eqN a u + eqN a a + eqN a v + eqN a z + eqN a w + eqN a b) % 2 = 0 →
  (eqN v u + eqN v a + eqN v v + eqN v z + eqN v w + eqN v b) % 2 = 0 →
  (eqN z u + eqN z a + eqN z v + eqN z z + eqN z w + eqN z b) % 2 = 0 →
  (eqN w u + eqN w a + eqN w v + eqN w z + eqN w w + eqN w b) % 2 = 0 →
  (eqN b u + eqN b a + eqN b v + eqN b z + eqN b w + eqN b b) % 2 = 0 →
  (neN u v * neN u z * neN u w * neN u b + neN v u * neN v z * neN v w * neN v b) *
      (eqN w b + eqN z b + eqN z w + 1) + eqN a z + eqN a w + eqN a b + eqN u v =
    eqN w b + eqN z b + eqN z w + 1

instance (u a v z w b : ℕ) : Decidable (SixMarksAt u a v z w b) := by
  unfold SixMarksAt
  infer_instance

/-- The check of `SixMarksAt` over the labellings in which the label of each
mark is at most its position. -/
def sixMarksAll : Bool :=
  (List.range 1).all fun u => (List.range 2).all fun a => (List.range 3).all fun v =>
    (List.range 4).all fun z => (List.range 5).all fun w => (List.range 6).all fun b =>
      decide (SixMarksAt u a v z w b)

set_option maxRecDepth 100000 in
theorem sixMarksAll_eq_true : sixMarksAll = true := by decide

/-- Six marks `u, a, v, z, w, b` carry class labels with the label of each
mark at most its position. If every class has an even number of marks, then
the weights of the two sides of (four) agree. The kernel checks the 720
labellings. -/
theorem six_marks_nat {u a v z w b : ℕ} (hu : u < 1) (ha : a < 2) (hv : v < 3) (hz : z < 4)
    (hw : w < 5) (hb : b < 6) : SixMarksAt u a v z w b := by
  have h := sixMarksAll_eq_true
  unfold sixMarksAll at h
  have h1 := List.all_eq_true.mp h u (List.mem_range.mpr hu)
  have h2 := List.all_eq_true.mp h1 a (List.mem_range.mpr ha)
  have h3 := List.all_eq_true.mp h2 v (List.mem_range.mpr hv)
  have h4 := List.all_eq_true.mp h3 z (List.mem_range.mpr hz)
  have h5 := List.all_eq_true.mp h4 w (List.mem_range.mpr hw)
  exact of_decide_eq_true (List.all_eq_true.mp h5 b (List.mem_range.mpr hb))

/-- The classes of an equivalence relation on `Fin n` have labels, the least
index of each class, with the label of `i` at most `i`. -/
theorem exists_class_label {n : ℕ} (R : Fin n → Fin n → Prop) (hrefl : ∀ i, R i i)
    (hsymm : ∀ i j, R i j → R j i) (htrans : ∀ i j k, R i j → R j k → R i k) :
    ∃ ρ : Fin n → ℕ, (∀ i, ρ i ≤ i) ∧ ∀ i j, R i j ↔ ρ i = ρ j := by
  classical
  have hne : ∀ i : Fin n, (Finset.univ.filter fun j => R j i).Nonempty := fun i =>
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrefl i⟩⟩
  have hmem : ∀ i, R ((Finset.univ.filter fun j => R j i).min' (hne i)) i := fun i =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne i))).2
  have hcongr : ∀ (s t : Finset (Fin n)) (hs : s.Nonempty) (ht : t.Nonempty), s = t →
      s.min' hs = t.min' ht := by
    intro s t hs ht h
    subst h
    rfl
  refine ⟨fun i => ((Finset.univ.filter fun j => R j i).min' (hne i) : Fin n),
    fun i => ?_, fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Fin.le_def.mp (Finset.min'_le (Finset.univ.filter fun j => R j i) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrefl i⟩))
  · refine congrArg Fin.val (hcongr _ _ _ _ ?_)
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hk => htrans _ _ _ hk h, fun hk => htrans _ _ _ hk (hsymm _ _ h)⟩
  · have heq : (Finset.univ.filter fun k => R k i).min' (hne i) =
        (Finset.univ.filter fun k => R k j).min' (hne j) := Fin.ext h
    have hj := hmem j
    rw [← heq] at hj
    exact htrans _ _ _ (hsymm _ _ (hmem i)) hj

variable {V : Type*} [DecidableEq V]

/-! ### The parity of the marks in a component -/

theorem card_symmDiff_inter_mod_two (A B C : Finset V) :
    #((A ∆ B) ∩ C) % 2 = (#(A ∩ C) + #(B ∩ C)) % 2 := by
  have h1 : (A ∆ B) ∩ C = (A ∩ C) ∆ (B ∩ C) := inf_symmDiff_distrib_right A B C
  have h2 : ∀ X Y : Finset V, #(X ∆ Y) + 2 * #(X ∩ Y) = #X + #Y := by
    intro X Y
    have e1 := Finset.card_sdiff_add_card_inter X Y
    have e2 := Finset.card_sdiff_add_card_inter Y X
    have e3 : #(X ∆ Y) = #(X \ Y) + #(Y \ X) := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    rw [Finset.inter_comm Y X] at e2
    omega
  have h3 := h2 (A ∩ C) (B ∩ C)
  rw [h1]
  omega

open Classical in
/-- The indicator of a connection as a natural number. -/
def connN (H : Finset (Sym2 V)) (x y : V) : ℕ := if Conn H x y then 1 else 0

omit [DecidableEq V] in
theorem connInd_eq_connN (H : Finset (Sym2 V)) (x y : V) : connInd H x y = (connN H x y : ℝ) := by
  unfold connInd connN
  split_ifs <;> simp

theorem card_singleton_inter_cluster (H : Finset (Sym2 V)) (p q : V) :
    #({q} ∩ cluster H p) = connN H p q := by
  by_cases h : Conn H p q
  · rw [Finset.singleton_inter_of_mem (mem_cluster.mpr h), Finset.card_singleton, connN, ite_eq_left h]
  · rw [Finset.singleton_inter_of_notMem fun h' => h (mem_cluster.mp h'), Finset.card_empty,
      connN, ite_eq_right h]

/-- When some set of edges of `H` has the six marks as its odd sites, every
component of `H` contains an even number of the marks, counted with
repetition. -/
theorem six_marks_parity {H F : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) (hF : F ⊆ H)
    {u a v z w b : V} (hb : bdry F = ({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) (p : V) :
    (connN H p u + connN H p a + connN H p v + connN H p z + connN H p w + connN H p b) % 2 =
      0 := by
  have hC : ∀ x y, s(x, y) ∈ F → (x ∈ cluster H p ↔ y ∈ cluster H p) := by
    intro x y hxy
    have hc : Conn H x y := Conn.of_mem (hF hxy)
    rw [mem_cluster, mem_cluster]
    exact ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
  have hev := Nat.even_iff.mp (even_card_bdry_inter (fun e he => hH e (hF he)) hC)
  rw [hb] at hev
  have e1 := card_symmDiff_inter_mod_two ({u} ∆ {a}) ({v} ∆ {z} ∆ {w} ∆ {b}) (cluster H p)
  have e2 := card_symmDiff_inter_mod_two {u} {a} (cluster H p)
  have e3 := card_symmDiff_inter_mod_two ({v} ∆ {z} ∆ {w}) {b} (cluster H p)
  have e4 := card_symmDiff_inter_mod_two ({v} ∆ {z}) {w} (cluster H p)
  have e5 := card_symmDiff_inter_mod_two {v} {z} (cluster H p)
  rw [card_singleton_inter_cluster, card_singleton_inter_cluster] at e2 e5
  rw [card_singleton_inter_cluster] at e3 e4
  omega

/-- **The identity for six marks.** At an occupied set `H` that admits the
six marks `u, a, v, z, w, b` as the sources of a current, the indicator that
none of `v, z, w, b` is joined to `u`, plus the same for `v` and `u`
exchanged, times one plus the number of joined pairs among `z, w, b`, is the
combination of indicators on the right. -/
theorem six_marks_identity {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) {u a v z w b : V}
    (hex : ∃ F ∈ H.powerset, bdry F = ({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) :
    ((1 - connInd H u v) * (1 - connInd H u z) * (1 - connInd H u w) * (1 - connInd H u b) +
        (1 - connInd H v u) * (1 - connInd H v z) * (1 - connInd H v w) *
          (1 - connInd H v b)) * (connInd H w b + connInd H z b + connInd H z w + 1) =
      connInd H w b + connInd H z b + connInd H z w + 1 - connInd H a z - connInd H a w -
        connInd H a b - connInd H u v := by
  obtain ⟨F, hF, hb⟩ := hex
  have hF' := mem_powerset.mp hF
  obtain ⟨ρ, hle, hρ⟩ := exists_class_label
    (fun i j : Fin 6 => Conn H (![u, a, v, z, w, b] i) (![u, a, v, z, w, b] j))
    (fun i => Conn.refl H _) (fun i j h => h.symm) (fun i j k h₁ h₂ => h₁.trans h₂)
  have key : ∀ i j : Fin 6,
      connN H (![u, a, v, z, w, b] i) (![u, a, v, z, w, b] j) = eqN (ρ i) (ρ j) := by
    intro i j
    unfold connN eqN
    by_cases h : Conn H (![u, a, v, z, w, b] i) (![u, a, v, z, w, b] j)
    · rw [ite_eq_left h, ite_eq_left ((hρ i j).mp h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hρ i j).mpr h')]
  have par : ∀ i : Fin 6, (eqN (ρ i) (ρ 0) + eqN (ρ i) (ρ 1) + eqN (ρ i) (ρ 2) +
      eqN (ρ i) (ρ 3) + eqN (ρ i) (ρ 4) + eqN (ρ i) (ρ 5)) % 2 = 0 := by
    intro i
    rw [← key i 0, ← key i 1, ← key i 2, ← key i 3, ← key i 4, ← key i 5]
    exact six_marks_parity hH hF' hb (![u, a, v, z, w, b] i)
  have h0 : ρ 0 ≤ 0 := hle 0
  have h1 : ρ 1 ≤ 1 := hle 1
  have h2 : ρ 2 ≤ 2 := hle 2
  have h3 : ρ 3 ≤ 3 := hle 3
  have h4 : ρ 4 ≤ 4 := hle 4
  have h5 : ρ 5 ≤ 5 := hle 5
  have hnat := six_marks_nat (u := ρ 0) (a := ρ 1) (v := ρ 2) (z := ρ 3) (w := ρ 4) (b := ρ 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (par 0) (par 1) (par 2) (par 3) (par 4) (par 5)
  have hc : ∀ i j : Fin 6,
      connInd H (![u, a, v, z, w, b] i) (![u, a, v, z, w, b] j) = (eqN (ρ i) (ρ j) : ℝ) := by
    intro i j
    rw [connInd_eq_connN, key]
  have hn : ∀ p q : ℕ, (neN p q : ℝ) = 1 - (eqN p q : ℝ) := by
    intro p q
    unfold neN eqN
    split_ifs <;> simp
  have e_uv : connInd H u v = (eqN (ρ 0) (ρ 2) : ℝ) := hc 0 2
  have e_uz : connInd H u z = (eqN (ρ 0) (ρ 3) : ℝ) := hc 0 3
  have e_uw : connInd H u w = (eqN (ρ 0) (ρ 4) : ℝ) := hc 0 4
  have e_ub : connInd H u b = (eqN (ρ 0) (ρ 5) : ℝ) := hc 0 5
  have e_vu : connInd H v u = (eqN (ρ 2) (ρ 0) : ℝ) := hc 2 0
  have e_vz : connInd H v z = (eqN (ρ 2) (ρ 3) : ℝ) := hc 2 3
  have e_vw : connInd H v w = (eqN (ρ 2) (ρ 4) : ℝ) := hc 2 4
  have e_vb : connInd H v b = (eqN (ρ 2) (ρ 5) : ℝ) := hc 2 5
  have e_wb : connInd H w b = (eqN (ρ 4) (ρ 5) : ℝ) := hc 4 5
  have e_zb : connInd H z b = (eqN (ρ 3) (ρ 5) : ℝ) := hc 3 5
  have e_zw : connInd H z w = (eqN (ρ 3) (ρ 4) : ℝ) := hc 3 4
  have e_az : connInd H a z = (eqN (ρ 1) (ρ 3) : ℝ) := hc 1 3
  have e_aw : connInd H a w = (eqN (ρ 1) (ρ 4) : ℝ) := hc 1 4
  have e_ab : connInd H a b = (eqN (ρ 1) (ρ 5) : ℝ) := hc 1 5
  rw [e_uv, e_uz, e_uw, e_ub, e_vu, e_vz, e_vw, e_vb, e_wb, e_zb, e_zw, e_az, e_aw, e_ab]
  have hR := congrArg (Nat.cast : ℕ → ℝ) hnat
  push_cast at hR
  simp only [hn] at hR
  linear_combination hR

/-! ### Linearity of the two-current means -/

theorem dcMean_add (K : Sym2 V → ℝ) (Λ A B : Finset V) (f g : Finset (Sym2 V) → ℝ) :
    dcMean K Λ (fun H => f H + g H) A B = dcMean K Λ f A B + dcMean K Λ g A B := by
  unfold dcMean dcSum
  simp only [add_mul, Finset.sum_add_distrib, add_div]

theorem dcMean_const_mul (K : Sym2 V → ℝ) (Λ A B : Finset V) (c : ℝ)
    (f : Finset (Sym2 V) → ℝ) :
    dcMean K Λ (fun H => c * f H) A B = c * dcMean K Λ f A B := by
  unfold dcMean dcSum
  simp only [mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem dcMean_linear (K : Sym2 V → ℝ) (Λ A B : Finset V) (c₁ c₂ c₃ c₄ : ℝ)
    (f₁ f₂ f₃ f₄ : Finset (Sym2 V) → ℝ) :
    dcMean K Λ (fun H => c₁ * f₁ H + c₂ * f₂ H + c₃ * f₃ H + c₄ * f₄ H) A B =
      c₁ * dcMean K Λ f₁ A B + c₂ * dcMean K Λ f₂ A B + c₃ * dcMean K Λ f₃ A B +
        c₄ * dcMean K Λ f₄ A B := by
  rw [dcMean_add, dcMean_add, dcMean_add, dcMean_const_mul, dcMean_const_mul, dcMean_const_mul,
    dcMean_const_mul]

theorem htSum_mul_div (K : Sym2 V → ℝ) {Λ A B : Finset V} (hA : A ⊆ Λ) (hB : B ⊆ Λ) :
    htSum K Λ A * htSum K Λ B / htSum K Λ ∅ ^ 2 = corr K Λ A * corr K Λ B := by
  rw [corr_eq_htSum K hA, corr_eq_htSum K hB, div_mul_div_comm, sq]

/-! ### Sources and regions -/

theorem symmDiff_subset {Λ A B : Finset V} (hA : A ⊆ Λ) (hB : B ⊆ Λ) : A ∆ B ⊆ Λ :=
  symmDiff_subset_union.trans (union_subset hA hB)

theorem four_subset {Λ : Finset V} {x y z w : V} (hx : x ∈ Λ) (hy : y ∈ Λ) (hz : z ∈ Λ)
    (hw : w ∈ Λ) : ({x} ∆ {y} ∆ {z} ∆ {w} : Finset V) ⊆ Λ :=
  symmDiff_subset (symmDiff_subset (pair_subset hx hy) (singleton_subset_iff.mpr hz))
    (singleton_subset_iff.mpr hw)

theorem four_of_mem (K : Sym2 V → ℝ) {Λ : Finset V} {x y z w : V} (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hz : z ∈ Λ) (hw : w ∈ Λ) : four K Λ x y z w = corr K Λ ({x} ∆ {y} ∆ {z} ∆ {w}) := by
  simp [four, hx, hy, hz, hw]

theorem toFinset_mk_of_ne {u v : V} (huv : u ≠ v) : (s(u, v) : Sym2 V).toFinset = {u} ∆ {v} := by
  rw [Sym2.toFinset_mk_eq, pair_eq_symmDiff huv]

/-- A pair function does not increase when a set of sites is removed. -/
theorem pair_outside_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ C : Finset V) (x y : V) :
    pair K (Λ \ C) x y ≤ pair K Λ x y := by
  by_cases h : x ∈ Λ \ C ∧ y ∈ Λ \ C
  · rw [pair_of_mem K h.1 h.2, pair_of_mem K (mem_sdiff.mp h.1).1 (mem_sdiff.mp h.2).1]
    exact corr_mono_region hK Finset.sdiff_subset _
  · have h0 : pair K (Λ \ C) x y = 0 := by
      unfold pair
      rw [ite_eq_right h]
    rw [h0]
    exact pair_nonneg hK Λ x y

theorem pair_outside_self (K : Sym2 V → ℝ) {Λ : Finset V} (H : Finset (Sym2 V)) (u : V) {z : V}
    (hz : z ∈ Λ) : pair K (Λ \ cluster H u) z z = 1 - connInd H u z := by
  rw [connInd_eq_ite]
  by_cases h : z ∈ cluster H u
  · have h0 : pair K (Λ \ cluster H u) z z = 0 := by simp [pair, h]
    rw [h0, ite_eq_left h, sub_self]
  · rw [ite_eq_right h, pair_self K (mem_sdiff.mpr ⟨hz, h⟩), sub_zero]

/-! ### The response to the coupling of an edge -/

/-- The response of `⟨σ_A⟩` to the coupling of the edge `e`:
`⟨σ_A σ_e⟩ - ⟨σ_A⟩ ⟨σ_e⟩`, where `σ_e` is the product of the two spins of
`e`. -/
def corrResp (K : Sym2 V → ℝ) (Λ : Finset V) (e : Sym2 V) (A : Finset V) : ℝ :=
  corr K Λ (A ∆ e.toFinset) - corr K Λ A * corr K Λ e.toFinset

/-- `M_e(a, z)`: the response of the pair function to the coupling of `e`. -/
def pairResp (K : Sym2 V → ℝ) (Λ : Finset V) (e : Sym2 V) (a z : V) : ℝ :=
  if a ∈ Λ ∧ z ∈ Λ then corrResp K Λ e ({a} ∆ {z}) else 0

/-- The response of the four-point function to the coupling of `e`. -/
def fourResp (K : Sym2 V → ℝ) (Λ : Finset V) (e : Sym2 V) (a z w b : V) : ℝ :=
  if a ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ ∧ b ∈ Λ then corrResp K Λ e ({a} ∆ {z} ∆ {w} ∆ {b}) else 0

/-- The response of the fourth cumulant `J` to the coupling of `e`, by the
product rule in definition (1). -/
def J4Resp (K : Sym2 V → ℝ) (Λ : Finset V) (e : Sym2 V) (a z w b : V) : ℝ :=
  (pairResp K Λ e a z * pair K Λ w b + pair K Λ a z * pairResp K Λ e w b +
    pairResp K Λ e a w * pair K Λ z b + pair K Λ a w * pairResp K Λ e z b +
    pairResp K Λ e a b * pair K Λ z w + pair K Λ a b * pairResp K Λ e z w -
    fourResp K Λ e a z w b) / 2

theorem pairResp_mk (K : Sym2 V → ℝ) {Λ : Finset V} {u v a z : V} (huv : u ≠ v) (hu : u ∈ Λ)
    (hv : v ∈ Λ) (ha : a ∈ Λ) (hz : z ∈ Λ) :
    pairResp K Λ s(u, v) a z =
      corr K Λ (({a} ∆ {z}) ∆ ({u} ∆ {v})) - pair K Λ a z * pair K Λ u v := by
  rw [pairResp, ite_eq_left ⟨ha, hz⟩, corrResp, toFinset_mk_of_ne huv, pair_of_mem K ha hz,
    pair_of_mem K hu hv]

theorem fourResp_mk (K : Sym2 V → ℝ) {Λ : Finset V} {u v a z w b : V} (huv : u ≠ v) (hu : u ∈ Λ)
    (hv : v ∈ Λ) (ha : a ∈ Λ) (hz : z ∈ Λ) (hw : w ∈ Λ) (hb : b ∈ Λ) :
    fourResp K Λ s(u, v) a z w b =
      corr K Λ (({a} ∆ {z} ∆ {w} ∆ {b}) ∆ ({u} ∆ {v})) - four K Λ a z w b * pair K Λ u v := by
  rw [fourResp, ite_eq_left ⟨ha, hz, hw, hb⟩, corrResp, toFinset_mk_of_ne huv,
    four_of_mem K ha hz hw hb, pair_of_mem K hu hv]

/-! ### The response of a pair: (bond) -/

/-- The mean of the pair function outside the component of `u`, under the
sources `u, a` and none: `G(u, a) G(v, z) - J(u, a, v, z)`. This is formula
(9). -/
theorem dcMean_pair_outside (K : Sym2 V → ℝ) {Λ : Finset V} {u a v z : V} (hu : u ∈ Λ)
    (ha : a ∈ Λ) (hv : v ∈ Λ) (hz : z ∈ Λ) :
    dcMean K Λ (fun H => pair K (Λ \ cluster H u) v z) ({u} ∆ {a}) ∅ =
      pair K Λ u a * pair K Λ v z - J4 K Λ u a v z := by
  have h1 := dcSum_loss K Λ u v z ({u} ∆ {a})
  have h2 := dcMean_loss K hu ha hv hz
  have h0 := (htSum_empty_pos K Λ).ne'
  rw [dcMean] at h2 ⊢
  rw [← h2, h1, pair_of_mem K hu ha, corr_eq_htSum K (pair_subset hu ha)]
  field_simp
  ring

set_option linter.unusedSimpArgs false in
/-- **Lemma 8.1, (bond).** The response of the pair function to the coupling
of the bond `u v` is the sum over the two orientations of the bond of
`G(u, a) E^{ua,0} B(v, z)`, where `B` is the pair function of the region
outside the component of `u`. -/
theorem pairResp_eq_dcMean (K : Sym2 V → ℝ) {Λ : Finset V} {u v a z : V} (huv : u ≠ v)
    (hu : u ∈ Λ) (hv : v ∈ Λ) (ha : a ∈ Λ) (hz : z ∈ Λ) :
    pairResp K Λ s(u, v) a z =
      dcMean K Λ (fun H => pair K (Λ \ cluster H u) v z) ({u} ∆ {a}) ∅ +
        dcMean K Λ (fun H => pair K (Λ \ cluster H v) u z) ({v} ∆ {a}) ∅ := by
  have e1 : ({u} ∆ {a} ∆ {v} ∆ {z} : Finset V) = ({a} ∆ {z}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e2 : ({v} ∆ {a} ∆ {u} ∆ {z} : Finset V) = ({a} ∆ {z}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  rw [dcMean_pair_outside K hu ha hv hz, dcMean_pair_outside K hv ha hu hz,
    pairResp_mk K huv hu hv ha hz]
  unfold J4
  rw [four_of_mem K hu ha hv hz, four_of_mem K hv ha hu hz, e1, e2, pair_comm K Λ v u,
    pair_comm K Λ a v, pair_comm K Λ a u]
  ring

/-! ### Exposing the component: products of correlations outside -/

/-- At a fixed component `C` of `u`, under the sources `u, a` and none:
inserting two correlations of the region outside `C`, with source sets `T₁`
and `T₂` outside `C`, is the same as adding `T₁` to the sources of the first
current and giving the second current the sources `T₂`. -/
theorem corr_outside_mul_exposed (K : Sym2 V → ℝ) {Λ C : Finset V} (u a : V) {T₁ T₂ : Finset V}
    (h₁ : T₁ ⊆ Λ \ C) (h₂ : T₂ ⊆ Λ \ C) :
    corr K (Λ \ C) T₁ * corr K (Λ \ C) T₂ * exposed K Λ C u ({u} ∆ {a}) ∅ =
      exposed K Λ C u (({u} ∆ {a}) ∆ T₁) T₂ := by
  have hd₁ : Disjoint T₁ C := Finset.disjoint_of_subset_left h₁ Finset.sdiff_disjoint
  have hd₂ : Disjoint T₂ C := Finset.disjoint_of_subset_left h₂ Finset.sdiff_disjoint
  have hz := (htSum_empty_pos K (Λ \ C)).ne'
  unfold exposed
  rw [symmDiff_comm ({u} ∆ {a}) T₁, symmDiff_inter_of_disjoint hd₁,
    symmDiff_sdiff_of_disjoint hd₁, Finset.disjoint_iff_inter_eq_empty.mp hd₂,
    Finset.sdiff_eq_self_of_disjoint hd₂, Finset.empty_inter, Finset.empty_sdiff]
  by_cases huC : u ∈ C
  · by_cases haC : a ∈ C
    · have hbot : T₁ ∆ ∅ = T₁ := by
        ext x
        simp [mem_symmDiff]
      rw [Finset.sdiff_eq_empty_iff_subset.mpr (pair_subset huC haC), hbot,
        corr_eq_htSum K h₁, corr_eq_htSum K h₂, div_mul_div_comm, div_mul_eq_mul_div,
        div_eq_iff (mul_ne_zero hz hz)]
      ring
    · rw [pair_inter_of_notMem huC haC, clusterSum_singleton]
      ring
  · rw [clusterSum_of_notMem K huC]
    ring

/-- The indicator that none of four sites lies in `C`. -/
def outInd (C : Finset V) (p q r s : V) : ℝ :=
  (1 - if p ∈ C then 1 else 0) * (1 - if q ∈ C then 1 else 0) * (1 - if r ∈ C then 1 else 0) *
    (1 - if s ∈ C then 1 else 0)

theorem outInd_of_mem {C : Finset V} {p q r s : V} (h : p ∈ C ∨ q ∈ C ∨ r ∈ C ∨ s ∈ C) :
    outInd C p q r s = 0 := by
  unfold outInd
  rcases h with h | h | h | h <;> simp [h]

theorem outInd_of_notMem {C : Finset V} {p q r s : V} (hp : p ∉ C) (hq : q ∉ C) (hr : r ∉ C)
    (hs : s ∉ C) : outInd C p q r s = 1 := by
  simp [outInd, hp, hq, hr, hs]

theorem outInd_cluster (H : Finset (Sym2 V)) (u p q r s : V) :
    outInd (cluster H u) p q r s =
      (1 - connInd H u p) * (1 - connInd H u q) * (1 - connInd H u r) * (1 - connInd H u s) := by
  simp only [outInd, connInd_eq_ite]

theorem pair_mul_pair_outside_mul_exposed (K : Sym2 V → ℝ) {Λ C : Finset V} {p q r s : V}
    (hp : p ∈ Λ) (hq : q ∈ Λ) (hr : r ∈ Λ) (hs : s ∈ Λ) (u a : V) :
    pair K (Λ \ C) p q * pair K (Λ \ C) r s * exposed K Λ C u ({u} ∆ {a}) ∅ =
      outInd C p q r s * exposed K Λ C u (({u} ∆ {a}) ∆ ({p} ∆ {q})) ({r} ∆ {s}) := by
  by_cases h : p ∈ C ∨ q ∈ C ∨ r ∈ C ∨ s ∈ C
  · have h0 : pair K (Λ \ C) p q * pair K (Λ \ C) r s = 0 := by
      rcases h with h | h | h | h <;> simp [pair, h]
    rw [h0, outInd_of_mem h, zero_mul, zero_mul]
  · push Not at h
    obtain ⟨hp', hq', hr', hs'⟩ := h
    have hpD : p ∈ Λ \ C := mem_sdiff.mpr ⟨hp, hp'⟩
    have hqD : q ∈ Λ \ C := mem_sdiff.mpr ⟨hq, hq'⟩
    have hrD : r ∈ Λ \ C := mem_sdiff.mpr ⟨hr, hr'⟩
    have hsD : s ∈ Λ \ C := mem_sdiff.mpr ⟨hs, hs'⟩
    rw [outInd_of_notMem hp' hq' hr' hs', one_mul, pair_of_mem K hpD hqD, pair_of_mem K hrD hsD]
    exact corr_outside_mul_exposed K u a (pair_subset hpD hqD) (pair_subset hrD hsD)

theorem four_outside_mul_exposed (K : Sym2 V → ℝ) {Λ C : Finset V} {p q r s : V} (hp : p ∈ Λ)
    (hq : q ∈ Λ) (hr : r ∈ Λ) (hs : s ∈ Λ) (u a : V) :
    four K (Λ \ C) p q r s * exposed K Λ C u ({u} ∆ {a}) ∅ =
      outInd C p q r s * exposed K Λ C u (({u} ∆ {a}) ∆ ({p} ∆ {q} ∆ {r} ∆ {s})) ∅ := by
  by_cases h : p ∈ C ∨ q ∈ C ∨ r ∈ C ∨ s ∈ C
  · have h0 : four K (Λ \ C) p q r s = 0 := by
      rcases h with h | h | h | h <;> simp [four, h]
    rw [h0, outInd_of_mem h, zero_mul, zero_mul]
  · push Not at h
    obtain ⟨hp', hq', hr', hs'⟩ := h
    have hpD : p ∈ Λ \ C := mem_sdiff.mpr ⟨hp, hp'⟩
    have hqD : q ∈ Λ \ C := mem_sdiff.mpr ⟨hq, hq'⟩
    have hrD : r ∈ Λ \ C := mem_sdiff.mpr ⟨hr, hr'⟩
    have hsD : s ∈ Λ \ C := mem_sdiff.mpr ⟨hs, hs'⟩
    have h := corr_outside_mul_exposed K u a (four_subset hpD hqD hrD hsD)
      (empty_subset (Λ \ C))
    rw [corr_empty, mul_one] at h
    rw [outInd_of_notMem hp' hq' hr' hs', one_mul, four_of_mem K hpD hqD hrD hsD]
    exact h

/-- The three products of two pair functions of the region outside `C`, one
for each pairing of `v, z, w, b`, plus the four-point function outside
`C`. -/
def outsideSum (K : Sym2 V → ℝ) (Λ C : Finset V) (v z w b : V) : ℝ :=
  pair K (Λ \ C) v z * pair K (Λ \ C) w b + pair K (Λ \ C) v w * pair K (Λ \ C) z b +
    pair K (Λ \ C) v b * pair K (Λ \ C) z w + four K (Λ \ C) v z w b

set_option linter.unusedSimpArgs false in
/-- Under the sources `u, a` and none, the mean of `outsideSum` at the
component of `u` is the weight, under two currents whose first has all six
marks as sources, of the event that none of `v, z, w, b` is joined to `u`,
counted once and once more for each joined pair among `z, w, b`. -/
theorem dcSum_outside_products (K : Sym2 V → ℝ) {Λ : Finset V} {u v z w b : V} (hu : u ∈ Λ)
    (hv : v ∈ Λ) (hz : z ∈ Λ) (hw : w ∈ Λ) (hb : b ∈ Λ) (a : V) :
    dcSum K Λ (fun H => outsideSum K Λ (cluster H u) v z w b) ({u} ∆ {a}) ∅ =
      dcSum K Λ (fun H => outInd (cluster H u) v z w b *
        (connInd H w b + connInd H z b + connInd H z w + 1))
        (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ := by
  have e1 : (({u} ∆ {a}) ∆ ({v} ∆ {z}) : Finset V) =
      ({w} ∆ {b}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e2 : (({u} ∆ {a}) ∆ ({v} ∆ {w}) : Finset V) =
      ({z} ∆ {b}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e3 : (({u} ∆ {a}) ∆ ({v} ∆ {b}) : Finset V) =
      ({z} ∆ {w}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have hN2 : ∀ C : Finset V, outInd C v w z b = outInd C v z w b := fun C => by
    unfold outInd
    ring
  have hN3 : ∀ C : Finset V, outInd C v b z w = outInd C v z w b := fun C => by
    unfold outInd
    ring
  have step : ∀ C : Finset V, outsideSum K Λ C v z w b * exposed K Λ C u ({u} ∆ {a}) ∅ =
      outInd C v z w b * exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {z})) ({w} ∆ {b}) +
        outInd C v z w b * exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {w})) ({z} ∆ {b}) +
        outInd C v z w b * exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {b})) ({z} ∆ {w}) +
        outInd C v z w b *
          exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ := by
    intro C
    rw [outsideSum, add_mul, add_mul, add_mul,
      pair_mul_pair_outside_mul_exposed K hv hz hw hb,
      pair_mul_pair_outside_mul_exposed K hv hw hz hb,
      pair_mul_pair_outside_mul_exposed K hv hb hz hw, four_outside_mul_exposed K hv hz hw hb,
      hN2, hN3]
  have h7 : dcSum K Λ (fun H => outInd (cluster H u) v z w b) (({u} ∆ {a}) ∆ ({v} ∆ {z}))
        ({w} ∆ {b}) +
      dcSum K Λ (fun H => outInd (cluster H u) v z w b) (({u} ∆ {a}) ∆ ({v} ∆ {w}))
        ({z} ∆ {b}) +
      dcSum K Λ (fun H => outInd (cluster H u) v z w b) (({u} ∆ {a}) ∆ ({v} ∆ {b}))
        ({z} ∆ {w}) +
      dcSum K Λ (fun H => outInd (cluster H u) v z w b)
        (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ =
      dcSum K Λ (fun H => outInd (cluster H u) v z w b *
        (connInd H w b + connInd H z b + connInd H z w + 1))
        (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ := by
    unfold dcSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hH' := not_isDiag_of_subset_edges (mem_powerset.mp hH)
    rw [e1, e2, e3, dcInner_switch_pair K hH', dcInner_switch_pair K hH',
      dcInner_switch_pair K hH']
    ring
  calc dcSum K Λ (fun H => outsideSum K Λ (cluster H u) v z w b) ({u} ∆ {a}) ∅
      = ∑ C ∈ Λ.powerset, outsideSum K Λ C v z w b * exposed K Λ C u ({u} ∆ {a}) ∅ :=
        dcSum_cluster K hu (fun C => outsideSum K Λ C v z w b) ({u} ∆ {a}) ∅
    _ = ∑ C ∈ Λ.powerset,
          (outInd C v z w b * exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {z})) ({w} ∆ {b}) +
            outInd C v z w b * exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {w})) ({z} ∆ {b}) +
            outInd C v z w b * exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {b})) ({z} ∆ {w}) +
            outInd C v z w b *
              exposed K Λ C u (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅) :=
        Finset.sum_congr rfl fun C _ => step C
    _ = dcSum K Λ (fun H => outInd (cluster H u) v z w b) (({u} ∆ {a}) ∆ ({v} ∆ {z}))
            ({w} ∆ {b}) +
          dcSum K Λ (fun H => outInd (cluster H u) v z w b) (({u} ∆ {a}) ∆ ({v} ∆ {w}))
            ({z} ∆ {b}) +
          dcSum K Λ (fun H => outInd (cluster H u) v z w b) (({u} ∆ {a}) ∆ ({v} ∆ {b}))
            ({z} ∆ {w}) +
          dcSum K Λ (fun H => outInd (cluster H u) v z w b)
            (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          dcSum_cluster K hu (fun C => outInd C v z w b),
          dcSum_cluster K hu (fun C => outInd C v z w b),
          dcSum_cluster K hu (fun C => outInd C v z w b),
          dcSum_cluster K hu (fun C => outInd C v z w b)]
    _ = _ := h7

set_option linter.unusedSimpArgs false in
/-- The two orientations together: the weights of the two sides of (four)
before normalization, with all six marks as sources of the first current. -/
theorem dcSum_outside_products_add (K : Sym2 V → ℝ) {Λ : Finset V} {u v z w b : V} (hu : u ∈ Λ)
    (hv : v ∈ Λ) (hz : z ∈ Λ) (hw : w ∈ Λ) (hb : b ∈ Λ) (a : V) :
    dcSum K Λ (fun H => outsideSum K Λ (cluster H u) v z w b) ({u} ∆ {a}) ∅ +
        dcSum K Λ (fun H => outsideSum K Λ (cluster H v) u z w b) ({v} ∆ {a}) ∅ =
      dcSum K Λ (fun H => connInd H w b + connInd H z b + connInd H z w + 1 - connInd H a z -
        connInd H a w - connInd H a b - connInd H u v)
        (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ := by
  have eS : (({v} ∆ {a}) ∆ ({u} ∆ {z} ∆ {w} ∆ {b}) : Finset V) =
      ({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  rw [dcSum_outside_products K hu hv hz hw hb a, dcSum_outside_products K hv hu hz hw hb a, eS]
  unfold dcSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun H hH => ?_
  have hH' := not_isDiag_of_subset_edges (mem_powerset.mp hH)
  by_cases hex : ∃ F ∈ H.powerset, bdry F = ({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})
  · have h6 := six_marks_identity hH' hex
    beta_reduce
    rw [outInd_cluster, outInd_cluster]
    linear_combination (dcInner K H (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅) * h6
  · rw [dcInner_eq_zero hex]
    ring

set_option linter.unusedSimpArgs false in
/-- The weight on the right of `dcSum_outside_products_add` as a combination
of products of two spin sums. -/
theorem dcSum_marks_eq (K : Sym2 V → ℝ) (Λ : Finset V) (u a v z w b : V) :
    dcSum K Λ (fun H => connInd H w b + connInd H z b + connInd H z w + 1 - connInd H a z -
        connInd H a w - connInd H a b - connInd H u v)
        (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ =
      htSum K Λ (({a} ∆ {z}) ∆ ({u} ∆ {v})) * htSum K Λ ({w} ∆ {b}) +
        htSum K Λ (({a} ∆ {w}) ∆ ({u} ∆ {v})) * htSum K Λ ({z} ∆ {b}) +
        htSum K Λ (({a} ∆ {b}) ∆ ({u} ∆ {v})) * htSum K Λ ({z} ∆ {w}) +
        htSum K Λ (({a} ∆ {z} ∆ {w} ∆ {b}) ∆ ({u} ∆ {v})) * htSum K Λ ∅ -
        htSum K Λ (({w} ∆ {b}) ∆ ({u} ∆ {v})) * htSum K Λ ({a} ∆ {z}) -
        htSum K Λ (({z} ∆ {b}) ∆ ({u} ∆ {v})) * htSum K Λ ({a} ∆ {w}) -
        htSum K Λ (({z} ∆ {w}) ∆ ({u} ∆ {v})) * htSum K Λ ({a} ∆ {b}) -
        htSum K Λ ({a} ∆ {z} ∆ {w} ∆ {b}) * htSum K Λ ({u} ∆ {v}) := by
  have e1 : (({w} ∆ {b}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      ({a} ∆ {z}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e2 : (({z} ∆ {b}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      ({a} ∆ {w}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e3 : (({z} ∆ {w}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      ({a} ∆ {b}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e4 : ((({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      ({a} ∆ {z} ∆ {w} ∆ {b}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e5 : (({a} ∆ {z}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      ({w} ∆ {b}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e6 : (({a} ∆ {w}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      ({z} ∆ {b}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e7 : (({a} ∆ {b}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      ({z} ∆ {w}) ∆ ({u} ∆ {v}) := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have e8 : (({u} ∆ {v}) ∆ (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) : Finset V) =
      {a} ∆ {z} ∆ {w} ∆ {b} := by
    simp only [symmDiff_assoc, symmDiff_comm, symmDiff_left_comm, symmDiff_self,
      symmDiff_symmDiff_cancel_left, symmDiff_bot, bot_symmDiff]
  have hlin : dcSum K Λ (fun H => connInd H w b + connInd H z b + connInd H z w + 1 -
        connInd H a z - connInd H a w - connInd H a b - connInd H u v)
        (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ =
      dcSum K Λ (fun H => connInd H w b) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ +
        dcSum K Λ (fun H => connInd H z b) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ +
        dcSum K Λ (fun H => connInd H z w) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ +
        dcSum K Λ (fun _ => 1) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ -
        dcSum K Λ (fun H => connInd H a z) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ -
        dcSum K Λ (fun H => connInd H a w) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ -
        dcSum K Λ (fun H => connInd H a b) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ -
        dcSum K Λ (fun H => connInd H u v) (({u} ∆ {a}) ∆ ({v} ∆ {z} ∆ {w} ∆ {b})) ∅ := by
    unfold dcSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun H _ => by ring
  rw [hlin, dcSum_connInd_pair, dcSum_connInd_pair, dcSum_connInd_pair, dcSum_connInd_pair,
    dcSum_connInd_pair, dcSum_connInd_pair, dcSum_connInd_pair, ← htSum_mul_htSum, e1, e2, e3,
    e5, e6, e7, e8, e4]

/-! ### The response of the fourth cumulant: (four) -/

/-- The term of the orientation `(u, v)` of the bond in (four):
`G(u, a) E^{ua,0} [J_H(v, z, w, b) + B(v, z) D(w, b) + B(v, w) D(b, z) +
B(v, b) D(z, w)]`, where `H` is the region outside the component `C` of `u`,
`B` is its pair function and `D = G - B`. -/
def J4Term (K : Sym2 V → ℝ) (Λ : Finset V) (u v a z w b : V) : ℝ :=
  dcMean K Λ (fun H => J4 K (Λ \ cluster H u) v z w b +
      pair K (Λ \ cluster H u) v z * (pair K Λ w b - pair K (Λ \ cluster H u) w b) +
      pair K (Λ \ cluster H u) v w * (pair K Λ b z - pair K (Λ \ cluster H u) b z) +
      pair K (Λ \ cluster H u) v b * (pair K Λ z w - pair K (Λ \ cluster H u) z w))
    ({u} ∆ {a}) ∅

theorem J4Term_eq (K : Sym2 V → ℝ) (Λ : Finset V) (u v a z w b : V) :
    J4Term K Λ u v a z w b =
      pair K Λ w b * dcMean K Λ (fun H => pair K (Λ \ cluster H u) v z) ({u} ∆ {a}) ∅ +
        pair K Λ b z * dcMean K Λ (fun H => pair K (Λ \ cluster H u) v w) ({u} ∆ {a}) ∅ +
        pair K Λ z w * dcMean K Λ (fun H => pair K (Λ \ cluster H u) v b) ({u} ∆ {a}) ∅ +
        (-1 / 2) * dcMean K Λ (fun H => outsideSum K Λ (cluster H u) v z w b) ({u} ∆ {a}) ∅ := by
  rw [← dcMean_linear]
  unfold J4Term
  congr 1
  funext H
  unfold J4 outsideSum
  rw [pair_comm K (Λ \ cluster H u) b z]
  ring

/-- With nonnegative couplings every term of (four) is nonnegative. -/
theorem J4Term_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (u v a z w b : V) :
    0 ≤ J4Term K Λ u v a z w b := by
  unfold J4Term
  refine dcMean_nonneg hK Λ (fun H => ?_) _ _
  have h1 := J4_nonneg hK (Λ \ cluster H u) v z w b
  have p1 := pair_nonneg hK (Λ \ cluster H u) v z
  have p2 := pair_nonneg hK (Λ \ cluster H u) v w
  have p3 := pair_nonneg hK (Λ \ cluster H u) v b
  have d1 := sub_nonneg.mpr (pair_outside_le hK Λ (cluster H u) w b)
  have d2 := sub_nonneg.mpr (pair_outside_le hK Λ (cluster H u) b z)
  have d3 := sub_nonneg.mpr (pair_outside_le hK Λ (cluster H u) z w)
  exact add_nonneg (add_nonneg (add_nonneg h1 (mul_nonneg p1 d1)) (mul_nonneg p2 d2))
    (mul_nonneg p3 d3)

/-- **Lemma 8.1, (four).** The response of the fourth cumulant to the
coupling of the bond `u v` is the sum of `J4Term` over the two orientations
of the bond. -/
theorem J4Resp_eq (K : Sym2 V → ℝ) {Λ : Finset V} {u v a z w b : V} (huv : u ≠ v) (hu : u ∈ Λ)
    (hv : v ∈ Λ) (ha : a ∈ Λ) (hz : z ∈ Λ) (hw : w ∈ Λ) (hb : b ∈ Λ) :
    J4Resp K Λ s(u, v) a z w b = J4Term K Λ u v a z w b + J4Term K Λ v u a z w b := by
  have hT := J4Term_eq K Λ u v a z w b
  have hT' := J4Term_eq K Λ v u a z w b
  have b1 := pairResp_eq_dcMean K huv hu hv ha hz
  have b2 := pairResp_eq_dcMean K huv hu hv ha hw
  have b3 := pairResp_eq_dcMean K huv hu hv ha hb
  have r_az := pairResp_mk K huv hu hv ha hz
  have r_aw := pairResp_mk K huv hu hv ha hw
  have r_ab := pairResp_mk K huv hu hv ha hb
  have r_wb := pairResp_mk K huv hu hv hw hb
  have r_zb := pairResp_mk K huv hu hv hz hb
  have r_zw := pairResp_mk K huv hu hv hz hw
  have r_Q := fourResp_mk K huv hu hv ha hz hw hb
  have hE := pair_subset hu hv
  have star : dcMean K Λ (fun H => outsideSum K Λ (cluster H u) v z w b) ({u} ∆ {a}) ∅ +
        dcMean K Λ (fun H => outsideSum K Λ (cluster H v) u z w b) ({v} ∆ {a}) ∅ =
      corr K Λ (({a} ∆ {z}) ∆ ({u} ∆ {v})) * pair K Λ w b +
        corr K Λ (({a} ∆ {w}) ∆ ({u} ∆ {v})) * pair K Λ z b +
        corr K Λ (({a} ∆ {b}) ∆ ({u} ∆ {v})) * pair K Λ z w +
        corr K Λ (({a} ∆ {z} ∆ {w} ∆ {b}) ∆ ({u} ∆ {v})) -
        corr K Λ (({w} ∆ {b}) ∆ ({u} ∆ {v})) * pair K Λ a z -
        corr K Λ (({z} ∆ {b}) ∆ ({u} ∆ {v})) * pair K Λ a w -
        corr K Λ (({z} ∆ {w}) ∆ ({u} ∆ {v})) * pair K Λ a b -
        four K Λ a z w b * pair K Λ u v := by
    have h := dcSum_outside_products_add K hu hv hz hw hb a
    rw [dcSum_marks_eq] at h
    have hdiv := congrArg (fun t => t / htSum K Λ ∅ ^ 2) h
    simp only [add_div, sub_div] at hdiv
    rw [htSum_mul_div K (symmDiff_subset (pair_subset ha hz) hE) (pair_subset hw hb),
      htSum_mul_div K (symmDiff_subset (pair_subset ha hw) hE) (pair_subset hz hb),
      htSum_mul_div K (symmDiff_subset (pair_subset ha hb) hE) (pair_subset hz hw),
      htSum_mul_div K (symmDiff_subset (four_subset ha hz hw hb) hE) (empty_subset Λ),
      htSum_mul_div K (symmDiff_subset (pair_subset hw hb) hE) (pair_subset ha hz),
      htSum_mul_div K (symmDiff_subset (pair_subset hz hb) hE) (pair_subset ha hw),
      htSum_mul_div K (symmDiff_subset (pair_subset hz hw) hE) (pair_subset ha hb),
      htSum_mul_div K (four_subset ha hz hw hb) hE, corr_empty, mul_one] at hdiv
    rw [pair_of_mem K hw hb, pair_of_mem K hz hb, pair_of_mem K hz hw, pair_of_mem K ha hz,
      pair_of_mem K ha hw, pair_of_mem K ha hb, pair_of_mem K hu hv, four_of_mem K ha hz hw hb]
    unfold dcMean
    linear_combination hdiv
  rw [J4Resp, hT, hT', pair_comm K Λ b z]
  linear_combination (pair K Λ w b) * b1 + (pair K Λ z b) * b2 + (pair K Λ z w) * b3 +
    (1 / 2 : ℝ) * star + (-(1 / 2) * pair K Λ w b) * r_az + (-(1 / 2) * pair K Λ z b) * r_aw +
    (-(1 / 2) * pair K Λ z w) * r_ab + ((1 / 2) * pair K Λ a z) * r_wb +
    ((1 / 2) * pair K Λ a w) * r_zb + ((1 / 2) * pair K Λ a b) * r_zw + (-(1 / 2 : ℝ)) * r_Q

/-- With nonnegative couplings the response of the fourth cumulant to the
coupling of a bond is nonnegative. -/
theorem J4Resp_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V} {u v a z w b : V}
    (huv : u ≠ v) (hu : u ∈ Λ) (hv : v ∈ Λ) (ha : a ∈ Λ) (hz : z ∈ Λ) (hw : w ∈ Λ)
    (hb : b ∈ Λ) : 0 ≤ J4Resp K Λ s(u, v) a z w b := by
  rw [J4Resp_eq K huv hu hv ha hz hw hb]
  exact add_nonneg (J4Term_nonneg hK Λ u v a z w b) (J4Term_nonneg hK Λ v u a z w b)

/-! ### The cancellation at a repeated label -/

/-- **Lemma 8.2.** For the list `(a, z, z, w)` the terms of (four) that carry
the loss `D(z, w)` at the repeated site, together with the visit of `z` by
the component, add up to `G(a, z) M(z, w)`. Coincidences among the labels
are allowed. -/
theorem repeat_response (K : Sym2 V → ℝ) {Λ : Finset V} {u v a z w : V} (huv : u ≠ v)
    (hu : u ∈ Λ) (hv : v ∈ Λ) (ha : a ∈ Λ) (hz : z ∈ Λ) (hw : w ∈ Λ) :
    dcMean K Λ (fun H => pair K (Λ \ cluster H u) v z *
          (pair K Λ z w - pair K (Λ \ cluster H u) z w) +
        pair K (Λ \ cluster H u) v w * connInd H u z) ({u} ∆ {a}) ∅ +
      dcMean K Λ (fun H => pair K (Λ \ cluster H v) u z *
          (pair K Λ z w - pair K (Λ \ cluster H v) z w) +
        pair K (Λ \ cluster H v) u w * connInd H v z) ({v} ∆ {a}) ∅ =
      pair K Λ a z * pairResp K Λ s(u, v) z w := by
  have h4 := J4Resp_eq K huv hu hv ha hz hz hw
  have t : ∀ p q : V, J4Term K Λ p q a z z w =
      pair K Λ z w * dcMean K Λ (fun H => pair K (Λ \ cluster H p) q z) ({p} ∆ {a}) ∅ +
        dcMean K Λ (fun H => pair K (Λ \ cluster H p) q z *
            (pair K Λ z w - pair K (Λ \ cluster H p) z w) +
          pair K (Λ \ cluster H p) q w * connInd H p z) ({p} ∆ {a}) ∅ := by
    intro p q
    rw [← dcMean_const_mul, ← dcMean_add]
    unfold J4Term
    congr 1
    funext H
    rw [J4_repeat, pair_self K hz, pair_outside_self K H p hz, pair_comm K Λ w z,
      pair_comm K (Λ \ cluster H p) w z]
    ring
  have b1 := pairResp_eq_dcMean K huv hu hv ha hz
  have hzz : pairResp K Λ s(u, v) z z = 0 := by
    rw [pairResp, ite_eq_left ⟨hz, hz⟩, corrResp, symmDiff_self, bot_symmDiff,
      Finset.bot_eq_empty, corr_empty, one_mul, sub_self]
  have hfr : fourResp K Λ s(u, v) a z z w = pairResp K Λ s(u, v) a w := by
    rw [fourResp, ite_eq_left ⟨ha, hz, hz, hw⟩, pairResp, ite_eq_left ⟨ha, hw⟩,
      symmDiff_symmDiff_cancel_right]
  have hJ : J4Resp K Λ s(u, v) a z z w =
      pairResp K Λ s(u, v) a z * pair K Λ z w + pair K Λ a z * pairResp K Λ s(u, v) z w := by
    unfold J4Resp
    rw [hzz, hfr, pair_self K hz]
    ring
  rw [hJ, t u v, t v u] at h4
  linear_combination (-1 : ℝ) * h4 + (pair K Λ z w) * b1

end HigherVoa.Ising
