module

public import HigherVoa.Ising.Transport
public import HigherVoa.Ising.Totals
public import HigherVoa.Ising.Exposure
public import Mathlib.Algebra.BigOperators.Field

/-!
# Two observation sites: the sum over totals

This is the second half of the proof of Proposition 3.2 of the manuscript: the
inequality `S_M² ≤ T (Q₀ + Q₁)` of `Transport.lean` is multiplied by the weight
(6) and summed over the totals.

The three sums over totals are computed by `Totals.lean`. The sum of the
meeting counts is `J(x₁, x₂, x₃, x₄)`. The sum of `C_{uv}` is
`G(x₁, u) G(x₄, v) J(x₂, u, x₃, v)`. The second moments become sums of
products of two weights of two visits, `twoVisit`: the weight
`G(a, b) P^{ab,0}(u, w ∈ C_ab)` of the event that the component of `a` under
a current from `a` to `b` and a vacuum current contains `u` and `w`.

The first result, `Ising.transport_region`, is inequality (13) for sites of
a finite region with the weights of two visits on the right. The bound on two
visits from formula (10), `Ising.twoVisit_le` of `Exposure.lean`, replaces
each weight by `G(u, w) (G(a, u) G(b, w) + G(a, w) G(b, u))`. This gives
(13) for sites of a finite region, `Ising.transport_sites`. The marks may
coincide.

## Main definitions

* `Ising.visitBound G a a' u w`: `G(u, w) H(u, w)` with
  `H(u, w) = a(u) a'(w) + a(w) a'(u)`, for two rows `a, a'` of the pair
  function.
* `Ising.diagram U b G a₁ a₂ a₃ a₄`: the sum on the right of (13) for the
  pairing `12|34` of four rows.

## Main statements

* `Ising.tendsto_totSum_meetCount`, `Ising.tendsto_totSum_connCount`,
  `Ising.tendsto_totSum_obs₀`, `Ising.tendsto_totSum_obs₁`: the sums over
  totals.
* `Ising.sq_totSum_le`: Cauchy–Schwarz over the totals of a box.
* `Ising.transport_region`: inequality (13) in a finite region, with the
  weights of two visits.
* `Ising.transport_sites`: inequality (13) for sites of a finite region.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Complements of pairs of colours and sources inside the region -/

theorem compl_pair_fst : ({(0, 0), (0, 1)} : Finset F2)ᶜ = {(1, 0), (1, 1)} := by decide

theorem compl_pair_snd : ({(0, 0), (1, 0)} : Finset F2)ᶜ = {(0, 1), (1, 1)} := by decide

theorem compl_pair_mid : ({(0, 1), (1, 0)} : Finset F2)ᶜ = {(0, 0), (1, 1)} := by decide

omit [DecidableEq V] in
theorem pairSrc_subset {Λ X Y : Finset V} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (k : F2) :
    pairSrc ((0, 0) : F2) (0, 1) X Y (fun _ => ∅) k ⊆ Λ := by
  unfold pairSrc
  split_ifs
  · exact hX
  · exact hY
  · exact empty_subset _

omit [DecidableEq V] in
theorem src4_subset {Λ X₁ X₂ X₃ X₄ : Finset V} (h₁ : X₁ ⊆ Λ) (h₂ : X₂ ⊆ Λ) (h₃ : X₃ ⊆ Λ)
    (h₄ : X₄ ⊆ Λ) (k : F2) : src4 X₁ X₂ X₃ X₄ k ⊆ Λ := by
  unfold src4
  split_ifs <;> assumption

/-! ### A connection under two pairs of sources -/

omit [DecidableEq V] in
theorem meetInd_eq_connInd_of_conn {H : Finset (Sym2 V)} {a u c v : V} (h₁ : Conn H a u)
    (h₂ : Conn H c v) : meetInd H a u c v = connInd H u v := by
  unfold meetInd
  rw [connInd_of_conn h₁, one_mul]
  by_cases h : Conn H u v
  · rw [connInd_of_conn h, connInd_of_conn (h₁.trans (h.trans h₂.symm)),
      connInd_of_conn (h₁.trans h), mul_one]
  · rw [connInd_of_not_conn h, connInd_of_not_conn fun h' : Conn H a v => h (h₁.symm.trans h'),
      mul_zero]

/-- With the sources `a, u` in one current and `c, v` in the other, the four
sites are together exactly when `u` is joined to `v`. -/
theorem connInd_mul_dcInner (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (a u c v : V) :
    connInd H u v * dcInner K H ({a} ∆ {u}) ({c} ∆ {v}) =
      meetInd H a u c v * dcInner K H ({a} ∆ {u}) ({c} ∆ {v}) := by
  by_cases h₁ : Conn H a u
  · by_cases h₂ : Conn H c v
    · rw [meetInd_eq_connInd_of_conn h₁ h₂]
    · have h0 : dcInner K H ({a} ∆ {u}) ({c} ∆ {v}) = 0 := by
        rw [dcInner_comm K H ({a} ∆ {u}) ({c} ∆ {v}), dcInner_pair K hH c v,
          connInd_of_not_conn h₂, zero_mul]
      rw [h0, mul_zero, mul_zero]
  · have h0 : dcInner K H ({a} ∆ {u}) ({c} ∆ {v}) = 0 := by
      rw [dcInner_pair K hH a u, connInd_of_not_conn h₁, zero_mul]
    rw [h0, mul_zero, mul_zero]

theorem dcSum_connInd_eq (K : Sym2 V → ℝ) (Λ : Finset V) (a u c v : V) :
    dcSum K Λ (fun H => connInd H u v) ({a} ∆ {u}) ({c} ∆ {v}) =
      dcSum K Λ (fun H => meetInd H a u c v) ({a} ∆ {u}) ({c} ∆ {v}) := by
  unfold dcSum
  exact Finset.sum_congr rfl fun H hH =>
    connInd_mul_dcInner K (not_isDiag_of_subset_edges (mem_powerset.mp hH)) a u c v

theorem dcSum_comm (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (A B : Finset V) :
    dcSum K Λ Φ A B = dcSum K Λ Φ B A := by
  unfold dcSum
  exact Finset.sum_congr rfl fun H _ => by rw [dcInner_comm]

/-! ### Sums over the totals of a box -/

/-- The sum over the totals in the box `N` of the weight of the total times a
number attached to the total. -/
def totSum (K : Sym2 V → ℝ) (Λ : Finset V) (N : ℕ) (X : (edges Λ → ℕ) → ℝ) : ℝ :=
  ∑ m ∈ totalBox (edges Λ) N, totalWeight K (edges Λ) m * X m

theorem totSum_sum (K : Sym2 V → ℝ) (Λ : Finset V) (N : ℕ) {β : Type*} (s : Finset β)
    (X : β → (edges Λ → ℕ) → ℝ) :
    totSum K Λ N (fun m => ∑ j ∈ s, X j m) = ∑ j ∈ s, totSum K Λ N (X j) := by
  unfold totSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]

theorem totSum_const_mul (K : Sym2 V → ℝ) (Λ : Finset V) (N : ℕ) (a : ℝ)
    (X : (edges Λ → ℕ) → ℝ) : totSum K Λ N (fun m => a * X m) = a * totSum K Λ N X := by
  unfold totSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem totSum_add (K : Sym2 V → ℝ) (Λ : Finset V) (N : ℕ) (X Y : (edges Λ → ℕ) → ℝ) :
    totSum K Λ N (fun m => X m + Y m) = totSum K Λ N X + totSum K Λ N Y := by
  unfold totSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- **Cauchy–Schwarz over the totals of a box.** -/
theorem sq_totSum_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (N : ℕ)
    {S T Q : (edges Λ → ℕ) → ℝ} (hT : ∀ m, 0 ≤ T m) (hQ : ∀ m, 0 ≤ Q m)
    (h : ∀ m, S m ^ 2 ≤ T m * Q m) :
    totSum K Λ N S ^ 2 ≤ totSum K Λ N T * totSum K Λ N Q := by
  unfold totSum
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun m _ => mul_nonneg (totalWeight_nonneg hK _ m) (hT m))
    (fun m _ => mul_nonneg (totalWeight_nonneg hK _ m) (hQ m)) fun m _ => ?_
  calc (totalWeight K (edges Λ) m * S m) ^ 2
      = totalWeight K (edges Λ) m ^ 2 * S m ^ 2 := by ring
    _ ≤ totalWeight K (edges Λ) m ^ 2 * (T m * Q m) :=
        mul_le_mul_of_nonneg_left (h m) (sq_nonneg _)
    _ = totalWeight K (edges Λ) m * T m * (totalWeight K (edges Λ) m * Q m) := by ring

/-! ### The three sums over totals -/

/-- The sum over totals of the meeting count. Divided by `Z⁴` it is
`J(x₁, x₂, x₃, x₄)`. -/
theorem tendsto_totSum_meetCount (K : Sym2 V → ℝ) {Λ : Finset V} {x₁ x₂ x₃ x₄ : V}
    (h₁ : x₁ ∈ Λ) (h₂ : x₂ ∈ Λ) (h₃ : x₃ ∈ Λ) (h₄ : x₄ ∈ Λ) :
    Tendsto (fun N => totSum K Λ N fun m => meetCount (tends (edges Λ) m) x₁ x₂ x₃ x₄) atTop
      (𝓝 (dcSum K Λ (fun H => meetInd H x₁ x₂ x₃ x₄) ({x₁} ∆ {x₂}) ({x₃} ∆ {x₄}) *
        (htSum K Λ ∅ * htSum K Λ ∅))) := by
  have h : Tendsto (fun N => occSum K Λ
      (pairSrc ((0, 0) : F2) (0, 1) ({x₁} ∆ {x₂}) ({x₃} ∆ {x₄}) fun _ => ∅) {(0, 0), (0, 1)} N
      fun H₁ H₂ => meetInd H₁ x₁ x₂ x₃ x₄ * (fun _ => (1 : ℝ)) H₂) atTop
      (𝓝 (dcSum K Λ (fun H => meetInd H x₁ x₂ x₃ x₄) ({x₁} ∆ {x₂}) ({x₃} ∆ {x₄}) *
        dcSum K Λ (fun _ => 1) ∅ ∅)) :=
    tendsto_occSum_mul K Λ (pairSrc_subset (pair_subset h₁ h₂) (pair_subset h₃ h₄))
      (by decide) (by decide) compl_pair_fst (fun H => meetInd H x₁ x₂ x₃ x₄) fun _ => 1
  rw [htSum_mul_htSum]
  refine Tendsto.congr (fun N => ?_) h
  unfold occSum boxSum totSum meetCount
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_one _

/-- The sum over totals of `C_{uv}`. Divided by `Z⁴` it is
`G(x₁, u) G(x₄, v) J(x₂, u, x₃, v)`. -/
theorem tendsto_totSum_connCount (K : Sym2 V → ℝ) {Λ : Finset V} {x₁ x₂ x₃ x₄ u v : V}
    (h₁ : x₁ ∈ Λ) (h₂ : x₂ ∈ Λ) (h₃ : x₃ ∈ Λ) (h₄ : x₄ ∈ Λ) (hu : u ∈ Λ) (hv : v ∈ Λ) :
    Tendsto (fun N => totSum K Λ N fun m => connCount (tends (edges Λ) m) x₁ x₂ x₃ x₄ u v)
      atTop (𝓝 (dcSum K Λ (fun H => connInd H u v) ({x₂} ∆ {u}) ({x₃} ∆ {v}) *
        (htSum K Λ ({x₁} ∆ {u}) * htSum K Λ ({x₄} ∆ {v})))) := by
  have h : Tendsto (fun N => occSum K Λ
      (src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v})) {(0, 1), (1, 0)} N
      fun H₁ H₂ => connInd H₁ u v * (fun _ => (1 : ℝ)) H₂) atTop
      (𝓝 (dcSum K Λ (fun H => connInd H u v) ({x₂} ∆ {u}) ({x₃} ∆ {v}) *
        dcSum K Λ (fun _ => 1) ({x₁} ∆ {u}) ({x₄} ∆ {v}))) :=
    tendsto_occSum_mul K Λ (src4_subset (pair_subset h₁ hu) (pair_subset h₂ hu)
      (pair_subset h₃ hv) (pair_subset h₄ hv)) (by decide) (by decide) compl_pair_mid
      (fun H => connInd H u v) fun _ => 1
  rw [htSum_mul_htSum]
  refine Tendsto.congr (fun N => ?_) h
  unfold occSum boxSum totSum connCount
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_one _

/-- The sum over totals of the second moment of the observable of the first
grouping. -/
theorem tendsto_totSum_obs₀ (K : Sym2 V → ℝ) {Λ : Finset V} {x₁ x₂ x₃ x₄ : V} (h₁ : x₁ ∈ Λ)
    (h₂ : x₂ ∈ Λ) (h₃ : x₃ ∈ Λ) (h₄ : x₄ ∈ Λ) (U : Finset V) (b : V → V → ℝ) :
    Tendsto (fun N => totSum K Λ N fun m =>
        ∑ c ∈ colourings (tends (edges Λ) m) (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
          obs₀ (tends (edges Λ) m) x₁ x₃ U b c ^ 2) atTop
      (𝓝 (∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (dcSum K Λ (fun H => connInd H x₁ u * connInd H x₁ w) ∅ ({x₁} ∆ {x₂}) *
          dcSum K Λ (fun H => connInd H x₃ v * connInd H x₃ z) ∅ ({x₃} ∆ {x₄})))) := by
  have h : Tendsto (fun N => occSum K Λ (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄}))
      {(0, 0), (0, 1)} N fun H₁ H₂ =>
        (∑ u ∈ U, ∑ v ∈ U, b u v * (connInd H₁ x₁ u * connInd H₂ x₃ v)) ^ 2) atTop
      (𝓝 (∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (dcSum K Λ (fun H => connInd H x₁ u * connInd H x₁ w) ∅ ({x₁} ∆ {x₂}) *
          dcSum K Λ (fun H => connInd H x₃ v * connInd H x₃ z) ∅ ({x₃} ∆ {x₄})))) :=
    tendsto_occSum_sq K Λ (src4_subset (empty_subset _) (pair_subset h₁ h₂) (empty_subset _)
      (pair_subset h₃ h₄)) (by decide) (by decide) compl_pair_fst U b
      (fun u H => connInd H x₁ u) fun v H => connInd H x₃ v
  refine Tendsto.congr (fun N => ?_) h
  unfold occSum boxSum totSum obs₀
  rw [compl_pair_fst]

/-- The sum over totals of the second moment of the observable of the second
grouping. -/
theorem tendsto_totSum_obs₁ (K : Sym2 V → ℝ) {Λ : Finset V} {x₁ x₂ x₃ x₄ : V} (h₁ : x₁ ∈ Λ)
    (h₂ : x₂ ∈ Λ) (h₃ : x₃ ∈ Λ) (h₄ : x₄ ∈ Λ) (U : Finset V) (b : V → V → ℝ) :
    Tendsto (fun N => totSum K Λ N fun m =>
        ∑ c ∈ colourings (tends (edges Λ) m) (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
          obs₁ (tends (edges Λ) m) x₁ x₂ U b c ^ 2) atTop
      (𝓝 (∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (dcSum K Λ (fun H => connInd H x₁ u * connInd H x₁ w) ∅ ({x₁} ∆ {x₃}) *
          dcSum K Λ (fun H => connInd H x₂ v * connInd H x₂ z) ∅ ({x₂} ∆ {x₄})))) := by
  have h : Tendsto (fun N => occSum K Λ (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}))
      {(0, 0), (1, 0)} N fun H₁ H₂ =>
        (∑ u ∈ U, ∑ v ∈ U, b u v * (connInd H₁ x₁ u * connInd H₂ x₂ v)) ^ 2) atTop
      (𝓝 (∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (dcSum K Λ (fun H => connInd H x₁ u * connInd H x₁ w) ∅ ({x₁} ∆ {x₃}) *
          dcSum K Λ (fun H => connInd H x₂ v * connInd H x₂ z) ∅ ({x₂} ∆ {x₄})))) :=
    tendsto_occSum_sq K Λ (src4_subset (empty_subset _) (empty_subset _) (pair_subset h₁ h₃)
      (pair_subset h₂ h₄)) (by decide) (by decide) compl_pair_snd U b
      (fun u H => connInd H x₁ u) fun v H => connInd H x₂ v
  refine Tendsto.congr (fun N => ?_) h
  unfold occSum boxSum totSum obs₁
  rw [compl_pair_snd]

/-! ### Inequality (13) in a finite region -/

/-- **Two observation sites in a finite region.** For sites `x₁, …, x₄` of
`Λ`, a set `U ⊆ Λ` of observation sites and `b ≥ 0`,
`[∑_{u,v} b(u,v) G(x₁,u) G(x₄,v) J(x₂,u,x₃,v)]²` is at most
`J(x₁,x₂,x₃,x₄)` times the sum over the pairings `12|34` and `13|24` of
`∑ b(u,v) b(w,z) W(u,w) W'(v,z)`, where `W` and `W'` are the weights of two
visits of the two pairs of the pairing. This is (13) of the manuscript before
the weights of two visits are bounded by (10). -/
theorem transport_region {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V} {x₁ x₂ x₃ x₄ : V}
    (h₁ : x₁ ∈ Λ) (h₂ : x₂ ∈ Λ) (h₃ : x₃ ∈ Λ) (h₄ : x₄ ∈ Λ) {U : Finset V} (hU : U ⊆ Λ)
    {b : V → V → ℝ} (hb : ∀ u v, 0 ≤ b u v) :
    (∑ u ∈ U, ∑ v ∈ U, b u v * (pair K Λ x₁ u * pair K Λ x₄ v * J4 K Λ x₂ u x₃ v)) ^ 2 ≤
      J4 K Λ x₁ x₂ x₃ x₄ *
        (∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
            (twoVisit K Λ x₁ x₂ u w * twoVisit K Λ x₃ x₄ v z) +
          ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
            (twoVisit K Λ x₁ x₃ u w * twoVisit K Λ x₂ x₄ v z)) := by
  have hZ : 0 < htSum K Λ ∅ := htSum_empty_pos K Λ
  have hZne : htSum K Λ ∅ ≠ 0 := hZ.ne'
  -- The inequality at a fixed total, summed over a box by Cauchy–Schwarz.
  have hN : ∀ N : ℕ,
      (totSum K Λ N fun m =>
        ∑ u ∈ U, ∑ v ∈ U, b u v * connCount (tends (edges Λ) m) x₁ x₂ x₃ x₄ u v) ^ 2 ≤
      (totSum K Λ N fun m => meetCount (tends (edges Λ) m) x₁ x₂ x₃ x₄) *
        totSum K Λ N fun m =>
          (∑ c ∈ colourings (tends (edges Λ) m) (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
            obs₀ (tends (edges Λ) m) x₁ x₃ U b c ^ 2) +
          ∑ c ∈ colourings (tends (edges Λ) m) (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
            obs₁ (tends (edges Λ) m) x₁ x₂ U b c ^ 2 := by
    intro N
    refine sq_totSum_le hK Λ N (fun m => meetCount_nonneg _ _ _ _ _)
      (fun m => add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) fun m => ?_
    exact transport_fixed_total (tends (edges Λ) m) (tends_not_isDiag Λ m) x₁ x₂ x₃ x₄ U b hb
  -- The three limits.
  have hS : Tendsto (fun N => totSum K Λ N fun m =>
      ∑ u ∈ U, ∑ v ∈ U, b u v * connCount (tends (edges Λ) m) x₁ x₂ x₃ x₄ u v) atTop
      (𝓝 (∑ u ∈ U, ∑ v ∈ U, b u v *
        (dcSum K Λ (fun H => connInd H u v) ({x₂} ∆ {u}) ({x₃} ∆ {v}) *
          (htSum K Λ ({x₁} ∆ {u}) * htSum K Λ ({x₄} ∆ {v}))))) := by
    have e : ∀ N : ℕ, (totSum K Λ N fun m =>
        ∑ u ∈ U, ∑ v ∈ U, b u v * connCount (tends (edges Λ) m) x₁ x₂ x₃ x₄ u v) =
        ∑ u ∈ U, ∑ v ∈ U, b u v *
          totSum K Λ N fun m => connCount (tends (edges Λ) m) x₁ x₂ x₃ x₄ u v := by
      intro N
      rw [totSum_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [totSum_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [totSum_const_mul]
    refine Tendsto.congr (fun N => (e N).symm) ?_
    exact tendsto_finsetSum _ fun u hu => tendsto_finsetSum _ fun v hv =>
      Tendsto.const_mul _ (tendsto_totSum_connCount K h₁ h₂ h₃ h₄ (hU hu) (hU hv))
  have hT := tendsto_totSum_meetCount K h₁ h₂ h₃ h₄
  have hQ : Tendsto (fun N => totSum K Λ N fun m =>
      (∑ c ∈ colourings (tends (edges Λ) m) (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
        obs₀ (tends (edges Λ) m) x₁ x₃ U b c ^ 2) +
      ∑ c ∈ colourings (tends (edges Λ) m) (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
        obs₁ (tends (edges Λ) m) x₁ x₂ U b c ^ 2) atTop
      (𝓝 ((∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
          (dcSum K Λ (fun H => connInd H x₁ u * connInd H x₁ w) ∅ ({x₁} ∆ {x₂}) *
            dcSum K Λ (fun H => connInd H x₃ v * connInd H x₃ z) ∅ ({x₃} ∆ {x₄}))) +
        ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
          (dcSum K Λ (fun H => connInd H x₁ u * connInd H x₁ w) ∅ ({x₁} ∆ {x₃}) *
            dcSum K Λ (fun H => connInd H x₂ v * connInd H x₂ z) ∅ ({x₂} ∆ {x₄})))) := by
    refine Tendsto.congr (fun N => (totSum_add K Λ N _ _).symm) ?_
    exact (tendsto_totSum_obs₀ K h₁ h₂ h₃ h₄ U b).add (tendsto_totSum_obs₁ K h₁ h₂ h₃ h₄ U b)
  have hmain := le_of_tendsto_of_tendsto' (hS.pow 2) (hT.mul hQ) hN
  -- The normalization by the fourth power of the partition function.
  have eS : ∑ u ∈ U, ∑ v ∈ U, b u v * (pair K Λ x₁ u * pair K Λ x₄ v * J4 K Λ x₂ u x₃ v) =
      (∑ u ∈ U, ∑ v ∈ U, b u v *
        (dcSum K Λ (fun H => connInd H u v) ({x₂} ∆ {u}) ({x₃} ∆ {v}) *
          (htSum K Λ ({x₁} ∆ {u}) * htSum K Λ ({x₄} ∆ {v})))) / htSum K Λ ∅ ^ 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [pair_of_mem K h₁ (hU hu), pair_of_mem K h₄ (hU hv),
      J4_eq_dcMean K h₂ (hU hu) h₃ (hU hv), dcMean, ← dcSum_connInd_eq,
      corr_eq_htSum K (pair_subset h₁ (hU hu)), corr_eq_htSum K (pair_subset h₄ (hU hv))]
    ring
  have eT : J4 K Λ x₁ x₂ x₃ x₄ =
      dcSum K Λ (fun H => meetInd H x₁ x₂ x₃ x₄) ({x₁} ∆ {x₂}) ({x₃} ∆ {x₄}) *
        (htSum K Λ ∅ * htSum K Λ ∅) / htSum K Λ ∅ ^ 4 := by
    rw [J4_eq_dcMean K h₁ h₂ h₃ h₄, dcMean,
      div_eq_div_iff (pow_ne_zero 2 hZne) (pow_ne_zero 4 hZne)]
    ring
  have eQ : ∀ a b' c d : V,
      ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (twoVisit K Λ a b' u w * twoVisit K Λ c d v z) =
      (∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (dcSum K Λ (fun H => connInd H a u * connInd H a w) ∅ ({a} ∆ {b'}) *
          dcSum K Λ (fun H => connInd H c v * connInd H c z) ∅ ({c} ∆ {d}))) /
        htSum K Λ ∅ ^ 4 := by
    intro a b' c d
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
    rw [twoVisit, twoVisit, dcMean, dcMean, dcSum_comm K Λ _ ({a} ∆ {b'}) ∅,
      dcSum_comm K Λ _ ({c} ∆ {d}) ∅]
    ring
  rw [eS, eT, eQ x₁ x₂ x₃ x₄, eQ x₁ x₃ x₂ x₄, ← add_div, div_pow, sq (htSum K Λ ∅ ^ 4),
    div_mul_div_comm]
  exact div_le_div_of_nonneg_right hmain (by positivity)

/-! ### Inequality (13) for sites of a finite region -/

/-- The bound (10) on a weight of two visits: `G(u, w) H(u, w)` with
`H(u, w) = a(u) a'(w) + a(w) a'(u)`, for a pair function `G` and two of its
rows `a = G(A, ·)` and `a' = G(A', ·)`. -/
def visitBound (G : V → V → ℝ) (a a' : V → ℝ) (u w : V) : ℝ :=
  G u w * (a u * a' w + a w * a' u)

/-- The diagram on the right of (13) for the pairing `12|34` of four rows:
`∑ b(u,v) b(w,z) G(u,w) G(v,z) H₁₂(u,w) H₃₄(v,z)` over `u, w, v, z ∈ U`. -/
def diagram (U : Finset V) (b : V → V → ℝ) (G : V → V → ℝ) (a₁ a₂ a₃ a₄ : V → ℝ) : ℝ :=
  ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U,
    b u v * b w z * (visitBound G a₁ a₂ u w * visitBound G a₃ a₄ v z)

omit [DecidableEq V] in
theorem visitBound_nonneg {G : V → V → ℝ} {a a' : V → ℝ} (hG : ∀ u w, 0 ≤ G u w)
    (ha : ∀ u, 0 ≤ a u) (ha' : ∀ u, 0 ≤ a' u) (u w : V) : 0 ≤ visitBound G a a' u w := by
  unfold visitBound
  exact mul_nonneg (hG u w) (add_nonneg (mul_nonneg (ha u) (ha' w)) (mul_nonneg (ha w) (ha' u)))

omit [DecidableEq V] in
theorem diagram_nonneg {U : Finset V} {b : V → V → ℝ} (hb : ∀ u v, 0 ≤ b u v)
    {G : V → V → ℝ} (hG : ∀ u w, 0 ≤ G u w) {a₁ a₂ a₃ a₄ : V → ℝ} (h₁ : ∀ u, 0 ≤ a₁ u)
    (h₂ : ∀ u, 0 ≤ a₂ u) (h₃ : ∀ u, 0 ≤ a₃ u) (h₄ : ∀ u, 0 ≤ a₄ u) :
    0 ≤ diagram U b G a₁ a₂ a₃ a₄ := by
  unfold diagram
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun v _ =>
    Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hb u v) (hb w z))
      (mul_nonneg (visitBound_nonneg hG h₁ h₂ u w) (visitBound_nonneg hG h₃ h₄ v z))

/-- The sum of products of two weights of two visits is at most the diagram
of the pairing, by the bound (10) on two visits. -/
theorem sum_twoVisit_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V} {a a' c c' : V}
    (ha : a ∈ Λ) (ha' : a' ∈ Λ) (hc : c ∈ Λ) (hc' : c' ∈ Λ) {U : Finset V} (hU : U ⊆ Λ)
    {b : V → V → ℝ} (hb : ∀ u v, 0 ≤ b u v) :
    ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U, ∑ z ∈ U, b u v * b w z *
        (twoVisit K Λ a a' u w * twoVisit K Λ c c' v z) ≤
      diagram U b (pair K Λ) (pair K Λ a) (pair K Λ a') (pair K Λ c) (pair K Λ c') := by
  unfold diagram
  refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw =>
    Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun z hz => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hb u v) (hb w z))
  have h1 : twoVisit K Λ a a' u w ≤ visitBound (pair K Λ) (pair K Λ a) (pair K Λ a') u w :=
    twoVisit_le hK ha ha' (hU hu) (hU hw)
  have h2 : twoVisit K Λ c c' v z ≤ visitBound (pair K Λ) (pair K Λ c) (pair K Λ c') v z :=
    twoVisit_le hK hc hc' (hU hv) (hU hz)
  exact mul_le_mul h1 h2 (twoVisit_nonneg hK Λ c c' v z)
    (visitBound_nonneg (pair_nonneg hK Λ) (pair_nonneg hK Λ a) (pair_nonneg hK Λ a') u w)

/-- **Two observation sites: inequality (13) for sites of a finite region.**
For sites `x₁, …, x₄` of `Λ`, a set `U ⊆ Λ` of observation sites and `b ≥ 0`,
`[∑_{u,v} b(u,v) G(x₁,u) G(x₄,v) J(x₂,u,x₃,v)]²` is at most
`J(x₁,x₂,x₃,x₄)` times the sum over the pairings `12|34` and `13|24` of
`∑ b(u,v) b(w,z) G(u,w) G(v,z) H_{ij}(u,w) H_{kl}(v,z)`, where
`H_{ij}(u,w) = G(x_i,u) G(x_j,w) + G(x_i,w) G(x_j,u)`. The sites `x₁, …, x₄`
need not be distinct. -/
theorem transport_sites {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V} {x₁ x₂ x₃ x₄ : V}
    (h₁ : x₁ ∈ Λ) (h₂ : x₂ ∈ Λ) (h₃ : x₃ ∈ Λ) (h₄ : x₄ ∈ Λ) {U : Finset V} (hU : U ⊆ Λ)
    {b : V → V → ℝ} (hb : ∀ u v, 0 ≤ b u v) :
    (∑ u ∈ U, ∑ v ∈ U, b u v * (pair K Λ x₁ u * pair K Λ x₄ v * J4 K Λ x₂ u x₃ v)) ^ 2 ≤
      J4 K Λ x₁ x₂ x₃ x₄ *
        (diagram U b (pair K Λ) (pair K Λ x₁) (pair K Λ x₂) (pair K Λ x₃) (pair K Λ x₄) +
          diagram U b (pair K Λ) (pair K Λ x₁) (pair K Λ x₃) (pair K Λ x₂) (pair K Λ x₄)) :=
  (transport_region hK h₁ h₂ h₃ h₄ hU hb).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (sum_twoVisit_le hK h₁ h₂ h₃ h₄ hU hb) (sum_twoVisit_le hK h₁ h₃ h₂ h₄ hU hb))
      (J4_nonneg hK Λ x₁ x₂ x₃ x₄))

end HigherVoa.Ising
