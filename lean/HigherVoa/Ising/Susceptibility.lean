module

public import HigherVoa.Ising.Symmetry
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The pair sum over a cube at a critical coupling

Section 5 needs a linear lower bound on the susceptibility in a cube.
Here `X_s ≥ s + 1` follows from Simon's inequality on finite regions
and divergence of the full susceptibility.

The argument is the one of Simon and Lieb in finite volume. Let `φ_k` be the
sum of the pair function of the free state over the sphere of radius `k` in
the maximum norm. On a finite region `Λ`, Simon's inequality around a site
`x` bounds the row sum `∑_y G_Λ(x,y)` by the number of sites of a cube plus
`φ_k` times the largest row sum. If `φ_k < 1` the row sums are bounded
uniformly in `Λ`, hence the susceptibility is finite. At a coupling of
infinite susceptibility `φ_k ≥ 1` for every `k`, and `X_s` is the sum of
`φ_k` over `k ≤ s`.

## Main statements

* `Ising.Conn.exists_level`: a chain of edges crosses every level of a
  function that changes by at most one along an edge.
* `Ising.pair_le_sum_shell`: Simon's inequality for the nearest-neighbour
  model on a finite region, with the sphere around `x` as separating set.
* `Ising.chi_lt_top_of_sphereSum_lt_one`: `φ_k < 1` implies `χ < ∞`.
* `Ising.X_ge_of_chi_eq_top`: `χ = ∞` implies `X_s ≥ s + 1`.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped symmDiff Topology

namespace HigherVoa.Ising

/-! ### Chains of edges -/

section Chains

variable {V : Type*} [DecidableEq V]

/-- A chain of edges of a region that starts in the region ends in it. -/
theorem Conn.mem_of_subset_edges {Λ : Finset V} {H : Finset (Sym2 V)} (hH : H ⊆ edges Λ)
    {x y : V} (h : Conn H x y) (hx : x ∈ Λ) : y ∈ Λ := by
  unfold Conn at h
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact mem_of_mem_edges (hH hbc) (Sym2.mem_mk_right _ _)

omit [DecidableEq V] in
/-- A chain of edges crosses every level of a function that increases by at
most one along each edge. -/
theorem Conn.exists_level {H : Finset (Sym2 V)} {f : V → ℕ}
    (hf : ∀ a b, s(a, b) ∈ H → f b ≤ f a + 1) {x y : V} (h : Conn H x y) {k : ℕ}
    (hx : f x ≤ k) (hy : k ≤ f y) : ∃ b, f b = k ∧ Conn H x b := by
  unfold Conn at h
  induction h with
  | refl => exact ⟨x, le_antisymm hx hy, Conn.refl H x⟩
  | @tail b c hxb hbc ih =>
    by_cases hb : k ≤ f b
    · exact ih hb
    · have := hf b c hbc
      exact ⟨c, by omega, Relation.ReflTransGen.tail hxb hbc⟩

/-- The pair function of a finite region is at most that of the free
state. -/
theorem pair_le_pairInf {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (x y : V) :
    pair K Λ x y ≤ pairInf K x y := by
  unfold pair
  split_ifs
  · exact corr_le_corrInf K Λ _
  · exact pairInf_nonneg hK x y

end Chains

/-! ### The maximum norm on the cubic lattice -/

/-- The maximum norm of a site. -/
def nrm (x : Site) : ℕ := Finset.univ.sup fun i => (x i).natAbs

theorem nrm_le {x : Site} {s : ℕ} : nrm x ≤ s ↔ ∀ i, (x i).natAbs ≤ s := by
  simp [nrm, Finset.sup_le_iff]

theorem nrm_zero : nrm 0 = 0 := Nat.le_zero.mp (nrm_le.mpr fun i => by simp)

theorem mem_box_iff_nrm {s : ℕ} {x : Site} : x ∈ box s ↔ nrm x ≤ s := by
  rw [mem_box, nrm_le]
  refine forall_congr' fun i => ?_
  rw [Int.abs_eq_natAbs, Int.ofNat_le]

theorem dist1_of_nnCoupling_ne_zero {β : ℝ} {x y : Site} (h : nnCoupling β s(x, y) ≠ 0) :
    dist1 x y = 1 := by
  by_contra hd
  exact h (by simp [hd])

theorem natAbs_le_of_dist1 {x y : Site} (h : dist1 x y = 1) (i : Fin 3) :
    (y i).natAbs ≤ (x i).natAbs + 1 := by
  have h1 : |x i - y i| ≤ dist1 x y :=
    Finset.single_le_sum (f := fun i => |x i - y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  rw [h, abs_le] at h1
  omega

/-- The maximum norm changes by at most one along a nearest-neighbour edge. -/
theorem nrm_le_of_dist1 {x y : Site} (h : dist1 x y = 1) : nrm y ≤ nrm x + 1 :=
  nrm_le.mpr fun i => (natAbs_le_of_dist1 h i).trans
    (Nat.add_le_add_right (nrm_le.mp le_rfl i) 1)

/-- The sphere of radius `k` in the maximum norm. -/
def sphere (k : ℕ) : Finset Site := {x ∈ box k | nrm x = k}

theorem mem_sphere {k : ℕ} {x : Site} : x ∈ sphere k ↔ nrm x = k := by
  rw [sphere, Finset.mem_filter, mem_box_iff_nrm]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- `φ_k`: the sum of the pair function of the free state from the origin
over the sphere of radius `k`. -/
def sphereSum (β : ℝ) (k : ℕ) : ℝ := ∑ b ∈ sphere k, G β 0 b

theorem sphereSum_nonneg {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) : 0 ≤ sphereSum β k :=
  Finset.sum_nonneg fun b _ => G_nonneg hβ 0 b

/-! ### Simon's inequality around a site -/

/-- Simon's inequality for the nearest-neighbour model on a finite region:
the sites of the region at distance exactly `k` from `x` separate `x` from
every site at distance at least `k`. -/
theorem pair_le_sum_shell {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ)
    (hy : y ∈ Λ) {k : ℕ} (hk : k ≤ nrm (y - x)) :
    pair (nnCoupling β) Λ x y ≤
      ∑ b ∈ Λ with nrm (b - x) = k,
        pair (nnCoupling β) Λ x b * pair (nnCoupling β) Λ b y := by
  refine pair_simon (nnCoupling_nonneg hβ) hx hy (Finset.filter_subset _ _)
    fun H hH hsupp hc => ?_
  have hf : ∀ a b, s(a, b) ∈ H → nrm (b - x) ≤ nrm (a - x) + 1 := fun a b hab =>
    nrm_le_of_dist1 (by
      rw [dist1_sub_right]
      exact dist1_of_nnCoupling_ne_zero (hsupp _ hab))
  have h0 : nrm (x - x) ≤ k := by
    rw [sub_self, nrm_zero]
    exact Nat.zero_le k
  obtain ⟨b, hb, hcb⟩ := Conn.exists_level (f := fun z => nrm (z - x)) hf hc h0 hk
  exact ⟨b, Finset.mem_filter.mpr
    ⟨hcb.mem_of_subset_edges (Finset.mem_powerset.mp hH) hx, hb⟩, hcb⟩

/-- The pair function of a finite region, summed over the sites at distance
`k` from `x`, is at most `φ_k`. -/
theorem sum_shell_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (x : Site) (k : ℕ) :
    ∑ b ∈ Λ with nrm (b - x) = k, pair (nnCoupling β) Λ x b ≤ sphereSum β k := by
  have h1 : ∀ b ∈ ({b ∈ Λ | nrm (b - x) = k} : Finset Site),
      pair (nnCoupling β) Λ x b ≤ G β 0 (b - x) := fun b _ => by
    rw [← G_eq_zero_sub]
    exact pair_le_pairInf (nnCoupling_nonneg hβ) Λ x b
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 : ∑ b ∈ Λ with nrm (b - x) = k, G β 0 (b - x) =
      ∑ c ∈ ({b ∈ Λ | nrm (b - x) = k} : Finset Site).image (fun b => b - x), G β 0 c :=
    (Finset.sum_image fun a _ b _ h => sub_left_inj.mp h).symm
  rw [h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => G_nonneg hβ 0 c
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  exact mem_sphere.mpr (Finset.mem_filter.mp hb).2

/-- One step of the Simon–Lieb argument: a row sum of the pair function of a
finite region is at most the number of sites of a cube plus `φ_k` times a
common bound `M` for the row sums. -/
theorem rowSum_le_add {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {x : Site} (hx : x ∈ Λ) (k : ℕ)
    {M : ℝ} (hM : ∀ b ∈ Λ, ∑ y ∈ Λ, pair (nnCoupling β) Λ b y ≤ M) :
    ∑ y ∈ Λ, pair (nnCoupling β) Λ x y ≤ (box k).card + sphereSum β k * M := by
  have hK := nnCoupling_nonneg hβ
  have hM0 : 0 ≤ M :=
    (Finset.sum_nonneg fun y _ => pair_nonneg hK Λ x y).trans (hM x hx)
  rw [← Finset.sum_filter_add_sum_filter_not Λ (fun y => nrm (y - x) < k)]
  refine add_le_add ?_ ?_
  · -- the sites closer than `k`: each term is at most one
    have hcard : ({y ∈ Λ | nrm (y - x) < k} : Finset Site).card ≤ (box k).card :=
      Finset.card_le_card_of_injOn (fun y => y - x)
        (fun y hy => by
          have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          exact Finset.mem_coe.mpr (mem_box_iff_nrm.mpr h.le))
        (fun a _ b _ h => sub_left_inj.mp h)
    calc ∑ y ∈ Λ with nrm (y - x) < k, pair (nnCoupling β) Λ x y
        ≤ ∑ _y ∈ Λ with nrm (_y - x) < k, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => pair_le_one _ Λ x y
      _ = (({y ∈ Λ | nrm (y - x) < k} : Finset Site).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (box k).card := Nat.cast_le.mpr hcard
  · -- the sites at distance at least `k`: Simon's inequality
    have hstep : ∀ y ∈ ({y ∈ Λ | ¬ nrm (y - x) < k} : Finset Site),
        pair (nnCoupling β) Λ x y ≤
          ∑ b ∈ Λ with nrm (b - x) = k,
            pair (nnCoupling β) Λ x b * pair (nnCoupling β) Λ b y := fun y hy => by
      have hy' := Finset.mem_filter.mp hy
      exact pair_le_sum_shell hβ hx hy'.1 (not_lt.mp hy'.2)
    calc ∑ y ∈ Λ with ¬ nrm (y - x) < k, pair (nnCoupling β) Λ x y
        ≤ ∑ y ∈ Λ with ¬ nrm (y - x) < k, ∑ b ∈ Λ with nrm (b - x) = k,
            pair (nnCoupling β) Λ x b * pair (nnCoupling β) Λ b y := Finset.sum_le_sum hstep
      _ ≤ ∑ y ∈ Λ, ∑ b ∈ Λ with nrm (b - x) = k,
            pair (nnCoupling β) Λ x b * pair (nnCoupling β) Λ b y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
            Finset.sum_nonneg fun b _ => mul_nonneg (pair_nonneg hK Λ x b) (pair_nonneg hK Λ b y)
      _ = ∑ b ∈ Λ with nrm (b - x) = k,
            pair (nnCoupling β) Λ x b * ∑ y ∈ Λ, pair (nnCoupling β) Λ b y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ b ∈ Λ with nrm (b - x) = k, pair (nnCoupling β) Λ x b * M :=
          Finset.sum_le_sum fun b hb =>
            mul_le_mul_of_nonneg_left (hM b (Finset.mem_filter.mp hb).1) (pair_nonneg hK Λ x b)
      _ = (∑ b ∈ Λ with nrm (b - x) = k, pair (nnCoupling β) Λ x b) * M :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ sphereSum β k * M := mul_le_mul_of_nonneg_right (sum_shell_le hβ Λ x k) hM0

/-- If `φ_k < 1`, the row sums of the pair function are bounded uniformly in
the finite region. -/
theorem rowSum_le {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hφ : sphereSum β k < 1) (Λ : Finset Site)
    {x : Site} (hx : x ∈ Λ) :
    ∑ y ∈ Λ, pair (nnCoupling β) Λ x y ≤ (box k).card / (1 - sphereSum β k) := by
  have hne : Λ.Nonempty := ⟨x, hx⟩
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image Λ
    (fun b => ∑ y ∈ Λ, pair (nnCoupling β) Λ b y) hne
  have hstep := rowSum_le_add hβ Λ hx₀ k hmax
  have hpos : 0 < 1 - sphereSum β k := sub_pos.mpr hφ
  have hbound : ∑ y ∈ Λ, pair (nnCoupling β) Λ x₀ y ≤ (box k).card / (1 - sphereSum β k) := by
    rw [le_div_iff₀ hpos]
    linarith
  exact (hmax x hx).trans hbound

/-- If `φ_k < 1`, every finite sum of the pair function of the free state
from the origin is bounded by the same constant. -/
theorem sum_G_le {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hφ : sphereSum β k < 1) (F : Finset Site) :
    ∑ y ∈ F, G β 0 y ≤ (box k).card / (1 - sphereSum β k) := by
  have hK := nnCoupling_nonneg hβ
  have hlim : Tendsto (fun Λ : Finset Site => ∑ y ∈ F, pair (nnCoupling β) Λ 0 y) atTop
      (𝓝 (∑ y ∈ F, G β 0 y)) :=
    tendsto_finsetSum F fun y _ => tendsto_pair hK 0 y
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (F ∪ {0})] with Λ hΛ
  have hF : F ⊆ Λ := Finset.union_subset_left hΛ
  have h0 : (0 : Site) ∈ Λ := hΛ (Finset.mem_union_right F (Finset.mem_singleton_self 0))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hF fun y _ _ => pair_nonneg hK Λ 0 y).trans
    (rowSum_le hβ hφ Λ h0)

/-- If the pair function of the free state sums to less than one over some
sphere, the susceptibility is finite. -/
theorem chi_lt_top_of_sphereSum_lt_one {β : ℝ} (hβ : 0 ≤ β) {k : ℕ}
    (hφ : sphereSum β k < 1) : chi β < ⊤ := by
  refine lt_of_le_of_lt ?_
    (ENNReal.ofReal_lt_top (r := ((box k).card : ℝ) / (1 - sphereSum β k)))
  unfold chi
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => G_nonneg hβ 0 y]
  exact ENNReal.ofReal_le_ofReal (sum_G_le hβ hφ F)

/-- At a coupling of infinite susceptibility the pair function of the free
state sums to at least one over every sphere. -/
theorem one_le_sphereSum {β : ℝ} (hβ : 0 ≤ β) (hχ : chi β = ⊤) (k : ℕ) : 1 ≤ sphereSum β k :=
  not_lt.mp fun h => (chi_lt_top_of_sphereSum_lt_one hβ h).ne hχ

/-! ### The sum over a cube -/

theorem X_eq_sum_sphereSum (β : ℝ) (s : ℕ) :
    X β s = ∑ k ∈ Finset.range (s + 1), sphereSum β k := by
  unfold X sphereSum
  refine (Finset.sum_fiberwise_of_maps_to (g := nrm) (t := Finset.range (s + 1))
    (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_box_iff_nrm.mp hx)))
    (fun x => G β 0 x)).symm.trans ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hset : ({x ∈ box s | nrm x = k} : Finset Site) = sphere k := by
    ext x
    rw [Finset.mem_filter, mem_sphere, mem_box_iff_nrm]
    exact ⟨fun h => h.2, fun h => ⟨h.le.trans hks, h⟩⟩
  rw [hset]

/-- **`X_s ≥ s + 1` at a coupling of infinite susceptibility.** This is the
bound `X_s ≥ c s` of Section 5 of the manuscript, with `c = 1`. -/
theorem X_ge_of_chi_eq_top {β : ℝ} (hβ : 0 ≤ β) (hχ : chi β = ⊤) (s : ℕ) :
    (s : ℝ) + 1 ≤ X β s := by
  rw [X_eq_sum_sphereSum]
  calc (s : ℝ) + 1 = ∑ _k ∈ Finset.range (s + 1), (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ Finset.range (s + 1), sphereSum β k :=
        Finset.sum_le_sum fun k _ => one_le_sphereSum hβ hχ k

theorem IsCritical.nonneg {β : ℝ} (h : IsCritical β) : 0 ≤ β := h.1.le

theorem IsCritical.le_X {β : ℝ} (h : IsCritical β) (s : ℕ) : (s : ℝ) + 1 ≤ X β s :=
  X_ge_of_chi_eq_top h.nonneg h.2.2 s

end HigherVoa.Ising
