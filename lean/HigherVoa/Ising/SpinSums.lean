module

public import HigherVoa.Ising.TwoSites
public import HigherVoa.Ising.FreeState

/-!
# Two observation sites: spin sums and the free state

The last step of Proposition 3.2 extends (13) from sites in a finite region to
the free state and to spin sums with nonnegative coefficients.

A spin sum `A = ∑_{x ∈ X} α(x) σ_x` is given by a finite set `X` of sites and
coefficients `α`. A quantity that is linear in one spin takes on `A` the
value `Ising.wsum X α f = ∑_{x ∈ X} α(x) f(x)`. So `a(u) = G(A, u)` is
`Ising.row G X α u`, and `J(A₁, A₂, A₃, A₄)` is the fourfold weighted sum of
`J(x₁, x₂, x₃, x₄)`.

For sites the inequality reads `S² ≤ J Q`. Each of `S`, `J` and `Q` is
linear in each of the four slots, and all three are nonnegative. The
Cauchy–Schwarz inequality for weighted sums, applied once in each slot,
gives the inequality for the four spin sums. The marks may coincide, since
`Ising.transport_sites` allows it; no source leaves are attached.

## Main statements

* `Ising.transport_sites_inf`: inequality (13) for sites in the free state.
* `Ising.sq_wsum_le`: Cauchy–Schwarz for a weighted sum.
* `Ising.transport_wsum`: the passage from sites to spin sums, for any pair
  function and fourth cumulant that satisfy the inequality for sites.
* `Ising.transport_inf`: Proposition 3.2 in the free state.
* `Ising.transport_region_sums`: Proposition 3.2 in a finite region.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### Weighted sums -/

section Wsum

variable {ι : Type*}

/-- The weighted sum `∑_{x ∈ X} α(x) f(x)`: the value on the spin sum
`∑_{x ∈ X} α(x) σ_x` of a quantity `f` that is linear in one spin. -/
def wsum (X : Finset ι) (α : ι → ℝ) (f : ι → ℝ) : ℝ := ∑ x ∈ X, α x * f x

theorem wsum_add (X : Finset ι) (α : ι → ℝ) (f g : ι → ℝ) :
    wsum X α (fun x => f x + g x) = wsum X α f + wsum X α g := by
  unfold wsum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem wsum_const_mul (X : Finset ι) (α : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    wsum X α (fun x => c * f x) = c * wsum X α f := by
  unfold wsum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem wsum_mul_const (X : Finset ι) (α : ι → ℝ) (f : ι → ℝ) (c : ℝ) :
    wsum X α (fun x => f x * c) = wsum X α f * c := by
  unfold wsum
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem wsum_sum {κ : Type*} (X : Finset ι) (α : ι → ℝ) (s : Finset κ) (f : ι → κ → ℝ) :
    wsum X α (fun x => ∑ u ∈ s, f x u) = ∑ u ∈ s, wsum X α fun x => f x u := by
  unfold wsum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

theorem wsum_nonneg {X : Finset ι} {α : ι → ℝ} (hα : ∀ x ∈ X, 0 ≤ α x) {f : ι → ℝ}
    (hf : ∀ x ∈ X, 0 ≤ f x) : 0 ≤ wsum X α f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hα x hx) (hf x hx)

/-- The weighted sum over one site with weight one. -/
theorem wsum_singleton (x : ι) (f : ι → ℝ) : wsum {x} (fun _ => 1) f = f x := by
  unfold wsum
  rw [Finset.sum_singleton, one_mul]

/-- **Cauchy–Schwarz for a weighted sum.** If `S(x)² ≤ T(x) Q(x)` with
`T, Q ≥ 0` at every site of `X` and the weights are nonnegative, the same
inequality holds for the weighted sums. -/
theorem sq_wsum_le {X : Finset ι} {α : ι → ℝ} (hα : ∀ x ∈ X, 0 ≤ α x) {S T Q : ι → ℝ}
    (hT : ∀ x ∈ X, 0 ≤ T x) (hQ : ∀ x ∈ X, 0 ≤ Q x) (h : ∀ x ∈ X, S x ^ 2 ≤ T x * Q x) :
    wsum X α S ^ 2 ≤ wsum X α T * wsum X α Q := by
  unfold wsum
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x hx => mul_nonneg (hα x hx) (hT x hx))
    (fun x hx => mul_nonneg (hα x hx) (hQ x hx)) fun x hx => ?_
  calc (α x * S x) ^ 2
      = α x ^ 2 * S x ^ 2 := by ring
    _ ≤ α x ^ 2 * (T x * Q x) := mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _)
    _ = α x * T x * (α x * Q x) := by ring

end Wsum

variable {V : Type*} [DecidableEq V]

/-- The row `u ↦ G(A, u)` of the spin sum `A = ∑_{x ∈ X} α(x) σ_x`. -/
def row (G : V → V → ℝ) (X : Finset V) (α : V → ℝ) (u : V) : ℝ := wsum X α fun x => G x u

omit [DecidableEq V] in
theorem row_nonneg {G : V → V → ℝ} (hG : ∀ u w, 0 ≤ G u w) {X : Finset V} {α : V → ℝ}
    (hα : ∀ x ∈ X, 0 ≤ α x) (u : V) : 0 ≤ row G X α u :=
  wsum_nonneg hα fun x _ => hG x u

omit [DecidableEq V] in
/-- The row of a single site with weight one. -/
theorem row_singleton (G : V → V → ℝ) (x u : V) : row G {x} (fun _ => 1) u = G x u :=
  wsum_singleton x fun y => G y u

/-! ### The free state, for sites -/

omit [DecidableEq V] in
theorem tendsto_diagram {κ : Type*} {l : Filter κ} {U : Finset V} {b : V → V → ℝ}
    {G : κ → V → V → ℝ} {G' : V → V → ℝ} (hG : ∀ u w, Tendsto (fun n => G n u w) l (𝓝 (G' u w)))
    {a₁ a₂ a₃ a₄ : κ → V → ℝ} {a₁' a₂' a₃' a₄' : V → ℝ}
    (h₁ : ∀ u, Tendsto (fun n => a₁ n u) l (𝓝 (a₁' u)))
    (h₂ : ∀ u, Tendsto (fun n => a₂ n u) l (𝓝 (a₂' u)))
    (h₃ : ∀ u, Tendsto (fun n => a₃ n u) l (𝓝 (a₃' u)))
    (h₄ : ∀ u, Tendsto (fun n => a₄ n u) l (𝓝 (a₄' u))) :
    Tendsto (fun n => diagram U b (G n) (a₁ n) (a₂ n) (a₃ n) (a₄ n)) l
      (𝓝 (diagram U b G' a₁' a₂' a₃' a₄')) := by
  unfold diagram visitBound
  exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun w _ =>
    tendsto_finsetSum _ fun v _ => tendsto_finsetSum _ fun z _ => Tendsto.const_mul _
      (((hG u w).mul (((h₁ u).mul (h₂ w)).add ((h₁ w).mul (h₂ u)))).mul
        ((hG v z).mul (((h₃ v).mul (h₄ z)).add ((h₃ z).mul (h₄ v)))))

/-- **Inequality (13) for sites in the free state.** The sites `x₁, …, x₄`
need not be distinct. -/
theorem transport_sites_inf {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (x₁ x₂ x₃ x₄ : V)
    (U : Finset V) {b : V → V → ℝ} (hb : ∀ u v, 0 ≤ b u v) :
    (∑ u ∈ U, ∑ v ∈ U, b u v * (pairInf K x₁ u * pairInf K x₄ v * J4Inf K x₂ u x₃ v)) ^ 2 ≤
      J4Inf K x₁ x₂ x₃ x₄ *
        (diagram U b (pairInf K) (pairInf K x₁) (pairInf K x₂) (pairInf K x₃) (pairInf K x₄) +
          diagram U b (pairInf K) (pairInf K x₁) (pairInf K x₃) (pairInf K x₂)
            (pairInf K x₄)) := by
  have hL : Tendsto (fun Λ : Finset V =>
      ∑ u ∈ U, ∑ v ∈ U, b u v * (pair K Λ x₁ u * pair K Λ x₄ v * J4 K Λ x₂ u x₃ v)) atTop
      (𝓝 (∑ u ∈ U, ∑ v ∈ U, b u v *
        (pairInf K x₁ u * pairInf K x₄ v * J4Inf K x₂ u x₃ v))) :=
    tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ => Tendsto.const_mul _
      (((tendsto_pair hK x₁ u).mul (tendsto_pair hK x₄ v)).mul (tendsto_J4 hK x₂ u x₃ v))
  have hD : ∀ a a' c c' : V, Tendsto (fun Λ : Finset V =>
      diagram U b (pair K Λ) (pair K Λ a) (pair K Λ a') (pair K Λ c) (pair K Λ c')) atTop
      (𝓝 (diagram U b (pairInf K) (pairInf K a) (pairInf K a') (pairInf K c)
        (pairInf K c'))) :=
    fun a a' c c' => tendsto_diagram (tendsto_pair hK) (tendsto_pair hK a) (tendsto_pair hK a')
      (tendsto_pair hK c) (tendsto_pair hK c')
  refine le_of_tendsto_of_tendsto (hL.pow 2)
    ((tendsto_J4 hK x₁ x₂ x₃ x₄).mul ((hD x₁ x₂ x₃ x₄).add (hD x₁ x₃ x₂ x₄))) ?_
  filter_upwards [eventually_ge_atTop ({x₁, x₂, x₃, x₄} ∪ U : Finset V)] with Λ hΛ
  have hmem : ∀ y ∈ ({x₁, x₂, x₃, x₄} : Finset V), y ∈ Λ :=
    fun y hy => hΛ (mem_union_left _ hy)
  exact transport_sites hK (hmem x₁ (by simp)) (hmem x₂ (by simp)) (hmem x₃ (by simp))
    (hmem x₄ (by simp)) (fun u hu => hΛ (mem_union_right _ hu)) hb

/-! ### From sites to spin sums -/

omit [DecidableEq V] in
/-- **The passage from sites to spin sums.** Let `G` and `J` be any pair
function and fourth cumulant for which inequality (13) holds at the sites of
four finite sets, with `J` and the diagrams nonnegative there. Then (13)
holds for the four spin sums with nonnegative coefficients on these sets. -/
theorem transport_wsum {G : V → V → ℝ} {J : V → V → V → V → ℝ} {U : Finset V}
    {b : V → V → ℝ} {X₁ X₂ X₃ X₄ : Finset V} {α₁ α₂ α₃ α₄ : V → ℝ}
    (hα₁ : ∀ x ∈ X₁, 0 ≤ α₁ x) (hα₂ : ∀ x ∈ X₂, 0 ≤ α₂ x) (hα₃ : ∀ x ∈ X₃, 0 ≤ α₃ x)
    (hα₄ : ∀ x ∈ X₄, 0 ≤ α₄ x)
    (hJ : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ x₃ ∈ X₃, ∀ x₄ ∈ X₄, 0 ≤ J x₁ x₂ x₃ x₄)
    (hD : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ x₃ ∈ X₃, ∀ x₄ ∈ X₄,
      0 ≤ diagram U b G (G x₁) (G x₂) (G x₃) (G x₄) +
        diagram U b G (G x₁) (G x₃) (G x₂) (G x₄))
    (h : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, ∀ x₃ ∈ X₃, ∀ x₄ ∈ X₄,
      (∑ u ∈ U, ∑ v ∈ U, b u v * (G x₁ u * G x₄ v * J x₂ u x₃ v)) ^ 2 ≤
        J x₁ x₂ x₃ x₄ *
          (diagram U b G (G x₁) (G x₂) (G x₃) (G x₄) +
            diagram U b G (G x₁) (G x₃) (G x₂) (G x₄))) :
    (∑ u ∈ U, ∑ v ∈ U, b u v *
        (row G X₁ α₁ u * row G X₄ α₄ v *
          wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J x₂ u x₃ v)) ^ 2 ≤
      (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
          wsum X₄ α₄ fun x₄ => J x₁ x₂ x₃ x₄) *
        (diagram U b G (row G X₁ α₁) (row G X₂ α₂) (row G X₃ α₃) (row G X₄ α₄) +
          diagram U b G (row G X₁ α₁) (row G X₃ α₃) (row G X₂ α₂) (row G X₄ α₄)) := by
  -- Cauchy–Schwarz in each of the four slots.
  have key : (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
        wsum X₄ α₄ fun x₄ =>
          ∑ u ∈ U, ∑ v ∈ U, b u v * (G x₁ u * G x₄ v * J x₂ u x₃ v)) ^ 2 ≤
      (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
          wsum X₄ α₄ fun x₄ => J x₁ x₂ x₃ x₄) *
        (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
          wsum X₄ α₄ fun x₄ =>
            diagram U b G (G x₁) (G x₂) (G x₃) (G x₄) +
              diagram U b G (G x₁) (G x₃) (G x₂) (G x₄)) :=
    sq_wsum_le hα₁
      (fun x₁ h₁ => wsum_nonneg hα₂ fun x₂ h₂ => wsum_nonneg hα₃ fun x₃ h₃ =>
        wsum_nonneg hα₄ fun x₄ h₄ => hJ x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
      (fun x₁ h₁ => wsum_nonneg hα₂ fun x₂ h₂ => wsum_nonneg hα₃ fun x₃ h₃ =>
        wsum_nonneg hα₄ fun x₄ h₄ => hD x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
      fun x₁ h₁ => sq_wsum_le hα₂
        (fun x₂ h₂ => wsum_nonneg hα₃ fun x₃ h₃ => wsum_nonneg hα₄ fun x₄ h₄ =>
          hJ x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
        (fun x₂ h₂ => wsum_nonneg hα₃ fun x₃ h₃ => wsum_nonneg hα₄ fun x₄ h₄ =>
          hD x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
        fun x₂ h₂ => sq_wsum_le hα₃
          (fun x₃ h₃ => wsum_nonneg hα₄ fun x₄ h₄ => hJ x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
          (fun x₃ h₃ => wsum_nonneg hα₄ fun x₄ h₄ => hD x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
          fun x₃ h₃ => sq_wsum_le hα₄ (fun x₄ h₄ => hJ x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
            (fun x₄ h₄ => hD x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄)
            fun x₄ h₄ => h x₁ h₁ x₂ h₂ x₃ h₃ x₄ h₄
  -- Each side is linear in each slot.
  have eS : (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
        wsum X₄ α₄ fun x₄ =>
          ∑ u ∈ U, ∑ v ∈ U, b u v * (G x₁ u * G x₄ v * J x₂ u x₃ v)) =
      ∑ u ∈ U, ∑ v ∈ U, b u v *
        (row G X₁ α₁ u * row G X₄ α₄ v *
          wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J x₂ u x₃ v) := by
    unfold row
    simp only [wsum_sum, wsum_const_mul, wsum_mul_const]
  have eD : (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
        wsum X₄ α₄ fun x₄ =>
          diagram U b G (G x₁) (G x₂) (G x₃) (G x₄) +
            diagram U b G (G x₁) (G x₃) (G x₂) (G x₄)) =
      diagram U b G (row G X₁ α₁) (row G X₂ α₂) (row G X₃ α₃) (row G X₄ α₄) +
        diagram U b G (row G X₁ α₁) (row G X₃ α₃) (row G X₂ α₂) (row G X₄ α₄) := by
    unfold diagram visitBound row
    simp only [wsum_add, wsum_sum, wsum_const_mul, wsum_mul_const]
  rw [eS, eD] at key
  exact key

/-! ### Proposition 3.2 -/

/-- **Proposition 3.2 (two observation sites) in the free state.** For four
spin sums `A_i = ∑_{x ∈ X_i} α_i(x) σ_x` with nonnegative coefficients, rows
`a_i(u) = G(A_i, u)`, a finite set `U` of observation sites and `b ≥ 0`,
`[∑_{u,v} b(u,v) a₁(u) a₄(v) J(A₂, u, A₃, v)]²` is at most
`J(A₁, A₂, A₃, A₄)` times the sum over the pairings `12|34` and `13|24` of
`∑ b(u,v) b(w,z) G(u,w) G(v,z) H_{ij}(u,w) H_{kl}(v,z)`, where
`H_{ij}(u,w) = a_i(u) a_j(w) + a_i(w) a_j(u)`. This is (13) of the
manuscript. -/
theorem transport_inf {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {X₁ X₂ X₃ X₄ : Finset V}
    {α₁ α₂ α₃ α₄ : V → ℝ} (hα₁ : ∀ x ∈ X₁, 0 ≤ α₁ x) (hα₂ : ∀ x ∈ X₂, 0 ≤ α₂ x)
    (hα₃ : ∀ x ∈ X₃, 0 ≤ α₃ x) (hα₄ : ∀ x ∈ X₄, 0 ≤ α₄ x) (U : Finset V) {b : V → V → ℝ}
    (hb : ∀ u v, 0 ≤ b u v) :
    (∑ u ∈ U, ∑ v ∈ U, b u v *
        (row (pairInf K) X₁ α₁ u * row (pairInf K) X₄ α₄ v *
          wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4Inf K x₂ u x₃ v)) ^ 2 ≤
      (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
          wsum X₄ α₄ fun x₄ => J4Inf K x₁ x₂ x₃ x₄) *
        (diagram U b (pairInf K) (row (pairInf K) X₁ α₁) (row (pairInf K) X₂ α₂)
            (row (pairInf K) X₃ α₃) (row (pairInf K) X₄ α₄) +
          diagram U b (pairInf K) (row (pairInf K) X₁ α₁) (row (pairInf K) X₃ α₃)
            (row (pairInf K) X₂ α₂) (row (pairInf K) X₄ α₄)) :=
  transport_wsum hα₁ hα₂ hα₃ hα₄ (fun x₁ _ x₂ _ x₃ _ x₄ _ => J4Inf_nonneg hK x₁ x₂ x₃ x₄)
    (fun x₁ _ x₂ _ x₃ _ x₄ _ => add_nonneg
      (diagram_nonneg hb (pairInf_nonneg hK) (pairInf_nonneg hK x₁) (pairInf_nonneg hK x₂)
        (pairInf_nonneg hK x₃) (pairInf_nonneg hK x₄))
      (diagram_nonneg hb (pairInf_nonneg hK) (pairInf_nonneg hK x₁) (pairInf_nonneg hK x₃)
        (pairInf_nonneg hK x₂) (pairInf_nonneg hK x₄)))
    fun x₁ _ x₂ _ x₃ _ x₄ _ => transport_sites_inf hK x₁ x₂ x₃ x₄ U hb

/-- **Proposition 3.2 (two observation sites) in a finite region.** The
statement of `Ising.transport_inf` for the Gibbs state of a finite region
`Λ`, with the spin sums and the observation sites inside `Λ`. -/
theorem transport_region_sums {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V}
    {X₁ X₂ X₃ X₄ : Finset V} (hX₁ : X₁ ⊆ Λ) (hX₂ : X₂ ⊆ Λ) (hX₃ : X₃ ⊆ Λ) (hX₄ : X₄ ⊆ Λ)
    {α₁ α₂ α₃ α₄ : V → ℝ} (hα₁ : ∀ x ∈ X₁, 0 ≤ α₁ x) (hα₂ : ∀ x ∈ X₂, 0 ≤ α₂ x)
    (hα₃ : ∀ x ∈ X₃, 0 ≤ α₃ x) (hα₄ : ∀ x ∈ X₄, 0 ≤ α₄ x) {U : Finset V} (hU : U ⊆ Λ)
    {b : V → V → ℝ} (hb : ∀ u v, 0 ≤ b u v) :
    (∑ u ∈ U, ∑ v ∈ U, b u v *
        (row (pair K Λ) X₁ α₁ u * row (pair K Λ) X₄ α₄ v *
          wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ => J4 K Λ x₂ u x₃ v)) ^ 2 ≤
      (wsum X₁ α₁ fun x₁ => wsum X₂ α₂ fun x₂ => wsum X₃ α₃ fun x₃ =>
          wsum X₄ α₄ fun x₄ => J4 K Λ x₁ x₂ x₃ x₄) *
        (diagram U b (pair K Λ) (row (pair K Λ) X₁ α₁) (row (pair K Λ) X₂ α₂)
            (row (pair K Λ) X₃ α₃) (row (pair K Λ) X₄ α₄) +
          diagram U b (pair K Λ) (row (pair K Λ) X₁ α₁) (row (pair K Λ) X₃ α₃)
            (row (pair K Λ) X₂ α₂) (row (pair K Λ) X₄ α₄)) :=
  transport_wsum hα₁ hα₂ hα₃ hα₄ (fun x₁ _ x₂ _ x₃ _ x₄ _ => J4_nonneg hK Λ x₁ x₂ x₃ x₄)
    (fun x₁ _ x₂ _ x₃ _ x₄ _ => add_nonneg
      (diagram_nonneg hb (pair_nonneg hK Λ) (pair_nonneg hK Λ x₁) (pair_nonneg hK Λ x₂)
        (pair_nonneg hK Λ x₃) (pair_nonneg hK Λ x₄))
      (diagram_nonneg hb (pair_nonneg hK Λ) (pair_nonneg hK Λ x₁) (pair_nonneg hK Λ x₃)
        (pair_nonneg hK Λ x₂) (pair_nonneg hK Λ x₄)))
    fun _ h₁ _ h₂ _ h₃ _ h₄ =>
      transport_sites hK (hX₁ h₁) (hX₂ h₂) (hX₃ h₃) (hX₄ h₄) hU hb

end HigherVoa.Ising
