module

public import HigherVoa.Ising.ExactComparison
public import HigherVoa.Ising.Susceptibility

/-!
# The cube cut in the bulk

Before Corollary 7.2 of the manuscript the bonds between the sites of the
scaled closed cube and its complement are deleted from a large free box and
restored; for each fixed `h > 0` both ends of every varied bond lie in the
shell `S_{R,h}` for large `R`. The proof of the corollary begins: for
nonnegative `f`, `g'` supported inside and outside the cube and `u = f + g'`,

`P_∞^{D₁}(u, u) ≤ P_∞^{D₀}(u, u) ≤ G₀(f, f) + G₀(g', g') ≤ G₁(f, f) + G₁(g', g')`,

by the exact comparison, disconnection and Griffiths' inequality, so the
projection energy of `u` on the spins of the shell is at least `2 G₁(f, g')`;
then "take free exhaustion at fixed `R` first".

This file proves that statement for the free state: for nonnegative couplings
`K` on `ℤ³`, a finite set `Q` of sites, a box `U` and a shell `S` that contain
both ends of every bond of nonzero coupling between `Q` and its complement,

`P_∞(f + g, f + g) ≤ G(f, f) + G(g, g)`

for nonnegative `f` vanishing outside `Q` and `g` vanishing on `Q`, where
`G` is the pair function of the free state and `P_∞(u, u)` is the infimum of
`G(u − x, u − x)` over the predictors `x` on the shell.

The limit over the regions is taken on the penalized forms, which are
continuous in the pair function, and not on `P_∞`: at each region
`P_t(u, u) ≤ G₀(f, f) + G₀(g, g) + C / c` with `C` independent of the region,
and `P_∞ ≤ P_t` in the free state. So the invertibility of the Gram matrix
of the observed spins in the free state, which the manuscript takes from
full support, is not used.

## Main statements

* `tendsto_pen`, `tendsto_penForm_region`: `P_t` is continuous in the matrix
  `G`, and `P_t(f, f)` of a region tends to that of the free state.
* `exactFormInf_le_penFormInf`: `P_∞ ≤ P_t` in the free state.
* `pair_eq_zero_of_cut`: disconnection.
* `penForm_sub_cut_le`: the penalized forms of the full and the cut
  couplings at a finite region, for every real test.
* `penForm_add_le_of_cut`: the comparison at a finite region.
* `exactFormInf_add_le_of_cut`: **the comparison in the free state**.
* `two_mul_cross_le_of_cut`, `two_mul_G_le_of_cut`: the projection energy
  is at least `2 G(f, g)`.
* `mem_cubeShell_of_cut`: both ends of a nearest-neighbour bond that leaves
  a rectangle lie in its shell of width `w > 1`.
* `two_mul_G_le_of_cube`: the statement for a rectangle and its shell.
-/

@[expose] public section

noncomputable section

open Finset Matrix Filter
open scoped symmDiff Topology

namespace HigherVoa.Ising

/-! ### The penalized matrix at a limit -/

section Quadratic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `P = (1 + c G E)⁻¹ G` at a limit of matrices `G`. -/
theorem tendsto_pen {ι : Type*} {l : Filter ι} {G : ι → Matrix n n ℝ} {G₀ : Matrix n n ℝ}
    (hG : Tendsto G l (𝓝 G₀)) (c : ℝ) (E : Matrix n n ℝ) (h : (1 + c • (G₀ * E)).det ≠ 0) :
    Tendsto (fun i => pen c (G i) E) l (𝓝 (pen c G₀ E)) := by
  have hA : Continuous fun A : Matrix n n ℝ => (1 : Matrix n n ℝ) + c • (A * E) :=
    continuous_const.add ((continuous_id'.matrix_mul continuous_const).const_smul c)
  have hring : ContinuousAt Ring.inverse (1 + c • (G₀ * E)).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h
  have hinv : ContinuousAt (fun A : Matrix n n ℝ => (1 + c • (A * E))⁻¹) G₀ :=
    ContinuousAt.comp (f := fun A : Matrix n n ℝ => (1 : Matrix n n ℝ) + c • (A * E))
      (continuousAt_matrix_inv _ hring) hA.continuousAt
  unfold pen
  exact (hinv.tendsto.comp hG).mul hG

omit [DecidableEq n] in
/-- A quadratic form at a limit of matrices. -/
theorem tendsto_quad {ι : Type*} {l : Filter ι} {G : ι → Matrix n n ℝ} {G₀ : Matrix n n ℝ}
    (hG : Tendsto G l (𝓝 G₀)) (f : n → ℝ) :
    Tendsto (fun i => f ⬝ᵥ G i *ᵥ f) l (𝓝 (f ⬝ᵥ G₀ *ᵥ f)) := by
  have hq : Continuous fun A : Matrix n n ℝ => f ⬝ᵥ A *ᵥ f :=
    continuous_const.dotProduct (continuous_id'.matrix_mulVec continuous_const)
  exact (hq.tendsto _).comp hG

/-- The quadratic form of `P` at a limit of matrices `G`. -/
theorem tendsto_quad_pen {ι : Type*} {l : Filter ι} {G : ι → Matrix n n ℝ} {G₀ : Matrix n n ℝ}
    (hG : Tendsto G l (𝓝 G₀)) (c : ℝ) (E : Matrix n n ℝ) (h : (1 + c • (G₀ * E)).det ≠ 0)
    (f : n → ℝ) :
    Tendsto (fun i => f ⬝ᵥ pen c (G i) E *ᵥ f) l (𝓝 (f ⬝ᵥ pen c G₀ E *ᵥ f)) :=
  tendsto_quad (tendsto_pen hG c E h) f

/-- The form of a nonnegative diagonal matrix is nonnegative. -/
theorem dotProduct_diagonal_nonneg {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (v : n → ℝ) :
    0 ≤ v ⬝ᵥ diagonal d *ᵥ v := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by
    nlinarith [mul_nonneg (hd i) (mul_self_nonneg (v i))]

end Quadratic

variable {V : Type*} [DecidableEq V]

/-! ### The forms of the free state -/

/-- The pair function of the free state compressed to the box `U`. -/
def pairMatInf (K : Sym2 V → ℝ) (U : Finset V) : Matrix U U ℝ := fun a z => pairInf K a z

theorem tendsto_pairMat {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U : Finset V) :
    Tendsto (fun Λ : Finset V => pairMat K Λ U) atTop (𝓝 (pairMatInf K U)) :=
  tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun z => tendsto_pair hK a z

theorem pairMatInf_psd {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U : Finset V) (x : U → ℝ) :
    0 ≤ x ⬝ᵥ pairMatInf K U *ᵥ x :=
  ge_of_tendsto' (tendsto_quad (tendsto_pairMat hK U) x) fun Λ => pairMat_psd K Λ U x

/-- `1 + c G E` is invertible in the free state, for every `c ≥ 0`. -/
theorem penMatInf_det_ne_zero {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V) {c : ℝ}
    (hc : 0 ≤ c) : (1 + c • (pairMatInf K U * diagonal (shellVec U S))).det ≠ 0 :=
  det_one_add_ne_zero hc (pairMatInf_psd hK U) (shellVec_nonneg U S)

/-- `G(g, g)` in the free state, for `g` on the box `U`. -/
def pairFormInf (K : Sym2 V → ℝ) (U : Finset V) (g : V → ℝ) : ℝ :=
  ∑ a ∈ U, ∑ z ∈ U, g a * g z * pairInf K a z

/-- `P_t(f, f)` in the free state, with `c = t / X`. -/
def penFormInf (K : Sym2 V → ℝ) (U S : Finset V) (c : ℝ) (f : V → ℝ) : ℝ :=
  (fun a : U => f a) ⬝ᵥ
    pen c (pairMatInf K U) (diagonal (shellVec U S)) *ᵥ (fun a : U => f a)

/-- **`P_∞(f, f)` in the free state**: the infimum over the predictors `x`
supported on the shell `S` of `G(f − x, f − x)`. With `G(f, f)` it gives the
squared norm of the projection of `∑ f_a σ_a` on the span of the spins of
the shell, `G(f, f) − P_∞(f, f)`. -/
def exactFormInf (K : Sym2 V → ℝ) (U S : Finset V) (f : V → ℝ) : ℝ :=
  ⨅ x : V → ℝ, pairFormInf K U fun a => f a - (if a ∈ S then x a else 0)

theorem tendsto_pairForm {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U : Finset V) (g : V → ℝ) :
    Tendsto (fun Λ : Finset V => pairForm K Λ U g) atTop (𝓝 (pairFormInf K U g)) := by
  unfold pairForm pairFormInf
  exact tendsto_finsetSum U fun a _ => tendsto_finsetSum U fun z _ =>
    (tendsto_pair hK a z).const_mul (g a * g z)

theorem pairFormInf_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U : Finset V) (g : V → ℝ) :
    0 ≤ pairFormInf K U g :=
  ge_of_tendsto' (tendsto_pairForm hK U g) fun Λ => pairForm_nonneg K Λ U g

/-- For a nonnegative test the form of a region is at most that of the free
state. -/
theorem pairForm_le_pairFormInf {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U : Finset V)
    {g : V → ℝ} (hg : ∀ a, 0 ≤ g a) : pairForm K Λ U g ≤ pairFormInf K U g :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (pair_le_pairInf hK Λ a z) (mul_nonneg (hg a) (hg z))

/-- For a nonnegative test the form of a region increases with the
couplings. -/
theorem pairForm_mono_coupling {K K' : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKK' : ∀ e, K e ≤ K' e) (Λ U : Finset V) {g : V → ℝ} (hg : ∀ a, 0 ≤ g a) :
    pairForm K Λ U g ≤ pairForm K' Λ U g :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (pair_mono_coupling hK hKK' Λ a z) (mul_nonneg (hg a) (hg z))

/-- **The penalized form of a region tends to that of the free state.** -/
theorem tendsto_penForm_region {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V) {c : ℝ}
    (hc : 0 ≤ c) (f : V → ℝ) :
    Tendsto (fun Λ : Finset V => penForm K Λ U S c f) atTop (𝓝 (penFormInf K U S c f)) :=
  tendsto_quad_pen (tendsto_pairMat hK U) c (diagonal (shellVec U S))
    (penMatInf_det_ne_zero hK U S hc) fun a : U => f a

theorem exactFormInf_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V) (f x : V → ℝ) :
    exactFormInf K U S f ≤ pairFormInf K U fun a => f a - (if a ∈ S then x a else 0) :=
  ciInf_le ⟨0, by
    rintro _ ⟨y, rfl⟩
    exact pairFormInf_nonneg hK U _⟩ x

theorem exactFormInf_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    (f : V → ℝ) : 0 ≤ exactFormInf K U S f :=
  le_ciInf fun _ => pairFormInf_nonneg hK U _

/-- **`P_∞ ≤ P_t` in the free state**: the penalized residual is `f` less a
predictor supported on the shell. -/
theorem exactFormInf_le_penFormInf {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (U S : Finset V)
    {c : ℝ} (hc : 0 ≤ c) (f : V → ℝ) : exactFormInf K U S f ≤ penFormInf K U S c f := by
  have h := quad_pen_eq (penMatInf_det_ne_zero hK U S hc) (fun a : U => f a)
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, x = fun a => if h : a ∈ U then
      c * (pen c (pairMatInf K U) (diagonal (shellVec U S)) *ᵥ fun b : U => f b) ⟨a, h⟩
      else 0 := ⟨_, rfl⟩
  have hxU : ∀ a : U, x a =
      c * (pen c (pairMatInf K U) (diagonal (shellVec U S)) *ᵥ fun b : U => f b) a := by
    intro a
    rw [hx]
    exact dite_eq_left a.2
  have e1 : resid c (pairMatInf K U) (diagonal (shellVec U S)) (fun a : U => f a) ⬝ᵥ
      pairMatInf K U *ᵥ resid c (pairMatInf K U) (diagonal (shellVec U S)) (fun a : U => f a) =
      pairFormInf K U (fun a => f a - (if a ∈ S then x a else 0)) :=
    dotProduct_mulVec_eq_sum U _ (fun a => f a - (if a ∈ S then x a else 0))
      (fun a => by
        change f a - (if (a : V) ∈ S then x a else 0) =
          f a - c * ((diagonal (shellVec U S) *ᵥ
            (pen c (pairMatInf K U) (diagonal (shellVec U S)) *ᵥ fun b : U => f b)) a)
        rw [Matrix.mulVec_diagonal, hxU a]
        by_cases ha : (a : V) ∈ S
        · have e : shellVec U S a = 1 := ite_eq_left ha
          rw [e, one_mul, ite_eq_left ha]
        · have e : shellVec U S a = 0 := ite_eq_right ha
          rw [e, zero_mul, mul_zero, ite_eq_right ha])
      (fun a z => pairInf K a z)
  have e2 := dotProduct_diagonal_nonneg (shellVec_nonneg U S)
    (pen c (pairMatInf K U) (diagonal (shellVec U S)) *ᵥ fun a : U => f a)
  have h1 := exactFormInf_le hK U S f x
  rw [← e1] at h1
  have h3 := mul_nonneg hc e2
  unfold penFormInf
  linarith

/-- The form of a sum in the free state: the cross term is `2 G(f, g)`. -/
theorem pairFormInf_add (K : Sym2 V → ℝ) (U : Finset V) (f g : V → ℝ) :
    pairFormInf K U (fun a => f a + g a) = pairFormInf K U f +
      2 * ∑ a ∈ U, ∑ z ∈ U, f a * g z * pairInf K a z + pairFormInf K U g := by
  have hsw : ∑ a ∈ U, ∑ z ∈ U, g a * f z * pairInf K a z =
      ∑ a ∈ U, ∑ z ∈ U, f a * g z * pairInf K a z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by
      rw [pairInf_comm K z a]
      ring
  have e0 : pairFormInf K U (fun a => f a + g a) =
      ∑ a ∈ U, ∑ z ∈ U, (f a * f z * pairInf K a z + f a * g z * pairInf K a z +
        g a * f z * pairInf K a z + g a * g z * pairInf K a z) := by
    simp only [pairFormInf]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  rw [e0]
  simp only [Finset.sum_add_distrib]
  rw [hsw]
  unfold pairFormInf
  ring

/-! ### Deleting the bonds that leave a set -/

/-- The couplings `K` with the bonds between `Q` and its complement
deleted. -/
def cutCoupling (K : Sym2 V → ℝ) (Q : Finset V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => if (u ∈ Q ↔ v ∈ Q) then K s(u, v) else 0, fun u v => by
    show (if (u ∈ Q ↔ v ∈ Q) then K s(u, v) else 0) =
      if (v ∈ Q ↔ u ∈ Q) then K s(v, u) else 0
    by_cases h : (u ∈ Q ↔ v ∈ Q)
    · rw [ite_eq_left h, ite_eq_left h.symm, Sym2.eq_swap]
    · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]⟩

theorem cutCoupling_mk (K : Sym2 V → ℝ) (Q : Finset V) (u v : V) :
    cutCoupling K Q s(u, v) = if (u ∈ Q ↔ v ∈ Q) then K s(u, v) else 0 := rfl

theorem cutCoupling_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Q : Finset V) (e : Sym2 V) :
    0 ≤ cutCoupling K Q e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [cutCoupling_mk]
    split_ifs
    exacts [hK _, le_rfl]

theorem cutCoupling_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Q : Finset V) (e : Sym2 V) :
    cutCoupling K Q e ≤ K e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [cutCoupling_mk]
    split_ifs
    exacts [le_rfl, hK _]

theorem cutCoupling_cut (K : Sym2 V → ℝ) (Q : Finset V) {a b : V} (ha : a ∈ Q) (hb : b ∉ Q) :
    cutCoupling K Q s(a, b) = 0 := by
  rw [cutCoupling_mk]
  exact ite_eq_right fun h => hb (h.mp ha)

omit [DecidableEq V] in
/-- A chain of bonds of nonzero coupling does not leave a set whose bonds to
its complement have zero coupling. -/
theorem mem_of_conn_of_cut {K : Sym2 V → ℝ} {Q : Finset V}
    (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {H : Finset (Sym2 V)}
    (hH : ∀ e ∈ H, K e ≠ 0) {i j : V} (hc : Conn H i j) (hi : i ∈ Q) : j ∈ Q := by
  unfold Conn at hc
  induction hc with
  | refl => exact hi
  | tail _ hbc ih =>
    by_contra hj
    exact hH _ hbc (hcut _ _ ih hj)

/-- **Disconnection**: the pair function vanishes between a set and its
complement when the bonds between them have zero coupling. -/
theorem pair_eq_zero_of_cut {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) {Q : Finset V}
    (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {i j : V} (hi : i ∈ Q) (hj : j ∉ Q) :
    pair K Λ i j = 0 := by
  by_cases hm : i ∈ Λ ∧ j ∈ Λ
  · refine le_antisymm ?_ (pair_nonneg hK Λ i j)
    have h := pair_simon hK hm.1 hm.2 (Finset.empty_subset Λ)
      (fun H _ hH hc => absurd (mem_of_conn_of_cut hcut hH hc hi) hj)
    rwa [Finset.sum_empty] at h
  · exact pair_of_notMem K hm

/-- With the bonds between `Q` and its complement at zero coupling, the form
of a test inside `Q` plus a test outside is the sum of the two forms. -/
theorem pairForm_add_of_cut {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ U : Finset V)
    {Q : Finset V} (hcut : ∀ a b, a ∈ Q → b ∉ Q → K s(a, b) = 0) {f g : V → ℝ}
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    pairForm K Λ U (fun a => f a + g a) = pairForm K Λ U f + pairForm K Λ U g := by
  have hcross : ∑ a ∈ U, g a * ∑ z ∈ U, pair K Λ a z * f z = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a ∈ Q
    · rw [hgQ a ha, zero_mul]
    · have h0 : ∑ z ∈ U, pair K Λ a z * f z = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z ∈ Q
        · rw [pair_comm K Λ a z, pair_eq_zero_of_cut hK Λ hcut hz ha, zero_mul]
        · rw [hfQ z hz, mul_zero]
      rw [h0, mul_zero]
  rw [pairForm_add, hcross, mul_zero, add_zero]

/-! ### The comparison across a cut -/

/-- **The comparison of the penalized forms across a cut.** For nonnegative
couplings on `ℤ³`, a set `Q` of sites, a box `U` inside the region and a
shell `S` that contain both ends of every bond of nonzero coupling between
`Q` and its complement, and every real `f`:
`P_t(f, f) − P_t⁰(f, f) ≤ C / c`, where `P_t⁰` belongs to the couplings with
those bonds deleted and `C` does not depend on the region. -/
theorem penForm_sub_cut_le (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {Λ U S Q : Finset Site} (hU : U ⊆ Λ)
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {c : ℝ} (hc : 0 < c) (f : Site → ℝ) :
    penForm K Λ U S c f - penForm (cutCoupling K Q) Λ U S c f ≤
      (∑ e ∈ edges U, K e) * (2 * ((∑ a ∈ U, |f a|) ^ 2 / c)) := by
  have h₀ := cutCoupling_nonneg hK Q
  have h₁ := cutCoupling_le hK Q
  have hcut' : ∀ u v, s(u, v) ∈ edges Λ → K s(u, v) - cutCoupling K Q s(u, v) ≠ 0 →
      (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S := by
    intro u v _ hne
    rw [cutCoupling_mk] at hne
    by_cases h : (u ∈ Q ↔ v ∈ Q)
    · rw [ite_eq_left h, sub_self] at hne
      exact absurd rfl hne
    · rw [ite_eq_right h, sub_zero] at hne
      by_cases hu : u ∈ Q
      · exact hcut u v hu (fun hv => h ⟨fun _ => hv, fun _ => hu⟩) hne
      · have hv : v ∈ Q := by
          by_contra hv
          exact h ⟨fun h' => absurd h' hu, fun h' => absurd h' hv⟩
        rw [Sym2.eq_swap] at hne
        have h2 := hcut v u hv hu hne
        exact ⟨h2.2, h2.1⟩
  have h2 := penForm_sub_le_of_shell hD h₀ h₁ hU hcut' hc f
  have hsum : ∑ e ∈ edges Λ, (K e - cutCoupling K Q e) ≤ ∑ e ∈ edges U, K e := by
    have hsub : ∑ e ∈ edges U, (K e - cutCoupling K Q e) =
        ∑ e ∈ edges Λ, (K e - cutCoupling K Q e) := by
      refine Finset.sum_subset (edges_mono hU) fun e he hne => ?_
      induction e using Sym2.ind with
      | _ u v =>
        by_contra h0
        have hm := hcut' u v he h0
        exact hne (mk_mem_edges.mpr ⟨hm.1.1, hm.2.1, (mk_mem_edges.mp he).2.2⟩)
    rw [← hsub]
    exact Finset.sum_le_sum fun e _ => by linarith [h₀ e]
  have hfac : 0 ≤ 2 * ((∑ a ∈ U, |f a|) ^ 2 / c) :=
    mul_nonneg zero_le_two (div_nonneg (sq_nonneg _) hc.le)
  have h3 := mul_le_mul_of_nonneg_right hsum hfac
  linarith

/-- **The comparison at a finite region.** For nonnegative couplings on
`ℤ³`, a set `Q` of sites, a box `U` inside the region and a shell `S` that
contain both ends of every bond of nonzero coupling between `Q` and its
complement, and nonnegative `f` vanishing outside `Q` and `g` vanishing on
`Q`: `P_t(f + g, f + g) ≤ G(f, f) + G(g, g) + C / c`, where `C` does not
depend on the region. -/
theorem penForm_add_le_of_cut (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {Λ U S Q : Finset Site} (hU : U ⊆ Λ)
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {c : ℝ} (hc : 0 < c) {f g : Site → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    penForm K Λ U S c (fun a => f a + g a) ≤ pairForm K Λ U f + pairForm K Λ U g +
      (∑ e ∈ edges U, K e) * (2 * ((∑ a ∈ U, |f a + g a|) ^ 2 / c)) := by
  have h₀ := cutCoupling_nonneg hK Q
  have h₁ := cutCoupling_le hK Q
  have h2 := penForm_sub_cut_le hD hK hU hcut hc (fun a => f a + g a)
  have h4 := penForm_le_pairForm (cutCoupling K Q) Λ U S hc (fun a => f a + g a)
  have h5 := pairForm_add_of_cut h₀ Λ U (fun a b ha hb => cutCoupling_cut K Q ha hb) hfQ hgQ
  have h6 := pairForm_mono_coupling h₀ h₁ Λ U hf
  have h7 := pairForm_mono_coupling h₀ h₁ Λ U hg
  linarith

/-- The comparison for the penalized form of the free state. -/
theorem penFormInf_add_le_of_cut (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {U S Q : Finset Site}
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {c : ℝ} (hc : 0 < c) {f g : Site → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    penFormInf K U S c (fun a => f a + g a) ≤ pairFormInf K U f + pairFormInf K U g +
      (∑ e ∈ edges U, K e) * (2 * ((∑ a ∈ U, |f a + g a|) ^ 2 / c)) := by
  refine le_of_tendsto (tendsto_penForm_region hK U S hc.le fun a => f a + g a) ?_
  filter_upwards [eventually_ge_atTop U] with Λ hΛ
  have h1 := penForm_add_le_of_cut hD hK hΛ hcut hc hf hg hfQ hgQ
  have h2 := pairForm_le_pairFormInf hK Λ U hf
  have h3 := pairForm_le_pairFormInf hK Λ U hg
  linarith

/-- **The comparison across a cut in the free state.** For nonnegative
couplings on `ℤ³` and the input `FieldCovarianceBound`: if the box `U` and
the shell `S` contain both ends of every bond of nonzero coupling between
`Q` and its complement, then for nonnegative `f` vanishing outside `Q` and
`g` vanishing on `Q`, `P_∞(f + g, f + g) ≤ G(f, f) + G(g, g)`. -/
theorem exactFormInf_add_le_of_cut (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {U S Q : Finset Site}
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {f g : Site → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    exactFormInf K U S (fun a => f a + g a) ≤ pairFormInf K U f + pairFormInf K U g := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ,
      Dn = (∑ e ∈ edges U, K e) * (2 * (∑ a ∈ U, |f a + g a|) ^ 2) := ⟨_, rfl⟩
  have hDn0 : 0 ≤ Dn := by
    rw [hDn]
    exact mul_nonneg (Finset.sum_nonneg fun e _ => hK e)
      (mul_nonneg zero_le_two (sq_nonneg _))
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Dn + 1) / ε := ⟨_, rfl⟩
  have hc : 0 < c := by
    rw [hcdef]
    exact div_pos (by linarith) hε
  have hcε : c * ε = Dn + 1 := by rw [hcdef, div_mul_cancel₀ _ hε.ne']
  have h1 := exactFormInf_le_penFormInf hK U S hc.le (fun a => f a + g a)
  have h2 := penFormInf_add_le_of_cut hD hK hcut hc hf hg hfQ hgQ
  have h4 : (∑ e ∈ edges U, K e) * (2 * ((∑ a ∈ U, |f a + g a|) ^ 2 / c)) = Dn / c := by
    rw [hDn]
    ring
  have h5 : Dn / c ≤ ε := by
    rw [div_le_iff₀ hc]
    linarith
  linarith

/-- **The projection energy across a cut.** In the free state the squared
norm of the projection of `∑ (f + g)_a σ_a` on the span of the spins of the
shell, `G(f + g, f + g) − P_∞(f + g, f + g)`, is at least `2 G(f, g)`. -/
theorem two_mul_cross_le_of_cut (hD : FieldCovarianceBound) {K : Sym2 Site → ℝ}
    (hK : ∀ e, 0 ≤ K e) {U S Q : Finset Site}
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → K s(u, v) ≠ 0 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {f g : Site → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    2 * ∑ a ∈ U, ∑ z ∈ U, f a * g z * pairInf K a z ≤
      pairFormInf K U (fun a => f a + g a) - exactFormInf K U S (fun a => f a + g a) := by
  have h := exactFormInf_add_le_of_cut hD hK hcut hf hg hfQ hgQ
  rw [pairFormInf_add]
  linarith

/-- The projection energy across a cut for the nearest-neighbour model at
coupling `β`: the box and the shell contain both ends of every
nearest-neighbour bond between `Q` and its complement. -/
theorem two_mul_G_le_of_cut (hD : FieldCovarianceBound) {β : ℝ} (hβ : 0 ≤ β)
    {U S Q : Finset Site}
    (hcut : ∀ u v, u ∈ Q → v ∉ Q → dist1 u v = 1 → (u ∈ U ∧ u ∈ S) ∧ v ∈ U ∧ v ∈ S)
    {f g : Site → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfQ : ∀ a, a ∉ Q → f a = 0) (hgQ : ∀ a, a ∈ Q → g a = 0) :
    2 * ∑ a ∈ U, ∑ z ∈ U, f a * g z * G β a z ≤
      pairFormInf (nnCoupling β) U (fun a => f a + g a) -
        exactFormInf (nnCoupling β) U S (fun a => f a + g a) :=
  two_mul_cross_le_of_cut hD (nnCoupling_nonneg hβ)
    (fun u v hu hv hne => hcut u v hu hv (by
      by_contra h
      exact hne (by rw [nnCoupling_mk, ite_eq_right h])))
    hf hg hfQ hgQ

/-! ### The shell of a rectangle -/

/-- The sites of the closed rectangle with real corners `lo` and `hi`. For
the corners multiplied by `R` these are the sites of the scaled closed cube
of the manuscript. -/
def cubeSites (lo hi : Fin 3 → ℝ) : Finset Site :=
  Fintype.piFinset fun k => Finset.Icc ⌈lo k⌉ ⌊hi k⌋

theorem mem_cubeSites {lo hi : Fin 3 → ℝ} {i : Site} :
    i ∈ cubeSites lo hi ↔ ∀ k, lo k ≤ (i k : ℝ) ∧ (i k : ℝ) ≤ hi k := by
  simp only [cubeSites, Fintype.mem_piFinset, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

/-- The sites at distance less than `w`, in the maximum norm, from the
boundary of the rectangle with corners `lo` and `hi`: the open rectangle
enlarged by `w` less the closed rectangle reduced by `w`. For the corners
and the width multiplied by `R` this is the shell `S_{R,h}` of the
manuscript, `w = h R`. -/
def cubeShell (lo hi : Fin 3 → ℝ) (w : ℝ) : Finset Site :=
  {i ∈ cubeSites (fun k => lo k - w) (fun k => hi k + w) |
    (∀ k, lo k - w < (i k : ℝ) ∧ (i k : ℝ) < hi k + w) ∧
      ¬ ∀ k, lo k + w ≤ (i k : ℝ) ∧ (i k : ℝ) ≤ hi k - w}

theorem mem_cubeShell {lo hi : Fin 3 → ℝ} {w : ℝ} {i : Site} :
    i ∈ cubeShell lo hi w ↔ (∀ k, lo k - w < (i k : ℝ) ∧ (i k : ℝ) < hi k + w) ∧
      ¬ ∀ k, lo k + w ≤ (i k : ℝ) ∧ (i k : ℝ) ≤ hi k - w := by
  unfold cubeShell
  rw [Finset.mem_filter, mem_cubeSites]
  exact ⟨fun h => h.2, fun h => ⟨fun k => ⟨(h.1 k).1.le, (h.1 k).2.le⟩, h⟩⟩

/-- Along a nearest-neighbour bond each coordinate changes by at most one. -/
theorem abs_sub_le_one_of_dist1 {u v : Site} (h : dist1 u v = 1) (k : Fin 3) :
    |(u k : ℝ) - (v k : ℝ)| ≤ 1 := by
  have h1 : |u k - v k| ≤ dist1 u v :=
    Finset.single_le_sum (f := fun i => |u i - v i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ k)
  rw [h] at h1
  have h2 : |((u k - v k : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h1
  rwa [Int.cast_sub] at h2

/-- **The varied bonds lie in the shell.** Both ends of a nearest-neighbour
bond between the sites of a rectangle and its complement lie in the shell of
width `w > 1`. In the manuscript: for each fixed `h > 0`, all varied bonds
have both ends in `S_{R,h}` for large `R`; here `w = h R > 1`. -/
theorem mem_cubeShell_of_cut {lo hi : Fin 3 → ℝ} {w : ℝ} (hw : 1 < w) {u v : Site}
    (hu : u ∈ cubeSites lo hi) (hv : v ∉ cubeSites lo hi) (huv : dist1 u v = 1) :
    u ∈ cubeShell lo hi w ∧ v ∈ cubeShell lo hi w := by
  rw [mem_cubeSites] at hu hv
  have hd : ∀ k, -1 ≤ (u k : ℝ) - (v k : ℝ) ∧ (u k : ℝ) - (v k : ℝ) ≤ 1 := fun k =>
    abs_le.mp (abs_sub_le_one_of_dist1 huv k)
  obtain ⟨k, hk⟩ : ∃ k, ¬ (lo k ≤ (v k : ℝ) ∧ (v k : ℝ) ≤ hi k) := by
    by_contra h
    exact hv fun k => by
      by_contra hk
      exact h ⟨k, hk⟩
  rw [mem_cubeShell, mem_cubeShell]
  refine ⟨⟨fun j => ⟨by linarith [(hu j).1], by linarith [(hu j).2]⟩, fun hin => ?_⟩,
    ⟨fun j => ?_, fun hin => ?_⟩⟩
  · have h1 := hin k
    exact hk ⟨by linarith [h1.1, (hd k).2], by linarith [h1.2, (hd k).1]⟩
  · exact ⟨by linarith [(hu j).1, (hd j).2], by linarith [(hu j).2, (hd j).1]⟩
  · have h1 := hin k
    exact hk ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- **The cube cut in the free state.** For the nearest-neighbour model on
`ℤ³` at coupling `β ≥ 0` and the input `FieldCovarianceBound`: let `f ≥ 0`
vanish outside the sites of a rectangle and `g ≥ 0` vanish on them, and let
the box `U` contain the shell of width `w > 1` of the rectangle. Then the
squared norm of the projection of `∑ (f + g)_a σ_a` on the span of the spins
of the shell is at least `2 G(f, g)`. -/
theorem two_mul_G_le_of_cube (hD : FieldCovarianceBound) {β : ℝ} (hβ : 0 ≤ β)
    {lo hi : Fin 3 → ℝ} {w : ℝ} (hw : 1 < w) {U : Finset Site}
    (hU : cubeShell lo hi w ⊆ U) {f g : Site → ℝ} (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hfQ : ∀ a, a ∉ cubeSites lo hi → f a = 0) (hgQ : ∀ a, a ∈ cubeSites lo hi → g a = 0) :
    2 * ∑ a ∈ U, ∑ z ∈ U, f a * g z * G β a z ≤
      pairFormInf (nnCoupling β) U (fun a => f a + g a) -
        exactFormInf (nnCoupling β) U (cubeShell lo hi w) (fun a => f a + g a) :=
  two_mul_G_le_of_cut hD hβ
    (fun _ _ hu hv huv =>
      have h := mem_cubeShell_of_cut hw hu hv huv
      ⟨⟨hU h.1, h.1⟩, hU h.2, h.2⟩)
    hf hg hfQ hgQ

end HigherVoa.Ising
