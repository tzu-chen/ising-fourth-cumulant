module

public import HigherVoa.Ising.PairMeasure

/-!
# Exact linear prediction in the continuum: the statement of Lemma 6.2

Section 6.2 of the manuscript fixes a closed axis-parallel cube with boundary
`Γ`, the open set `U_h = {x : dist_∞(x, Γ) < h}` and the lattice shell
`S_{R,h} = {i : i / R ∈ U_h}`. Lemma 6.2 says that at every continuity point
`h` of the projection energy `‖Π_h f‖²_μ`,

`‖Π_{R,h} σ(f_R)‖² / (N X) → ‖Π_h f‖²_μ`,

and that the excess of the penalized minimum over the exact one tends to
zero in the order `lim_{t → ∞} limsup_R`.

This file states the lemma and does not prove it. The Hilbert space of the
covariance norm is not constructed. Since `‖Π_h f‖² = ‖f‖² − inf_p ‖f − p‖²`
over the predictors `p ∈ C_c^∞(U_h)`, the lemma is stated for the residual

`contResid α k a b h f = inf_p (f − p, f − p)_μ`,

and on the lattice for `exactFormInf`, the infimum of `G(f − x, f − x)` over
the predictors on the shell, which is `P_∞(f, f)`. The limit of `G(f_R, f_R)`
is `PairLimit.tendsto_cross`.

## Main definitions

* `Ising.shellSet a b h`: the set `U_h` for the rectangle with corners `a`
  and `b`.
* `Ising.IsPredictor a b h p`: `p` is smooth with compact support in `U_h`.
* `Ising.contResid α k a b h f`: the squared distance of `f` from the predictors
  in the limiting covariance.
* `Ising.ProjectLimit β R α k`: **the conclusion of Lemma 6.2** along the
  radii `R n`.

## Main statements

* `mem_cubeShell_iff`: the lattice shell `cubeShell` of the scaled rectangle
  is `{i : i / R ∈ U_h}`.
* `volume_shellSet`: the volume of `U_h`.
* `PairLimit.contResid_le`, `PairLimit.contResid_nonneg`, `PairLimit.contResid_antitone`:
  the residual is an infimum of nonnegative numbers and decreases with `h`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology ContDiff

namespace HigherVoa.Ising

/-! ### The neighbourhood of the boundary of a rectangle -/

/-- The set `U_h` of the points at distance less than `h`, in the maximum
norm, from the boundary of the rectangle with corners `a` and `b`: the open
rectangle enlarged by `h` less the closed rectangle reduced by `h`. -/
def shellSet (a b : Space) (h : ℝ) : Set Space :=
  {x | (∀ k, a k - h < x k ∧ x k < b k + h) ∧ ¬ ∀ k, a k + h ≤ x k ∧ x k ≤ b k - h}

theorem shellSet_mono (a b : Space) {h h' : ℝ} (hh : h ≤ h') :
    shellSet a b h ⊆ shellSet a b h' := fun x hx =>
  ⟨fun k => ⟨by linarith [(hx.1 k).1], by linarith [(hx.1 k).2]⟩,
    fun hin => hx.2 fun k => ⟨by linarith [(hin k).1], by linarith [(hin k).2]⟩⟩

theorem shellSet_eq (a b : Space) (h : ℝ) :
    shellSet a b h = (Set.pi Set.univ fun k => Set.Ioo (a k - h) (b k + h)) \
      Set.pi Set.univ fun k => Set.Icc (a k + h) (b k - h) := by
  ext x
  simp only [shellSet, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_Icc]

theorem measurableSet_shellSet (a b : Space) (h : ℝ) : MeasurableSet (shellSet a b h) := by
  rw [shellSet_eq]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).diff
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

/-- **The lattice shell is the set of sites whose scaled points lie in
`U_h`**: `cubeShell` of the rectangle and the width multiplied by `R` is
`S_{R,h} = {i : i / R ∈ U_h}` of the manuscript. -/
theorem mem_cubeShell_iff {a b : Space} {h : ℝ} {R : ℕ} (hR : 0 < R) {i : Site} :
    i ∈ cubeShell (fun k => (R : ℝ) * a k) (fun k => (R : ℝ) * b k) (h * R) ↔
      sitePoint R i ∈ shellSet a b h := by
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have e1 : ∀ k, ((R : ℝ) * a k - h * R < (i k : ℝ) ↔ a k - h < (i k : ℝ) / R) := fun k => by
    rw [lt_div_iff₀ hRr]
    have e : (a k - h) * R = R * a k - h * R := by ring
    rw [e]
  have e2 : ∀ k, ((i k : ℝ) < (R : ℝ) * b k + h * R ↔ (i k : ℝ) / R < b k + h) := fun k => by
    rw [div_lt_iff₀ hRr]
    have e : (b k + h) * R = R * b k + h * R := by ring
    rw [e]
  have e3 : ∀ k, ((R : ℝ) * a k + h * R ≤ (i k : ℝ) ↔ a k + h ≤ (i k : ℝ) / R) := fun k => by
    rw [le_div_iff₀ hRr]
    have e : (a k + h) * R = R * a k + h * R := by ring
    rw [e]
  have e4 : ∀ k, ((i k : ℝ) ≤ (R : ℝ) * b k - h * R ↔ (i k : ℝ) / R ≤ b k - h) := fun k => by
    rw [div_le_iff₀ hRr]
    have e : (b k - h) * R = R * b k - h * R := by ring
    rw [e]
  rw [mem_cubeShell]
  simp only [shellSet, Set.mem_ofPred_eq, sitePoint, e1, e2, e3, e4]

/-- The volume of `U_h`, for `h > 0` at most half of every side. -/
theorem volume_shellSet (a b : Space) {h : ℝ} (hh : 0 < h) (hab : ∀ k, a k + h ≤ b k - h) :
    volume (shellSet a b h) =
      ENNReal.ofReal (∏ k, (b k - a k + 2 * h) - ∏ k, (b k - a k - 2 * h)) := by
  have hsub : (Set.pi Set.univ fun k => Set.Icc (a k + h) (b k - h)) ⊆
      Set.pi Set.univ fun k => Set.Ioo (a k - h) (b k + h) := fun x hx =>
    Set.mem_univ_pi.mpr fun k => by
      have hk := Set.mem_univ_pi.mp hx k
      rw [Set.mem_Icc] at hk
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hIcc : volume (Set.pi Set.univ fun k => Set.Icc (a k + h) (b k - h)) =
      ∏ k, ENNReal.ofReal (b k - a k - 2 * h) := by
    rw [Set.pi_univ_Icc (fun k => a k + h) fun k => b k - h, Real.volume_Icc_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    ring
  have hIoo : volume (Set.pi Set.univ fun k => Set.Ioo (a k - h) (b k + h)) =
      ∏ k, ENNReal.ofReal (b k - a k + 2 * h) := by
    rw [Real.volume_pi_Ioo]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 1
    ring
  rw [shellSet_eq, measure_sdiff hsub
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet
    (by
      rw [hIcc]
      exact ENNReal.prod_ne_top fun k _ => ENNReal.ofReal_ne_top), hIoo, hIcc,
    ENNReal.ofReal_sub _ (Finset.prod_nonneg fun k _ => by linarith [hab k]),
    ENNReal.ofReal_prod_of_nonneg fun k _ => by linarith [hab k],
    ENNReal.ofReal_prod_of_nonneg fun k _ => by linarith [hab k]]

/-! ### Predictors and the residual -/

/-- The predictors of the continuum problem at width `h`: the smooth
functions with compact support in `U_h`. -/
def IsPredictor (a b : Space) (h : ℝ) (p : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ tsupport p ⊆ shellSet a b h

theorem isPredictor_zero (a b : Space) (h : ℝ) : IsPredictor a b h fun _ => 0 := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  have e : tsupport (fun _ : Space => (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.mpr rfl
  rw [e]
  exact Set.empty_subset _

theorem IsPredictor.mono {a b : Space} {h h' : ℝ} {p : Space → ℝ} (hp : IsPredictor a b h p)
    (hh : h ≤ h') : IsPredictor a b h' p :=
  ⟨hp.1, hp.2.1, hp.2.2.trans (shellSet_mono a b hh)⟩

theorem IsPredictor.continuous {a b : Space} {h : ℝ} {p : Space → ℝ}
    (hp : IsPredictor a b h p) : Continuous p := hp.1.continuous

theorem IsPredictor.mem_shellSet {a b : Space} {h : ℝ} {p : Space → ℝ}
    (hp : IsPredictor a b h p) {x : Space} (hx : p x ≠ 0) : x ∈ shellSet a b h :=
  hp.2.2 (subset_tsupport p hx)

/-- **The residual of exact prediction in the continuum**: the infimum of
`(f − p, f − p)_μ` over the predictors `p ∈ C_c^∞(U_h)`. In the Hilbert space
of the covariance norm it is `‖(I − Π_h) f‖²_μ`. -/
def contResid (α : ℝ) (k : Space → ℝ) (a b : Space) (h : ℝ) (f : Space → ℝ) : ℝ :=
  ⨅ p : {p : Space → ℝ // IsPredictor a b h p},
    covForm α k (fun x => f x - p.1 x) fun x => f x - p.1 x

section Resid

variable {β : ℝ} {R : ℕ → ℕ} {α : ℝ} {k : Space → ℝ}

theorem PairLimit.covForm_sub_nonneg (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {f p : Space → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hp : Continuous p) (hpc : HasCompactSupport p) :
    0 ≤ covForm α k (fun x => f x - p x) fun x => f x - p x := by
  obtain ⟨L₁, h₁⟩ := exists_suppIn hfc
  obtain ⟨L₂, h₂⟩ := exists_suppIn hpc
  have e₁ : (L₁ : ℝ) ≤ ((max L₁ L₂ : ℕ) : ℝ) := by exact_mod_cast le_max_left L₁ L₂
  have e₂ : (L₂ : ℝ) ≤ ((max L₁ L₂ : ℕ) : ℝ) := by exact_mod_cast le_max_right L₁ L₂
  exact hμ.covForm_nonneg hβ hR (hf.sub hp) ((h₁.mono e₁).sub (h₂.mono e₂))

theorem PairLimit.contResid_le (hμ : PairLimit β R α k) (hβ : 0 ≤ β) (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) {a b : Space} {h : ℝ}
    {p : Space → ℝ} (hp : IsPredictor a b h p) :
    contResid α k a b h f ≤ covForm α k (fun x => f x - p x) fun x => f x - p x :=
  ciInf_le (f := fun p : {p : Space → ℝ // IsPredictor a b h p} =>
      covForm α k (fun x => f x - p.1 x) fun x => f x - p.1 x)
    ⟨0, by
      rintro _ ⟨q, rfl⟩
      exact hμ.covForm_sub_nonneg hβ hR hf hfc q.2.continuous q.2.2.1⟩ ⟨p, hp⟩

theorem PairLimit.contResid_nonneg (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {f : Space → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (a b : Space) (h : ℝ) : 0 ≤ contResid α k a b h f :=
  haveI : Nonempty {p : Space → ℝ // IsPredictor a b h p} := ⟨⟨_, isPredictor_zero a b h⟩⟩
  le_ciInf fun p => hμ.covForm_sub_nonneg hβ hR hf hfc p.2.continuous p.2.2.1

/-- The residual decreases as the neighbourhood `U_h` grows. -/
theorem PairLimit.contResid_antitone (hμ : PairLimit β R α k) (hβ : 0 ≤ β)
    (hR : Tendsto R atTop atTop) {f : Space → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (a b : Space) : Antitone fun h => contResid α k a b h f :=
  fun h _ hh =>
    haveI : Nonempty {p : Space → ℝ // IsPredictor a b h p} := ⟨⟨_, isPredictor_zero a b h⟩⟩
    le_ciInf fun p => hμ.contResid_le hβ hR hf hfc (p.2.mono hh)

end Resid

/-! ### The statement of Lemma 6.2 -/

/-- **The conclusion of Lemma 6.2** along the radii `R n`, for the limiting
pair measure `α δ₀ + k(x) dx`. For every rectangle with corners `a < b`,
every smooth test `f` that vanishes outside the cube `[-L, L]³`, and every
`h > 0` at which the residual `h ↦ contResid α k a b h f` is continuous, with
the rectangle enlarged by `h` inside the same cube:

1. `P_∞(f_R, f_R) / (N X) → contResid α k a b h f`, where `P_∞` is the exact
   residual of the free state for the observed spins of the shell
   `S_{R,h}`, compressed to the box of radius `L R`. With
   `PairLimit.tendsto_cross` this is (project) of the manuscript;
2. the excess of the penalized minimum over the exact one, divided by `N X`,
   tends to zero in the order `lim_{t → ∞} limsup_R`: for every `ε > 0`
   there is `t₀` such that for every `t ≥ t₀`, at all large `n`,
   `P_t(f_R, f_R) − P_∞(f_R, f_R) ≤ ε N X`, with the penalty `t / X_R`. -/
def ProjectLimit (β : ℝ) (R : ℕ → ℕ) (α : ℝ) (k : Space → ℝ) : Prop :=
  ∀ (a b : Space) (h : ℝ) (f : Space → ℝ) (L : ℕ), (∀ i, a i < b i) → 0 < h →
    ContDiff ℝ ∞ f → SuppIn L f → (∀ i, -(L : ℝ) ≤ a i - h ∧ b i + h ≤ L) →
    ContinuousAt (fun h' => contResid α k a b h' f) h →
    Tendsto (fun n => exactFormInf (nnCoupling β) (box (L * R n))
        (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
        (scaled f (R n)) / ((R n : ℝ) ^ 3 * X β (R n))) atTop (𝓝 (contResid α k a b h f)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ᶠ n in atTop,
        penFormInf (nnCoupling β) (box (L * R n))
            (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
            (t * (X β (R n))⁻¹) (scaled f (R n)) -
          exactFormInf (nnCoupling β) (box (L * R n))
            (cubeShell (fun i => (R n : ℝ) * a i) (fun i => (R n : ℝ) * b i) (h * R n))
            (scaled f (R n)) ≤ ε * ((R n : ℝ) ^ 3 * X β (R n))

end HigherVoa.Ising
