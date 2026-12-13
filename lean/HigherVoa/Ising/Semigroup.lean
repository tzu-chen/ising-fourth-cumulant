module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# The semigroup of a generator on a finite state space

Section 9 of the manuscript runs a jump process on a finite state space. Here
the process is represented by its semigroup: for a linear operator `G` on the
real functions of a finite type, `semi G s` is `exp (s G)`, and `semi G s φ i`
is the mean of `φ` at time `s` for the process started at `i`.

## Main statements

* `hasDerivAt_semi_apply`: Dynkin's formula for a function that depends on
  time, `d/ds E[φ_s] = E[G φ_s + ∂_s φ_s]`.
* `semi_apply_nonneg`: if `G + λ` maps nonnegative functions to nonnegative
  functions for some real `λ`, then so does `semi G s` for `s ≥ 0`.
* `semi_apply_const`: if `G` annihilates the constants, `semi G s` fixes them.
* `abs_semi_apply_le`, `sq_semi_apply_abs_le`: `|E φ| ≤ E|φ|` and
  `(E|φ|)² ≤ E[φ²]`.
-/

@[expose] public section

noncomputable section

namespace HigherVoa.Ising

section Semigroup

variable {σ : Type*} [Fintype σ]

/-- The semigroup `exp (s G)` of a linear operator on the functions of a
finite state space. -/
def semi (G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) (s : ℝ) : (σ → ℝ) →L[ℝ] (σ → ℝ) :=
  NormedSpace.exp (s • LinearMap.toContinuousLinearMap G)

theorem semi_zero (G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) (φ : σ → ℝ) : semi G 0 φ = φ := by
  unfold semi
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

theorem hasDerivAt_semi (G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) (s : ℝ) :
    HasDerivAt (fun u => semi G u) (semi G s * LinearMap.toContinuousLinearMap G) s :=
  hasDerivAt_exp_smul_const (LinearMap.toContinuousLinearMap G) s

/-- **Dynkin's formula** for a function of the state that depends on time:
the derivative of `E[φ_s]` is `E[G φ_s + ∂_s φ_s]`. -/
theorem hasDerivAt_semi_apply (G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)) {φ : ℝ → σ → ℝ} {φ' : σ → ℝ} {s : ℝ}
    (hφ : ∀ i, HasDerivAt (fun u => φ u i) (φ' i) s) (i : σ) :
    HasDerivAt (fun u => semi G u (φ u) i) (semi G s (fun j => G (φ s) j + φ' j) i) s := by
  have hφ' : HasDerivAt φ φ' s := hasDerivAt_pi.mpr hφ
  have h := (hasDerivAt_semi G s).clm_apply hφ'
  have e : (semi G s * LinearMap.toContinuousLinearMap G) (φ s) + semi G s φ' =
      semi G s (fun j => G (φ s) j + φ' j) := by
    have e1 : (fun j => G (φ s) j + φ' j) = G (φ s) + φ' := rfl
    rw [e1, map_add, mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap']
  rw [e] at h
  exact hasDerivAt_pi.mp h i

omit [Fintype σ] in
/-- Powers of an operator that preserves the nonnegative functions. -/
theorem pow_apply_nonneg {B : (σ → ℝ) →L[ℝ] (σ → ℝ)}
    (hB : ∀ φ : σ → ℝ, (∀ i, 0 ≤ φ i) → ∀ i, 0 ≤ B φ i) (n : ℕ) :
    ∀ φ : σ → ℝ, (∀ i, 0 ≤ φ i) → ∀ i, 0 ≤ (B ^ n) φ i := by
  induction n with
  | zero =>
    intro φ hφ i
    rw [pow_zero]
    exact hφ i
  | succ n ih =>
    intro φ hφ i
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (B φ) (hB φ hφ) i

/-- The exponential of an operator that preserves the nonnegative functions
preserves them: every term of the series does. -/
theorem exp_apply_nonneg {B : (σ → ℝ) →L[ℝ] (σ → ℝ)}
    (hB : ∀ φ : σ → ℝ, (∀ i, 0 ≤ φ i) → ∀ i, 0 ≤ B φ i) {φ : σ → ℝ} (hφ : ∀ i, 0 ≤ φ i)
    (i : σ) : 0 ≤ NormedSpace.exp B φ i := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hs1 := hs.mapL (ContinuousLinearMap.apply ℝ (σ → ℝ) φ)
  simp only [ContinuousLinearMap.apply_apply] at hs1
  have hs2 := Pi.hasSum.mp hs1 i
  have hterm : ∀ n : ℕ, 0 ≤ (((n.factorial : ℝ)⁻¹ • B ^ n) φ) i := fun n => by
    rw [smul_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_apply_nonneg hB n φ hφ i)
  exact HasSum.nonneg hterm hs2

/-- **Positivity of the semigroup.** If `G + λ` maps nonnegative functions
to nonnegative functions, so does `exp (s G)` for `s ≥ 0`. -/
theorem semi_apply_nonneg {G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)} {lam : ℝ}
    (hG : ∀ φ : σ → ℝ, (∀ i, 0 ≤ φ i) → ∀ i, 0 ≤ G φ i + lam * φ i) {s : ℝ} (hs : 0 ≤ s)
    {φ : σ → ℝ} (hφ : ∀ i, 0 ≤ φ i) (i : σ) : 0 ≤ semi G s φ i := by
  obtain ⟨L, hL⟩ : ∃ L : (σ → ℝ) →L[ℝ] (σ → ℝ), L = LinearMap.toContinuousLinearMap G :=
    ⟨_, rfl⟩
  have hLapp : ∀ ψ : σ → ℝ, L ψ = G ψ := fun ψ => by
    rw [hL, LinearMap.coe_toContinuousLinearMap']
  have hB : ∀ ψ : σ → ℝ, (∀ j, 0 ≤ ψ j) → ∀ j,
      0 ≤ (s • (L + lam • (1 : (σ → ℝ) →L[ℝ] (σ → ℝ)))) ψ j := by
    intro ψ hψ j
    have e : (s • (L + lam • (1 : (σ → ℝ) →L[ℝ] (σ → ℝ)))) ψ j = s * (G ψ j + lam * ψ j) := by
      simp only [smul_apply, add_apply,
        one_apply_eq_self, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hLapp]
    rw [e]
    exact mul_nonneg hs (hG ψ hψ j)
  have hsplit : s • L = s • (L + lam • (1 : (σ → ℝ) →L[ℝ] (σ → ℝ))) +
      algebraMap ℝ ((σ → ℝ) →L[ℝ] (σ → ℝ)) (-(s * lam)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, neg_smul]
    exact (add_neg_cancel_right _ _).symm
  have hcomm : Commute (s • (L + lam • (1 : (σ → ℝ) →L[ℝ] (σ → ℝ))))
      (algebraMap ℝ ((σ → ℝ) →L[ℝ] (σ → ℝ)) (-(s * lam))) :=
    Algebra.commute_algebraMap_right _ _
  have hexp : semi G s = NormedSpace.exp (s • (L + lam • (1 : (σ → ℝ) →L[ℝ] (σ → ℝ)))) *
      algebraMap ℝ ((σ → ℝ) →L[ℝ] (σ → ℝ)) (Real.exp (-(s * lam))) := by
    have hball : ∀ x : (σ → ℝ) →L[ℝ] (σ → ℝ), x ∈ Metric.eball (0 : (σ → ℝ) →L[ℝ] (σ → ℝ))
        (NormedSpace.expSeries ℝ ((σ → ℝ) →L[ℝ] (σ → ℝ))).radius := fun x =>
      (NormedSpace.expSeries_radius_eq_top ℝ ((σ → ℝ) →L[ℝ] (σ → ℝ))).symm ▸ edist_lt_top _ _
    unfold semi
    rw [← hL, hsplit, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm (hball _)
      (hball _), Real.exp_eq_exp_ℝ, NormedSpace.algebraMap_exp_comm]
  have hval : semi G s φ i = Real.exp (-(s * lam)) *
      NormedSpace.exp (s • (L + lam • (1 : (σ → ℝ) →L[ℝ] (σ → ℝ)))) φ i := by
    rw [hexp, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, map_smul, Pi.smul_apply,
      smul_eq_mul]
  rw [hval]
  exact mul_nonneg (Real.exp_pos _).le (exp_apply_nonneg hB hφ i)

theorem semi_apply_mono {G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)} {lam : ℝ}
    (hG : ∀ φ : σ → ℝ, (∀ i, 0 ≤ φ i) → ∀ i, 0 ≤ G φ i + lam * φ i) {s : ℝ} (hs : 0 ≤ s)
    {φ ψ : σ → ℝ} (h : ∀ i, φ i ≤ ψ i) (i : σ) : semi G s φ i ≤ semi G s ψ i := by
  have h0 := semi_apply_nonneg hG hs (φ := ψ - φ) (fun j => sub_nonneg.mpr (h j)) i
  rw [map_sub, Pi.sub_apply] at h0
  linarith

/-- If `G` annihilates a constant, the semigroup fixes it. -/
theorem semi_apply_const {G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)} {c : ℝ} (hG : G (fun _ => c) = 0)
    (s : ℝ) : semi G s (fun _ => c) = fun _ => c := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => semi G u (fun _ => c)) 0 u := by
    intro u
    have h := (hasDerivAt_semi G u).clm_apply (hasDerivAt_const u (fun _ : σ => c))
    have e : (semi G u * LinearMap.toContinuousLinearMap G) (fun _ => c) +
        semi G u (0 : σ → ℝ) = 0 := by
      rw [mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap', hG, map_zero,
        add_zero]
    rw [e] at h
    exact h
  have h0 : semi G s (fun _ => c) = semi G 0 (fun _ => c) :=
    is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  rw [h0]
  exact semi_zero G _

theorem abs_semi_apply_le {G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)} {lam : ℝ}
    (hG : ∀ φ : σ → ℝ, (∀ i, 0 ≤ φ i) → ∀ i, 0 ≤ G φ i + lam * φ i) {s : ℝ} (hs : 0 ≤ s)
    (φ : σ → ℝ) (i : σ) : |semi G s φ i| ≤ semi G s (fun j => |φ j|) i := by
  rw [abs_le]
  constructor
  · have h := semi_apply_mono hG hs (φ := -fun j => |φ j|) (ψ := φ)
      (fun j => neg_abs_le (φ j)) i
    rw [map_neg, Pi.neg_apply] at h
    exact h
  · exact semi_apply_mono hG hs (fun j => le_abs_self (φ j)) i

/-- `(E|φ|)² ≤ E[φ²]` for a positive semigroup that fixes the constants. -/
theorem sq_semi_apply_abs_le {G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ)} {lam : ℝ}
    (hG : ∀ φ : σ → ℝ, (∀ i, 0 ≤ φ i) → ∀ i, 0 ≤ G φ i + lam * φ i)
    (h1 : ∀ c : ℝ, G (fun _ => c) = 0) {s : ℝ} (hs : 0 ≤ s) (φ : σ → ℝ) (i : σ) :
    semi G s (fun j => |φ j|) i ^ 2 ≤ semi G s (fun j => φ j ^ 2) i := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = semi G s (fun j => |φ j|) i := ⟨_, rfl⟩
  have h0 := semi_apply_nonneg hG hs (φ := fun j => (|φ j| - m) ^ 2) (fun j => sq_nonneg _) i
  have e : (fun j => (|φ j| - m) ^ 2) =
      (fun j => φ j ^ 2) - (2 * m) • (fun j => |φ j|) + fun _ => m ^ 2 := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sq_abs (φ j)]
    ring
  have hc := semi_apply_const (h1 (m ^ 2)) s
  rw [e, map_add, map_sub, map_smul, hc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← hm] at h0
  rw [← hm]
  nlinarith [h0]

end Semigroup

end HigherVoa.Ising
