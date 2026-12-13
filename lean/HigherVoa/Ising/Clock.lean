module

public import HigherVoa.Ising.SoftComparison
public import HigherVoa.Ising.Semigroup
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The erasure process of Section 9

This file proves the stochastic part of Lemma 9.1 on a finite region.

The process. Clocks ring at the sites of the shell `S` at rate `r = 1/X` per
site. When the clock of a surviving site `l` rings, the component of `l` in a
pair of sourceless currents on the surviving set is erased. The state is the
set of surviving sites, `Surv D`, and the process is represented by its
generator `clockGen` and the semigroup `clockE K D S r s φ`, the mean of `φ`
of the state at time `s` from the full region `D` (`Semigroup.lean`).

## Main statements

* `markMean_vacuum`: switching for a marked pair after a component of a
  sourceless pair is erased.
* `markMean_erase_pair`, `markMean_lossRow_sq_le`: the two parts of (jump).
* `clockE_pair`: formula (clock), with no condition on the signs.
* `abs_clockRow_sub_penRow_le`: (relative) joined with (clock), with the
  error proportional to the row of `v` over the shell and an explicit
  constant; `abs_clockRow_sub_penRow_depleted_le` is the same on every
  depleted graph and for every coupling below a given one.
* `abs_penForm_sub_le_of_rows`: Theorem 10.1 on a finite region from the two
  deterministic estimates of Lemma 9.1 (a bound on `P_t f` on the shell, and
  (tail)) and two moment bounds; `abs_penForm_sub_le_of_tail` is the same
  from two instances of (tail).
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Further rules for the mean under a marked pair -/

theorem markMean_congr (K : Sym2 V → ℝ) (Λ : Finset V) {Φ Ψ : Finset (Sym2 V) → ℝ}
    (h : ∀ H, H ⊆ edges Λ → Φ H = Ψ H) (x y : V) :
    markMean K Λ Φ x y = markMean K Λ Ψ x y := by
  rw [markMean_eq_sum, markMean_eq_sum]
  exact Finset.sum_congr rfl fun H hH => by rw [h H (Finset.mem_powerset.mp hH)]

theorem markMean_sub (K : Sym2 V → ℝ) (Λ : Finset V) (Φ Ψ : Finset (Sym2 V) → ℝ) (x y : V) :
    markMean K Λ (fun H => Φ H - Ψ H) x y = markMean K Λ Φ x y - markMean K Λ Ψ x y := by
  have e : (fun H => Φ H - Ψ H) = fun H => Φ H + (-1) * Ψ H := by
    funext H
    ring
  rw [e, markMean_add K Λ Φ (fun H => (-1) * Ψ H), markMean_const_mul]
  ring

theorem markMean_self_const (K : Sym2 V → ℝ) {A : Finset V} {l : V} (hl : l ∈ A) (c : ℝ) :
    markMean K A (fun _ => c) l l = c := by
  rw [markMean_const, pair_self K hl, mul_one]

/-- A pair function does not increase when the region shrinks. -/
theorem pair_mono_region {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {A D : Finset V} (h : A ⊆ D)
    (x y : V) : pair K A x y ≤ pair K D x y := by
  have h1 := pair_outside_le hK D (D \ A) x y
  rw [Finset.sdiff_sdiff_eq_self h] at h1
  exact h1

/-- **Switching with a vacuum component.** Erase the component of `l` in a
pair of sourceless currents and then draw a marked pair with sources `v, z`
on what remains. The mean of a function of the component of `v` is its mean
under the marked pair on the whole region, restricted to the event that this
component misses `l`. -/
theorem markMean_vacuum (K : Sym2 V → ℝ) {A : Finset V} {l : V} (hl : l ∈ A) (ψ : Finset V → ℝ)
    (v z : V) :
    markMean K A (fun H => markMean K (A \ cluster H l) (fun H' => ψ (cluster H' v)) v z) l l =
      markMean K A (fun H => ψ (cluster H v) * (1 - if l ∈ cluster H v then 1 else 0)) v z := by
  have e : (fun H : Finset (Sym2 V) => ψ (cluster H v) * pair K (A \ cluster H v) l l) =
      fun H => ψ (cluster H v) * (1 - if l ∈ cluster H v then 1 else 0) := by
    funext H
    rw [pair_outside_self K H v hl, connInd_eq_ite]
  rw [markMean_second K A ψ l l v z, e]

/-- **(jump), the mean.** The mean of the pair function after the component
of `l` in a pair of sourceless currents is erased:
`E_l G'(i,z) = G(i,z) − G(i,l) G(l,z)`. -/
theorem markMean_erase_pair (K : Sym2 V → ℝ) {A : Finset V} {l : V} (hl : l ∈ A) (i z : V) :
    markMean K A (fun H => pair K (A \ cluster H l) i z) l l =
      pair K A i z - pair K A i l * pair K A l z := by
  have h : markMean K A (fun H => markMean K (A \ cluster H l) (fun _ => (1 : ℝ)) i z) l l =
      markMean K A (fun H => (1 : ℝ) * (1 - if l ∈ cluster H i then 1 else 0)) i z :=
    markMean_vacuum K hl (fun _ => 1) i z
  have e1 : (fun H : Finset (Sym2 V) => markMean K (A \ cluster H l) (fun _ => (1 : ℝ)) i z) =
      fun H => pair K (A \ cluster H l) i z := by
    funext H
    rw [markMean_const, one_mul]
  have e2 : (fun H : Finset (Sym2 V) => (1 : ℝ) * (1 - if l ∈ cluster H i then 1 else 0)) =
      fun H => 1 + (-1) * (if l ∈ cluster H i then 1 else 0) := by
    funext H
    ring
  rw [e1, e2, markMean_add K A (fun _ => (1 : ℝ))
    (fun H => (-1) * (if l ∈ cluster H i then 1 else 0)), markMean_const, markMean_const_mul,
    markMean_visit] at h
  rw [h]
  ring

theorem loss_eq_zero_of_notMem (K : Sym2 V → ℝ) {A : Finset V} (a i : V) (H : Finset (Sym2 V))
    {z : V} (hz : z ∉ A) : loss K A a i z H = 0 := by
  unfold loss
  rw [pair_of_notMem K fun h => hz h.2,
    pair_of_notMem K fun h => hz (Finset.mem_sdiff.mp h.2).1, sub_self]

theorem loss_eq_zero_of_notMem_left (K : Sym2 V → ℝ) {A : Finset V} (a : V) {i : V} (z : V)
    (H : Finset (Sym2 V)) (hi : i ∉ A) : loss K A a i z H = 0 := by
  unfold loss
  rw [pair_of_notMem K fun h => hi h.1,
    pair_of_notMem K fun h => hi (Finset.mem_sdiff.mp h.1).1, sub_self]

/-- **(jump), the second moment, as an identity.** Erase the component of
`l` in a pair of sourceless currents. The mean of the product of the losses
of `G(i,a)` and `G(i,b)` is the mean of the squared loss of `G(i,l)` when the
component of `a` under a pair with sources `a, b` is erased. -/
theorem markMean_loss_mul_loss (K : Sym2 V → ℝ) {A : Finset V} {i l a b : V} (hi : i ∈ A)
    (hl : l ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    markMean K A (fun H => loss K A l i a H * loss K A l i b H) l l =
      markMean K A (fun H => loss K A a i l H ^ 2) a b := by
  have hM2 : markMean K A
      (fun H => pair K (A \ cluster H l) i a * pair K (A \ cluster H l) i b) l l =
      pair K A a i * pair K A i b - twoVisit K A a b i l := by
    have e1 : (fun H : Finset (Sym2 V) =>
        pair K (A \ cluster H l) i a * pair K (A \ cluster H l) i b) = fun H =>
        markMean K (A \ cluster H l) (fun H' => if i ∈ cluster H' a then (1 : ℝ) else 0) a b := by
      funext H
      rw [markMean_visit, pair_comm K (A \ cluster H l) i a]
    have h : markMean K A (fun H => markMean K (A \ cluster H l)
        (fun H' => if i ∈ cluster H' a then (1 : ℝ) else 0) a b) l l =
        markMean K A (fun H => (if i ∈ cluster H a then (1 : ℝ) else 0) *
          (1 - if l ∈ cluster H a then 1 else 0)) a b :=
      markMean_vacuum K hl (fun C => if i ∈ C then 1 else 0) a b
    have e2 : (fun H : Finset (Sym2 V) => (if i ∈ cluster H a then (1 : ℝ) else 0) *
        (1 - if l ∈ cluster H a then 1 else 0)) = fun H =>
        (if i ∈ cluster H a then (1 : ℝ) else 0) - connInd H a i * connInd H a l := by
      funext H
      rw [connInd_eq_ite, connInd_eq_ite]
      ring
    rw [e1, h, e2, markMean_sub, markMean_visit, markMean_of_mem K _ ha hb, twoVisit]
  have hE : ∀ x : V, markMean K A (fun H => pair K (A \ cluster H l) i x) l l =
      pair K A i x - pair K A i l * pair K A l x := fun x => markMean_erase_pair K hl i x
  have e : (fun H : Finset (Sym2 V) => loss K A l i a H * loss K A l i b H) = fun H =>
      pair K A i a * pair K A i b + (-(pair K A i a)) * pair K (A \ cluster H l) i b +
        (-(pair K A i b)) * pair K (A \ cluster H l) i a +
        pair K (A \ cluster H l) i a * pair K (A \ cluster H l) i b := by
    funext H
    unfold loss
    ring
  rw [e, markMean_add, markMean_add, markMean_add, markMean_const, markMean_const_mul,
    markMean_const_mul, hE b, hE a, hM2, pair_self K hl, twoVisit_eq K ha hb hi hl,
    markMean_of_mem K _ ha hb, pair_comm K A a i, pair_comm K A b l, pair_comm K A a l,
    pair_comm K A b i]
  ring

/-- **(jump), the second moment.** `E_l[(Δ_l G Y)_i²] ≤ G(i,l) J(i,l,Y,Y)`,
with `Y` the box `U`: the second moment of the loss of the row of `i` over
the box when the component of `l` in a pair of sourceless currents is
erased. -/
theorem markMean_lossRow_sq_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {A : Finset V}
    (U : Finset V) (i : V) {l : V} (hl : l ∈ A) :
    markMean K A (fun H => (∑ z ∈ U, loss K A l i z H) ^ 2) l l ≤
      pair K A i l * ∑ a ∈ U, ∑ b ∈ U, J4 K A a b i l := by
  by_cases hi : i ∈ A
  · have e : (fun H : Finset (Sym2 V) => (∑ z ∈ U, loss K A l i z H) ^ 2) = fun H =>
        ∑ a ∈ U, ∑ b ∈ U, loss K A l i a H * loss K A l i b H := by
      funext H
      rw [sq, Finset.sum_mul_sum]
    rw [e, markMean_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [markMean_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hab : a ∈ A ∧ b ∈ A
    · have hJ : markMean K A (loss K A a i l) a b = J4 K A a b i l := by
        rw [markMean_of_mem K _ hab.1 hab.2, dcMean_loss K hab.1 hab.2 hi hl]
      rw [markMean_loss_mul_loss K hi hl hab.1 hab.2, ← hJ, ← markMean_const_mul]
      refine markMean_mono hK A (fun H => ?_) a b
      have h0 : 0 ≤ loss K A a i l H := sub_nonneg.mpr (pair_outside_le hK A _ i l)
      have h1 : loss K A a i l H ≤ pair K A i l := sub_le_self _ (pair_nonneg hK _ i l)
      change loss K A a i l H ^ 2 ≤ pair K A i l * loss K A a i l H
      rw [sq]
      exact mul_le_mul_of_nonneg_right h1 h0
    · have h0 : (fun H : Finset (Sym2 V) => loss K A l i a H * loss K A l i b H) =
          fun _ => 0 := by
        funext H
        by_cases ha : a ∈ A
        · rw [loss_eq_zero_of_notMem K l i H fun hb => hab ⟨ha, hb⟩, mul_zero]
        · rw [loss_eq_zero_of_notMem K l i H ha, zero_mul]
      rw [h0, markMean_const, zero_mul]
      exact mul_nonneg (pair_nonneg hK A i l) (J4_nonneg hK A a b i l)
  · have h0 : (fun H : Finset (Sym2 V) => (∑ z ∈ U, loss K A l i z H) ^ 2) = fun _ => 0 := by
      funext H
      rw [Finset.sum_eq_zero fun z _ => loss_eq_zero_of_notMem_left K l z H hi]
      exact zero_pow two_ne_zero
    rw [h0, markMean_const, zero_mul]
    exact mul_nonneg (pair_nonneg hK A i l)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => J4_nonneg hK A a b i l)

/-! ### The erasure process -/

/-- The states of the erasure process on the region `D`: the sets of
surviving sites. -/
abbrev Surv (D : Finset V) : Type _ := {A : Finset V // A ∈ D.powerset}

/-- The initial state: no site has been erased. -/
def survTop (D : Finset V) : Surv D := ⟨D, Finset.mem_powerset.mpr (Finset.Subset.refl D)⟩

/-- The state after the set `C` is erased. -/
def survErase {D : Finset V} (A : Surv D) (C : Finset V) : Surv D :=
  ⟨(A : Finset V) \ C, Finset.mem_powerset.mpr
    (Finset.sdiff_subset.trans (Finset.mem_powerset.mp A.2))⟩

omit [DecidableEq V] in
theorem surv_subset {D : Finset V} (A : Surv D) : (A : Finset V) ⊆ D :=
  Finset.mem_powerset.mp A.2

theorem survErase_subset {D : Finset V} (A : Surv D) (C : Finset V) :
    ((survErase A C : Surv D) : Finset V) ⊆ (A : Finset V) :=
  Finset.sdiff_subset

/-- The generator of the erasure process. At rate `r` the clock of a
surviving site `l` of the shell `S` rings, and the component of `l` in a pair
of sourceless currents on the surviving set is erased. -/
def clockGenFun (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) (φ : Surv D → ℝ) (A : Surv D) : ℝ :=
  r * ∑ l ∈ S ∩ (A : Finset V),
    (markMean K (A : Finset V) (fun H => φ (survErase A (cluster H l))) l l - φ A)

/-- The generator as a linear operator on the functions of the state. -/
def clockGen (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) : (Surv D → ℝ) →ₗ[ℝ] (Surv D → ℝ) where
  toFun := clockGenFun K D S r
  map_add' φ ψ := by
    funext A
    change r * ∑ l ∈ S ∩ (A : Finset V), (markMean K (A : Finset V)
        (fun H => φ (survErase A (cluster H l)) + ψ (survErase A (cluster H l))) l l -
          (φ A + ψ A)) =
      r * ∑ l ∈ S ∩ (A : Finset V), (markMean K (A : Finset V)
        (fun H => φ (survErase A (cluster H l))) l l - φ A) +
      r * ∑ l ∈ S ∩ (A : Finset V), (markMean K (A : Finset V)
        (fun H => ψ (survErase A (cluster H l))) l l - ψ A)
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (fun x => r * x) (Finset.sum_congr rfl fun l _ => ?_)
    rw [markMean_add K (A : Finset V) (fun H => φ (survErase A (cluster H l)))
      (fun H => ψ (survErase A (cluster H l)))]
    ring
  map_smul' c φ := by
    funext A
    have e : ∀ l ∈ S ∩ (A : Finset V), markMean K (A : Finset V)
        (fun H => c * φ (survErase A (cluster H l))) l l - c * φ A =
        c * (markMean K (A : Finset V) (fun H => φ (survErase A (cluster H l))) l l - φ A) :=
      fun l _ => by
        rw [markMean_const_mul]
        ring
    change r * ∑ l ∈ S ∩ (A : Finset V), (markMean K (A : Finset V)
        (fun H => c * φ (survErase A (cluster H l))) l l - c * φ A) =
      c * (r * ∑ l ∈ S ∩ (A : Finset V), (markMean K (A : Finset V)
        (fun H => φ (survErase A (cluster H l))) l l - φ A))
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    ring

theorem clockGen_apply (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) (φ : Surv D → ℝ) (A : Surv D) :
    clockGen K D S r φ A = r * ∑ l ∈ S ∩ (A : Finset V),
      (markMean K (A : Finset V) (fun H => φ (survErase A (cluster H l))) l l - φ A) :=
  rfl

/-- The generator annihilates the constants. -/
theorem clockGen_const (K : Sym2 V → ℝ) (D S : Finset V) (r c : ℝ) :
    clockGen K D S r (fun _ => c) = 0 := by
  funext A
  have e : ∀ l ∈ S ∩ (A : Finset V), markMean K (A : Finset V) (fun _ => c) l l - c = 0 :=
    fun l hl => by rw [markMean_self_const K (Finset.mem_inter.mp hl).2, sub_self]
  change r * ∑ l ∈ S ∩ (A : Finset V), (markMean K (A : Finset V) (fun _ => c) l l - c) = 0
  rw [Finset.sum_eq_zero e, mul_zero]

/-- The generator plus the total rate of the clocks maps nonnegative
functions to nonnegative functions. -/
theorem clockGen_add_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D S : Finset V) {r : ℝ}
    (hr : 0 ≤ r) (φ : Surv D → ℝ) (hφ : ∀ A, 0 ≤ φ A) (A : Surv D) :
    0 ≤ clockGen K D S r φ A + r * (S.card : ℝ) * φ A := by
  rw [clockGen_apply]
  have h1 : ∀ l ∈ S ∩ (A : Finset V),
      0 ≤ markMean K (A : Finset V) (fun H => φ (survErase A (cluster H l))) l l :=
    fun l _ => markMean_nonneg hK _ (fun H => hφ _) l l
  have h2 : ∑ l ∈ S ∩ (A : Finset V), (0 - φ A) ≤ ∑ l ∈ S ∩ (A : Finset V),
      (markMean K (A : Finset V) (fun H => φ (survErase A (cluster H l))) l l - φ A) :=
    Finset.sum_le_sum fun l hl => sub_le_sub_right (h1 l hl) _
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 : ((S ∩ (A : Finset V)).card : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (hφ A)) hr
  have h5 := mul_le_mul_of_nonneg_left h2 hr
  nlinarith [h4, h5]

/-- The mean of `φ` of the state at time `s`, from the full region. -/
def clockE (K : Sym2 V → ℝ) (D S : Finset V) (r s : ℝ) (φ : Surv D → ℝ) : ℝ :=
  semi (clockGen K D S r) s φ (survTop D)

theorem clockE_zero (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) (φ : Surv D → ℝ) :
    clockE K D S r 0 φ = φ (survTop D) := by
  unfold clockE
  rw [semi_zero]

theorem clockE_add (K : Sym2 V → ℝ) (D S : Finset V) (r s : ℝ) (φ ψ : Surv D → ℝ) :
    clockE K D S r s (fun A => φ A + ψ A) = clockE K D S r s φ + clockE K D S r s ψ :=
  congrFun (map_add (semi (clockGen K D S r) s) φ ψ) (survTop D)

theorem clockE_const (K : Sym2 V → ℝ) (D S : Finset V) (r s c : ℝ) :
    clockE K D S r s (fun _ => c) = c :=
  congrFun (semi_apply_const (clockGen_const K D S r c) s) (survTop D)

theorem clockE_sum_mul (K : Sym2 V → ℝ) (D S : Finset V) (r s : ℝ) {ι : Type*} (T : Finset ι)
    (c : ι → ℝ) (φ : ι → Surv D → ℝ) :
    clockE K D S r s (fun A => ∑ j ∈ T, c j * φ j A) =
      ∑ j ∈ T, c j * clockE K D S r s (φ j) := by
  have e : (fun A : Surv D => ∑ j ∈ T, c j * φ j A) = ∑ j ∈ T, c j • φ j := by
    funext A
    exact (Finset.sum_apply A T fun j => c j • φ j).symm
  unfold clockE
  rw [e, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ =>
    congrFun (map_smul (semi (clockGen K D S r) s) (c j) (φ j)) (survTop D)

theorem clockE_lin (K : Sym2 V → ℝ) (D S : Finset V) (r s : ℝ) {ι : Type*} (T : Finset ι)
    (c : ι → ℝ) (φ : ι → Surv D → ℝ) (c0 : ℝ) :
    clockE K D S r s (fun A => ∑ j ∈ T, c j * φ j A + c0) =
      ∑ j ∈ T, c j * clockE K D S r s (φ j) + c0 := by
  rw [clockE_add K D S r s (fun A => ∑ j ∈ T, c j * φ j A) (fun _ => c0), clockE_sum_mul,
    clockE_const]

theorem clockE_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D S : Finset V) {r : ℝ}
    (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s) {φ : Surv D → ℝ} (hφ : ∀ A, 0 ≤ φ A) :
    0 ≤ clockE K D S r s φ :=
  semi_apply_nonneg (clockGen_add_nonneg hK D S hr) hs hφ (survTop D)

theorem clockE_mono {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D S : Finset V) {r : ℝ}
    (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s) {φ ψ : Surv D → ℝ} (h : ∀ A, φ A ≤ ψ A) :
    clockE K D S r s φ ≤ clockE K D S r s ψ :=
  semi_apply_mono (clockGen_add_nonneg hK D S hr) hs h (survTop D)

theorem abs_clockE_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D S : Finset V) {r : ℝ}
    (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s) (φ : Surv D → ℝ) :
    |clockE K D S r s φ| ≤ clockE K D S r s (fun A => |φ A|) :=
  abs_semi_apply_le (clockGen_add_nonneg hK D S hr) hs φ (survTop D)

/-- `(E|φ|)² ≤ E[φ²]` for the erasure process. -/
theorem sq_clockE_abs_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D S : Finset V) {r : ℝ}
    (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s) (φ : Surv D → ℝ) :
    clockE K D S r s (fun A => |φ A|) ^ 2 ≤ clockE K D S r s (fun A => φ A ^ 2) :=
  sq_semi_apply_abs_le (clockGen_add_nonneg hK D S hr) (clockGen_const K D S r) hs φ (survTop D)

/-- **Dynkin's formula** for the erasure process and a function of the state
that depends on time. -/
theorem hasDerivAt_clockE (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) {φ : ℝ → Surv D → ℝ}
    {φ' : Surv D → ℝ} {s : ℝ} (hφ : ∀ A, HasDerivAt (fun u => φ u A) (φ' A) s) :
    HasDerivAt (fun u => clockE K D S r u (φ u))
      (clockE K D S r s (fun A => clockGen K D S r (φ s) A + φ' A)) s :=
  hasDerivAt_semi_apply (clockGen K D S r) hφ (survTop D)

/-- The generator on a combination of functions of the state. -/
theorem clockGen_lin (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) {ι : Type*} (T : Finset ι)
    (φ : ι → Surv D → ℝ) (c : ι → ℝ) (c0 : ℝ) (A : Surv D) :
    clockGen K D S r (fun A' => ∑ j ∈ T, φ j A' * c j - c0) A =
      ∑ j ∈ T, clockGen K D S r (φ j) A * c j := by
  have e : (fun A' : Surv D => ∑ j ∈ T, φ j A' * c j - c0) =
      ∑ j ∈ T, c j • φ j - fun _ => c0 := by
    funext A'
    exact (congrArg (fun x => x - c0)
      (Finset.sum_congr rfl fun j _ => mul_comm (φ j A') (c j))).trans
      (congrArg (fun x => x - c0) (Finset.sum_apply A' T fun j => c j • φ j).symm)
  rw [e, map_sub, map_sum, clockGen_const, sub_zero, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ =>
    (congrFun (map_smul (clockGen K D S r) (c j) (φ j)) A).trans (mul_comm _ _)

/-- The carré du champ of the erasure process: the generator on a square. -/
theorem clockGen_sq (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) (φ : Surv D → ℝ) (A : Surv D) :
    clockGen K D S r (fun A' => φ A' ^ 2) A = 2 * φ A * clockGen K D S r φ A +
      r * ∑ l ∈ S ∩ (A : Finset V),
        markMean K (A : Finset V) (fun H => (φ A - φ (survErase A (cluster H l))) ^ 2) l l := by
  have e : ∀ l ∈ S ∩ (A : Finset V),
      markMean K (A : Finset V) (fun H => φ (survErase A (cluster H l)) ^ 2) l l - φ A ^ 2 =
        2 * φ A * (markMean K (A : Finset V) (fun H => φ (survErase A (cluster H l))) l l -
          φ A) +
          markMean K (A : Finset V) (fun H => (φ A - φ (survErase A (cluster H l))) ^ 2) l l := by
    intro l hl
    have e1 : (fun H : Finset (Sym2 V) => (φ A - φ (survErase A (cluster H l))) ^ 2) = fun H =>
        φ A ^ 2 + (-(2 * φ A)) * φ (survErase A (cluster H l)) +
          φ (survErase A (cluster H l)) ^ 2 := by
      funext H
      ring
    rw [e1, markMean_add, markMean_add, markMean_const, markMean_const_mul,
      pair_self K (Finset.mem_inter.mp hl).2]
    ring
  rw [clockGen_apply, clockGen_apply, Finset.sum_congr rfl e, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem sum_inter_pair (K : Sym2 V → ℝ) (S A : Finset V) (i : V) (g : V → ℝ) :
    ∑ l ∈ S ∩ A, pair K A i l * g l = ∑ l ∈ S, pair K A i l * g l := by
  refine Finset.sum_subset Finset.inter_subset_left fun l hl hl' => ?_
  have h : l ∉ A := fun h => hl' (Finset.mem_inter.mpr ⟨hl, h⟩)
  rw [pair_of_notMem K fun h' => h h'.2, zero_mul]

/-- The generator on a pair function: the first part of (jump) summed over
the clocks. -/
theorem clockGen_pair (K : Sym2 V → ℝ) (D S : Finset V) (r : ℝ) (i z : V) (A : Surv D) :
    clockGen K D S r (fun A' => pair K (A' : Finset V) i z) A =
      -(r * ∑ l ∈ S, pair K (A : Finset V) i l * pair K (A : Finset V) l z) := by
  have e : ∀ l ∈ S ∩ (A : Finset V), markMean K (A : Finset V) (fun H =>
      pair K ((survErase A (cluster H l) : Surv D) : Finset V) i z) l l -
        pair K (A : Finset V) i z =
      -(pair K (A : Finset V) i l * pair K (A : Finset V) l z) := by
    intro l hl
    have h := markMean_erase_pair K (Finset.mem_inter.mp hl).2 i z
    change markMean K (A : Finset V) (fun H => pair K ((A : Finset V) \ cluster H l) i z) l l -
      pair K (A : Finset V) i z = -(pair K (A : Finset V) i l * pair K (A : Finset V) l z)
    rw [h]
    ring
  rw [clockGen_apply, Finset.sum_congr rfl e, Finset.sum_neg_distrib, mul_neg,
    sum_inter_pair K S (A : Finset V) i (fun l => pair K (A : Finset V) l z)]

/-! ### Formula (clock) -/

/-- The right side of (clock) on the region `A`, with `c = t / X`:
`G_A(v,z) E_A^{vz,0} exp(−c |C_{vz} ∩ S|)`. -/
def clockFun (K : Sym2 V → ℝ) (S : Finset V) (c : ℝ) (v z : V) (A : Finset V) : ℝ :=
  markMean K A (fun H => shellExp c S (cluster H v)) v z

theorem clockFun_zero (K : Sym2 V → ℝ) (S : Finset V) (v z : V) (A : Finset V) :
    clockFun K S 0 v z A = pair K A v z := by
  have e : (fun H : Finset (Sym2 V) => shellExp 0 S (cluster H v)) = fun _ => 1 := by
    funext H
    unfold shellExp
    rw [zero_mul, neg_zero, Real.exp_zero]
  unfold clockFun
  rw [e, markMean_const, one_mul]

theorem hasDerivAt_shellExp (S C : Finset V) (r t s : ℝ) :
    HasDerivAt (fun u => shellExp ((t - u) * r) S C)
      (r * ((C ∩ S).card : ℝ) * shellExp ((t - s) * r) S C) s := by
  have h1 : HasDerivAt (fun u : ℝ => -((t - u) * r * ((C ∩ S).card : ℝ)))
      (r * ((C ∩ S).card : ℝ)) s :=
    ((((hasDerivAt_id' s).const_sub t).mul_const r).mul_const
      ((C ∩ S).card : ℝ)).fun_neg.congr_deriv (by ring)
  exact h1.exp.congr_deriv (by unfold shellExp; ring)

theorem hasDerivAt_clockFun (K : Sym2 V → ℝ) (S : Finset V) (r t : ℝ) (v z : V) (A : Finset V)
    (s : ℝ) :
    HasDerivAt (fun u => clockFun K S ((t - u) * r) v z A)
      (markMean K A (fun H => r * ((cluster H v ∩ S).card : ℝ) *
        shellExp ((t - s) * r) S (cluster H v)) v z) s := by
  have e : (fun u => clockFun K S ((t - u) * r) v z A) = fun u =>
      ∑ H ∈ (edges A).powerset,
        shellExp ((t - u) * r) S (cluster H v) * markWeight K A v z H := by
    funext u
    exact markMean_eq_sum K A _ v z
  rw [e, markMean_eq_sum]
  exact HasDerivAt.fun_sum fun H _ => (hasDerivAt_shellExp S (cluster H v) r t s).mul_const _

/-- The generator on the right side of (clock): each clock on the component
removes its weight. -/
theorem clockGen_clockFun (K : Sym2 V → ℝ) (D S : Finset V) (r c : ℝ) (v z : V) (A : Surv D) :
    clockGen K D S r (fun A' => clockFun K S c v z (A' : Finset V)) A =
      markMean K (A : Finset V) (fun H => -(r * ((cluster H v ∩ S).card : ℝ)) *
        shellExp c S (cluster H v)) v z := by
  by_cases hv : v ∈ (A : Finset V)
  · have e : ∀ l ∈ S ∩ (A : Finset V),
        markMean K (A : Finset V) (fun H => clockFun K S c v z
          ((survErase A (cluster H l) : Surv D) : Finset V)) l l -
          clockFun K S c v z (A : Finset V) =
        markMean K (A : Finset V) (fun H => -(shellExp c S (cluster H v) *
          (if l ∈ cluster H v then 1 else 0))) v z := by
      intro l hl
      have h : markMean K (A : Finset V) (fun H => markMean K ((A : Finset V) \ cluster H l)
          (fun H' => shellExp c S (cluster H' v)) v z) l l =
          markMean K (A : Finset V) (fun H => shellExp c S (cluster H v) *
            (1 - if l ∈ cluster H v then 1 else 0)) v z :=
        markMean_vacuum K (Finset.mem_inter.mp hl).2 (fun C => shellExp c S C) v z
      change markMean K (A : Finset V) (fun H => markMean K ((A : Finset V) \ cluster H l)
          (fun H' => shellExp c S (cluster H' v)) v z) l l -
          markMean K (A : Finset V) (fun H => shellExp c S (cluster H v)) v z = _
      rw [h, ← markMean_sub]
      exact markMean_congr K (A : Finset V) (fun H _ => by ring) v z
    rw [clockGen_apply, Finset.sum_congr rfl e, ← markMean_sum, ← markMean_const_mul]
    refine markMean_congr K (A : Finset V) (fun H hH => ?_) v z
    have hsub : cluster H v ⊆ (A : Finset V) := cluster_subset hH hv
    have hset : (S ∩ (A : Finset V)).filter (fun l => l ∈ cluster H v) = cluster H v ∩ S := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h2, hsub h1⟩, h1⟩
    have hcard : ∑ l ∈ S ∩ (A : Finset V), (if l ∈ cluster H v then (1 : ℝ) else 0) =
        ((cluster H v ∩ S).card : ℝ) := by
      rw [Finset.sum_boole, hset]
    change r * ∑ l ∈ S ∩ (A : Finset V), -(shellExp c S (cluster H v) *
        (if l ∈ cluster H v then (1 : ℝ) else 0)) =
      -(r * ((cluster H v ∩ S).card : ℝ)) * shellExp c S (cluster H v)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hcard]
    ring
  · have h0 : ∀ B : Finset V, B ⊆ (A : Finset V) → clockFun K S c v z B = 0 := fun B hB =>
      markMean_of_notMem K _ fun h => hv (hB h.1)
    have e : ∀ l ∈ S ∩ (A : Finset V),
        markMean K (A : Finset V) (fun H => clockFun K S c v z
          ((survErase A (cluster H l) : Surv D) : Finset V)) l l -
          clockFun K S c v z (A : Finset V) = 0 := by
      intro l _
      have e1 : (fun H : Finset (Sym2 V) => clockFun K S c v z
          ((survErase A (cluster H l) : Surv D) : Finset V)) = fun _ => 0 := by
        funext H
        exact h0 _ (survErase_subset A _)
      rw [e1, markMean_const, zero_mul, h0 _ (Finset.Subset.refl _), sub_zero]
    rw [clockGen_apply, Finset.sum_congr rfl e, Finset.sum_const_zero, mul_zero,
      markMean_of_notMem K _ fun h => hv h.1]

/-- **Formula (clock)**: the mean of the pair function of the surviving set
at time `t` is `G(v,z) E^{vz,0} exp(−t r |C_{vz} ∩ S|)`. -/
theorem clockE_pair (K : Sym2 V → ℝ) (D S : Finset V) (r t : ℝ) (v z : V) :
    clockE K D S r t (fun A => pair K (A : Finset V) v z) = clockFun K S (t * r) v z D := by
  have hd : ∀ s : ℝ, HasDerivAt
      (fun u => clockE K D S r u (fun A => clockFun K S ((t - u) * r) v z (A : Finset V))) 0 s := by
    intro s
    have h : HasDerivAt
        (fun u => clockE K D S r u (fun A => clockFun K S ((t - u) * r) v z (A : Finset V)))
        (clockE K D S r s (fun A : Surv D => clockGen K D S r
          (fun A' => clockFun K S ((t - s) * r) v z (A' : Finset V)) A +
          markMean K (A : Finset V) (fun H => r * ((cluster H v ∩ S).card : ℝ) *
            shellExp ((t - s) * r) S (cluster H v)) v z)) s :=
      hasDerivAt_clockE K D S r
        (φ := fun u A => clockFun K S ((t - u) * r) v z (A : Finset V))
        (fun A => hasDerivAt_clockFun K S r t v z (A : Finset V) s)
    have e : (fun A : Surv D => clockGen K D S r
        (fun A' => clockFun K S ((t - s) * r) v z (A' : Finset V)) A +
        markMean K (A : Finset V) (fun H => r * ((cluster H v ∩ S).card : ℝ) *
          shellExp ((t - s) * r) S (cluster H v)) v z) = fun _ => 0 := by
      funext A
      rw [clockGen_clockFun, ← markMean_add]
      have e0 : (fun H : Finset (Sym2 V) => -(r * ((cluster H v ∩ S).card : ℝ)) *
          shellExp ((t - s) * r) S (cluster H v) + r * ((cluster H v ∩ S).card : ℝ) *
          shellExp ((t - s) * r) S (cluster H v)) = fun _ => 0 := by
        funext H
        ring
      rw [e0, markMean_const, zero_mul]
    rw [e, clockE_const] at h
    exact h
  have hc : clockE K D S r t (fun A : Surv D => clockFun K S ((t - t) * r) v z (A : Finset V)) =
      clockE K D S r 0 (fun A : Surv D => clockFun K S ((t - 0) * r) v z (A : Finset V)) :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have e1 : (fun A : Surv D => clockFun K S ((t - t) * r) v z (A : Finset V)) =
      fun A : Surv D => pair K (A : Finset V) v z := by
    funext A
    rw [sub_self, zero_mul, clockFun_zero]
  rw [e1, clockE_zero, sub_zero] at hc
  exact hc

/-! ### Rows of the penalized matrix -/

/-- `W_t = f − c E P_t f` at a site of the box. -/
theorem residual_eq (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) {a : V}
    (ha : a ∈ U) :
    residual K Λ U S c f a = f a - c * (if a ∈ S then penRow K Λ U S c f a else 0) := by
  rw [residual_of_mem K Λ U S c f ha, penRow_of_mem K Λ U S c f ha]
  change f a - c * ((diagonal (shellVec U S) *ᵥ (penMat K Λ U S c *ᵥ fun b : U => f b))
      ⟨a, ha⟩) =
    f a - c * (if a ∈ S then (penMat K Λ U S c *ᵥ fun b : U => f b) ⟨a, ha⟩ else 0)
  rw [Matrix.mulVec_diagonal]
  by_cases h : a ∈ S
  · have e : shellVec U S ⟨a, ha⟩ = 1 := ite_eq_left h
    rw [e, one_mul, ite_eq_left h]
  · have e : shellVec U S ⟨a, ha⟩ = 0 := ite_eq_right h
    rw [e, zero_mul, ite_eq_right h]

/-- The rows of `P_t f` through the entries of `P_t`. -/
theorem penRow_eq_sum (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) (f : V → ℝ) {v : V}
    (hv : v ∈ U) : penRow K Λ U S c f v = ∑ w ∈ U, penEntry K Λ U S c v w * f w := by
  rw [penRow_of_mem K Λ U S c f hv,
    ← Finset.sum_coe_sort U (fun w => penEntry K Λ U S c v w * f w)]
  change ∑ w : U, penMat K Λ U S c ⟨v, hv⟩ w * f w = ∑ w : U, penEntry K Λ U S c v w * f w
  exact Finset.sum_congr rfl fun w _ => by rw [penEntry_of_mem K Λ U S c hv w.2]

theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  rwa [abs_neg, ← sub_eq_add_neg] at h

/-- A bound on a row of `P_t f` from a bound on the entries of `P_t`. -/
theorem abs_penRow_le (K : Sym2 V → ℝ) (Λ U S : Finset V) (c : ℝ) {f : V → ℝ}
    (hf : ∀ a ∈ U, |f a| ≤ 1) {R : V → ℝ} {κ ρ : ℝ} {z : V} (hz : z ∈ U)
    (hent : ∀ w ∈ U, |penEntry K Λ U S c z w| ≤ R w + κ) (hrow : ∑ w ∈ U, R w ≤ ρ) :
    |penRow K Λ U S c f z| ≤ ρ + κ * (U.card : ℝ) := by
  rw [penRow_eq_sum K Λ U S c f hz]
  have h : ∀ w ∈ U, |penEntry K Λ U S c z w * f w| ≤ R w + κ := fun w hw => by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf w hw) (abs_nonneg _)).trans
      ((mul_one _).le.trans (hent w hw))
  have h2 := (Finset.abs_sum_le_sum_abs (fun w => penEntry K Λ U S c z w * f w) U).trans
    (Finset.sum_le_sum h)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h2
  linarith

/-- A bound on the residual from a bound on the rows of `P_t f` on the
shell. -/
theorem abs_residual_le (K : Sym2 V → ℝ) (Λ U S : Finset V) {c : ℝ} (hc : 0 ≤ c) {f : V → ℝ}
    (hf : ∀ a ∈ U, |f a| ≤ 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z ∈ S, |penRow K Λ U S c f z| ≤ p) {a : V} (ha : a ∈ U) :
    |residual K Λ U S c f a| ≤ 1 + c * p := by
  rw [residual_eq K Λ U S c f ha]
  have h1 : |if a ∈ S then penRow K Λ U S c f a else 0| ≤ p := by
    split_ifs with h
    · exact hp a h
    · rw [abs_zero]
      exact hp0
  refine (abs_sub_le_add _ _).trans (add_le_add (hf a ha) ?_)
  rw [abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left h1 hc

/-! ### The error of the backward equation -/

/-- The test of the backward equation at time `s`:
`b_s = f − (t − s) r E P_t f`. -/
def clockTest (K : Sym2 V → ℝ) (D U S : Finset V) (r t : ℝ) (f : V → ℝ) (s : ℝ) (z : V) : ℝ :=
  f z - (t - s) * r * (if z ∈ S then penRow K D U S (t * r) f z else 0)

/-- The error at the coordinate `i` on the surviving set `A`:
`(B_s b_s)_i − (P_t f)_i` with `B_s` the pair function of `A`. It is `X`
times the `e_s(i)` of the manuscript. -/
def clockErr (K : Sym2 V → ℝ) (D U S : Finset V) (r t : ℝ) (f : V → ℝ) (s : ℝ) (A : Finset V)
    (i : V) : ℝ :=
  ∑ z ∈ U, pair K A i z * clockTest K D U S r t f s z - penRow K D U S (t * r) f i

theorem hasDerivAt_clockTest (K : Sym2 V → ℝ) (D U S : Finset V) (r t : ℝ) (f : V → ℝ) (z : V)
    (s : ℝ) :
    HasDerivAt (fun u => clockTest K D U S r t f u z)
      (r * (if z ∈ S then penRow K D U S (t * r) f z else 0)) s :=
  (((((hasDerivAt_id' s).const_sub t).mul_const r).mul_const
    (if z ∈ S then penRow K D U S (t * r) f z else 0)).const_sub (f z)).congr_deriv (by ring)

theorem abs_clockTest_le (K : Sym2 V → ℝ) (D U S : Finset V) {r t : ℝ} (hr : 0 ≤ r)
    {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z ∈ S, |penRow K D U S (t * r) f z| ≤ p) {s : ℝ} (hs : s ∈ Set.Icc 0 t) {z : V}
    (hz : z ∈ U) : |clockTest K D U S r t f s z| ≤ 1 + t * r * p := by
  have h1 : |if z ∈ S then penRow K D U S (t * r) f z else 0| ≤ p := by
    split_ifs with h
    · exact hp z h
    · rw [abs_zero]
      exact hp0
  have h2 : 0 ≤ (t - s) * r := mul_nonneg (sub_nonneg.mpr hs.2) hr
  have h3 : (t - s) * r * p ≤ t * r * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_self t hs.1) hr) hp0
  unfold clockTest
  refine (abs_sub_le_add _ _).trans ((add_le_add (hf z hz) ?_).trans (add_le_add_right h3 1))
  rw [abs_mul, abs_of_nonneg h2]
  exact mul_le_mul_of_nonneg_left h1 h2

theorem sum_ite_shell {U S : Finset V} (hSU : S ⊆ U) (g : V → ℝ) :
    ∑ z ∈ U, (if z ∈ S then g z else 0) = ∑ l ∈ S, g l := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSU]

theorem hasDerivAt_clockErr (K : Sym2 V → ℝ) (D : Finset V) {U S : Finset V} (hSU : S ⊆ U)
    (r t : ℝ) (f : V → ℝ) (A : Finset V) (i : V) (s : ℝ) :
    HasDerivAt (fun u => clockErr K D U S r t f u A i)
      (r * ∑ l ∈ S, pair K A i l * penRow K D U S (t * r) f l) s := by
  have h := (HasDerivAt.fun_sum fun z (_ : z ∈ U) =>
    (hasDerivAt_clockTest K D U S r t f z s).const_mul (pair K A i z)).sub_const
      (penRow K D U S (t * r) f i)
  refine h.congr_deriv ?_
  rw [← sum_ite_shell hSU (fun l => pair K A i l * penRow K D U S (t * r) f l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

/-- At time zero and on the full region the error vanishes on the box: this
is the equation `P_t = G − c G E P_t`. -/
theorem clockErr_zero (K : Sym2 V → ℝ) (D U S : Finset V) {r t : ℝ} (hc : 0 ≤ t * r)
    (f : V → ℝ) {i : V} (hi : i ∈ U) : clockErr K D U S r t f 0 D i = 0 := by
  have e : ∀ z ∈ U, pair K D i z * clockTest K D U S r t f 0 z =
      pair K D i z * residual K D U S (t * r) f z := fun z hz => by
    rw [residual_eq K D U S (t * r) f hz]
    unfold clockTest
    rw [sub_zero t]
  unfold clockErr
  rw [Finset.sum_congr rfl e, sum_pair_mul_residual K D U S hc f hi, sub_self]

/-- **The drift of the error.** The generator and the derivative in time
together: `−r ∑_{l ∈ S} G_A(i,l) e_s(l)`. -/
theorem clockGen_clockErr (K : Sym2 V → ℝ) (D U S : Finset V) (r t : ℝ) (f : V → ℝ) (s : ℝ)
    (i : V) (A : Surv D) :
    clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) i) A +
        r * ∑ l ∈ S, pair K (A : Finset V) i l * penRow K D U S (t * r) f l =
      -(r * ∑ l ∈ S, pair K (A : Finset V) i l * clockErr K D U S r t f s (A : Finset V) l) := by
  have h : clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) i) A =
      ∑ z ∈ U, clockGen K D S r (fun A' : Surv D => pair K (A' : Finset V) i z) A *
        clockTest K D U S r t f s z :=
    clockGen_lin K D S r U (fun z (A' : Surv D) => pair K (A' : Finset V) i z)
      (fun z => clockTest K D U S r t f s z) (penRow K D U S (t * r) f i) A
  have hL : ∀ z ∈ U, clockGen K D S r (fun A' : Surv D => pair K (A' : Finset V) i z) A *
      clockTest K D U S r t f s z =
      -(r * ∑ l ∈ S, pair K (A : Finset V) i l * pair K (A : Finset V) l z *
        clockTest K D U S r t f s z) := by
    intro z _
    rw [clockGen_pair, neg_mul, mul_assoc, Finset.sum_mul]
  have hR : ∀ l ∈ S, pair K (A : Finset V) i l * clockErr K D U S r t f s (A : Finset V) l =
      ∑ z ∈ U, pair K (A : Finset V) i l * pair K (A : Finset V) l z *
        clockTest K D U S r t f s z -
        pair K (A : Finset V) i l * penRow K D U S (t * r) f l := by
    intro l _
    unfold clockErr
    rw [mul_sub, Finset.mul_sum]
    exact congrArg (fun x => x - pair K (A : Finset V) i l * penRow K D U S (t * r) f l)
      (Finset.sum_congr rfl fun z _ => (mul_assoc _ _ _).symm)
  rw [h, Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm]
  ring

/-- The square of a jump of the error is at most the square of the lost row,
times the square of a bound on the test. -/
theorem clockErr_jump_sq_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D U S : Finset V) (r t : ℝ)
    (f : V → ℝ) (s : ℝ) {β : ℝ} (hb : ∀ z ∈ U, |clockTest K D U S r t f s z| ≤ β)
    (A : Finset V) (i l : V) (H : Finset (Sym2 V)) :
    (clockErr K D U S r t f s A i - clockErr K D U S r t f s (A \ cluster H l) i) ^ 2 ≤
      β ^ 2 * (∑ z ∈ U, loss K A l i z H) ^ 2 := by
  have e : clockErr K D U S r t f s A i - clockErr K D U S r t f s (A \ cluster H l) i =
      ∑ z ∈ U, loss K A l i z H * clockTest K D U S r t f s z := by
    unfold clockErr loss
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h0 : ∀ z, 0 ≤ loss K A l i z H := fun z =>
    sub_nonneg.mpr (pair_outside_le hK A _ i z)
  have h1 : |∑ z ∈ U, loss K A l i z H * clockTest K D U S r t f s z| ≤
      β * ∑ z ∈ U, loss K A l i z H := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
    rw [abs_mul, abs_of_nonneg (h0 z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb z hz) (h0 z)
  rw [e, ← mul_pow]
  exact sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)

/-- **The rate of squared jumps** at one clock: by (jump) it is at most
`β² G(i,l) J(i,l,Y,Y)`. -/
theorem markMean_clockErr_jump_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D U S : Finset V)
    (r t : ℝ) (f : V → ℝ) (s : ℝ) {β : ℝ} (hb : ∀ z ∈ U, |clockTest K D U S r t f s z| ≤ β)
    {A : Finset V} (i : V) {l : V} (hl : l ∈ A) :
    markMean K A (fun H => (clockErr K D U S r t f s A i -
        clockErr K D U S r t f s (A \ cluster H l) i) ^ 2) l l ≤
      β ^ 2 * (pair K A i l * ∑ a ∈ U, ∑ b ∈ U, J4 K A a b i l) := by
  refine (markMean_mono hK A
    (fun H => clockErr_jump_sq_le hK D U S r t f s hb A i l H) l l).trans ?_
  rw [markMean_const_mul]
  exact mul_le_mul_of_nonneg_left (markMean_lossRow_sq_le hK U i hl) (sq_nonneg β)

/-- The second moment of the error at the coordinate `i` at time `s`. -/
def clockVar (K : Sym2 V → ℝ) (D U S : Finset V) (r t : ℝ) (f : V → ℝ) (s : ℝ) (i : V) : ℝ :=
  clockE K D S r s (fun A => clockErr K D U S r t f s (A : Finset V) i ^ 2)

/-- The drift of the squared error at the coordinate `i`: twice the error
times its drift, plus the rate of squared jumps. -/
def clockDrift (K : Sym2 V → ℝ) (D U S : Finset V) (r t : ℝ) (f : V → ℝ) (s : ℝ) (i : V)
    (A : Surv D) : ℝ :=
  2 * clockErr K D U S r t f s (A : Finset V) i *
      (-(r * ∑ l ∈ S, pair K (A : Finset V) i l * clockErr K D U S r t f s (A : Finset V) l)) +
    r * ∑ l ∈ S ∩ (A : Finset V), markMean K (A : Finset V) (fun H =>
      (clockErr K D U S r t f s (A : Finset V) i -
        clockErr K D U S r t f s ((A : Finset V) \ cluster H l) i) ^ 2) l l

theorem clockVar_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D U S : Finset V) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) (f : V → ℝ) {s : ℝ} (hs : 0 ≤ s) (i : V) :
    0 ≤ clockVar K D U S r t f s i :=
  clockE_nonneg hK D S hr hs fun _ => sq_nonneg _

theorem hasDerivAt_sq_real {c : ℝ → ℝ} {c' s : ℝ} (h : HasDerivAt c c' s) :
    HasDerivAt (fun u => c u ^ 2) (2 * c s * c') s := by
  have e : (fun u => c u ^ 2) = fun u => c u * c u := funext fun u => sq (c u)
  rw [e]
  exact (h.fun_mul h).congr_deriv (by ring)

/-- The derivative of the second moment of the error: Dynkin's formula with
the carré du champ. -/
theorem hasDerivAt_clockVar (K : Sym2 V → ℝ) (D : Finset V) {U S : Finset V} (hSU : S ⊆ U)
    (r t : ℝ) (f : V → ℝ) (i : V) (s : ℝ) :
    HasDerivAt (fun u => clockVar K D U S r t f u i)
      (clockE K D S r s (clockDrift K D U S r t f s i)) s := by
  have h : HasDerivAt
      (fun u => clockE K D S r u (fun A => clockErr K D U S r t f u (A : Finset V) i ^ 2))
      (clockE K D S r s (fun A : Surv D =>
        clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) i ^ 2) A +
          2 * clockErr K D U S r t f s (A : Finset V) i *
            (r * ∑ l ∈ S, pair K (A : Finset V) i l * penRow K D U S (t * r) f l))) s :=
    hasDerivAt_clockE K D S r
      (φ := fun u (A : Surv D) => clockErr K D U S r t f u (A : Finset V) i ^ 2)
      (fun A => hasDerivAt_sq_real (hasDerivAt_clockErr K D hSU r t f (A : Finset V) i s))
  have e : (fun A : Surv D =>
      clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) i ^ 2) A +
        2 * clockErr K D U S r t f s (A : Finset V) i *
          (r * ∑ l ∈ S, pair K (A : Finset V) i l * penRow K D U S (t * r) f l)) =
      clockDrift K D U S r t f s i := by
    funext A
    have h1 : clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) i ^ 2) A =
        2 * clockErr K D U S r t f s (A : Finset V) i *
          clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) i) A +
        r * ∑ l ∈ S ∩ (A : Finset V), markMean K (A : Finset V) (fun H =>
          (clockErr K D U S r t f s (A : Finset V) i -
            clockErr K D U S r t f s ((A : Finset V) \ cluster H l) i) ^ 2) l l :=
      clockGen_sq K D S r (fun A' : Surv D => clockErr K D U S r t f s (A' : Finset V) i) A
    have h2 := clockGen_clockErr K D U S r t f s i A
    unfold clockDrift
    linear_combination h1 + 2 * clockErr K D U S r t f s (A : Finset V) i * h2
  rw [e] at h
  exact h

theorem abs_two_mul_sum_le {ι : Type*} (T : Finset ι) {r : ℝ} (hr : 0 ≤ r) (x : ℝ)
    {g g' : ι → ℝ} (y : ι → ℝ) (hg : ∀ l ∈ T, 0 ≤ g l) (hgg' : ∀ l ∈ T, g l ≤ g' l) :
    |2 * x * (-(r * ∑ l ∈ T, g l * y l))| ≤ ∑ l ∈ T, r * g' l * (x ^ 2 + y l ^ 2) := by
  have e : 2 * x * (-(r * ∑ l ∈ T, g l * y l)) = ∑ l ∈ T, r * g l * (-(2 * x * y l)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have h1 : |-(2 * x * y l)| ≤ x ^ 2 + y l ^ 2 := by
    rw [abs_neg, abs_le]
    constructor <;> nlinarith [sq_nonneg (x - y l), sq_nonneg (x + y l)]
  have h2 : 0 ≤ r * g l := mul_nonneg hr (hg l hl)
  rw [abs_mul, abs_of_nonneg h2]
  exact (mul_le_mul_of_nonneg_left h1 h2).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hgg' l hl) hr) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The drift of the squared error, pointwise in the state: the cross term
by `2|ab| ≤ a² + b²`, the jumps by (jump) and monotonicity in the region. -/
theorem abs_clockDrift_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D : Finset V) {U S : Finset V}
    {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (f : V → ℝ) (s : ℝ) {β : ℝ}
    (hb : ∀ z ∈ U, |clockTest K D U S r t f s z| ≤ β) {i : V} {Ξ : ℝ}
    (hΞ : ∑ l ∈ S, pair K D i l * ∑ a ∈ U, ∑ b ∈ U, J4 K D a b i l ≤ Ξ) (A : Surv D) :
    |clockDrift K D U S r t f s i A| ≤
      ∑ l ∈ S, r * pair K D i l * (clockErr K D U S r t f s (A : Finset V) i ^ 2 +
        clockErr K D U S r t f s (A : Finset V) l ^ 2) + r * β ^ 2 * Ξ := by
  have hT1 := abs_two_mul_sum_le S hr (clockErr K D U S r t f s (A : Finset V) i)
    (g := fun l => pair K (A : Finset V) i l) (g' := fun l => pair K D i l)
    (fun l => clockErr K D U S r t f s (A : Finset V) l)
    (fun l _ => pair_nonneg hK _ i l) (fun l _ => pair_mono_region hK (surv_subset A) i l)
  have hT2a : 0 ≤ r * ∑ l ∈ S ∩ (A : Finset V), markMean K (A : Finset V) (fun H =>
      (clockErr K D U S r t f s (A : Finset V) i -
        clockErr K D U S r t f s ((A : Finset V) \ cluster H l) i) ^ 2) l l :=
    mul_nonneg hr (Finset.sum_nonneg fun l _ =>
      markMean_nonneg hK _ (fun H => sq_nonneg _) l l)
  have h1 : ∀ l ∈ S ∩ (A : Finset V), markMean K (A : Finset V) (fun H =>
      (clockErr K D U S r t f s (A : Finset V) i -
        clockErr K D U S r t f s ((A : Finset V) \ cluster H l) i) ^ 2) l l ≤
      β ^ 2 * (pair K D i l * ∑ a ∈ U, ∑ b ∈ U, J4 K D a b i l) := by
    intro l hl
    refine (markMean_clockErr_jump_le hK D U S r t f s hb i (Finset.mem_inter.mp hl).2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    exact mul_le_mul (pair_mono_region hK (surv_subset A) i l)
      (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        J4_mono_region hK (surv_subset A) a b i l)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => J4_nonneg hK _ a b i l)
      (pair_nonneg hK D i l)
  have h2 : ∑ l ∈ S ∩ (A : Finset V),
      β ^ 2 * (pair K D i l * ∑ a ∈ U, ∑ b ∈ U, J4 K D a b i l) ≤ β ^ 2 * Ξ := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg β)
    refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      fun l _ _ => ?_).trans hΞ
    exact mul_nonneg (pair_nonneg hK D i l)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => J4_nonneg hK _ a b i l)
  have hT2b := (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h1).trans h2) hr).trans
    (mul_assoc r (β ^ 2) Ξ).symm.le
  unfold clockDrift
  exact (abs_add_le _ _).trans (add_le_add hT1 ((abs_of_nonneg hT2a).le.trans hT2b))

/-- The derivative of the second moment at one coordinate in terms of a
bound on the second moments at all coordinates. -/
theorem abs_clockE_clockDrift_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D : Finset V)
    {U S : Finset V} (hSU : S ⊆ U) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (f : V → ℝ) {s : ℝ}
    (hs : 0 ≤ s) {β : ℝ} (hb : ∀ z ∈ U, |clockTest K D U S r t f s z| ≤ β) {i : V} {M : ℝ}
    (hM : ∑ l ∈ S, pair K D i l ≤ M) {Ξ : ℝ}
    (hΞ : ∑ l ∈ S, pair K D i l * ∑ a ∈ U, ∑ b ∈ U, J4 K D a b i l ≤ Ξ) {N : ℝ}
    (hN : ∀ l ∈ U, clockVar K D U S r t f s l ≤ N) (hi : i ∈ U) :
    |clockE K D S r s (clockDrift K D U S r t f s i)| ≤ 2 * r * M * N + r * β ^ 2 * Ξ := by
  have hN0 : 0 ≤ N := (clockVar_nonneg hK D U S hr t f hs i).trans (hN i hi)
  have h1 := abs_clockE_le hK D S hr hs (clockDrift K D U S r t f s i)
  have h2 := clockE_mono hK D S hr hs (fun A => abs_clockDrift_le hK D hr t f s hb hΞ A)
  have h3 : clockE K D S r s (fun A : Surv D =>
      ∑ l ∈ S, r * pair K D i l * (clockErr K D U S r t f s (A : Finset V) i ^ 2 +
        clockErr K D U S r t f s (A : Finset V) l ^ 2) + r * β ^ 2 * Ξ) =
      ∑ l ∈ S, r * pair K D i l * clockE K D S r s (fun A : Surv D =>
        clockErr K D U S r t f s (A : Finset V) i ^ 2 +
          clockErr K D U S r t f s (A : Finset V) l ^ 2) + r * β ^ 2 * Ξ :=
    clockE_lin K D S r s S (fun l => r * pair K D i l)
      (fun l (A : Surv D) => clockErr K D U S r t f s (A : Finset V) i ^ 2 +
        clockErr K D U S r t f s (A : Finset V) l ^ 2) (r * β ^ 2 * Ξ)
  have h4 : ∀ l ∈ S, r * pair K D i l * clockE K D S r s (fun A : Surv D =>
      clockErr K D U S r t f s (A : Finset V) i ^ 2 +
        clockErr K D U S r t f s (A : Finset V) l ^ 2) ≤ r * pair K D i l * (2 * N) := by
    intro l hl
    have e : clockE K D S r s (fun A : Surv D =>
        clockErr K D U S r t f s (A : Finset V) i ^ 2 +
          clockErr K D U S r t f s (A : Finset V) l ^ 2) =
        clockVar K D U S r t f s i + clockVar K D U S r t f s l :=
      clockE_add K D S r s _ _
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr (pair_nonneg hK D i l))
    linarith [hN i hi, hN l (hSU hl)]
  have h5 : ∑ l ∈ S, r * pair K D i l * (2 * N) = 2 * r * N * ∑ l ∈ S, pair K D i l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h6 : 2 * r * N * ∑ l ∈ S, pair K D i l ≤ 2 * r * N * M :=
    mul_le_mul_of_nonneg_left hM (mul_nonneg (mul_nonneg zero_le_two hr) hN0)
  have h7 := (Finset.sum_le_sum h4).trans h5.le
  have h8 := h2.trans h3.le
  linarith

/-- Grönwall's bound from zero initial data in a closed form. -/
theorem gronwallBound_zero_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (x : ℝ) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with h
  · rw [h, zero_mul, Real.exp_zero]
    linarith
  · have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h2 := Real.add_one_le_exp (-(K * x))
      have h3 : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h4 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (K * x)).le
      nlinarith [h4, h3]
    have h4 : ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hε hK)
    have h5 : ε / K * (K * x * Real.exp (K * x)) = ε * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_eq_iff h]
      ring
    linarith

/-- **The second moments of the error.** Grönwall's inequality for the
second moments at all coordinates of the box together; the maximum over the
coordinates is taken after each second moment. -/
theorem clockVar_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D : Finset V) {U S : Finset V}
    (hSU : S ⊆ U) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (f : V → ℝ) {β : ℝ}
    (hb : ∀ s ∈ Set.Icc 0 t, ∀ z ∈ U, |clockTest K D U S r t f s z| ≤ β) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ U, ∑ l ∈ S, pair K D i l ≤ M) {Ξ : ℝ} (hΞ0 : 0 ≤ Ξ)
    (hΞ : ∀ i ∈ U, ∑ l ∈ S, pair K D i l * ∑ a ∈ U, ∑ b ∈ U, J4 K D a b i l ≤ Ξ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 t) {i : V} (hi : i ∈ U) :
    clockVar K D U S r t f s i ≤ r * β ^ 2 * Ξ * s * Real.exp (2 * r * M * s) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → (U → ℝ),
      Ψ = fun (u : ℝ) (j : U) => clockVar K D U S r t f u j := ⟨_, rfl⟩
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ' : ℝ → (U → ℝ),
      Ψ' = fun (u : ℝ) (j : U) => clockE K D S r u (clockDrift K D U S r t f u j) := ⟨_, rfl⟩
  have hΨa : ∀ (u : ℝ) (j : U), Ψ u j = clockVar K D U S r t f u j := fun u j => by rw [hΨ]
  have hΨ'a : ∀ (u : ℝ) (j : U), Ψ' u j = clockE K D S r u (clockDrift K D U S r t f u j) :=
    fun u j => by rw [hΨ']
  have hder : ∀ u, HasDerivAt Ψ (Ψ' u) u := fun u => by
    rw [hΨ, hΨ']
    exact hasDerivAt_pi.mpr fun j => hasDerivAt_clockVar K D hSU r t f j u
  have hΨ0 : Ψ 0 = 0 := by
    funext j
    have h : clockVar K D U S r t f 0 j = 0 := by
      unfold clockVar
      rw [clockE_zero]
      change clockErr K D U S r t f 0 D j ^ 2 = 0
      rw [clockErr_zero K D U S (mul_nonneg ht hr) f j.2, zero_pow two_ne_zero]
    exact (hΨa 0 j).trans h
  have hcont : ContinuousOn Ψ (Set.Icc 0 t) := fun u _ =>
    (hder u).continuousAt.continuousWithinAt
  have hder' : ∀ u ∈ Set.Ico 0 t, HasDerivWithinAt Ψ (Ψ' u) (Set.Ici u) u := fun u _ =>
    (hder u).hasDerivWithinAt
  have h0 : ‖Ψ 0‖ ≤ 0 := by rw [hΨ0, norm_zero]
  have hbound : ∀ u ∈ Set.Ico 0 t, ‖Ψ' u‖ ≤ 2 * r * M * ‖Ψ u‖ + r * β ^ 2 * Ξ := by
    intro u hu
    have hC : 0 ≤ 2 * r * M * ‖Ψ u‖ + r * β ^ 2 * Ξ :=
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr) hM0) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hr (sq_nonneg β)) hΞ0)
    refine (pi_norm_le_iff_of_nonneg hC).mpr fun j => ?_
    rw [hΨ'a, Real.norm_eq_abs]
    refine abs_clockE_clockDrift_le hK D hSU hr t f hu.1 (hb u ⟨hu.1, hu.2.le⟩) (hM j j.2)
      (hΞ j j.2) (fun l hl => ?_) j.2
    have h1 := norm_le_pi_norm (Ψ u) ⟨l, hl⟩
    rw [hΨa, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder' h0 hbound s hs
  have h1 := norm_le_pi_norm (Ψ s) ⟨i, hi⟩
  rw [hΨa, Real.norm_eq_abs] at h1
  have h2 := gronwallBound_zero_le (mul_nonneg (mul_nonneg zero_le_two hr) hM0)
    (mul_nonneg (mul_nonneg hr (sq_nonneg β)) hΞ0) (s - 0)
  rw [sub_zero] at hG h2
  exact (le_abs_self _).trans (h1.trans (hG.trans h2))

/-- The derivative of the mean of the error. -/
theorem hasDerivAt_clockMean (K : Sym2 V → ℝ) (D : Finset V) {U S : Finset V} (hSU : S ⊆ U)
    (r t : ℝ) (f : V → ℝ) (v : V) (s : ℝ) :
    HasDerivAt (fun u => clockE K D S r u (fun A => clockErr K D U S r t f u (A : Finset V) v))
      (clockE K D S r s (fun A => -(r * ∑ l ∈ S, pair K (A : Finset V) v l *
        clockErr K D U S r t f s (A : Finset V) l))) s := by
  have h : HasDerivAt
      (fun u => clockE K D S r u (fun A => clockErr K D U S r t f u (A : Finset V) v))
      (clockE K D S r s (fun A : Surv D =>
        clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) v) A +
          r * ∑ l ∈ S, pair K (A : Finset V) v l * penRow K D U S (t * r) f l)) s :=
    hasDerivAt_clockE K D S r
      (φ := fun u (A : Surv D) => clockErr K D U S r t f u (A : Finset V) v)
      (fun A => hasDerivAt_clockErr K D hSU r t f (A : Finset V) v s)
  have e : (fun A : Surv D =>
      clockGen K D S r (fun A' => clockErr K D U S r t f s (A' : Finset V) v) A +
        r * ∑ l ∈ S, pair K (A : Finset V) v l * penRow K D U S (t * r) f l) =
      fun A : Surv D => -(r * ∑ l ∈ S, pair K (A : Finset V) v l *
        clockErr K D U S r t f s (A : Finset V) l) :=
    funext fun A => clockGen_clockErr K D U S r t f s v A
  rw [e] at h
  exact h

/-- The derivative of the mean of the error at `v`, with the row of `v` over
the shell kept as a factor. -/
theorem abs_clockE_drift_mean_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D : Finset V)
    {U S : Finset V} {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (f : V → ℝ) {s : ℝ} (hs : 0 ≤ s) (v : V)
    {N : ℝ} (hN : ∀ l ∈ S, clockVar K D U S r t f s l ≤ N) :
    |clockE K D S r s (fun A => -(r * ∑ l ∈ S, pair K (A : Finset V) v l *
        clockErr K D U S r t f s (A : Finset V) l))| ≤
      r * Real.sqrt N * ∑ l ∈ S, pair K D v l := by
  have h1 := abs_clockE_le hK D S hr hs (fun A : Surv D =>
    -(r * ∑ l ∈ S, pair K (A : Finset V) v l * clockErr K D U S r t f s (A : Finset V) l))
  have h2 : ∀ A : Surv D, |-(r * ∑ l ∈ S, pair K (A : Finset V) v l *
      clockErr K D U S r t f s (A : Finset V) l)| ≤
      ∑ l ∈ S, r * pair K D v l * |clockErr K D U S r t f s (A : Finset V) l| := by
    intro A
    rw [abs_neg, abs_mul, abs_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hr).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [abs_mul, abs_of_nonneg (pair_nonneg hK _ v l), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pair_mono_region hK (surv_subset A) v l) (abs_nonneg _)) hr
  have h3 := clockE_mono hK D S hr hs h2
  have h4 : clockE K D S r s (fun A : Surv D =>
      ∑ l ∈ S, r * pair K D v l * |clockErr K D U S r t f s (A : Finset V) l|) =
      ∑ l ∈ S, r * pair K D v l * clockE K D S r s (fun A : Surv D =>
        |clockErr K D U S r t f s (A : Finset V) l|) :=
    clockE_sum_mul K D S r s S (fun l => r * pair K D v l)
      (fun l (A : Surv D) => |clockErr K D U S r t f s (A : Finset V) l|)
  have h5 : ∀ l ∈ S, r * pair K D v l * clockE K D S r s (fun A : Surv D =>
      |clockErr K D U S r t f s (A : Finset V) l|) ≤ r * pair K D v l * Real.sqrt N := by
    intro l hl
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hr (pair_nonneg hK D v l))
    have h6 : clockE K D S r s (fun A : Surv D =>
        |clockErr K D U S r t f s (A : Finset V) l|) ^ 2 ≤ clockVar K D U S r t f s l :=
      sq_clockE_abs_le hK D S hr hs
        (fun A : Surv D => clockErr K D U S r t f s (A : Finset V) l)
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h6.trans (hN l hl)))
  have h7 : ∑ l ∈ S, r * pair K D v l * Real.sqrt N =
      r * Real.sqrt N * ∑ l ∈ S, pair K D v l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  exact h1.trans (h3.trans (h4.le.trans ((Finset.sum_le_sum h5).trans h7.le)))

/-- **Lemma 9.1, (relative) joined with (clock), on a finite region.** The
mean of the row `(B_t f)_v` over the erasures, in the form given by (clock),
differs from `(P_t f)_v` by at most a constant times the row of `v` over the
shell. With `r = 1/X`, `M = C X` and `Ξ = X³ ξ` the constant is
`C_t √ξ`. -/
theorem abs_clockRow_sub_penRow_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (D : Finset V)
    {U S : Finset V} (hSU : S ⊆ U) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {f : V → ℝ}
    (hf : ∀ a ∈ U, |f a| ≤ 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z ∈ S, |penRow K D U S (t * r) f z| ≤ p) {M : ℝ}
    (hM : ∀ i ∈ U, ∑ l ∈ S, pair K D i l ≤ M) {Ξ : ℝ}
    (hΞ : ∀ i ∈ U, ∑ l ∈ S, pair K D i l * ∑ a ∈ U, ∑ b ∈ U, J4 K D a b i l ≤ Ξ) {v : V}
    (hv : v ∈ U) :
    |clockRow K D U S (t * r) f v - penRow K D U S (t * r) f v| ≤
      t * r * Real.sqrt (r * (1 + t * r * p) ^ 2 * Ξ * t * Real.exp (2 * r * M * t)) *
        ∑ l ∈ S, pair K D v l := by
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun l _ => pair_nonneg hK D v l).trans (hM v hv)
  have hΞ0 : 0 ≤ Ξ := (Finset.sum_nonneg fun l _ => mul_nonneg (pair_nonneg hK D v l)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => J4_nonneg hK D a b v l)).trans
    (hΞ v hv)
  have hb : ∀ s ∈ Set.Icc 0 t, ∀ z ∈ U, |clockTest K D U S r t f s z| ≤ 1 + t * r * p :=
    fun s hs z hz => abs_clockTest_le K D U S hr hf hp0 hp hs hz
  -- the second moments on `[0, t]`
  have hvar : ∀ s ∈ Set.Icc 0 t, ∀ l ∈ S, clockVar K D U S r t f s l ≤
      r * (1 + t * r * p) ^ 2 * Ξ * t * Real.exp (2 * r * M * t) := by
    intro s hs l hl
    have h1 := clockVar_le hK D hSU hr ht f hb hM0 hM hΞ0 hΞ hs (hSU hl)
    have hc : 0 ≤ r * (1 + t * r * p) ^ 2 * Ξ := mul_nonneg (mul_nonneg hr (sq_nonneg _)) hΞ0
    have he : Real.exp (2 * r * M * s) ≤ Real.exp (2 * r * M * t) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (mul_nonneg zero_le_two hr) hM0))
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 hc)
      (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left he (mul_nonneg hc ht)))
  -- the mean
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ, μ = fun u =>
      clockE K D S r u (fun A => clockErr K D U S r t f u (A : Finset V) v) := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : ℝ → ℝ, μ' = fun u =>
      clockE K D S r u (fun A => -(r * ∑ l ∈ S, pair K (A : Finset V) v l *
        clockErr K D U S r t f u (A : Finset V) l)) := ⟨_, rfl⟩
  have hder : ∀ u ∈ Set.Icc 0 t, HasDerivWithinAt μ (μ' u) (Set.Icc 0 t) u := fun u _ => by
    rw [hμ, hμ']
    exact (hasDerivAt_clockMean K D hSU r t f v u).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Ico 0 t, ‖μ' u‖ ≤
      r * Real.sqrt (r * (1 + t * r * p) ^ 2 * Ξ * t * Real.exp (2 * r * M * t)) *
        ∑ l ∈ S, pair K D v l := by
    intro u hu
    rw [hμ', Real.norm_eq_abs]
    exact abs_clockE_drift_mean_le hK D hr t f hu.1 v (hvar u ⟨hu.1, hu.2.le⟩)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder hbd t (Set.right_mem_Icc.mpr ht)
  have hμ0 : μ 0 = 0 := by
    have h : clockE K D S r 0 (fun A => clockErr K D U S r t f 0 (A : Finset V) v) = 0 := by
      rw [clockE_zero]
      exact clockErr_zero K D U S (mul_nonneg ht hr) f hv
    rw [hμ]
    exact h
  have hμt : μ t = clockRow K D U S (t * r) f v - penRow K D U S (t * r) f v := by
    have e : (fun A : Surv D => clockErr K D U S r t f t (A : Finset V) v) = fun A : Surv D =>
        ∑ z ∈ U, f z * pair K (A : Finset V) v z + -penRow K D U S (t * r) f v := by
      funext A
      unfold clockErr
      rw [sub_eq_add_neg]
      refine congrArg (fun x => x + -penRow K D U S (t * r) f v)
        (Finset.sum_congr rfl fun z _ => ?_)
      unfold clockTest
      rw [sub_self, zero_mul, zero_mul, sub_zero, mul_comm]
    have h1 : clockE K D S r t (fun A : Surv D =>
        ∑ z ∈ U, f z * pair K (A : Finset V) v z + -penRow K D U S (t * r) f v) =
        ∑ z ∈ U, f z * clockE K D S r t (fun A : Surv D => pair K (A : Finset V) v z) +
          -penRow K D U S (t * r) f v :=
      clockE_lin K D S r t U f (fun z (A : Surv D) => pair K (A : Finset V) v z)
        (-penRow K D U S (t * r) f v)
    have h2 : ∀ z ∈ U, f z * clockE K D S r t (fun A : Surv D => pair K (A : Finset V) v z) =
        f z * clockFun K S (t * r) v z D := fun z _ => by rw [clockE_pair]
    have h3 : clockE K D S r t (fun A : Surv D => clockErr K D U S r t f t (A : Finset V) v) =
        ∑ z ∈ U, f z * clockFun K S (t * r) v z D + -penRow K D U S (t * r) f v := by
      rw [e, h1]
      exact congrArg (fun x => x + -penRow K D U S (t * r) f v) (Finset.sum_congr rfl h2)
    rw [hμ]
    exact h3.trans (sub_eq_add_neg _ _).symm
  rw [hμ0, sub_zero, sub_zero, Real.norm_eq_abs, hμt] at hmv
  exact hmv.trans (le_of_eq (by ring))

/-- **(relative) with (clock), uniformly over the depleted graphs.** The
same bound on the region with any set `C` of sites deleted and for any
couplings below `K₁`, with the constants of the full region at `K₁` and the
error proportional to the surviving row `B(v, Y)`. -/
theorem abs_clockRow_sub_penRow_depleted_le {K K₁ : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e)
    (hKK₁ : ∀ e, K e ≤ K₁ e) (Λ C : Finset V) {U S : Finset V} (hSU : S ⊆ U) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z ∈ S, |penRow K (Λ \ C) U S (t * r) f z| ≤ p) {M : ℝ}
    (hM : ∀ i ∈ U, ∑ l ∈ S, pair K₁ Λ i l ≤ M) {Ξ : ℝ}
    (hΞ : ∀ i ∈ U, ∑ l ∈ S, pair K₁ Λ i l * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b i l ≤ Ξ) {v : V}
    (hv : v ∈ U) :
    |clockRow K (Λ \ C) U S (t * r) f v - penRow K (Λ \ C) U S (t * r) f v| ≤
      t * r * Real.sqrt (r * (1 + t * r * p) ^ 2 * Ξ * t * Real.exp (2 * r * M * t)) *
        survRow K Λ U C v := by
  have hpair : ∀ x y, pair K (Λ \ C) x y ≤ pair K₁ Λ x y := fun x y =>
    (pair_outside_le hK Λ C x y).trans (pair_mono_coupling hK hKK₁ Λ x y)
  have hJ : ∀ a b i l, J4 K (Λ \ C) a b i l ≤ J4 K₁ Λ a b i l := fun a b i l =>
    (J4_mono_region hK Finset.sdiff_subset a b i l).trans (J4_mono_coupling hK hKK₁ Λ a b i l)
  have hM' : ∀ i ∈ U, ∑ l ∈ S, pair K (Λ \ C) i l ≤ M := fun i hi =>
    (Finset.sum_le_sum fun l _ => hpair i l).trans (hM i hi)
  have hΞ' : ∀ i ∈ U, ∑ l ∈ S, pair K (Λ \ C) i l *
      ∑ a ∈ U, ∑ b ∈ U, J4 K (Λ \ C) a b i l ≤ Ξ := fun i hi =>
    (Finset.sum_le_sum fun l _ => mul_le_mul (hpair i l)
      (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hJ a b i l)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => J4_nonneg hK _ a b i l)
      ((pair_nonneg hK _ i l).trans (hpair i l))).trans (hΞ i hi)
  have h := abs_clockRow_sub_penRow_le hK (Λ \ C) hSU hr ht hf hp0 hp hM' hΞ' hv
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg ht hr)
    (Real.sqrt_nonneg _)))
  exact Finset.sum_le_sum_of_subset_of_nonneg hSU fun b _ _ => pair_nonneg hK _ v b

/-- **Theorem 10.1 on a finite region from the deterministic estimates of
Lemma 9.1.** The inequality of `abs_penForm_sub_le` with its hypotheses on
the residual and on the rows discharged by the erasure process. What remains
are the two deterministic estimates of Lemma 9.1, namely a bound `p` on
`P_t f` at the sites of the shell on every depleted graph, and the remainder
`Rem` with small rows and the constant `κ` of (tail); a bound `M` on the rows
of the pair function over the box; and a bound `Ξ` on the rate of squared
jumps. The bound `p` is kept apart from `ρ` and `κ`, as in the text, where
the constant in `‖Q_t‖ ≤ C_T` does not depend on `η`. -/
theorem abs_penForm_sub_le_of_rows {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U S : Finset V} (hU : U ⊆ Λ) (hSU : S ⊆ U)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ U ∧ v ∈ U)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S,
      |penRow (linePath K₀ K₁ s) (Λ \ C) U S (t * r) f z| ≤ p) {ρ κ : ℝ} (hρ : 0 ≤ ρ)
    (hκ : 0 ≤ κ) {Rem : ℝ → Finset V → V → V → ℝ} (hR0 : ∀ s C z w, 0 ≤ Rem s C z w)
    (hRrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∑ w ∈ U, Rem s C z w ≤ ρ)
    (hRent : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∀ w ∈ U,
      |penEntry (linePath K₀ K₁ s) (Λ \ C) U S (t * r) z w| ≤ Rem s C z w + κ) {Ξ : ℝ}
    (hΞ : ∀ i ∈ U, ∑ l ∈ S, pair K₁ Λ i l * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b i l ≤ Ξ)
    {Wm ε : ℝ} (hWm : Wm = 1 + t * r * p)
    (hε : ε = t * r * Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t))) :
    |penForm K₁ Λ U S (t * r) f - penForm K₀ Λ U S (t * r) f -
        cutInt K₀ K₁ Λ U (fun _ _ _ a z C C' =>
          f a * f z * (shellExp (t * r) S C * shellExp (t * r) S C'))| ≤
      (Wm + 1) * (t * r * Wm) * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (t * r * Wm * (t * r * (ρ * M)) + ε) *
          ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) +
        (Wm + 1) * (t * r * Wm * (t * r * κ)) *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, J4 K₁ Λ a z w b := by
  have hc : 0 ≤ t * r := mul_nonneg ht hr
  have hWm0 : 0 ≤ Wm := by
    rw [hWm]
    exact add_nonneg zero_le_one (mul_nonneg hc hp0)
  have hres : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ U,
      |residual (linePath K₀ K₁ s) Λ U S (t * r) f a| ≤ Wm := by
    intro s hs a ha
    have h := hp s hs ∅
    rw [Finset.sdiff_empty] at h
    rw [hWm]
    exact abs_residual_le (linePath K₀ K₁ s) Λ U S hc hf hp0 h ha
  have hMS : ∀ i ∈ U, ∑ l ∈ S, pair K₁ Λ i l ≤ M := fun i hi =>
    (Finset.sum_le_sum_of_subset_of_nonneg hSU fun b _ _ =>
      pair_nonneg (fun e => (h₀ e).trans (h₁ e)) Λ i b).trans (hM i hi)
  have hrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ v ∈ U,
      |clockRow (linePath K₀ K₁ s) (Λ \ C) U S (t * r) f v -
        penRow (linePath K₀ K₁ s) (Λ \ C) U S (t * r) f v| ≤
        ε * survRow (linePath K₀ K₁ s) Λ U C v := by
    intro s hs C v hv
    rw [hε, hWm]
    exact abs_clockRow_sub_penRow_depleted_le (linePath_nonneg h₀ h₁ hs.1)
      (linePath_le h₁ hs.2) Λ C hSU hr ht hf hp0 (hp s hs C) hMS hΞ hv
  exact abs_penForm_sub_le h₀ h₁ hU hcut hc hf hWm0 hres hM0 hM hρ hκ hR0 hRrow hRent hrow

/-- **Theorem 10.1 on a finite region from (tail) alone.** In
`abs_penForm_sub_le_of_rows` the bound on `P_t f` at the sites of the shell
follows from (tail) with one fixed pair of constants `ρ₀`, `κ₀`, since a row
of `P_t` then has absolute sum at most `ρ₀ + κ₀ |U|`. The constants `ρ`, `κ`
of the error are a second instance of (tail) and can be chosen afterwards. -/
theorem abs_penForm_sub_le_of_tail {K₀ K₁ : Sym2 V → ℝ} (h₀ : ∀ e, 0 ≤ K₀ e)
    (h₁ : ∀ e, K₀ e ≤ K₁ e) {Λ U S : Finset V} (hU : U ⊆ Λ) (hSU : S ⊆ U)
    (hcut : ∀ u v, s(u, v) ∈ edges Λ → K₁ s(u, v) - K₀ s(u, v) ≠ 0 → u ∈ U ∧ v ∈ U)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) {f : V → ℝ} (hf : ∀ a ∈ U, |f a| ≤ 1) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ w ∈ U, ∑ b ∈ U, pair K₁ Λ w b ≤ M) {ρ₀ κ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hκ₀ : 0 ≤ κ₀) {Rem₀ : ℝ → Finset V → V → V → ℝ}
    (hRrow₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∑ w ∈ U, Rem₀ s C z w ≤ ρ₀)
    (hRent₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∀ w ∈ U,
      |penEntry (linePath K₀ K₁ s) (Λ \ C) U S (t * r) z w| ≤ Rem₀ s C z w + κ₀)
    {ρ κ : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) {Rem : ℝ → Finset V → V → V → ℝ}
    (hR0 : ∀ s C z w, 0 ≤ Rem s C z w)
    (hRrow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∑ w ∈ U, Rem s C z w ≤ ρ)
    (hRent : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ C, ∀ z ∈ S, ∀ w ∈ U,
      |penEntry (linePath K₀ K₁ s) (Λ \ C) U S (t * r) z w| ≤ Rem s C z w + κ) {Ξ : ℝ}
    (hΞ : ∀ i ∈ U, ∑ l ∈ S, pair K₁ Λ i l * ∑ a ∈ U, ∑ b ∈ U, J4 K₁ Λ a b i l ≤ Ξ)
    {Wm ε : ℝ} (hWm : Wm = 1 + t * r * (ρ₀ + κ₀ * (U.card : ℝ)))
    (hε : ε = t * r * Real.sqrt (r * Wm ^ 2 * Ξ * t * Real.exp (2 * r * M * t))) :
    |penForm K₁ Λ U S (t * r) f - penForm K₀ Λ U S (t * r) f -
        cutInt K₀ K₁ Λ U (fun _ _ _ a z C C' =>
          f a * f z * (shellExp (t * r) S C * shellExp (t * r) S C'))| ≤
      (Wm + 1) * (t * r * Wm) * cutInt K₀ K₁ Λ U (fun s _ _ _ z C _ =>
          if z ∈ S then lossRow (linePath K₀ K₁ s) Λ U C z else 0) +
        (Wm + 1) * (t * r * Wm * (t * r * (ρ * M)) + ε) *
          ∑ a ∈ U, ∑ z ∈ U, (pair K₁ Λ a z - pair K₀ Λ a z) +
        (Wm + 1) * (t * r * Wm * (t * r * κ)) *
          ∑ a ∈ U, ∑ z ∈ U, ∑ w ∈ U, ∑ b ∈ U, J4 K₁ Λ a z w b :=
  abs_penForm_sub_le_of_rows h₀ h₁ hU hSU hcut hr ht hf hM0 hM
    (add_nonneg hρ₀ (mul_nonneg hκ₀ (Nat.cast_nonneg _)))
    (fun s hs C z hz => abs_penRow_le (linePath K₀ K₁ s) (Λ \ C) U S (t * r) hf (hSU hz)
      (hRent₀ s hs C z hz) (hRrow₀ s hs C z hz))
    hρ hκ hR0 hRrow hRent hΞ hWm hε

end HigherVoa.Ising
