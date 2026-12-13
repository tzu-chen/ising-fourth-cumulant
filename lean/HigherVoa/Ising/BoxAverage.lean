module

public import HigherVoa.Ising.PairMeasure

/-!
# Averages over cubes of lattice functions and the pair form

The proof of Lemma 6.2 of the manuscript convolves the coefficients
of a lattice predictor twice with an averaging kernel at scale `η R`. This
file has the lattice facts about that operation, for the kernel that
averages over the cube of radius `m`:

`boxAvg m v x = (2 m + 1)⁻³ ∑_{|y| ≤ m} v(x + y)`.

The manuscript uses a smooth kernel. The cube is used here because its
Fourier multiplier is explicit, which is what Lemma 6.1 needs, and because
an average with equal weights needs no normalization. The bounded derivatives
of the text are replaced by a Hölder bound, `sq_boxAvg_sub_le`.

## Main definitions

* `Ising.gCross β U u w`: `∑_{a, z ∈ U} u_a w_z G(a, z)`, the covariance of
  two spin sums in the free state.
* `Ising.boxAvg m v`: the average of `v` over the cubes of radius `m`.

## Main statements

* `gCross_add_le`: `G(u + w, u + w) ≤ (1 + θ) G(u, u) + (1 + θ⁻¹) G(w, w)`.
* `gCross_boxAvg_le`: **averaging contracts the spin norm**, by translation
  invariance.
* `gCross_le_of_abs_le`: the bounded rows, `G(g, g) ≤ M² |Λ_s| X_{2s}` for
  `|g| ≤ M` on the cube of radius `s`.
* `sq_boxAvg_le`, `sq_boxAvg_sub_le`: the supremum and the differences of an
  average are bounded by the counting norm of the function.
* `abs_boxAvg_boxAvg_scaled_sub_le`: two averages of a scaled test stay near
  the test.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace HigherVoa.Ising

/-! ### The pair form of two lattice functions -/

/-- `∑_{a, z ∈ U} u_a w_z G(a, z)`. -/
def gCross (β : ℝ) (U : Finset Site) (u w : Site → ℝ) : ℝ :=
  ∑ a ∈ U, ∑ z ∈ U, u a * w z * G β a z

theorem gCross_self (β : ℝ) (U : Finset Site) (g : Site → ℝ) :
    gCross β U g g = pairFormInf (nnCoupling β) U g := rfl

theorem gCross_nonneg {β : ℝ} (hβ : 0 ≤ β) (U : Finset Site) (g : Site → ℝ) :
    0 ≤ gCross β U g g :=
  pairFormInf_nonneg (nnCoupling_nonneg hβ) U g

theorem gCross_comm (β : ℝ) (U : Finset Site) (u w : Site → ℝ) :
    gCross β U u w = gCross β U w u := by
  unfold gCross
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by
    rw [G_comm β z a]
    ring

/-- The pair form on the plane of two functions. -/
theorem gCross_lin (β : ℝ) (U : Finset Site) (u w : Site → ℝ) (s t : ℝ) :
    gCross β U (fun a => s * u a + t * w a) (fun a => s * u a + t * w a) =
      s ^ 2 * gCross β U u u + 2 * (s * t) * gCross β U u w + t ^ 2 * gCross β U w w := by
  have hsw := gCross_comm β U w u
  unfold gCross at hsw ⊢
  have e0 : ∑ a ∈ U, ∑ z ∈ U, (s * u a + t * w a) * (s * u z + t * w z) * G β a z =
      ∑ a ∈ U, ∑ z ∈ U, (s ^ 2 * (u a * u z * G β a z) + s * t * (u a * w z * G β a z) +
        s * t * (w a * u z * G β a z) + t ^ 2 * (w a * w z * G β a z)) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => by ring
  rw [e0]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsw]
  ring

theorem gCross_smul (β : ℝ) (U : Finset Site) (g : Site → ℝ) (c : ℝ) :
    gCross β U (fun a => c * g a) (fun a => c * g a) = c ^ 2 * gCross β U g g := by
  unfold gCross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem gCross_smul_smul (β : ℝ) (U : Finset Site) (u w : Site → ℝ) (s t : ℝ) :
    gCross β U (fun a => s * u a) (fun a => t * w a) = s * t * gCross β U u w := by
  unfold gCross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem two_mul_gCross_le {β : ℝ} (hβ : 0 ≤ β) (U : Finset Site) (u w : Site → ℝ) :
    2 * gCross β U u w ≤ gCross β U u u + gCross β U w w := by
  have h := gCross_nonneg hβ U (fun a => 1 * u a + (-1) * w a)
  rw [gCross_lin] at h
  linarith

/-- `G(u + w, u + w) ≤ (1 + θ) G(u, u) + (1 + θ⁻¹) G(w, w)`. -/
theorem gCross_add_le {β : ℝ} (hβ : 0 ≤ β) (U : Finset Site) (u w : Site → ℝ) {θ : ℝ}
    (hθ : 0 < θ) :
    gCross β U (fun a => u a + w a) (fun a => u a + w a) ≤
      (1 + θ) * gCross β U u u + (1 + θ⁻¹) * gCross β U w w := by
  have h1 := gCross_nonneg hβ U (fun a => θ * u a + (-1) * w a)
  rw [gCross_lin] at h1
  have h2 := gCross_lin β U u w 1 1
  have e : (fun a => 1 * u a + 1 * w a) = fun a => u a + w a := by
    funext a
    ring
  rw [e] at h2
  have h3 : 2 * gCross β U u w ≤ θ * gCross β U u u + θ⁻¹ * gCross β U w w := by
    have h4 : 0 ≤ θ⁻¹ * (θ ^ 2 * gCross β U u u + 2 * (θ * -1) * gCross β U u w +
        (-1) ^ 2 * gCross β U w w) := mul_nonneg (inv_nonneg.mpr hθ.le) h1
    have h5 : θ⁻¹ * (θ ^ 2 * gCross β U u u + 2 * (θ * -1) * gCross β U u w +
        (-1) ^ 2 * gCross β U w w) =
        θ⁻¹ * θ * (θ * gCross β U u u - 2 * gCross β U u w) + θ⁻¹ * gCross β U w w := by ring
    rw [h5, inv_mul_cancel₀ hθ.ne', one_mul] at h4
    linarith
  rw [h2]
  linarith

theorem gCross_sum_left (β : ℝ) (U : Finset Site) {ι : Type*} (W : Finset ι)
    (u : ι → Site → ℝ) (w : Site → ℝ) :
    gCross β U (fun a => ∑ y ∈ W, u y a) w = ∑ y ∈ W, gCross β U (u y) w := by
  simp only [gCross]
  have e : ∀ a ∈ U, ∑ z ∈ U, (∑ y ∈ W, u y a) * w z * G β a z =
      ∑ y ∈ W, ∑ z ∈ U, u y a * w z * G β a z := by
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]

theorem gCross_sum_sum (β : ℝ) (U : Finset Site) {ι : Type*} (W : Finset ι)
    (u : ι → Site → ℝ) :
    gCross β U (fun a => ∑ y ∈ W, u y a) (fun a => ∑ y ∈ W, u y a) =
      ∑ y ∈ W, ∑ y' ∈ W, gCross β U (u y) (u y') := by
  rw [gCross_sum_left]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [gCross_comm, gCross_sum_left]
  exact Finset.sum_congr rfl fun y' _ => gCross_comm β U (u y') (u y)

/-- **The pair form is convex**: the form of an average is at most the
average of the forms. -/
theorem gCross_avg_le {β : ℝ} (hβ : 0 ≤ β) (U : Finset Site) {ι : Type*} (W : Finset ι)
    (u : ι → Site → ℝ) {c : ℝ} (hcW : c * (W.card : ℝ) = 1) :
    gCross β U (fun a => c * ∑ y ∈ W, u y a) (fun a => c * ∑ y ∈ W, u y a) ≤
      c * ∑ y ∈ W, gCross β U (u y) (u y) := by
  have hsum := gCross_sum_sum β U W u
  have h1 : ∑ y ∈ W, ∑ y' ∈ W, gCross β U (u y) (u y') ≤
      ∑ y ∈ W, ∑ y' ∈ W, (gCross β U (u y) (u y) + gCross β U (u y') (u y')) / 2 :=
    Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => by
      linarith [two_mul_gCross_le hβ U (u y) (u y')]
  have h3 : ∀ y ∈ W, ∑ y' ∈ W, (gCross β U (u y) (u y) + gCross β U (u y') (u y')) / 2 =
      ((W.card : ℝ) * gCross β U (u y) (u y) + ∑ y' ∈ W, gCross β U (u y') (u y')) / 2 :=
    fun y _ => by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ y ∈ W, ∑ y' ∈ W, (gCross β U (u y) (u y) + gCross β U (u y') (u y')) / 2 =
      (W.card : ℝ) * ∑ y ∈ W, gCross β U (u y) (u y) := by
    rw [Finset.sum_congr rfl h3, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hc : 0 ≤ c := by
    by_contra hneg
    have hlt : c < 0 := lt_of_not_ge hneg
    have : c * (W.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlt.le (Nat.cast_nonneg _)
    linarith
  rw [gCross_smul, hsum]
  calc c ^ 2 * ∑ y ∈ W, ∑ y' ∈ W, gCross β U (u y) (u y')
      ≤ c ^ 2 * ((W.card : ℝ) * ∑ y ∈ W, gCross β U (u y) (u y)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2.le) (sq_nonneg c)
    _ = c * (W.card : ℝ) * (c * ∑ y ∈ W, gCross β U (u y) (u y)) := by ring
    _ = c * ∑ y ∈ W, gCross β U (u y) (u y) := by rw [hcW, one_mul]

/-- The pair form of functions that vanish outside `U` does not depend on a
larger region of summation. -/
theorem gCross_of_subset (β : ℝ) {U U' : Finset Site} (hU : U ⊆ U') {u w : Site → ℝ}
    (hu : ∀ a, a ∉ U → u a = 0) (hw : ∀ a, a ∉ U → w a = 0) :
    gCross β U' u w = gCross β U u w := by
  unfold gCross
  have h1 : ∀ a ∈ U', ∑ z ∈ U', u a * w z * G β a z = ∑ z ∈ U, u a * w z * G β a z :=
    fun a _ => (Finset.sum_subset hU fun z _ hz => by rw [hw z hz, mul_zero, zero_mul]).symm
  rw [Finset.sum_congr rfl h1]
  exact (Finset.sum_subset hU fun a _ ha =>
    Finset.sum_eq_zero fun z _ => by rw [hu a ha, zero_mul, zero_mul]).symm

/-! ### Translations -/

theorem mem_box_add {s m : ℕ} {a y : Site} (hy : y ∈ box m) (h : a + y ∈ box s) :
    a ∈ box (s + m) := by
  rw [mem_box] at hy h ⊢
  intro i
  have h1 := hy i
  have h2 := h i
  rw [Pi.add_apply] at h2
  have h3 : |a i| ≤ |a i + y i| + |y i| := by
    have e : a i = a i + y i - y i := by ring
    conv_lhs => rw [e]
    exact abs_sub _ _
  push_cast
  linarith

/-- A sum over a cube of a translate of a function that vanishes outside a
smaller cube. -/
theorem sum_box_add {s m : ℕ} {H : Site → ℝ} (hH : ∀ a, a ∉ box s → H a = 0) {y : Site}
    (hy : y ∈ box m) : ∑ a ∈ box (s + m), H (a + y) = ∑ a ∈ box s, H a := by
  rw [← tsum_eq_sum (L := SummationFilter.unconditional Site) hH,
    ← (Equiv.addRight y).tsum_eq H]
  simp only [Equiv.coe_addRight]
  symm
  exact tsum_eq_sum fun a ha => hH _ fun hmem => ha (mem_box_add hy hmem)

/-- **Translation invariance of the pair form.** -/
theorem gCross_translate (β : ℝ) {s m : ℕ} {u w : Site → ℝ} (hu : ∀ a, a ∉ box s → u a = 0)
    (hw : ∀ a, a ∉ box s → w a = 0) {y : Site} (hy : y ∈ box m) :
    gCross β (box (s + m)) (fun a => u (a + y)) (fun a => w (a + y)) =
      gCross β (box s) u w := by
  unfold gCross
  have h1 : ∀ a ∈ box (s + m), ∑ z ∈ box (s + m), u (a + y) * w (z + y) * G β a z =
      ∑ z ∈ box s, u (a + y) * w z * G β (a + y) z := by
    intro a _
    rw [← sum_box_add (H := fun z => u (a + y) * w z * G β (a + y) z)
      (fun z hz => by rw [hw z hz, mul_zero, zero_mul]) hy]
    exact Finset.sum_congr rfl fun z _ => by rw [G_add_right]
  rw [Finset.sum_congr rfl h1]
  exact sum_box_add (H := fun a => ∑ z ∈ box s, u a * w z * G β a z)
    (fun a ha => Finset.sum_eq_zero fun z _ => by rw [hu a ha, zero_mul, zero_mul]) hy

/-- The row sums of the pair function over a cube. -/
theorem sum_G_box_le {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} {a : Site} (ha : a ∈ box s) :
    ∑ z ∈ box s, G β a z ≤ X β (2 * s) := by
  have e : ∑ z ∈ box s, G β a z =
      ∑ w ∈ (box s).map (Equiv.subRight a).toEmbedding, G β 0 w :=
    (Finset.sum_congr rfl fun z _ => G_eq_zero_sub β a z).trans
      (Finset.sum_map (box s) (Equiv.subRight a).toEmbedding fun w => G β 0 w).symm
  rw [e, X]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => G_nonneg hβ 0 w
  rw [Finset.mem_map] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [mem_box] at ha hz ⊢
  intro i
  have h1 := ha i
  have h2 := hz i
  have h3 : |z i - a i| ≤ |z i| + |a i| := abs_sub _ _
  have h4 : |z i - a i| ≤ ((2 * s : ℕ) : ℤ) := by
    push_cast
    linarith
  exact h4

/-- **The bounded rows**: the pair form of a function bounded by `M₀` on the
cube of radius `s`. -/
theorem gCross_le_of_abs_le {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} {g : Site → ℝ} {M₀ : ℝ}
    (hM : ∀ a ∈ box s, |g a| ≤ M₀) :
    gCross β (box s) g g ≤ M₀ ^ 2 * ((2 * (s : ℝ) + 1) ^ 3 * X β (2 * s)) := by
  have h0 : (0 : Site) ∈ box s := mem_box.mpr fun i => by
    rw [Pi.zero_apply, abs_zero]
    positivity
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM 0 h0)
  unfold gCross
  have h1 : ∀ a ∈ box s, ∑ z ∈ box s, g a * g z * G β a z ≤ M₀ ^ 2 * X β (2 * s) := by
    intro a ha
    have hterm : ∀ z ∈ box s, g a * g z * G β a z ≤ M₀ ^ 2 * G β a z := fun z hz => by
      refine mul_le_mul_of_nonneg_right ?_ (G_nonneg hβ a z)
      calc g a * g z ≤ |g a * g z| := le_abs_self _
        _ = |g a| * |g z| := abs_mul _ _
        _ ≤ M₀ * M₀ := mul_le_mul (hM a ha) (hM z hz) (abs_nonneg _) hM0
        _ = M₀ ^ 2 := (sq M₀).symm
    calc ∑ z ∈ box s, g a * g z * G β a z ≤ ∑ z ∈ box s, M₀ ^ 2 * G β a z :=
          Finset.sum_le_sum hterm
      _ = M₀ ^ 2 * ∑ z ∈ box s, G β a z := (Finset.mul_sum _ _ _).symm
      _ ≤ M₀ ^ 2 * X β (2 * s) :=
          mul_le_mul_of_nonneg_left (sum_G_box_le hβ ha) (sq_nonneg _)
  calc ∑ a ∈ box s, ∑ z ∈ box s, g a * g z * G β a z
      ≤ ∑ _a ∈ box s, M₀ ^ 2 * X β (2 * s) := Finset.sum_le_sum h1
    _ = M₀ ^ 2 * ((2 * (s : ℝ) + 1) ^ 3 * X β (2 * s)) := by
        rw [Finset.sum_const, card_box, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one]
        ring

/-! ### Averages over cubes -/

/-- The average of `v` over the cube of radius `m` around a site. -/
def boxAvg (m : ℕ) (v : Site → ℝ) (x : Site) : ℝ :=
  ((2 * (m : ℝ) + 1) ^ 3)⁻¹ * ∑ y ∈ box m, v (x + y)

theorem card_box_cast (s : ℕ) : ((box s).card : ℝ) = (2 * (s : ℝ) + 1) ^ 3 := by
  rw [card_box, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

theorem boxAvg_sub (m : ℕ) (u v : Site → ℝ) (x : Site) :
    boxAvg m (fun a => u a - v a) x = boxAvg m u x - boxAvg m v x := by
  unfold boxAvg
  rw [Finset.sum_sub_distrib, mul_sub]

theorem boxAvg_ne_zero {m : ℕ} {v : Site → ℝ} {x : Site} (h : boxAvg m v x ≠ 0) :
    ∃ y ∈ box m, v (x + y) ≠ 0 := by
  by_contra hne
  push Not at hne
  exact h (by rw [boxAvg, Finset.sum_eq_zero hne, mul_zero])

/-- The average of a function that vanishes outside a cube vanishes outside
the cube enlarged by `m`. -/
theorem boxAvg_eq_zero {s m : ℕ} {v : Site → ℝ} (hv : ∀ a, a ∉ box s → v a = 0) {x : Site}
    (hx : x ∉ box (s + m)) : boxAvg m v x = 0 := by
  by_contra h
  obtain ⟨y, hy, hne⟩ := boxAvg_ne_zero h
  refine hx (mem_box_add hy ?_)
  by_contra hn
  exact hne (hv _ hn)

theorem abs_boxAvg_le {m : ℕ} {v : Site → ℝ} {M₀ : ℝ} (hM : ∀ a, |v a| ≤ M₀) (x : Site) :
    |boxAvg m v x| ≤ M₀ := by
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 3 := by positivity
  unfold boxAvg
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  calc |∑ y ∈ box m, v (x + y)| ≤ ∑ y ∈ box m, |v (x + y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ box m, M₀ := Finset.sum_le_sum fun y _ => hM _
    _ = (2 * (m : ℝ) + 1) ^ 3 * M₀ := by rw [Finset.sum_const, nsmul_eq_mul, card_box_cast]

/-- **Averaging contracts the spin norm**, by translation invariance and
convexity. -/
theorem gCross_boxAvg_le {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (m : ℕ) {v : Site → ℝ}
    (hv : ∀ a, a ∉ box s → v a = 0) :
    gCross β (box (s + m)) (boxAvg m v) (boxAvg m v) ≤ gCross β (box s) v v := by
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 3 := by positivity
  have hcW : ((2 * (m : ℝ) + 1) ^ 3)⁻¹ * ((box m).card : ℝ) = 1 := by
    rw [card_box_cast]
    exact inv_mul_cancel₀ hpos.ne'
  have h := gCross_avg_le hβ (box (s + m)) (box m) (fun y a => v (a + y)) hcW
  have e : ∀ y ∈ box m, gCross β (box (s + m)) (fun a => v (a + y)) (fun a => v (a + y)) =
      gCross β (box s) v v := fun y hy => gCross_translate β hv hv hy
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcW, one_mul] at h
  exact h

/-- The square of an average is bounded by the counting norm. -/
theorem sq_boxAvg_le {m : ℕ} {v : Site → ℝ} {A : ℝ}
    (hA : ∀ T : Finset Site, ∑ z ∈ T, v z ^ 2 ≤ A) (x : Site) :
    boxAvg m v x ^ 2 ≤ ((2 * (m : ℝ) + 1) ^ 3)⁻¹ * A := by
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 3 := by positivity
  have h1 : (∑ y ∈ box m, v (x + y)) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 3 * A := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := box m) (f := fun y => v (x + y))
    rw [card_box_cast] at h2
    have e : ∑ y ∈ box m, v (x + y) ^ 2 =
        ∑ z ∈ (box m).map (Equiv.addLeft x).toEmbedding, v z ^ 2 :=
      (Finset.sum_map (box m) (Equiv.addLeft x).toEmbedding fun z => v z ^ 2).symm
    have h3 : ∑ y ∈ box m, v (x + y) ^ 2 ≤ A := by
      rw [e]
      exact hA _
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hpos.le)
  unfold boxAvg
  rw [mul_pow]
  calc ((2 * (m : ℝ) + 1) ^ 3)⁻¹ ^ 2 * (∑ y ∈ box m, v (x + y)) ^ 2
      ≤ ((2 * (m : ℝ) + 1) ^ 3)⁻¹ ^ 2 * ((2 * (m : ℝ) + 1) ^ 3 * A) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = ((2 * (m : ℝ) + 1) ^ 3)⁻¹ *
          (((2 * (m : ℝ) + 1) ^ 3)⁻¹ * (2 * (m : ℝ) + 1) ^ 3) * A := by ring
    _ = ((2 * (m : ℝ) + 1) ^ 3)⁻¹ * A := by rw [inv_mul_cancel₀ hpos.ne', mul_one]

/-- The sites of a cube whose translate by `δ` leaves the cube lie within
`|δ|` of its faces. -/
theorem card_box_shift_le (m : ℕ) {δ : Site} {d : ℕ} (hδ : ∀ k, |δ k| ≤ (d : ℤ)) :
    (((box m).filter fun y => y + δ ∉ box m).card : ℝ) ≤
      6 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) := by
  have hsub : ((box m).filter fun y => y + δ ∉ box m) ⊆
      box m ∩ cubeShell (fun _ => -(m : ℝ)) (fun _ => (m : ℝ)) d := by
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨hyb, hny⟩ := hy
    rw [mem_box] at hny
    push Not at hny
    obtain ⟨k, hk⟩ := hny
    rw [Pi.add_apply] at hk
    have hyk := abs_le.mp (mem_box.mp hyb k)
    have hδk := abs_le.mp (hδ k)
    have hd : (0 : ℤ) < d := by
      rcases lt_abs.mp hk with h | h
      · linarith [hyk.2, hδk.2]
      · linarith [hyk.1, hδk.1]
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd
    rw [Finset.mem_inter, mem_cubeShell]
    refine ⟨hyb, fun j => ?_, fun hall => ?_⟩
    · have hyj := abs_le.mp (mem_box.mp hyb j)
      have h1 : -(m : ℝ) ≤ ((y j : ℤ) : ℝ) := by exact_mod_cast hyj.1
      have h2 : ((y j : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hyj.2
      exact ⟨by linarith, by linarith⟩
    · have h1 := hall k
      rcases lt_abs.mp hk with h | h
      · have h3 : (m : ℤ) - d < y k := by linarith [hδk.2]
        have h4 : (m : ℝ) - (d : ℝ) < ((y k : ℤ) : ℝ) := by exact_mod_cast h3
        linarith [h1.2]
      · have h3 : y k < -(m : ℤ) + d := by linarith [hδk.1]
        have h4 : ((y k : ℤ) : ℝ) < -(m : ℝ) + (d : ℝ) := by exact_mod_cast h3
        linarith [h1.1]
  have hcard : ((((box m).filter fun y => y + δ ∉ box m).card : ℕ) : ℝ) ≤
      ((box m ∩ cubeShell (fun _ => -(m : ℝ)) (fun _ => (m : ℝ)) d).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (card_inter_cubeShell_le (Nat.cast_nonneg d) (Finset.Subset.refl _))

theorem card_map_sdiff_le (m : ℕ) {x x' : Site} {d : ℕ} (hd : ∀ k, |x k - x' k| ≤ (d : ℤ)) :
    ((((box m).map (Equiv.addLeft x).toEmbedding) \
      ((box m).map (Equiv.addLeft x').toEmbedding)).card : ℝ) ≤
      6 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) := by
  have hsub : ((box m).map (Equiv.addLeft x).toEmbedding) \
      ((box m).map (Equiv.addLeft x').toEmbedding) ⊆
      ((box m).filter fun y => y + (x - x') ∉ box m).map (Equiv.addLeft x).toEmbedding := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_map] at hz
    obtain ⟨⟨y, hy, rfl⟩, hnot⟩ := hz
    rw [Finset.mem_map]
    refine ⟨y, Finset.mem_filter.mpr ⟨hy, fun hmem => hnot ?_⟩, rfl⟩
    rw [Finset.mem_map]
    refine ⟨y + (x - x'), hmem, ?_⟩
    show x' + (y + (x - x')) = x + y
    abel
  have hcard : (((((box m).map (Equiv.addLeft x).toEmbedding) \
      ((box m).map (Equiv.addLeft x').toEmbedding)).card : ℕ) : ℝ) ≤
      ((((box m).filter fun y => y + (x - x') ∉ box m).card : ℕ) : ℝ) := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_map] at h
    exact_mod_cast h
  exact hcard.trans (card_box_shift_le m fun k => by
    rw [Pi.sub_apply]
    exact hd k)

/-- **The differences of an average**: for sites at distance at most `d`,
the averages differ by at most a multiple of `√(d / m⁴)` times the counting
norm. -/
theorem sq_boxAvg_sub_le {m : ℕ} {v : Site → ℝ} {A : ℝ}
    (hA : ∀ T : Finset Site, ∑ z ∈ T, v z ^ 2 ≤ A) {x x' : Site} {d : ℕ}
    (hd : ∀ k, |x k - x' k| ≤ (d : ℤ)) :
    (boxAvg m v x - boxAvg m v x') ^ 2 ≤ ((2 * (m : ℝ) + 1) ^ 3)⁻¹ ^ 2 *
      (24 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) * A) := by
  obtain ⟨P, hP⟩ : ∃ P : Finset Site, P = (box m).map (Equiv.addLeft x).toEmbedding := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Finset Site, P' = (box m).map (Equiv.addLeft x').toEmbedding :=
    ⟨_, rfl⟩
  have e1 : ∑ y ∈ box m, v (x + y) = ∑ z ∈ P, v z := by
    rw [hP]
    exact (Finset.sum_map (box m) (Equiv.addLeft x).toEmbedding fun z => v z).symm
  have e2 : ∑ y ∈ box m, v (x' + y) = ∑ z ∈ P', v z := by
    rw [hP']
    exact (Finset.sum_map (box m) (Equiv.addLeft x').toEmbedding fun z => v z).symm
  have hA0 : 0 ≤ A := (Finset.sum_nonneg fun z _ => sq_nonneg (v z)).trans (hA ∅)
  have hside : ∀ D : Finset Site, (D.card : ℝ) ≤
      6 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) →
      (∑ z ∈ D, v z) ^ 2 ≤ 6 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) * A := by
    intro D hD
    calc (∑ z ∈ D, v z) ^ 2 ≤ (D.card : ℝ) * ∑ z ∈ D, v z ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (D.card : ℝ) * A := mul_le_mul_of_nonneg_left (hA D) (Nat.cast_nonneg _)
      _ ≤ 6 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) * A :=
          mul_le_mul_of_nonneg_right hD hA0
  have h1 : (∑ z ∈ P \ P', v z) ^ 2 ≤ 6 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) * A := by
    refine hside _ ?_
    rw [hP, hP']
    exact card_map_sdiff_le m hd
  have h2 : (∑ z ∈ P' \ P, v z) ^ 2 ≤ 6 * ((2 * (d : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ 2) * A := by
    refine hside _ ?_
    rw [hP, hP']
    exact card_map_sdiff_le m fun k => by
      rw [abs_sub_comm]
      exact hd k
  have hdiff : ∑ y ∈ box m, v (x + y) - ∑ y ∈ box m, v (x' + y) =
      ∑ z ∈ P \ P', v z - ∑ z ∈ P' \ P, v z := by
    rw [e1, e2]
    exact (Finset.sum_sdiff_sub_sum_sdiff (s₁ := P') (s₂ := P) (f := fun z => v z)).symm
  have e3 : boxAvg m v x - boxAvg m v x' = ((2 * (m : ℝ) + 1) ^ 3)⁻¹ *
      (∑ z ∈ P \ P', v z - ∑ z ∈ P' \ P, v z) := by
    rw [← hdiff, mul_sub]
    rfl
  rw [e3, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (∑ z ∈ P \ P', v z + ∑ z ∈ P' \ P, v z)]

/-! ### Averages of a scaled test -/

/-- The average of a scaled test over cubes inside the modulus of continuity
stays near the test. -/
theorem abs_boxAvg_scaled_sub_le {f : Space → ℝ} {R m : ℕ} (hR : 0 < R) {δ ε : ℝ}
    (hf : ∀ x y : Space, (∀ k, |x k - y k| ≤ δ) → |f x - f y| ≤ ε) (hm : (m : ℝ) ≤ δ * R)
    (i : Site) : |boxAvg m (scaled f R) i - scaled f R i| ≤ ε := by
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) ^ 3 := by positivity
  have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have e : boxAvg m (scaled f R) i - scaled f R i =
      ((2 * (m : ℝ) + 1) ^ 3)⁻¹ * ∑ y ∈ box m, (scaled f R (i + y) - scaled f R i) := by
    unfold boxAvg
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_box_cast, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  rw [e, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
  calc |∑ y ∈ box m, (scaled f R (i + y) - scaled f R i)|
      ≤ ∑ y ∈ box m, |scaled f R (i + y) - scaled f R i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ box m, ε := Finset.sum_le_sum fun y hy => by
        refine hf (sitePoint R (i + y)) (sitePoint R i) fun k => ?_
        have hyk : |((y k : ℤ) : ℝ)| ≤ m := by
          have := mem_box.mp hy k
          exact_mod_cast this
        have e2 : sitePoint R (i + y) k - sitePoint R i k = ((y k : ℤ) : ℝ) / R := by
          simp only [sitePoint, Pi.add_apply, Int.cast_add]
          ring
        rw [e2, abs_div, abs_of_pos hRr, div_le_iff₀ hRr]
        linarith
    _ = (2 * (m : ℝ) + 1) ^ 3 * ε := by rw [Finset.sum_const, nsmul_eq_mul, card_box_cast]

/-- Two averages of a scaled test stay near the test. -/
theorem abs_boxAvg_boxAvg_scaled_sub_le {f : Space → ℝ} {R m : ℕ} (hR : 0 < R) {δ ε : ℝ}
    (hf : ∀ x y : Space, (∀ k, |x k - y k| ≤ δ) → |f x - f y| ≤ ε) (hm : (m : ℝ) ≤ δ * R)
    (i : Site) : |boxAvg m (boxAvg m (scaled f R)) i - scaled f R i| ≤ 2 * ε := by
  have h1 := abs_boxAvg_le (m := m)
    (v := fun a => boxAvg m (scaled f R) a - scaled f R a)
    (fun a => abs_boxAvg_scaled_sub_le hR hf hm a) i
  rw [boxAvg_sub] at h1
  have h2 := abs_boxAvg_scaled_sub_le hR hf hm i
  have e : boxAvg m (boxAvg m (scaled f R)) i - scaled f R i =
      (boxAvg m (fun a => boxAvg m (scaled f R) a) i - boxAvg m (scaled f R) i) +
        (boxAvg m (scaled f R) i - scaled f R i) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

end HigherVoa.Ising
