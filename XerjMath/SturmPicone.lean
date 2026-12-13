module

public import Mathlib

/-!
# The Sturm-Picone Comparison Theorem

For second-order linear Sturm-Liouville differential equations
`(p₁ u')' + q₁ u = 0` and `(p₂ v')' + q₂ v = 0` on `[a, b]` (`a < b`) with `p₁ ≥ p₂ > 0`
and `q₂ ≥ q₁`:
1. `ode_uniqueness_zero`: Any solution `y` with `y x₀ = 0` and `y' x₀ = 0` vanishes identically
   on `[a, b]` (proved via the exponential-weighted energy `exp(∓ C (x - x₀)) (y² + (p y')²)`).
2. `picone_identity`: Where `v x ≠ 0`, the Picone function
   `W(x) = (u(x) / v(x)) * (p₁(x) u'(x) v(x) - p₂(x) u(x) v'(x))` has derivative
   `(p₁ - p₂) (u')² + (q₂ - q₁) u² + p₂ (u' - u v' / v)²`.
3. `sturm_picone`: If `u` is a nontrivial solution with `u a = u b = 0` and `v` is a solution
   of the comparison equation, then `v` has a zero in `[a, b]`.
4. `sturm_picone_strict`: If `v` has no zero in `(a, b)`, then `u` is a nonzero constant
   multiple of `v` on `[a, b]` (and `(p₁ - p₂) (u')² = 0`, `(q₂ - q₁) u² = 0`).
5. `sturm_separation`: For two linearly independent solutions `u, v` of the same equation
   `(p y')' + q y = 0` with `u a = u b = 0`, `v` has a zero in `(a, b)`.
-/

@[expose]
public section

namespace SturmPicone

open scoped Topology

/-- Uniqueness at zero for `(p y')' + q y = 0` on `[a, b]`: if `p > 0` and `q` are continuous on
`[a, b]`, and `y x₀ = 0`, `y' x₀ = 0` for some `x₀ ∈ [a, b]`, then `y x = 0` for all
`x ∈ [a, b]`. -/
theorem ode_uniqueness_zero {a b : ℝ} (_hab : a ≤ b)
    {p q y y' : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Icc a b))
    (hq_cont : ContinuousOn q (Set.Icc a b))
    (hp_pos : ∀ x ∈ Set.Icc a b, 0 < p x)
    (hy_cont : ContinuousOn y (Set.Icc a b))
    (hy'_cont : ContinuousOn y' (Set.Icc a b))
    (hy_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt y (y' x) x)
    (hy_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p t * y' t) (-q x * y x) x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hy0 : y x₀ = 0) (hy'0 : y' x₀ = 0) :
    ∀ x ∈ Set.Icc a b, y x = 0 := by
  let g : ℝ → ℝ := fun x => |1 / p x - q x|
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine ((continuousOn_const.div hp_cont fun x hx => (hp_pos x hx).ne').sub hq_cont).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by positivity
  have hC_ge : ∀ x ∈ Set.Icc a b, |1 / p x - q x| ≤ C := by
    intro x hx
    have h1 : ‖g x‖ ≤ M := hM x hx
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact h1.trans (le_trans (le_max_left M 0) (by linarith))
  let E : ℝ → ℝ := fun x => y x ^ 2 + (p x * y' x) ^ 2
  have hE_nonneg : ∀ x, 0 ≤ E x := fun x => by positivity
  have hE_zero : E x₀ = 0 := by simp [E, hy0, hy'0]
  have hE_deriv : ∀ x ∈ Set.Icc a b,
      HasDerivAt E (2 * y x * (p x * y' x) * (1 / p x - q x)) x := by
    intro x hx
    have hp_ne : p x ≠ 0 := (hp_pos x hx).ne'
    have h1 := (hy_deriv x hx).pow 2
    have h2 := (hy_ode x hx).pow 2
    convert h1.add h2 using 1
    simp only [Nat.cast_ofNat]
    field_simp [hp_ne]
    ring
  have hE_bound : ∀ x ∈ Set.Icc a b,
      |2 * y x * (p x * y' x) * (1 / p x - q x)| ≤ C * E x := by
    intro x hx
    have h_ab : |2 * y x * (p x * y' x)| ≤ E x := by
      have hsq : 0 ≤ (|y x| - |p x * y' x|) ^ 2 := sq_nonneg _
      have habs : 2 * |y x| * |p x * y' x| ≤ y x ^ 2 + (p x * y' x) ^ 2 := by
        nlinarith [sq_abs (y x), sq_abs (p x * y' x)]
      calc
        |2 * y x * (p x * y' x)| = 2 * |y x| * |p x * y' x| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ E x := habs
    calc
      |2 * y x * (p x * y' x) * (1 / p x - q x)|
          = |2 * y x * (p x * y' x)| * |1 / p x - q x| := abs_mul _ _
      _ ≤ E x * C := mul_le_mul h_ab (hC_ge x hx) (abs_nonneg _) (hE_nonneg x)
      _ = C * E x := mul_comm _ _
  have hE_cont : ContinuousOn E (Set.Icc a b) :=
    (hy_cont.pow 2).add ((hp_cont.mul hy'_cont).pow 2)
  have h_right : ∀ x ∈ Set.Icc x₀ b, E x = 0 := by
    intro x hx
    let F : ℝ → ℝ := fun t => Real.exp (-C * (t - x₀)) * E t
    have hF_cont : ContinuousOn F (Set.Icc x₀ b) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        (hE_cont.mono (Set.Icc_subset_Icc hx₀.1 le_rfl))
    let F' : ℝ → ℝ := fun t =>
      (-C * Real.exp (-C * (t - x₀))) * E t +
        Real.exp (-C * (t - x₀)) * (2 * y t * (p t * y' t) * (1 / p t - q t))
    have hF_deriv : ∀ t ∈ Set.Ioo x₀ b, HasDerivAt F (F' t) t := by
      intro t ht
      have ht_ab : t ∈ Set.Icc a b := ⟨hx₀.1.trans ht.1.le, ht.2.le⟩
      have h_exp : HasDerivAt (fun s => Real.exp (-C * (s - x₀)))
          (-C * Real.exp (-C * (t - x₀))) t := by
        have hlin : HasDerivAt (fun s => -C * (s - x₀)) (-C) t := by
          simpa using ((hasDerivAt_id t).sub_const x₀).const_mul (-C)
        simpa [mul_comm] using hlin.exp
      exact h_exp.mul (hE_deriv t ht_ab)
    have hF_nonpos : ∀ t ∈ Set.Ioo x₀ b, F' t ≤ 0 := by
      intro t ht
      have ht_ab : t ∈ Set.Icc a b := ⟨hx₀.1.trans ht.1.le, ht.2.le⟩
      have h_le : 2 * y t * (p t * y' t) * (1 / p t - q t) ≤ C * E t :=
        (abs_le.mp (hE_bound t ht_ab)).2
      have h_exp_pos : 0 < Real.exp (-C * (t - x₀)) := Real.exp_pos _
      calc
        F' t = Real.exp (-C * (t - x₀)) * (2 * y t * (p t * y' t) * (1 / p t - q t) - C * E t) := by
          dsimp [F']
          ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_exp_pos.le (sub_nonpos.mpr h_le)
    have hF_anti : AntitoneOn F (Set.Icc x₀ b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ b) hF_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hF_deriv t ht).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          exact hF_nonpos t ht)
    have hFx_le : F x ≤ F x₀ := hF_anti ⟨le_rfl, hx₀.2⟩ hx hx.1
    have hFx0 : F x₀ = 0 := by simp [F, hE_zero]
    have hFx_nonneg : 0 ≤ F x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
    have hFx_zero : F x = 0 := le_antisymm (hFx_le.trans_eq hFx0) hFx_nonneg
    exact (mul_eq_zero.mp hFx_zero).resolve_left (Real.exp_pos _).ne'
  have h_left : ∀ x ∈ Set.Icc a x₀, E x = 0 := by
    intro x hx
    let F : ℝ → ℝ := fun t => Real.exp (C * (t - x₀)) * E t
    have hF_cont : ContinuousOn F (Set.Icc a x₀) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        (hE_cont.mono (Set.Icc_subset_Icc le_rfl hx₀.2))
    let F' : ℝ → ℝ := fun t =>
      (C * Real.exp (C * (t - x₀))) * E t +
        Real.exp (C * (t - x₀)) * (2 * y t * (p t * y' t) * (1 / p t - q t))
    have hF_deriv : ∀ t ∈ Set.Ioo a x₀, HasDerivAt F (F' t) t := by
      intro t ht
      have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le.trans hx₀.2⟩
      have h_exp : HasDerivAt (fun s => Real.exp (C * (s - x₀)))
          (C * Real.exp (C * (t - x₀))) t := by
        have hlin : HasDerivAt (fun s => C * (s - x₀)) C t := by
          simpa using ((hasDerivAt_id t).sub_const x₀).const_mul C
        simpa [mul_comm] using hlin.exp
      exact h_exp.mul (hE_deriv t ht_ab)
    have hF_nonneg : ∀ t ∈ Set.Ioo a x₀, 0 ≤ F' t := by
      intro t ht
      have ht_ab : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le.trans hx₀.2⟩
      have h_le : -(C * E t) ≤ 2 * y t * (p t * y' t) * (1 / p t - q t) :=
        (abs_le.mp (hE_bound t ht_ab)).1
      have h_exp_pos : 0 < Real.exp (C * (t - x₀)) := Real.exp_pos _
      calc
        0 ≤ Real.exp (C * (t - x₀)) * (C * E t + 2 * y t * (p t * y' t) * (1 / p t - q t)) :=
          mul_nonneg h_exp_pos.le (by linarith)
        _ = F' t := by
          dsimp [F']
          ring
    have hF_mono : MonotoneOn F (Set.Icc a x₀) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a x₀) hF_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hF_deriv t ht).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          exact hF_nonneg t ht)
    have hFx_le : F x ≤ F x₀ := hF_mono hx ⟨hx₀.1, le_rfl⟩ hx.2
    have hFx0 : F x₀ = 0 := by simp [F, hE_zero]
    have hFx_nonneg : 0 ≤ F x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
    have hFx_zero : F x = 0 := le_antisymm (hFx_le.trans_eq hFx0) hFx_nonneg
    exact (mul_eq_zero.mp hFx_zero).resolve_left (Real.exp_pos _).ne'
  intro x hx
  have hEx : E x = 0 := by
    rcases le_or_gt x x₀ with h | h
    · exact h_left x ⟨hx.1, h⟩
    · exact h_right x ⟨h.le, hx.2⟩
  have hy_sq : y x ^ 2 = 0 := by
    have h1 : 0 ≤ y x ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (p x * y' x) ^ 2 := sq_nonneg _
    linarith [show E x = y x ^ 2 + (p x * y' x) ^ 2 from rfl]
  exact sq_eq_zero_iff.mp hy_sq

/-- **Picone's identity**: At any point `x` where `v x ≠ 0`, the Picone function
`W(t) = (u t / v t) * (p₁ t * u' t * v t - p₂ t * u t * v' t)` has derivative
`(p₁ x - p₂ x) * u' x ^ 2 + (q₂ x - q₁ x) * u x ^ 2 + p₂ x * (u' x - u x * v' x / v x) ^ 2`. -/
theorem picone_identity {p₁ p₂ q₁ q₂ u u' v v' : ℝ → ℝ} {x : ℝ}
    (hv_ne : v x ≠ 0)
    (hv_cont : ContinuousAt v x)
    (hu : HasDerivAt u (u' x) x)
    (hp₁u' : HasDerivAt (fun t => p₁ t * u' t) (-q₁ x * u x) x)
    (hv : HasDerivAt v (v' x) x)
    (hp₂v' : HasDerivAt (fun t => p₂ t * v' t) (-q₂ x * v x) x) :
    HasDerivAt (fun t => (u t / v t) * (p₁ t * u' t * v t - p₂ t * u t * v' t))
      ((p₁ x - p₂ x) * u' x ^ 2 + (q₂ x - q₁ x) * u x ^ 2 +
        p₂ x * (u' x - u x * v' x / v x) ^ 2) x := by
  have h_quot : HasDerivAt (fun t => u t ^ 2 / v t)
      ((2 * u x * u' x * v x - u x ^ 2 * v' x) / v x ^ 2) x := by
    have h1 := (hu.pow 2).div hv hv_ne
    convert h1 using 1
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp [hv_ne]
    ring
  have h_diff : HasDerivAt (fun t => u t * (p₁ t * u' t) - (u t ^ 2 / v t) * (p₂ t * v' t))
      ((u' x * (p₁ x * u' x) + u x * (-q₁ x * u x)) -
        (((2 * u x * u' x * v x - u x ^ 2 * v' x) / v x ^ 2) * (p₂ x * v' x) +
          (u x ^ 2 / v x) * (-q₂ x * v x))) x :=
    (hu.mul hp₁u').sub (h_quot.mul hp₂v')
  have h_eq_ev : (fun t => u t * (p₁ t * u' t) - (u t ^ 2 / v t) * (p₂ t * v' t)) =ᶠ[𝓝 x]
      fun t => (u t / v t) * (p₁ t * u' t * v t - p₂ t * u t * v' t) := by
    have h_ne_ev : ∀ᶠ t in 𝓝 x, v t ≠ 0 := hv_cont.eventually_ne hv_ne
    refine h_ne_ev.mono fun t ht => ?_
    field_simp [ht]
  refine (h_diff.congr_of_eventuallyEq h_eq_ev.symm).congr_deriv ?_
  field_simp [hv_ne]
  ring

/-- **Sturm-Picone comparison theorem** (closed interval): If `a < b`, `p₁ ≥ p₂ > 0`, `q₂ ≥ q₁`,
`u` is a nontrivial solution of `(p₁ u')' + q₁ u = 0` on `[a, b]` with `u a = 0` and `u b = 0`,
and `v` is a solution of `(p₂ v')' + q₂ v = 0` on `[a, b]`, then `v` has a zero in `[a, b]`. -/
theorem sturm_picone {a b : ℝ} (hab : a < b)
    {p₁ p₂ q₁ q₂ u u' v v' : ℝ → ℝ}
    (hp₁_le : ∀ x ∈ Set.Icc a b, p₂ x ≤ p₁ x)
    (hp₂_pos : ∀ x ∈ Set.Icc a b, 0 < p₂ x)
    (hq_le : ∀ x ∈ Set.Icc a b, q₁ x ≤ q₂ x)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hv_cont : ContinuousOn v (Set.Icc a b))
    (hv'_cont : ContinuousOn v' (Set.Icc a b))
    (hp₁_cont : ContinuousOn p₁ (Set.Icc a b))
    (hp₂_cont : ContinuousOn p₂ (Set.Icc a b))
    (hu_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p₁ t * u' t) (-q₁ x * u x) x)
    (hv_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p₂ t * v' t) (-q₂ x * v x) x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_nontriv : ∃ x ∈ Set.Icc a b, u x ≠ 0) :
    ∃ c ∈ Set.Icc a b, v c = 0 := by
  by_contra h_no_zero
  push Not at h_no_zero
  let W : ℝ → ℝ := fun x => (u x / v x) * (p₁ x * u' x * v x - p₂ x * u x * v' x)
  have hW_cont : ContinuousOn W (Set.Icc a b) := by
    refine (hu_cont.div hv_cont h_no_zero).mul ?_
    exact ((hp₁_cont.mul hu'_cont).mul hv_cont).sub ((hp₂_cont.mul hu_cont).mul hv'_cont)
  have hW_deriv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt W ((p₁ x - p₂ x) * u' x ^ 2 + (q₂ x - q₁ x) * u x ^ 2 +
        p₂ x * (u' x - u x * v' x / v x) ^ 2) x := by
    intro x hx
    have hx_ab : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hv_ca : ContinuousAt v x := (hv_deriv x hx_ab).continuousAt
    exact picone_identity (h_no_zero x hx_ab) hv_ca
      (hu_deriv x hx_ab) (hu_ode x hx_ab) (hv_deriv x hx_ab) (hv_ode x hx_ab)
  have hW_mono : MonotoneOn W (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hW_cont
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hW_deriv x hx).hasDerivWithinAt)
      (fun x hx => ?_)
    rw [interior_Icc] at hx
    have hx_ab : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have h1 : 0 ≤ (p₁ x - p₂ x) * u' x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hp₁_le x hx_ab)) (sq_nonneg _)
    have h2 : 0 ≤ (q₂ x - q₁ x) * u x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hq_le x hx_ab)) (sq_nonneg _)
    have h3 : 0 ≤ p₂ x * (u' x - u x * v' x / v x) ^ 2 :=
      mul_nonneg (hp₂_pos x hx_ab).le (sq_nonneg _)
    linarith
  have hWa : W a = 0 := by simp [W, hua]
  have hWb : W b = 0 := by simp [W, hub]
  have hW_zero : ∀ x ∈ Set.Icc a b, W x = 0 := by
    intro x hx
    have h1 : W a ≤ W x := hW_mono ⟨le_rfl, hab.le⟩ hx hx.1
    have h2 : W x ≤ W b := hW_mono hx ⟨hab.le, le_rfl⟩ hx.2
    linarith
  have h_uv_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => u t / v t) 0 x := by
    intro x hx
    have hx_ab : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have hW_zero_deriv : HasDerivAt W 0 x := by
      have h_ev : W =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht =>
          hW_zero t ⟨ht.1.le, ht.2.le⟩
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
    have h_sum_zero :
        (p₁ x - p₂ x) * u' x ^ 2 + (q₂ x - q₁ x) * u x ^ 2 +
          p₂ x * (u' x - u x * v' x / v x) ^ 2 = 0 :=
      (hW_deriv x hx).unique hW_zero_deriv
    have h1 : 0 ≤ (p₁ x - p₂ x) * u' x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hp₁_le x hx_ab)) (sq_nonneg _)
    have h2 : 0 ≤ (q₂ x - q₁ x) * u x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hq_le x hx_ab)) (sq_nonneg _)
    have h3 : 0 ≤ p₂ x * (u' x - u x * v' x / v x) ^ 2 :=
      mul_nonneg (hp₂_pos x hx_ab).le (sq_nonneg _)
    have hp2_sq_zero : p₂ x * (u' x - u x * v' x / v x) ^ 2 = 0 := by linarith
    have h_sq_zero : (u' x - u x * v' x / v x) ^ 2 = 0 :=
      (mul_eq_zero.mp hp2_sq_zero).resolve_left (hp₂_pos x hx_ab).ne'
    have h_diff_zero : u' x - u x * v' x / v x = 0 := sq_eq_zero_iff.mp h_sq_zero
    have h_num_zero : u' x * v x - u x * v' x = 0 := by
      have hv_ne : v x ≠ 0 := h_no_zero x hx_ab
      field_simp [hv_ne] at h_diff_zero
      linarith
    have h_div := (hu_deriv x hx_ab).div (hv_deriv x hx_ab) (h_no_zero x hx_ab)
    rwa [h_num_zero, zero_div] at h_div
  have h_uv_cont : ContinuousOn (fun t => u t / v t) (Set.Icc a b) :=
    hu_cont.div hv_cont h_no_zero
  have h_uv_mono : MonotoneOn (fun t => u t / v t) (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) h_uv_cont
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (h_uv_deriv x hx).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have h_uv_anti : AntitoneOn (fun t => u t / v t) (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) h_uv_cont
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (h_uv_deriv x hx).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  obtain ⟨x, hx_ab, hx_ne⟩ := hu_nontriv
  have h_le : u x / v x ≤ u a / v a := h_uv_anti ⟨le_rfl, hab.le⟩ hx_ab hx_ab.1
  have h_ge : u a / v a ≤ u x / v x := h_uv_mono ⟨le_rfl, hab.le⟩ hx_ab hx_ab.1
  have h_div_zero : u x / v x = 0 := by
    have ha : u a / v a = 0 := by simp [hua]
    linarith
  exact hx_ne ((div_eq_zero_iff.mp h_div_zero).resolve_right (h_no_zero x hx_ab))

private lemma picone_tendsto_zero_at_endpoint {a b x₀ : ℝ} (hab : a < b)
    (hx₀ : x₀ ∈ Set.Icc a b) (hx₀_end : x₀ ∉ Set.Ioo a b)
    {p₁ p₂ q₂ u u' v v' : ℝ → ℝ}
    (hp₂_cont : ContinuousOn p₂ (Set.Icc a b))
    (hq₂_cont : ContinuousOn q₂ (Set.Icc a b))
    (hp₂_pos : ∀ x ∈ Set.Icc a b, 0 < p₂ x)
    (hu_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hv_cont : ContinuousOn v (Set.Icc a b))
    (hv'_cont : ContinuousOn v' (Set.Icc a b))
    (hv_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p₂ t * v' t) (-q₂ x * v x) x)
    (hp₁u'_cont : ContinuousWithinAt (fun t => p₁ t * u' t) (Set.Icc a b) x₀)
    (hu_zero : u x₀ = 0)
    (hv_no_oo : ∀ t ∈ Set.Ioo a b, v t ≠ 0)
    (hv_nontriv : ∃ z ∈ Set.Icc a b, v z ≠ 0) :
    Filter.Tendsto (fun t => (u t / v t) * (p₁ t * u' t * v t - p₂ t * u t * v' t))
      (𝓝[Set.Ioo a b] x₀) (𝓝 0) := by
  have h_sub_nhds : 𝓝[Set.Ioo a b] x₀ ≤ 𝓝[Set.Icc a b] x₀ :=
    nhdsWithin_mono x₀ Set.Ioo_subset_Icc_self
  have hu_tendsto : Filter.Tendsto u (𝓝[Set.Ioo a b] x₀) (𝓝 0) := by
    rw [← hu_zero]
    exact (hu_deriv x₀ hx₀).continuousAt.tendsto.mono_left (le_trans h_sub_nhds nhdsWithin_le_nhds)
  have hp₁u'_tendsto : Filter.Tendsto (fun t => p₁ t * u' t) (𝓝[Set.Ioo a b] x₀) (𝓝 (p₁ x₀ * u' x₀)) :=
    hp₁u'_cont.mono_left h_sub_nhds
  have h_first : Filter.Tendsto (fun t => u t * (p₁ t * u' t)) (𝓝[Set.Ioo a b] x₀) (𝓝 0) := by
    simpa using hu_tendsto.mul hp₁u'_tendsto
  have hp₂v'_tendsto : Filter.Tendsto (fun t => p₂ t * v' t) (𝓝[Set.Ioo a b] x₀) (𝓝 (p₂ x₀ * v' x₀)) :=
    (hp₂_cont.mul hv'_cont x₀ hx₀).mono_left h_sub_nhds
  have h_second : Filter.Tendsto (fun t => (u t / v t) * (u t * (p₂ t * v' t)))
      (𝓝[Set.Ioo a b] x₀) (𝓝 0) := by
    by_cases hv0 : v x₀ = 0
    · have hv'0 : v' x₀ ≠ 0 := by
        intro h_zero
        obtain ⟨z, hz_ab, hz_ne⟩ := hv_nontriv
        exact hz_ne (ode_uniqueness_zero hab.le hp₂_cont hq₂_cont hp₂_pos hv_cont hv'_cont
          hv_deriv hv_ode hx₀ hv0 h_zero z hz_ab)
      have h_sub_ne : 𝓝[Set.Ioo a b] x₀ ≤ 𝓝[≠] x₀ :=
        nhdsWithin_mono x₀ fun t ht h_eq => hx₀_end (h_eq ▸ ht)
      have hu_slope : Filter.Tendsto (slope u x₀)
          (𝓝[Set.Ioo a b] x₀) (𝓝 (u' x₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hu_deriv x₀ hx₀)).mono_left h_sub_ne
      have hv_slope : Filter.Tendsto (slope v x₀)
          (𝓝[Set.Ioo a b] x₀) (𝓝 (v' x₀)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hv_deriv x₀ hx₀)).mono_left h_sub_ne
      have h_uv_ratio : Filter.Tendsto (fun t => u t / v t)
          (𝓝[Set.Ioo a b] x₀) (𝓝 (u' x₀ / v' x₀)) := by
        have h_div := hu_slope.div hv_slope hv'0
        refine h_div.congr' ?_
        have h_ne_ev : ∀ᶠ t in 𝓝[Set.Ioo a b] x₀, t ≠ x₀ :=
          h_sub_ne self_mem_nhdsWithin
        filter_upwards [h_ne_ev, self_mem_nhdsWithin] with t ht ht_oo
        have h_sub_ne0 : t - x₀ ≠ 0 := sub_ne_zero.mpr ht
        have h_vt_ne0 : v t ≠ 0 := hv_no_oo t ht_oo
        simp only [Pi.div_apply, slope_def_field, hu_zero, hv0, sub_zero]
        field_simp [h_sub_ne0, h_vt_ne0]
      have h_prod := h_uv_ratio.mul (hu_tendsto.mul hp₂v'_tendsto)
      simpa using h_prod
    · have hv_tendsto : Filter.Tendsto v (𝓝[Set.Ioo a b] x₀) (𝓝 (v x₀)) :=
        (hv_deriv x₀ hx₀).continuousAt.tendsto.mono_left (le_trans h_sub_nhds nhdsWithin_le_nhds)
      have h_uv_ratio : Filter.Tendsto (fun t => u t / v t) (𝓝[Set.Ioo a b] x₀) (𝓝 (0 / v x₀)) :=
        hu_tendsto.div hv_tendsto hv0
      simpa using h_uv_ratio.mul (hu_tendsto.mul hp₂v'_tendsto)
  have h_diff : Filter.Tendsto
      (fun t => u t * (p₁ t * u' t) - (u t / v t) * (u t * (p₂ t * v' t)))
      (𝓝[Set.Ioo a b] x₀) (𝓝 0) := by
    simpa [sub_zero] using h_first.sub h_second
  refine h_diff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  field_simp [hv_no_oo t ht]

/-- **Sturm-Picone comparison theorem** (strict / open-interval version): If `v` has no zero in
the open interval `(a, b)`, then `u` is a nonzero constant multiple of `v` on `[a, b]`, and
`(p₁ x - p₂ x) * u' x ^ 2 = 0` and `(q₂ x - q₁ x) * u x ^ 2 = 0` on `(a, b)`. -/
theorem sturm_picone_strict {a b : ℝ} (hab : a < b)
    {p₁ p₂ q₁ q₂ u u' v v' : ℝ → ℝ}
    (hp₁_le : ∀ x ∈ Set.Icc a b, p₂ x ≤ p₁ x)
    (hp₂_pos : ∀ x ∈ Set.Icc a b, 0 < p₂ x)
    (hq_le : ∀ x ∈ Set.Icc a b, q₁ x ≤ q₂ x)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hv_cont : ContinuousOn v (Set.Icc a b))
    (hv'_cont : ContinuousOn v' (Set.Icc a b))
    (hp₁_cont : ContinuousOn p₁ (Set.Icc a b))
    (hp₂_cont : ContinuousOn p₂ (Set.Icc a b))
    (hq₂_cont : ContinuousOn q₂ (Set.Icc a b))
    (hu_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p₁ t * u' t) (-q₁ x * u x) x)
    (hv_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p₂ t * v' t) (-q₂ x * v x) x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_nontriv : ∃ x ∈ Set.Icc a b, u x ≠ 0)
    (hv_no_oo : ∀ x ∈ Set.Ioo a b, v x ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ x ∈ Set.Icc a b, u x = c * v x) ∧
      (∀ x ∈ Set.Ioo a b, (p₁ x - p₂ x) * u' x ^ 2 = 0 ∧ (q₂ x - q₁ x) * u x ^ 2 = 0) := by
  let W : ℝ → ℝ := fun x => (u x / v x) * (p₁ x * u' x * v x - p₂ x * u x * v' x)
  have hW_cont : ContinuousOn W (Set.Ioo a b) := by
    refine (hu_cont.mono Set.Ioo_subset_Icc_self |>.div
      (hv_cont.mono Set.Ioo_subset_Icc_self) hv_no_oo).mul ?_
    exact (((hp₁_cont.mul hu'_cont).mul hv_cont).sub ((hp₂_cont.mul hu_cont).mul hv'_cont)).mono
      Set.Ioo_subset_Icc_self
  have hW_deriv : ∀ x ∈ Set.Ioo a b,
      HasDerivAt W ((p₁ x - p₂ x) * u' x ^ 2 + (q₂ x - q₁ x) * u x ^ 2 +
        p₂ x * (u' x - u x * v' x / v x) ^ 2) x := by
    intro x hx
    have hx_ab : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    exact picone_identity (hv_no_oo x hx) (hv_deriv x hx_ab).continuousAt
      (hu_deriv x hx_ab) (hu_ode x hx_ab) (hv_deriv x hx_ab) (hv_ode x hx_ab)
  have hW_mono : MonotoneOn W (Set.Ioo a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) hW_cont
      (fun x hx => by
        rw [interior_Ioo] at hx
        exact (hW_deriv x hx).hasDerivWithinAt)
      (fun x hx => ?_)
    rw [interior_Ioo] at hx
    have hx_ab : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have h1 : 0 ≤ (p₁ x - p₂ x) * u' x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hp₁_le x hx_ab)) (sq_nonneg _)
    have h2 : 0 ≤ (q₂ x - q₁ x) * u x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hq_le x hx_ab)) (sq_nonneg _)
    have h3 : 0 ≤ p₂ x * (u' x - u x * v' x / v x) ^ 2 :=
      mul_nonneg (hp₂_pos x hx_ab).le (sq_nonneg _)
    linarith
  let mid : ℝ := (a + b) / 2
  have hmid_oo : mid ∈ Set.Ioo a b := ⟨show a < (a + b) / 2 by linarith,
    show (a + b) / 2 < b by linarith⟩
  have hv_nontriv : ∃ z ∈ Set.Icc a b, v z ≠ 0 :=
    ⟨mid, ⟨hmid_oo.1.le, hmid_oo.2.le⟩, hv_no_oo mid hmid_oo⟩
  have hW_lim_a : Filter.Tendsto W (𝓝[Set.Ioo a b] a) (𝓝 0) :=
    picone_tendsto_zero_at_endpoint hab ⟨le_rfl, hab.le⟩ (fun h => lt_irrefl a h.1)
      hp₂_cont hq₂_cont hp₂_pos hu_deriv hv_cont hv'_cont hv_deriv hv_ode
      ((hp₁_cont.mul hu'_cont) a ⟨le_rfl, hab.le⟩) hua hv_no_oo hv_nontriv
  have hW_lim_b : Filter.Tendsto W (𝓝[Set.Ioo a b] b) (𝓝 0) :=
    picone_tendsto_zero_at_endpoint hab ⟨hab.le, le_rfl⟩ (fun h => lt_irrefl b h.2)
      hp₂_cont hq₂_cont hp₂_pos hu_deriv hv_cont hv'_cont hv_deriv hv_ode
      ((hp₁_cont.mul hu'_cont) b ⟨hab.le, le_rfl⟩) hub hv_no_oo hv_nontriv
  have : (𝓝[Set.Ioo a b] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  have : (𝓝[Set.Ioo a b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)
  have hW_zero : ∀ x ∈ Set.Ioo a b, W x = 0 := by
    intro x hx
    have h_le : 0 ≤ W x := by
      have h_ev : ∀ᶠ t in 𝓝[Set.Ioo a b] a, t < x :=
        nhdsWithin_le_nhds (Iio_mem_nhds hx.1)
      have h_ev2 : ∀ᶠ t in 𝓝[Set.Ioo a b] a, W t ≤ W x := by
        filter_upwards [self_mem_nhdsWithin, h_ev] with t ht htx
        exact hW_mono ht hx htx.le
      exact le_of_tendsto hW_lim_a h_ev2
    have h_ge : W x ≤ 0 := by
      have h_ev : ∀ᶠ t in 𝓝[Set.Ioo a b] b, x < t :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hx.2)
      have h_ev2 : ∀ᶠ t in 𝓝[Set.Ioo a b] b, W x ≤ W t := by
        filter_upwards [self_mem_nhdsWithin, h_ev] with t ht hxt
        exact hW_mono hx ht hxt.le
      exact ge_of_tendsto hW_lim_b h_ev2
    linarith
  have h_deriv_zero : ∀ x ∈ Set.Ioo a b,
      (p₁ x - p₂ x) * u' x ^ 2 + (q₂ x - q₁ x) * u x ^ 2 +
        p₂ x * (u' x - u x * v' x / v x) ^ 2 = 0 := by
    intro x hx
    have hW_zero_deriv : HasDerivAt W 0 x := by
      have h_ev : W =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hW_zero
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev
    exact (hW_deriv x hx).unique hW_zero_deriv
  have h_uv_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => u t / v t) 0 x := by
    intro x hx
    have hx_ab : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
    have h_sum_zero := h_deriv_zero x hx
    have h1 : 0 ≤ (p₁ x - p₂ x) * u' x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hp₁_le x hx_ab)) (sq_nonneg _)
    have h2 : 0 ≤ (q₂ x - q₁ x) * u x ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hq_le x hx_ab)) (sq_nonneg _)
    have h3 : 0 ≤ p₂ x * (u' x - u x * v' x / v x) ^ 2 :=
      mul_nonneg (hp₂_pos x hx_ab).le (sq_nonneg _)
    have hp2_sq_zero : p₂ x * (u' x - u x * v' x / v x) ^ 2 = 0 := by linarith
    have h_sq_zero : (u' x - u x * v' x / v x) ^ 2 = 0 :=
      (mul_eq_zero.mp hp2_sq_zero).resolve_left (hp₂_pos x hx_ab).ne'
    have h_diff_zero : u' x - u x * v' x / v x = 0 := sq_eq_zero_iff.mp h_sq_zero
    have h_num_zero : u' x * v x - u x * v' x = 0 := by
      have hv_ne : v x ≠ 0 := hv_no_oo x hx
      field_simp [hv_ne] at h_diff_zero
      linarith
    have h_div := (hu_deriv x hx_ab).div (hv_deriv x hx_ab) (hv_no_oo x hx)
    rwa [h_num_zero, zero_div] at h_div
  have h_uv_cont : ContinuousOn (fun t => u t / v t) (Set.Ioo a b) :=
    (hu_cont.mono Set.Ioo_subset_Icc_self).div (hv_cont.mono Set.Ioo_subset_Icc_self) hv_no_oo
  have h_uv_mono : MonotoneOn (fun t => u t / v t) (Set.Ioo a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo a b) h_uv_cont
      (fun x hx => by
        rw [interior_Ioo] at hx
        exact (h_uv_deriv x hx).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have h_uv_anti : AntitoneOn (fun t => u t / v t) (Set.Ioo a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo a b) h_uv_cont
      (fun x hx => by
        rw [interior_Ioo] at hx
        exact (h_uv_deriv x hx).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  let c : ℝ := u mid / v mid
  have h_uv_const : ∀ x ∈ Set.Ioo a b, u x / v x = c := by
    intro x hx
    rcases le_or_gt x mid with h | h
    · exact le_antisymm (h_uv_mono hx hmid_oo h) (h_uv_anti hx hmid_oo h)
    · exact le_antisymm (h_uv_anti hmid_oo hx h.le) (h_uv_mono hmid_oo hx h.le)
  have hu_eq_oo : ∀ x ∈ Set.Ioo a b, u x = c * v x := by
    intro x hx
    exact ((div_eq_iff (hv_no_oo x hx)).mp (h_uv_const x hx))
  have hu_eq_cc : ∀ x ∈ Set.Icc a b, u x = c * v x := by
    intro x hx
    have h_closed : IsClosed {t ∈ Set.Icc a b | u t - c * v t = 0} :=
      (hu_cont.sub (continuousOn_const.mul hv_cont)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have h_sub : Set.Ioo a b ⊆ {t ∈ Set.Icc a b | u t - c * v t = 0} := fun t ht =>
      ⟨⟨ht.1.le, ht.2.le⟩, sub_eq_zero.mpr (hu_eq_oo t ht)⟩
    have hx_clos : x ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact hx
    have hx_mem := h_closed.closure_subset_iff.mpr h_sub hx_clos
    exact sub_eq_zero.mp hx_mem.2
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨x, hx_ab, hx_ne⟩ := hu_nontriv
    exact hx_ne (by simpa [hc0] using hu_eq_cc x hx_ab)
  refine ⟨c, hc_ne, hu_eq_cc, fun x hx => ?_⟩
  have hx_ab : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
  have h_sum_zero := h_deriv_zero x hx
  have h1 : 0 ≤ (p₁ x - p₂ x) * u' x ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hp₁_le x hx_ab)) (sq_nonneg _)
  have h2 : 0 ≤ (q₂ x - q₁ x) * u x ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hq_le x hx_ab)) (sq_nonneg _)
  have h3 : 0 ≤ p₂ x * (u' x - u x * v' x / v x) ^ 2 :=
    mul_nonneg (hp₂_pos x hx_ab).le (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- **Sturm separation theorem**: If `u` and `v` are two solutions of `(p y')' + q y = 0` on
`[a, b]` (`a < b`) that are not proportional on `[a, b]`, and `u a = u b = 0` with `u`
nontrivial, then `v` has a zero in the open interval `(a, b)`. -/
theorem sturm_separation {a b : ℝ} (hab : a < b)
    {p q u u' v v' : ℝ → ℝ}
    (hp_pos : ∀ x ∈ Set.Icc a b, 0 < p x)
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hv_cont : ContinuousOn v (Set.Icc a b))
    (hv'_cont : ContinuousOn v' (Set.Icc a b))
    (hp_cont : ContinuousOn p (Set.Icc a b))
    (hq_cont : ContinuousOn q (Set.Icc a b))
    (hu_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p t * u' t) (-q x * u x) x)
    (hv_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv_ode : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t => p t * v' t) (-q x * v x) x)
    (hua : u a = 0) (hub : u b = 0)
    (hu_nontriv : ∃ x ∈ Set.Icc a b, u x ≠ 0)
    (h_not_prop : ∀ c : ℝ, ∃ x ∈ Set.Icc a b, u x ≠ c * v x) :
    ∃ c ∈ Set.Ioo a b, v c = 0 := by
  by_contra h_no_oo
  push Not at h_no_oo
  obtain ⟨c, _, hc_eq, _⟩ := sturm_picone_strict hab (fun _ _ => le_rfl) hp_pos
    (fun _ _ => le_rfl) hu_cont hu'_cont hv_cont hv'_cont hp_cont hp_cont hq_cont
    hu_deriv hu_ode hv_deriv hv_ode hua hub hu_nontriv h_no_oo
  obtain ⟨x, hx, hx_ne⟩ := h_not_prop c
  exact hx_ne (hc_eq x hx)

end SturmPicone
