/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math Swarm
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lyapunov-Malkin Theorem

This file formalizes the Lyapunov-Malkin theorem for critical ODE systems of the form
`x'(t) = A (x t) + X (x t) (y t)`, `y'(t) = Y (x t) (y t)` on real inner product spaces `E, F`:
1. `A : E →L[ℝ] E` admits a symmetric positive-definite Lyapunov operator `P : E →L[ℝ] E`
   satisfying `⟪A u, P u⟫ + ⟪u, P (A u)⟫ = -⟪u, Q u⟫` with `Q` coercive.
2. The nonlinear perturbations satisfy `‖X u v‖, ‖Y u v‖ ≤ M * ‖u‖ * (‖u‖ + ‖v‖)` on a
   neighborhood of `(0, 0)`.

Then:
- The equilibrium `(0, 0)` is **Lyapunov stable**.
- For sufficiently small initial data `(x 0, y 0)`, `x(t)` decays **exponentially** to `0`.
- If `F` is complete, `y(t)` **converges** to a finite limit `y_∞` as `t → ∞`.
-/

public section

namespace LyapunovMalkin

open scoped RealInnerProductSpace
open Filter Topology

/-- Helper: if `HasDerivAt y (y' t) t` and `HasDerivAt g (g' t) t` on `[a, b]` with
`‖y' t‖ ≤ g' t` for all `t ∈ [a, b]`, then `‖y b - y a‖ ≤ g b - g a`. -/
lemma norm_sub_le_sub_of_norm_hasDerivAt_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {y y' : ℝ → F} {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy : ∀ t ∈ Set.Icc a b, HasDerivAt y (y' t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Set.Icc a b, ‖y' t‖ ≤ g' t) :
    ‖y b - y a‖ ≤ g b - g a := by
  by_cases h_eq : y b = y a
  · rw [h_eq, sub_self, norm_zero]
    have hg_mono : MonotoneOn g (Set.Icc a b) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt
      · intro t ht
        have ht' := interior_subset ht
        exact le_trans (norm_nonneg _) (hle t ht')
    exact sub_nonneg.mpr (hg_mono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  · have h_pos : 0 < ‖y b - y a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)
    let v : F := (‖y b - y a‖⁻¹) • (y b - y a)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h_pos), inv_mul_cancel₀ h_pos.ne']
    let φ : ℝ → ℝ := fun t => ⟪y t, v⟫ - g t
    have hφ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt φ (⟪y' t, v⟫ - g' t) t := fun t ht =>
      ((hy t ht).inner ℝ (hasDerivAt_const t v)).sub (hg t ht) |>.congr_deriv (by simp)
    have hφ_anti : AntitoneOn φ (Set.Icc a b) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      · exact fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hφ_deriv t (interior_subset ht)).hasDerivWithinAt
      · intro t ht
        have ht' := interior_subset ht
        have hcs : ⟪y' t, v⟫ ≤ ‖y' t‖ * ‖v‖ := real_inner_le_norm (y' t) v
        rw [hv_norm, mul_one] at hcs
        linarith [hle t ht']
    have hφ_le := hφ_anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have h_inner : ⟪y b - y a, v⟫ = ‖y b - y a‖ := by
      dsimp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ h_pos.ne', one_mul]
    rw [← h_inner, inner_sub_left]
    linarith [hφ_le]

/-- Lyapunov stability and exponential decay of `x(t)` on `[0, T]` under boundedness of
`(x, y)` in a small ball. -/
lemma lyapunov_malkin_on_Icc {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A P Q : E →L[ℝ] E} {c₁ c₂ q : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q)
    (hP_symm : ∀ u v : E, ⟪P u, v⟫ = ⟪u, P v⟫)
    (hP_coercive : ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ ⟪u, P u⟫ ∧ ⟪u, P u⟫ ≤ c₂ * ‖u‖ ^ 2)
    (hQ_coercive : ∀ u : E, q * ‖u‖ ^ 2 ≤ ⟪u, Q u⟫)
    (hLyap : ∀ u : E, ⟪A u, P u⟫ + ⟪u, P (A u)⟫ = -⟪u, Q u⟫)
    {X : E → F → E} {Y : E → F → F} {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r)
    (hr_small : 4 * ‖P‖ * M * r ≤ q / 2)
    (hX : ∀ u : E, ∀ v : F, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖X u v‖ ≤ M * ‖u‖ * (‖u‖ + ‖v‖))
    (hY : ∀ u : E, ∀ v : F, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖Y u v‖ ≤ M * ‖u‖ * (‖u‖ + ‖v‖))
    {x : ℝ → E} {y : ℝ → F} {T : ℝ} (hT : 0 ≤ T)
    (hx_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (A (x t) + X (x t) (y t)) t)
    (hy_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (Y (x t) (y t)) t)
    (hx_bd : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ r)
    (hy_bd : ∀ t ∈ Set.Icc 0 T, ‖y t‖ ≤ r) :
    let α := q / (2 * c₂)
    (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t)) ∧
    (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, t₁ ≤ t₂ →
      ‖y t₂ - y t₁‖ ≤
        (4 * M * r * Real.sqrt (c₂ / c₁) * ‖x 0‖ / α) *
          (Real.exp (-(α / 2) * t₁) - Real.exp (-(α / 2) * t₂))) := by
  intro α
  have hα : 0 < α := div_pos hq (by linarith)
  let V : ℝ → ℝ := fun t => ⟪x t, P (x t)⟫
  let W : ℝ → ℝ := fun t => V t * Real.exp (α * t)
  have hV_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt V (⟪A (x t) + X (x t) (y t), P (x t)⟫ + ⟪x t, P (A (x t) + X (x t) (y t))⟫) t := by
    intro t ht
    have hx_t := hx_deriv t ht
    have hPx_t : HasDerivAt (fun s => P (x s)) (P (A (x t) + X (x t) (y t))) t :=
      P.hasFDerivAt.comp_hasDerivAt t hx_t
    exact (hx_t.inner ℝ hPx_t).congr_deriv (add_comm _ _)
  have hW_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt W
        ((⟪A (x t) + X (x t) (y t), P (x t)⟫ + ⟪x t, P (A (x t) + X (x t) (y t))⟫ + α * V t) *
          Real.exp (α * t)) t := by
    intro t ht
    have h_exp : HasDerivAt (fun s => Real.exp (α * s)) (α * Real.exp (α * t)) t := by
      have h1 : HasDerivAt (fun s => α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      exact ((Real.hasDerivAt_exp (α * t)).comp t h1).congr_deriv (by ring)
    exact ((hV_deriv t ht).mul h_exp).congr_deriv (by ring)
  have hW_anti : AntitoneOn W (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    · exact fun t ht => (hW_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hW_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have h_inner_eq : ⟪A (x t) + X (x t) (y t), P (x t)⟫ + ⟪x t, P (A (x t) + X (x t) (y t))⟫ =
          -⟪x t, Q (x t)⟫ + 2 * ⟪X (x t) (y t), P (x t)⟫ := by
        rw [inner_add_left, map_add, inner_add_right]
        linarith [hLyap (x t), hP_symm (x t) (X (x t) (y t)),
          real_inner_comm (x t) (P (X (x t) (y t))),
          real_inner_comm (X (x t) (y t)) (P (x t))]
      have h_X_bd : 2 * ⟪X (x t) (y t), P (x t)⟫ ≤ (q / 2) * ‖x t‖ ^ 2 := by
        have hcs : ⟪X (x t) (y t), P (x t)⟫ ≤ ‖X (x t) (y t)‖ * ‖P (x t)‖ :=
          real_inner_le_norm _ _
        have hP_le : ‖P (x t)‖ ≤ ‖P‖ * ‖x t‖ := P.le_opNorm (x t)
        have hX_le : ‖X (x t) (y t)‖ ≤ M * ‖x t‖ * (‖x t‖ + ‖y t‖) :=
          hX (x t) (y t) (hx_bd t ht') (hy_bd t ht')
        have hsum_le : ‖x t‖ + ‖y t‖ ≤ 2 * r := by linarith [hx_bd t ht', hy_bd t ht']
        have h_prod : ‖X (x t) (y t)‖ * ‖P (x t)‖ ≤ 2 * ‖P‖ * M * r * ‖x t‖ ^ 2 := by
          calc
            ‖X (x t) (y t)‖ * ‖P (x t)‖
                ≤ (M * ‖x t‖ * (‖x t‖ + ‖y t‖)) * (‖P‖ * ‖x t‖) :=
              mul_le_mul hX_le hP_le (norm_nonneg _)
                (mul_nonneg (mul_nonneg hM (norm_nonneg _)) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
            _ ≤ (M * ‖x t‖ * (2 * r)) * (‖P‖ * ‖x t‖) := by
              gcongr
            _ = 2 * ‖P‖ * M * r * ‖x t‖ ^ 2 := by ring
        have h_mul : 2 * ⟪X (x t) (y t), P (x t)⟫ ≤ (4 * ‖P‖ * M * r) * ‖x t‖ ^ 2 := by linarith
        exact le_trans h_mul (mul_le_mul_of_nonneg_right hr_small (sq_nonneg _))
      have hV_le : α * V t ≤ (q / 2) * ‖x t‖ ^ 2 := by
        have h1 : V t ≤ c₂ * ‖x t‖ ^ 2 := (hP_coercive (x t)).2
        have h2 : α * V t ≤ α * (c₂ * ‖x t‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hα.le
        have h3 : α * (c₂ * ‖x t‖ ^ 2) = (q / 2) * ‖x t‖ ^ 2 := by
          dsimp only [α]
          field_simp [hc₂.ne']
        linarith
      have hQ_ge := hQ_coercive (x t)
      have h_bracket : ⟪A (x t) + X (x t) (y t), P (x t)⟫ + ⟪x t, P (A (x t) + X (x t) (y t))⟫ + α * V t ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg h_bracket (Real.exp_pos _).le
  have hx_bound : ∀ t ∈ Set.Icc 0 T,
      ‖x t‖ ≤ Real.sqrt (c₂ / c₁) * ‖x 0‖ * Real.exp (-(α / 2) * t) := by
    intro t ht
    have hW_le : W t ≤ W 0 := hW_anti ⟨le_rfl, hT⟩ ht ht.1
    have hV_le : V t ≤ V 0 * Real.exp (-α * t) := by
      have hW0 : W 0 = V 0 := by simp [W]
      rw [hW0] at hW_le
      have hexp_pos : 0 < Real.exp (α * t) := Real.exp_pos _
      calc
        V t = (V t * Real.exp (α * t)) * Real.exp (-α * t) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
        _ ≤ V 0 * Real.exp (-α * t) := mul_le_mul_of_nonneg_right hW_le (Real.exp_pos _).le
    have hx_sq : ‖x t‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0‖ ^ 2 * Real.exp (-α * t) := by
      have h1 : c₁ * ‖x t‖ ^ 2 ≤ V t := (hP_coercive (x t)).1
      have h2 : V 0 ≤ c₂ * ‖x 0‖ ^ 2 := (hP_coercive (x 0)).2
      have h3 : c₁ * ‖x t‖ ^ 2 ≤ c₂ * ‖x 0‖ ^ 2 * Real.exp (-α * t) :=
        le_trans h1 (le_trans hV_le (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le))
      have h4 : c₁ * ((c₂ / c₁) * ‖x 0‖ ^ 2 * Real.exp (-α * t)) =
          c₂ * ‖x 0‖ ^ 2 * Real.exp (-α * t) := by
        field_simp [hc₁.ne']
      exact le_of_mul_le_mul_left (le_trans h3 h4.ge) hc₁
    have h_sqrt := Real.sqrt_le_sqrt hx_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (mul_nonneg (div_pos hc₂ hc₁).le (sq_nonneg _)),
      Real.sqrt_mul (div_pos hc₂ hc₁).le, Real.sqrt_sq (norm_nonneg _)] at h_sqrt
    have hexp_sqrt : Real.sqrt (Real.exp (-α * t)) = Real.exp (-(α / 2) * t) := by
      rw [← Real.exp_half (-α * t)]
      congr 1
      ring
    rwa [hexp_sqrt] at h_sqrt
  refine ⟨hx_bound, fun t₁ ht₁ t₂ ht₂ ht₁₂ => ?_⟩
  let C₁ := Real.sqrt (c₂ / c₁)
  let K := 2 * M * r * C₁ * ‖x 0‖
  let g : ℝ → ℝ := fun t => -(2 * K / α) * Real.exp (-(α / 2) * t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (K * Real.exp (-(α / 2) * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s => -(α / 2) * s) (-(α / 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(α / 2))
    have h2 : HasDerivAt (fun s => Real.exp (-(α / 2) * s))
        (Real.exp (-(α / 2) * t) * (-(α / 2))) t :=
      (Real.hasDerivAt_exp (-(α / 2) * t)).comp t h1
    refine (h2.const_mul (-(2 * K / α))).congr_deriv ?_
    field_simp [hα.ne']
  have hle : ∀ t ∈ Set.Icc t₁ t₂, ‖Y (x t) (y t)‖ ≤ K * Real.exp (-(α / 2) * t) := by
    intro t ht
    have ht0T : t ∈ Set.Icc 0 T := ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩
    have h1 : ‖Y (x t) (y t)‖ ≤ M * ‖x t‖ * (‖x t‖ + ‖y t‖) :=
      hY (x t) (y t) (hx_bd t ht0T) (hy_bd t ht0T)
    have h2 : ‖x t‖ + ‖y t‖ ≤ 2 * r := by linarith [hx_bd t ht0T, hy_bd t ht0T]
    have h3 : ‖x t‖ ≤ C₁ * ‖x 0‖ * Real.exp (-(α / 2) * t) := hx_bound t ht0T
    calc
      ‖Y (x t) (y t)‖ ≤ M * ‖x t‖ * (2 * r) := by
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM (norm_nonneg _)))
      _ = 2 * M * r * ‖x t‖ := by ring
      _ ≤ 2 * M * r * (C₁ * ‖x 0‖ * Real.exp (-(α / 2) * t)) := by
        gcongr
      _ = K * Real.exp (-(α / 2) * t) := by ring
  have h_sub := norm_sub_le_sub_of_norm_hasDerivAt_le ht₁₂
    (fun t ht => hy_deriv t ⟨le_trans ht₁.1 ht.1, le_trans ht.2 ht₂.2⟩)
    (fun t _ => hg_deriv t) hle
  have h_alg : g t₂ - g t₁ =
      (4 * M * r * C₁ * ‖x 0‖ / α) * (Real.exp (-(α / 2) * t₁) - Real.exp (-(α / 2) * t₂)) := by
    dsimp only [g, K]
    ring
  rwa [h_alg] at h_sub

/-- **Lyapunov-Malkin Theorem**: For a critical ODE system `x' = A x + X(x, y)`, `y' = Y(x, y)`
where `A` satisfies the Lyapunov equation `Aᵀ P + P A = -Q` (`P, Q` symmetric/coercive) and
`‖X(x, y)‖, ‖Y(x, y)‖ ≤ M ‖x‖ (‖x‖ + ‖y‖)` near `(0, 0)`:
1. The equilibrium `(0, 0)` is Lyapunov stable.
2. For small initial data, `x(t)` decays exponentially to `0` as `t → ∞`.
3. If `F` is complete, `y(t)` converges to a finite limit `y_∞` as `t → ∞`. -/
theorem lyapunov_malkin {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {A P Q : E →L[ℝ] E} {c₁ c₂ q : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq : 0 < q)
    (hP_symm : ∀ u v : E, ⟪P u, v⟫ = ⟪u, P v⟫)
    (hP_coercive : ∀ u : E, c₁ * ‖u‖ ^ 2 ≤ ⟪u, P u⟫ ∧ ⟪u, P u⟫ ≤ c₂ * ‖u‖ ^ 2)
    (hQ_coercive : ∀ u : E, q * ‖u‖ ^ 2 ≤ ⟪u, Q u⟫)
    (hLyap : ∀ u : E, ⟪A u, P u⟫ + ⟪u, P (A u)⟫ = -⟪u, Q u⟫)
    {X : E → F → E} {Y : E → F → F} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R)
    (hX : ∀ u : E, ∀ v : F, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖X u v‖ ≤ M * ‖u‖ * (‖u‖ + ‖v‖))
    (hY : ∀ u : E, ∀ v : F, ‖u‖ ≤ R → ‖v‖ ≤ R → ‖Y u v‖ ≤ M * ‖u‖ * (‖u‖ + ‖v‖)) :
    ∃ (r δ₀ γ C₁ : ℝ), 0 < r ∧ 0 < δ₀ ∧ 0 < γ ∧ 0 < C₁ ∧
      ∀ (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x : ℝ → E) (y : ℝ → F),
          (∀ t ≥ 0, HasDerivAt x (A (x t) + X (x t) (y t)) t) →
          (∀ t ≥ 0, HasDerivAt y (Y (x t) (y t)) t) →
          ‖x 0‖ < δ → ‖y 0‖ < δ →
            (∀ t ≥ 0, ‖x t‖ < ε ∧ ‖y t‖ < ε) ∧
            (∀ t ≥ 0, ‖x t‖ ≤ C₁ * ‖x 0‖ * Real.exp (-γ * t)) ∧
            (∃ y_inf : F, Tendsto y atTop (nhds y_inf)) := by
  let α := q / (2 * c₂)
  have hα : 0 < α := div_pos hq (by linarith)
  let r := min R (q / (8 * (‖P‖ + 1) * (M + 1)))
  have hr : 0 < r := lt_min hR (div_pos hq (by positivity))
  have hr_R : r ≤ R := min_le_left _ _
  have hr_small : 4 * ‖P‖ * M * r ≤ q / 2 := by
    have hr_le : r ≤ q / (8 * (‖P‖ + 1) * (M + 1)) := min_le_right _ _
    have h_pos_den : 0 < 8 * (‖P‖ + 1) * (M + 1) := by positivity
    have h1 : 4 * ‖P‖ * M * r ≤ 4 * ‖P‖ * M * (q / (8 * (‖P‖ + 1) * (M + 1))) :=
      mul_le_mul_of_nonneg_left hr_le (by positivity)
    have h2 : 4 * ‖P‖ * M ≤ 4 * (‖P‖ + 1) * (M + 1) := by
      have hp : 0 ≤ ‖P‖ := norm_nonneg _
      nlinarith
    have h3 : 4 * ‖P‖ * M * (q / (8 * (‖P‖ + 1) * (M + 1))) ≤
        4 * (‖P‖ + 1) * (M + 1) * (q / (8 * (‖P‖ + 1) * (M + 1))) :=
      mul_le_mul_of_nonneg_right h2 (div_nonneg hq.le h_pos_den.le)
    have h4 : 4 * (‖P‖ + 1) * (M + 1) * (q / (8 * (‖P‖ + 1) * (M + 1))) = q / 2 := by
      field_simp [h_pos_den.ne']
      ring
    linarith
  let C₁ := Real.sqrt (c₂ / c₁)
  have hC₁ : 0 < C₁ := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  let C₀ := 4 * M * r * C₁ / α
  have hC₀ : 0 ≤ C₀ := by positivity
  let γ := α / 2
  have hγ : 0 < γ := by positivity
  refine ⟨r, r / (2 * (1 + C₁ + C₀)), γ, C₁, hr, by positivity, hγ, hC₁, fun ε hε => ?_⟩
  let ε' := min ε r
  have hε' : 0 < ε' := lt_min hε hr
  let δ := ε' / (2 * (1 + C₁ + C₀))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun x y hx_deriv hy_deriv hx0 hy0 => ?_⟩
  have h_stay : ∀ t ≥ 0, ‖x t‖ < ε' ∧ ‖y t‖ < ε' := by
    by_contra h_exit
    push Not at h_exit
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ (ε' ≤ ‖x t‖ ∨ ε' ≤ ‖y t‖)}
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht0, h_or⟩ := h_exit
      rcases lt_or_ge ‖x t‖ ε' with hx_lt | hx_ge
      · exact ⟨t, ht0, Or.inr (h_or hx_lt)⟩
      · exact ⟨t, ht0, Or.inl hx_ge⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
    have hS_closed : IsClosed S := by
      have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht =>
        (hx_deriv t ht).continuousAt.continuousWithinAt
      have hy_cont : ContinuousOn y (Set.Ici 0) := fun t ht =>
        (hy_deriv t ht).continuousAt.continuousWithinAt
      have hS_eq : S = (Set.Ici 0 ∩ (fun t => ‖x t‖) ⁻¹' Set.Ici ε') ∪
          (Set.Ici 0 ∩ (fun t => ‖y t‖) ⁻¹' Set.Ici ε') := by
        ext t; simp [S, and_or_left]
      rw [hS_eq]
      refine IsClosed.union ?_ ?_
      · exact hx_cont.norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
      · exact hy_cont.norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    let T := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hT_nonneg : 0 ≤ T := hT_mem.1
    have h_lt_T : ∀ t ∈ Set.Ico 0 T, ‖x t‖ < ε' ∧ ‖y t‖ < ε' := by
      intro t ht
      by_contra h_not
      have ht_mem : t ∈ S := by
        rcases lt_or_ge ‖x t‖ ε' with hx_lt | hx_ge
        · exact ⟨ht.1, Or.inr (not_lt.mp fun hy_lt => h_not ⟨hx_lt, hy_lt⟩)⟩
        · exact ⟨ht.1, Or.inl hx_ge⟩
      exact not_lt_of_ge (csInf_le hS_bdd ht_mem) ht.2
    have h_le_T : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ r ∧ ‖y t‖ ≤ r := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · by_cases hT0 : T = 0
        · rw [hT0]
          have h1 : δ < ε' := by
            rw [div_lt_iff₀ (by positivity)]
            nlinarith [hε', hC₁, hC₀]
          exact ⟨le_trans (le_trans hx0.le h1.le) (min_le_right _ _),
            le_trans (le_trans hy0.le h1.le) (min_le_right _ _)⟩
        · have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
          have hx_cont : ContinuousAt x T := (hx_deriv T hT_nonneg).continuousAt
          have hy_cont : ContinuousAt y T := (hy_deriv T hT_nonneg).continuousAt
          have hx_lim : Tendsto (fun t => ‖x t‖) (nhdsWithin T (Set.Iio T)) (nhds ‖x T‖) :=
            hx_cont.norm.continuousWithinAt
          have hy_lim : Tendsto (fun t => ‖y t‖) (nhdsWithin T (Set.Iio T)) (nhds ‖y T‖) :=
            hy_cont.norm.continuousWithinAt
          have hx_ev : ∀ᶠ t in nhdsWithin T (Set.Iio T), ‖x t‖ ≤ ε' := by
            filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht_Ioo
            exact (h_lt_T t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).1.le
          have hy_ev : ∀ᶠ t in nhdsWithin T (Set.Iio T), ‖y t‖ ≤ ε' := by
            filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht_Ioo
            exact (h_lt_T t ⟨ht_Ioo.1.le, ht_Ioo.2⟩).2.le
          have : (nhdsWithin T (Set.Iio T)).NeBot := nhdsWithin_Iio_neBot (le_refl T)
          exact ⟨le_trans (le_of_tendsto hx_lim hx_ev) (min_le_right _ _),
            le_trans (le_of_tendsto hy_lim hy_ev) (min_le_right _ _)⟩
      · have h := h_lt_T t ⟨ht.1, ht_lt⟩
        exact ⟨le_trans h.1.le (min_le_right _ _), le_trans h.2.le (min_le_right _ _)⟩
    obtain ⟨hx_decay, hy_diff⟩ := lyapunov_malkin_on_Icc hc₁ hc₂ hq hP_symm hP_coercive
      hQ_coercive hLyap hM hr hr_small
      (fun u v hu hv => hX u v (le_trans hu hr_R) (le_trans hv hr_R))
      (fun u v hu hv => hY u v (le_trans hu hr_R) (le_trans hv hr_R))
      hT_nonneg
      (fun t ht => hx_deriv t ht.1) (fun t ht => hy_deriv t ht.1)
      (fun t ht => (h_le_T t ht).1) (fun t ht => (h_le_T t ht).2)
    have hxT : ‖x T‖ < ε' := by
      have h1 := hx_decay T ⟨hT_nonneg, le_rfl⟩
      have h2 : Real.exp (-(α / 2) * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hα, hT_nonneg])
      have h3 : ‖x T‖ ≤ C₁ * ‖x 0‖ := le_trans h1 (mul_le_of_le_one_right (by positivity) h2)
      have h4 : C₁ * ‖x 0‖ < C₁ * δ := mul_lt_mul_of_pos_left hx0 hC₁
      have h5 : C₁ * δ < ε' := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [hε', hC₁, hC₀]
      linarith
    have hyT : ‖y T‖ < ε' := by
      have h1 := hy_diff 0 ⟨le_rfl, hT_nonneg⟩ T ⟨hT_nonneg, le_rfl⟩ hT_nonneg
      have h2 : Real.exp (-(α / 2) * 0) - Real.exp (-(α / 2) * T) ≤ 1 := by
        simp only [mul_zero, Real.exp_zero]
        linarith [Real.exp_pos (-(α / 2) * T)]
      have h3 : ‖y T - y 0‖ ≤ C₀ * ‖x 0‖ := by
        have h_eq : 4 * M * r * C₁ * ‖x 0‖ / α = C₀ * ‖x 0‖ := by dsimp only [C₀]; ring
        rw [h_eq] at h1
        exact le_trans h1 (mul_le_of_le_one_right (by positivity) h2)
      have h4 : ‖y T‖ ≤ ‖y 0‖ + ‖y T - y 0‖ := by
        calc
          ‖y T‖ = ‖y 0 + (y T - y 0)‖ := by abel_nf
          _ ≤ ‖y 0‖ + ‖y T - y 0‖ := norm_add_le _ _
      have h5 : ‖y 0‖ + C₀ * ‖x 0‖ < (1 + C₀) * δ := by nlinarith [hx0, hy0, hC₀]
      have h6 : (1 + C₀) * δ < ε' := by
        dsimp only [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [hε', hC₁, hC₀]
      linarith
    rcases hT_mem.2 with hx_ge | hy_ge <;> linarith
  have h_stay_r : ∀ t ≥ 0, ‖x t‖ ≤ r ∧ ‖y t‖ ≤ r := fun t ht =>
    ⟨le_trans (h_stay t ht).1.le (min_le_right _ _), le_trans (h_stay t ht).2.le (min_le_right _ _)⟩
  have h_all : ∀ T ≥ 0,
      (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ C₁ * ‖x 0‖ * Real.exp (-γ * t)) ∧
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, t₁ ≤ t₂ →
        ‖y t₂ - y t₁‖ ≤ (C₀ * ‖x 0‖) * (Real.exp (-γ * t₁) - Real.exp (-γ * t₂))) := by
    intro T hT
    obtain ⟨h1, h2⟩ := lyapunov_malkin_on_Icc hc₁ hc₂ hq hP_symm hP_coercive
      hQ_coercive hLyap hM hr hr_small
      (fun u v hu hv => hX u v (le_trans hu hr_R) (le_trans hv hr_R))
      (fun u v hu hv => hY u v (le_trans hu hr_R) (le_trans hv hr_R))
      hT (fun t ht => hx_deriv t ht.1) (fun t ht => hy_deriv t ht.1)
      (fun t ht => (h_stay_r t ht.1).1) (fun t ht => (h_stay_r t ht.1).2)
    refine ⟨h1, fun t₁ ht₁ t₂ ht₂ ht₁₂ => ?_⟩
    have h_res := h2 t₁ ht₁ t₂ ht₂ ht₁₂
    have h_eq : 4 * M * r * Real.sqrt (c₂ / c₁) * ‖x 0‖ / (q / (2 * c₂)) = C₀ * ‖x 0‖ := by
      dsimp only [C₀, C₁, α]; ring
    have h_g : -(q / (2 * c₂) / 2 * t₁) = -(γ * t₁) := by dsimp only [γ, α]
    have h_g2 : -(q / (2 * c₂) / 2 * t₂) = -(γ * t₂) := by dsimp only [γ, α]
    simpa [h_eq, h_g, h_g2, neg_div] using h_res
  refine ⟨fun t ht => ⟨lt_of_lt_of_le (h_stay t ht).1 (min_le_left _ _),
      lt_of_lt_of_le (h_stay t ht).2 (min_le_left _ _)⟩,
    fun t ht => (h_all t ht).1 t ⟨ht, le_rfl⟩, ?_⟩
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro η hη
  have h_exp_tendsto : Tendsto (fun t : ℝ => (C₀ * ‖x 0‖) * Real.exp (-γ * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => -γ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-γ * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (C₀ * ‖x 0‖)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h_exp_tendsto (Iio_mem_nhds hη))
  refine ⟨max T₀ 0, fun t ht => ?_⟩
  have hT₀_le : T₀ ≤ max T₀ 0 := le_max_left _ _
  have h0_le : 0 ≤ max T₀ 0 := le_max_right _ _
  have ht0 : 0 ≤ t := le_trans h0_le ht
  have h_diff := (h_all t ht0).2 (max T₀ 0) ⟨h0_le, ht⟩ t ⟨ht0, le_rfl⟩ ht
  have h_bound : (C₀ * ‖x 0‖) * Real.exp (-γ * max T₀ 0) < η := hT₀ (max T₀ 0) hT₀_le
  have h_sub_le : (C₀ * ‖x 0‖) * (Real.exp (-γ * max T₀ 0) - Real.exp (-γ * t)) ≤
      (C₀ * ‖x 0‖) * Real.exp (-γ * max T₀ 0) := by
    have : Real.exp (-γ * max T₀ 0) - Real.exp (-γ * t) ≤ Real.exp (-γ * max T₀ 0) := by
      linarith [Real.exp_pos (-γ * t)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (le_trans h_diff h_sub_le) h_bound

end LyapunovMalkin
