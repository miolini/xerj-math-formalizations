module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Penrose-Hawking Singularity Theorems (Raychaudhuri Focusing Theorem)

This file formalizes the **Raychaudhuri focusing theorem** (the core ODE blowup / focal point
mechanism behind the Penrose-Hawking singularity theorems in general relativity):

If `θ : ℝ → ℝ` is differentiable on `[0, T]` (`T ≥ 0`) with initial expansion `θ 0 < 0`
(converging timelike or null geodesic congruence) and satisfies the Raychaudhuri inequality
`θ'(t) + (1 / n) * θ(t)^2 ≤ -R(t)` with `n > 0` and `R(t) ≥ 0` (the strong or null energy
condition, plus non-negative shear squared and zero vorticity), then:
1. `θ t ≤ θ 0 < 0` for all `t ∈ [0, T]`,
2. `1 + (t / n) * θ 0 > 0` and `θ t ≤ θ 0 / (1 + (t / n) * θ 0)` for all `t ∈ [0, T]`,
3. `T < -n / θ 0` (a focal point / geodesic incompleteness must occur within finite affine
   parameter `≤ -n / θ 0`).

We provide:
- `raychaudhuri_focusing`: general `HasDerivAt` version on `[0, T]`,
- `raychaudhuri_focusing_deriv`: `DifferentiableOn` + `deriv` version on `[0, T]`,
- `raychaudhuri_focusing_with_shear`: version including a non-negative shear term `2 * σ(t)^2`.
-/

public section

namespace RaychaudhuriSingularity

open Set

/-- **Raychaudhuri Focusing Theorem** (`HasDerivAt` form):
For `n > 0`, `T ≥ 0`, if `θ` has derivative `θ'` on `[0, T]`, satisfies the Raychaudhuri
inequality `θ' t + (1 / n) * (θ t) ^ 2 ≤ -R t` with `R t ≥ 0` on `[0, T]`, and `θ 0 < 0`,
then for every `t ∈ [0, T]`:
- `θ t ≤ θ 0 / (1 + (t / n) * θ 0)` (with `1 + (t / n) * θ 0 > 0`), and
- `T < -n / θ 0`. -/
theorem raychaudhuri_focusing {n T : ℝ} (hn : 0 < n) (hT : 0 ≤ T)
    {θ θ' R : ℝ → ℝ}
    (h_deriv : ∀ t ∈ Icc 0 T, HasDerivAt θ (θ' t) t)
    (h_ineq : ∀ t ∈ Icc 0 T, θ' t + (1 / n) * (θ t) ^ 2 ≤ -R t)
    (h_energy : ∀ t ∈ Icc 0 T, 0 ≤ R t)
    (hθ0 : θ 0 < 0) :
    (∀ t ∈ Icc 0 T, 0 < 1 + (t / n) * θ 0 ∧ θ t ≤ θ 0 / (1 + (t / n) * θ 0)) ∧
      T < -n / θ 0 := by
  have hθ_cont : ContinuousOn θ (Icc 0 T) := fun t ht =>
    (h_deriv t ht).continuousAt.continuousWithinAt
  have hθ'_nonpos : ∀ t ∈ Icc 0 T, θ' t ≤ 0 := by
    intro t ht
    have h1 := h_ineq t ht
    have h2 := h_energy t ht
    have h3 : 0 ≤ (1 / n) * (θ t) ^ 2 := mul_nonneg (one_div_nonneg.mpr hn.le) (sq_nonneg _)
    linarith
  have hθ_anti : AntitoneOn θ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (f' := θ') hθ_cont ?_ ?_
    · intro t ht
      exact (h_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact hθ'_nonpos t (interior_subset ht)
  have hθ_neg : ∀ t ∈ Icc 0 T, θ t < 0 := by
    intro t ht
    have hle : θ t ≤ θ 0 := hθ_anti ⟨le_rfl, hT⟩ ht ht.1
    linarith
  have hθ_ne : ∀ t ∈ Icc 0 T, θ t ≠ 0 := fun t ht => (hθ_neg t ht).ne
  let g : ℝ → ℝ := fun t => (θ t)⁻¹ - t / n
  have hg_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt g (-(θ' t) / (θ t) ^ 2 - 1 / n) t := by
    intro t ht
    have hinv := (h_deriv t ht).inv (hθ_ne t ht)
    have hlin : HasDerivAt (fun s : ℝ => s / n) (1 / n) t := by
      simpa using (hasDerivAt_id t).div_const n
    exact hinv.sub hlin
  have hg_cont : ContinuousOn g (Icc 0 T) := fun t ht =>
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f' := fun t => -(θ' t) / (θ t) ^ 2 - 1 / n) hg_cont ?_ ?_
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have hsq : 0 < (θ t) ^ 2 := sq_pos_of_ne_zero (hθ_ne t ht')
      have hineq := h_ineq t ht'
      have hR := h_energy t ht'
      have h_num : (1 / n) * (θ t) ^ 2 ≤ -(θ' t) := by linarith
      have h_div : 1 / n ≤ -(θ' t) / (θ t) ^ 2 := by
        rw [le_div_iff₀ hsq]
        exact h_num
      linarith
  have h_bound : ∀ t ∈ Icc 0 T, (θ 0)⁻¹ + t / n ≤ (θ t)⁻¹ := by
    intro t ht
    have hmono := hg_mono ⟨le_rfl, hT⟩ ht ht.1
    dsimp only [g] at hmono
    rw [zero_div, sub_zero] at hmono
    linarith
  have h_main : ∀ t ∈ Icc 0 T,
      0 < 1 + (t / n) * θ 0 ∧ θ t ≤ θ 0 / (1 + (t / n) * θ 0) := by
    intro t ht
    have hb := h_bound t ht
    have hθt_neg : θ t < 0 := hθ_neg t ht
    have h_inv_neg : (θ t)⁻¹ < 0 := inv_lt_zero.mpr hθt_neg
    have h_sum_neg : (θ 0)⁻¹ + t / n < 0 := lt_of_le_of_lt hb h_inv_neg
    have h_den_pos : 0 < 1 + (t / n) * θ 0 := by
      have hmul : 0 < ((θ 0)⁻¹ + t / n) * θ 0 := mul_pos_of_neg_of_neg h_sum_neg hθ0
      have h_eq : ((θ 0)⁻¹ + t / n) * θ 0 = 1 + (t / n) * θ 0 := by
        rw [add_mul, inv_mul_cancel₀ hθ0.ne]
      linarith
    refine ⟨h_den_pos, ?_⟩
    rw [le_div_iff₀ h_den_pos]
    have hprod_pos : 0 < θ t * θ 0 := mul_pos_of_neg_of_neg hθt_neg hθ0
    have hmul := mul_le_mul_of_nonneg_right hb hprod_pos.le
    have h_lhs : ((θ 0)⁻¹ + t / n) * (θ t * θ 0) = (1 + (t / n) * θ 0) * θ t := by
      have : (θ 0)⁻¹ * (θ t * θ 0) = θ t := by
        rw [mul_comm (θ t) (θ 0), ← mul_assoc, inv_mul_cancel₀ hθ0.ne, one_mul]
      linarith [this]
    have h_rhs : (θ t)⁻¹ * (θ t * θ 0) = θ 0 := by
      rw [← mul_assoc, inv_mul_cancel₀ hθt_neg.ne, one_mul]
    linarith
  refine ⟨h_main, ?_⟩
  have hT_pos := (h_main T ⟨hT, le_rfl⟩).1
  rw [lt_div_iff_of_neg hθ0]
  have h_mul := mul_lt_mul_of_pos_right hT_pos hn
  have h_eq1 : (1 + (T / n) * θ 0) * n = n + T * θ 0 := by
    rw [add_mul, one_mul, mul_assoc, mul_comm (θ 0) n, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
  linarith

/-- **Raychaudhuri Focusing Theorem** (`DifferentiableOn` + `deriv` form):
Convenient formulation directly in terms of `DifferentiableOn ℝ θ (Icc 0 T)` and `deriv θ`. -/
theorem raychaudhuri_focusing_deriv {n T : ℝ} (hn : 0 < n) (hT : 0 ≤ T)
    {θ R : ℝ → ℝ}
    (h_diff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ θ t)
    (h_ineq : ∀ t ∈ Icc 0 T, deriv θ t + (1 / n) * (θ t) ^ 2 ≤ -R t)
    (h_energy : ∀ t ∈ Icc 0 T, 0 ≤ R t)
    (hθ0 : θ 0 < 0) :
    (∀ t ∈ Icc 0 T, 0 < 1 + (t / n) * θ 0 ∧ θ t ≤ θ 0 / (1 + (t / n) * θ 0)) ∧
      T < -n / θ 0 :=
  raychaudhuri_focusing hn hT (fun t ht => (h_diff t ht).hasDerivAt) h_ineq h_energy hθ0

/-- **Raychaudhuri Focusing with Shear**:
If `θ'(t) + (1 / n) * θ(t)^2 + 2 * σ(t)^2 ≤ -R(t)` with `R(t) ≥ 0` (e.g., hypersurface-orthogonal
geodesic congruence with zero vorticity `ω = 0` and arbitrary shear `σ`), the same focusing bound
and finite-time singularity bound `T < -n / θ 0` hold. -/
theorem raychaudhuri_focusing_with_shear {n T : ℝ} (hn : 0 < n) (hT : 0 ≤ T)
    {θ θ' σ R : ℝ → ℝ}
    (h_deriv : ∀ t ∈ Icc 0 T, HasDerivAt θ (θ' t) t)
    (h_ineq : ∀ t ∈ Icc 0 T, θ' t + (1 / n) * (θ t) ^ 2 + 2 * (σ t) ^ 2 ≤ -R t)
    (h_energy : ∀ t ∈ Icc 0 T, 0 ≤ R t)
    (hθ0 : θ 0 < 0) :
    (∀ t ∈ Icc 0 T, 0 < 1 + (t / n) * θ 0 ∧ θ t ≤ θ 0 / (1 + (t / n) * θ 0)) ∧
      T < -n / θ 0 := by
  refine raychaudhuri_focusing hn hT h_deriv ?_ h_energy hθ0
  intro t ht
  have h1 := h_ineq t ht
  have h2 : 0 ≤ 2 * (σ t) ^ 2 := by positivity
  linarith

end RaychaudhuriSingularity
