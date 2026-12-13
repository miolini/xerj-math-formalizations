/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xerj Math
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Envelope Theorem

This file formalizes the **Envelope Theorem** in three forms:
1. **Milgrom-Segal Envelope Theorem (Theorem 1, `milgrom_segal_envelope`)**: for any value
   function `V t = sup_{x ∈ X} f x t` attained at `x₀` at `t₀`, if both `f x₀` and `V` are
   differentiable at `t₀`, then `deriv V t₀ = deriv (f x₀) t₀`.
2. **Milgrom-Segal Integral Envelope Theorem (Theorem 2, `milgrom_segal_integral`)**: under
   uniformly bounded partial derivatives `∂f/∂t` on `[a, b]`, `V` is Lipschitz (hence
   absolutely continuous) on `[a, b]` and `V b - V a = ∫ s in a..b, f' (x_star s) s`.
3. **Classical Smooth Envelope Theorem (`classical_envelope_theorem`)**: for a smooth
   objective `f : E × ℝ → ℝ` and differentiable optimal path `x_star : ℝ → E` with
   vanishing `x`-derivative at `(x_star t₀, t₀)`, the total derivative of `t ↦ f (x_star t) t`
   equals the partial derivative `∂f/∂t` at `(x_star t₀, t₀)`.
-/

namespace EnvelopeTheorem

open MeasureTheory Set
open scoped NNReal

public section

/-- **Milgrom-Segal Envelope Theorem (Theorem 1)**: if `f x₀ t ≤ V t` for all `t`,
`V t₀ = f x₀ t₀`, and both `f x₀` and `V` are differentiable at `t₀`, then
`deriv V t₀ = deriv (f x₀) t₀`. -/
public theorem milgrom_segal_envelope {f : ℝ → ℝ} {V : ℝ → ℝ} {t₀ : ℝ}
    (h_ub : ∀ t, f t ≤ V t) (h_att : V t₀ = f t₀)
    (hf_diff : DifferentiableAt ℝ f t₀) (hV_diff : DifferentiableAt ℝ V t₀) :
    deriv V t₀ = deriv f t₀ := by
  have hmin : IsLocalMin (fun t => V t - f t) t₀ := by
    refine Filter.Eventually.of_forall fun t => ?_
    change V t₀ - f t₀ ≤ V t - f t
    linarith [h_att, h_ub t]
  have hderiv : HasDerivAt (fun t => V t - f t) (deriv V t₀ - deriv f t₀) t₀ :=
    hV_diff.hasDerivAt.sub hf_diff.hasDerivAt
  have hzero : deriv V t₀ - deriv f t₀ = 0 := hmin.hasDerivAt_eq_zero hderiv
  exact sub_eq_zero.mp hzero

/-- **Value function Lipschitz lemma**: if `f x` has derivative bounded by `M` on `[a, b]` for
every `x`, and `V t = f (x_star t) t` with `f x t ≤ V t`, then `V` is `M`-Lipschitz on
`Set.uIcc a b`. -/
public lemma value_lipschitzOnWith {X : Type*} {f f' : X → ℝ → ℝ} {V : ℝ → ℝ}
    {x_star : ℝ → X} {a b : ℝ} {M : ℝ≥0}
    (h_ub : ∀ x t, f x t ≤ V t) (h_att : ∀ t, V t = f (x_star t) t)
    (h_deriv : ∀ x, ∀ t ∈ Set.uIcc a b, HasDerivAt (f x) (f' x t) t)
    (h_bound : ∀ x, ∀ t ∈ Set.uIcc a b, ‖f' x t‖ ≤ M) :
    LipschitzOnWith M V (Set.uIcc a b) := by
  have h_lip : ∀ x, LipschitzOnWith M (f x) (Set.uIcc a b) := by
    intro x
    apply Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_uIcc a b) (f' := f' x)
    · intro t ht
      exact (h_deriv x t ht).hasDerivWithinAt
    · intro t ht
      exact h_bound x t ht
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  have hst : V s - V t ≤ M * dist s t := by
    calc V s - V t = f (x_star s) s - V t := by rw [h_att s]
      _ ≤ f (x_star s) s - f (x_star s) t := by linarith [h_ub (x_star s) t]
      _ ≤ dist (f (x_star s) s) (f (x_star s) t) := le_trans (le_abs_self _) (Real.dist_eq _ _).ge
      _ ≤ M * dist s t := lipschitzOnWith_iff_dist_le_mul.mp (h_lip (x_star s)) s hs t ht
  have hts : V t - V s ≤ M * dist s t := by
    calc V t - V s = f (x_star t) t - V s := by rw [h_att t]
      _ ≤ f (x_star t) t - f (x_star t) s := by linarith [h_ub (x_star t) s]
      _ ≤ dist (f (x_star t) t) (f (x_star t) s) := le_trans (le_abs_self _) (Real.dist_eq _ _).ge
      _ ≤ M * dist t s := lipschitzOnWith_iff_dist_le_mul.mp (h_lip (x_star t)) t ht s hs
      _ = M * dist s t := by rw [dist_comm]
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Milgrom-Segal Integral Envelope Theorem (Theorem 2)**: if `V t = sup_{x ∈ X} f x t`
is attained by `x_star t` and `f x` has derivative `f' x t` on `Set.uIcc a b` uniformly bounded
by `M`, then `V b - V a = ∫ s in a..b, f' (x_star s) s`. -/
public theorem milgrom_segal_integral {X : Type*} {f f' : X → ℝ → ℝ} {V : ℝ → ℝ}
    {x_star : ℝ → X} {a b : ℝ} {M : ℝ≥0}
    (h_ub : ∀ x t, f x t ≤ V t) (h_att : ∀ t, V t = f (x_star t) t)
    (h_deriv : ∀ x, ∀ t ∈ Set.uIcc a b, HasDerivAt (f x) (f' x t) t)
    (h_bound : ∀ x, ∀ t ∈ Set.uIcc a b, ‖f' x t‖ ≤ M) :
    ∫ s in a..b, f' (x_star s) s = V b - V a := by
  have h_lip : LipschitzOnWith M V (Set.uIcc a b) :=
    value_lipschitzOnWith h_ub h_att h_deriv h_bound
  have h_ac : AbsolutelyContinuousOnInterval V a b := h_lip.absolutelyContinuousOnInterval
  have h_ftc : ∫ s in a..b, deriv V s = V b - V a := h_ac.integral_deriv_eq_sub
  have h_ae : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → deriv V s = f' (x_star s) s := by
    filter_upwards [h_ac.ae_differentiableAt] with s hs hs_mem
    have hs_ucc : s ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hs_mem
    have hV_diff : DifferentiableAt ℝ V s := hs hs_ucc
    have hf_has : HasDerivAt (f (x_star s)) (f' (x_star s) s) s := h_deriv (x_star s) s hs_ucc
    have h_env : deriv V s = deriv (f (x_star s)) s :=
      milgrom_segal_envelope (h_ub (x_star s)) (h_att s) hf_has.differentiableAt hV_diff
    rw [h_env, hf_has.deriv]
  rw [← h_ftc]
  exact (intervalIntegral.integral_congr_ae h_ae).symm

/-- **Classical Smooth Envelope Theorem**: if `f : E × ℝ → ℝ` is Fréchet differentiable at
`(x_star t₀, t₀)` with vanishing `E`-derivative and partial `t`-derivative `f_t`, and
`x_star : ℝ → E` is differentiable at `t₀`, then `t ↦ f (x_star t) t` has derivative `f_t`
at `t₀`. -/
public theorem classical_envelope_theorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} {x_star : ℝ → E} {x' : E} {t₀ f_t : ℝ}
    (hf : HasFDerivAt (fun p : E × ℝ => f p.1 p.2)
      ((0 : E →L[ℝ] ℝ).coprod (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f_t))
      (x_star t₀, t₀))
    (hx : HasDerivAt x_star x' t₀) :
    HasDerivAt (fun t => f (x_star t) t) f_t t₀ := by
  have hprod : HasFDerivAt (fun t => (x_star t, t))
      ((ContinuousLinearMap.toSpanSingleton ℝ x').prod (ContinuousLinearMap.toSpanSingleton ℝ 1)) t₀ :=
    hx.hasFDerivAt.prodMk (hasDerivAt_id t₀).hasFDerivAt
  have hcomp := (HasFDerivAt.comp (f := fun t => (x_star t, t)) t₀ hf hprod).hasDerivAt
  simpa [Function.comp_def] using hcomp

end

end EnvelopeTheorem
