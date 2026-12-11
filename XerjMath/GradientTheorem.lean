module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gradient Theorem (Fundamental Theorem of Calculus for Line Integrals)

This file proves the gradient theorem (`Q287347` in the Xerj Math observatory / Mathlib 1000+
list) in an arbitrary real Hilbert space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]
[CompleteSpace E]`):

## Main results

* `GradientTheorem.hasDerivAt_comp_of_hasGradientAt`: chain rule `d/dt f(γ(t)) = ⟪∇f(γ(t)), γ'(t)⟫`.
* `GradientTheorem.gradient_theorem_of_hasGradientAt`:
  `∫ t in a..b, inner ℝ (g (γ t)) (γ' t) = f (γ b) - f (γ a)` when `HasGradientAt f (g (γ t)) (γ t)`.
* `GradientTheorem.gradient_theorem`:
  `∫ t in a..b, inner ℝ (gradient f (γ t)) (deriv γ t) = f (γ b) - f (γ a)`.
* `GradientTheorem.gradient_lineIntegral_eq_of_endpoints`: path independence of line integrals of
  a gradient field.
* `GradientTheorem.gradient_lineIntegral_closed`: the line integral of a gradient field around a
  closed curve (`γ a = γ b`) vanishes.
* `GradientTheorem.exists_potential_of_triangle_integral_eq`: converse on an open convex set —
  a continuous vector field `F : E → E` with vanishing triangle integrals admits a potential `f`
  satisfying `∀ x ∈ U, HasGradientAt f (F x) x`.
-/

open Filter MeasureTheory Set Topology intervalIntegral

public section

namespace GradientTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Chain rule for `HasGradientAt`: if `f` has gradient `f'` at `γ t` and `γ` has derivative `γ'`
at `t`, then `f ∘ γ` has derivative `⟪f', γ'⟫` at `t`. -/
theorem hasDerivAt_comp_of_hasGradientAt {f : E → ℝ} {f' : E} {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hf : HasGradientAt f f' (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (f ∘ γ) (inner ℝ f' γ') t := by
  have hcomp : HasDerivAt (f ∘ γ) ((InnerProductSpace.toDual ℝ E f') γ') t :=
    hf.hasFDerivAt.comp_hasDerivAt t hγ
  simpa [InnerProductSpace.toDual_apply_apply] using hcomp

/-- **Gradient theorem** (`HasGradientAt` / `HasDerivAt` form):
`∫ t in a..b, ⟪g (γ t), γ' t⟫ = f (γ b) - f (γ a)`. -/
theorem gradient_theorem_of_hasGradientAt {f : E → ℝ} {g : E → E} {γ γ' : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, HasGradientAt f (g (γ t)) (γ t))
    (hγ : ∀ t ∈ Set.uIcc a b, HasDerivAt γ (γ' t) t)
    (hint : IntervalIntegrable (fun t => inner ℝ (g (γ t)) (γ' t)) volume a b) :
    ∫ t in a..b, inner ℝ (g (γ t)) (γ' t) = f (γ b) - f (γ a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f ∘ γ) (fun t ht => hasDerivAt_comp_of_hasGradientAt (hf t ht) (hγ t ht)) hint

/-- **Gradient theorem** (Fundamental theorem of calculus for line integrals):
`∫ t in a..b, ⟪gradient f (γ t), deriv γ t⟫ = f (γ b) - f (γ a)`. -/
theorem gradient_theorem {f : E → ℝ} {γ : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ f (γ t))
    (hγ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (fun t => inner ℝ (gradient f (γ t)) (deriv γ t)) volume a b) :
    ∫ t in a..b, inner ℝ (gradient f (γ t)) (deriv γ t) = f (γ b) - f (γ a) :=
  gradient_theorem_of_hasGradientAt
    (fun t ht => (hf t ht).hasGradientAt)
    (fun t ht => (hγ t ht).hasDerivAt)
    hint

/-- **Path independence**: the line integral of `gradient f` depends only on the endpoints of the
curve. -/
theorem gradient_lineIntegral_eq_of_endpoints {f : E → ℝ} {γ₁ γ₂ : ℝ → E} {a₁ b₁ a₂ b₂ : ℝ}
    (ha : γ₁ a₁ = γ₂ a₂) (hb : γ₁ b₁ = γ₂ b₂)
    (hf₁ : ∀ t ∈ Set.uIcc a₁ b₁, DifferentiableAt ℝ f (γ₁ t))
    (hγ₁ : ∀ t ∈ Set.uIcc a₁ b₁, DifferentiableAt ℝ γ₁ t)
    (hint₁ : IntervalIntegrable (fun t => inner ℝ (gradient f (γ₁ t)) (deriv γ₁ t)) volume a₁ b₁)
    (hf₂ : ∀ t ∈ Set.uIcc a₂ b₂, DifferentiableAt ℝ f (γ₂ t))
    (hγ₂ : ∀ t ∈ Set.uIcc a₂ b₂, DifferentiableAt ℝ γ₂ t)
    (hint₂ : IntervalIntegrable (fun t => inner ℝ (gradient f (γ₂ t)) (deriv γ₂ t)) volume a₂ b₂) :
    ∫ t in a₁..b₁, inner ℝ (gradient f (γ₁ t)) (deriv γ₁ t) =
      ∫ t in a₂..b₂, inner ℝ (gradient f (γ₂ t)) (deriv γ₂ t) := by
  rw [gradient_theorem hf₁ hγ₁ hint₁, gradient_theorem hf₂ hγ₂ hint₂, ha, hb]

/-- **Closed loop corollary**: the line integral of `gradient f` around any closed curve
(`γ a = γ b`) is zero. -/
theorem gradient_lineIntegral_closed {f : E → ℝ} {γ : ℝ → E} {a b : ℝ}
    (hclosed : γ a = γ b)
    (hf : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ f (γ t))
    (hγ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (fun t => inner ℝ (gradient f (γ t)) (deriv γ t)) volume a b) :
    ∫ t in a..b, inner ℝ (gradient f (γ t)) (deriv γ t) = 0 := by
  rw [gradient_theorem hf hγ hint, hclosed, sub_self]

/-- **Converse of the gradient theorem** (existence of a potential on an open convex set):
if `U` is an open convex set in `E` containing `x₀` and `F : E → E` is continuous on `U` and
satisfies the triangle-additivity (zero triangle loop integral) condition from `x₀`, then
`f x = ∫ t in 0..1, ⟪F (x₀ + t • (x - x₀)), x - x₀⟫` is a potential for `F` on `U`, i.e.,
`∀ x ∈ U, HasGradientAt f (F x) x`. -/
theorem exists_potential_of_triangle_integral_eq {U : Set E} (hU_open : IsOpen U)
    (x₀ : E) {F : E → E} (hF : ContinuousOn F U)
    (htri : ∀ x ∈ U, ∀ y ∈ U,
      (∫ t in (0 : ℝ)..1, inner ℝ (F (x₀ + t • (x - x₀))) (x - x₀)) +
      (∫ t in (0 : ℝ)..1, inner ℝ (F (x + t • (y - x))) (y - x)) =
      ∫ t in (0 : ℝ)..1, inner ℝ (F (x₀ + t • (y - x₀))) (y - x₀)) :
    ∃ f : E → ℝ, ∀ x ∈ U, HasGradientAt f (F x) x := by
  let f : E → ℝ := fun x => ∫ t in (0 : ℝ)..1, inner ℝ (F (x₀ + t • (x - x₀))) (x - x₀)
  refine ⟨f, fun x hx => ?_⟩
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- Use continuity of `F` at `x` and openness of `U` to find a ball `Metric.ball x δ ⊆ U`
  -- where `‖F z - F x‖ ≤ c`.
  have hcont_at : ContinuousAt F x := hF.continuousAt (hU_open.mem_nhds hx)
  have hmem_nhds : U ∩ {z : E | ‖F z - F x‖ ≤ c} ∈ 𝓝 x := by
    refine Filter.inter_mem (hU_open.mem_nhds hx) ?_
    have hlt : {z : E | ‖F z - F x‖ < c} ∈ 𝓝 x := by
      have := Metric.tendsto_nhds.mp hcont_at.tendsto c hc
      filter_upwards [this] with z hz
      simpa [dist_eq_norm] using hz
    filter_upwards [hlt] with z hz
    exact hz.le
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h hh => ?_⟩
  have hh_norm : ‖h‖ < δ := by simpa [dist_zero_right] using hh
  have hxh_mem : x + h ∈ U := (hδ_ball (by simpa [Metric.mem_ball, dist_eq_norm] using hh_norm)).1
  -- Express `f (x + h) - f x` via the triangle identity.
  have hdiff : f (x + h) - f x = ∫ t in (0 : ℝ)..1, inner ℝ (F (x + t • h)) h := by
    have ht := htri x hx (x + h) hxh_mem
    have hsub : x + h - x = h := add_sub_cancel_left x h
    rw [hsub] at ht
    dsimp only [f]
    linarith
  have hconst_int :
      (InnerProductSpace.toDual ℝ E (F x)) h = ∫ _t in (0 : ℝ)..1, inner ℝ (F x) h := by
    simp [InnerProductSpace.toDual_apply_apply]
  -- Continuity of `t ↦ ⟪F (x + t • h), h⟫` on `[0, 1]` gives integrability.
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ Metric.ball x δ := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hle : t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
    linarith
  have hcont_seg : ContinuousOn (fun t : ℝ => inner ℝ (F (x + t • h)) h) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hFcomp : ContinuousOn (fun t : ℝ => F (x + t • h)) (Set.Icc 0 1) :=
      hF.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        (fun t ht => (hδ_ball (hseg_mem t ht)).1)
    exact hFcomp.inner continuousOn_const
  have hint_seg : IntervalIntegrable (fun t : ℝ => inner ℝ (F (x + t • h)) h) volume 0 1 :=
    hcont_seg.intervalIntegrable
  have hint_const : IntervalIntegrable (fun _t : ℝ => inner ℝ (F x) h) volume 0 1 :=
    intervalIntegrable_const
  -- Combine into a single integral and bound via Cauchy–Schwarz.
  have hsub_int :
      f (x + h) - f x - (InnerProductSpace.toDual ℝ E (F x)) h =
        ∫ t in (0 : ℝ)..1, inner ℝ (F (x + t • h) - F x) h := by
    rw [hdiff, hconst_int, ← intervalIntegral.integral_sub hint_seg hint_const]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [inner_sub_left]
  rw [hsub_int]
  have hbound :
      ‖∫ t in (0 : ℝ)..1, inner ℝ (F (x + t • h) - F x) h‖ ≤ (c * ‖h‖) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hFz : ‖F (x + t • h) - F x‖ ≤ c := (hδ_ball (hseg_mem t ht_icc)).2
    calc
      ‖inner ℝ (F (x + t • h) - F x) h‖
        ≤ ‖F (x + t • h) - F x‖ * ‖h‖ := norm_inner_le_norm _ _
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hFz (norm_nonneg h)
  simpa using hbound

end GradientTheorem

end
