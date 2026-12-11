module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Meusnier's Theorem

This file formalizes **Meusnier's theorem** (1776) in differential geometry: for any regular `C²`
curve `γ` lying on an implicit hypersurface `{x | F x = 0}` in a real inner product space `E`
(in particular `EuclideanSpace ℝ (Fin 3)`), the normal component of the curvature vector depends
only on the point `p = γ t₀` and the unit tangent direction `v = ‖γ' t₀‖⁻¹ • γ' t₀`, and equals
the normal curvature `κ_n = -⟪H v, v⟫ / ‖∇F(p)‖` (where `H` is the Hessian operator of `F` at `p`).

Equivalently, for a unit-speed curve with curvature `κ = ‖γ''(t₀)‖` and angle `θ` between the
principal normal and the unit surface normal `N = ‖∇F(p)‖⁻¹ • ∇F(p)`:

$$\kappa \cos \theta = \kappa_n.$$

## Main results

* `Meusnier.inner_grad_vel_eq_zero`: the velocity `γ' t₀` of a curve on `{x | F x = 0}` is
  orthogonal to `∇F(γ t₀)`.
* `Meusnier.inner_accel_grad_eq_neg_hess`: `⟪a, ∇F(γ t₀)⟫ = -⟪H (γ' t₀), γ' t₀⟫`.
* `Meusnier.meusnier_general`: for any regular `C²` curve `γ` (`γ' t₀ ≠ 0`) on `{x | F x = 0}`
  with `∇F(γ t₀) ≠ 0`, unit normal `N = ‖∇F(γ t₀)‖⁻¹ • ∇F(γ t₀)`, and unit tangent
  `v = ‖γ' t₀‖⁻¹ • γ' t₀`:
  `‖γ' t₀‖ ^ (-2 : ℤ) * ⟪a, N⟫ = -⟪H v, v⟫ / ‖∇F(γ t₀)‖` (written as `(‖γ' t₀‖ ^ 2)⁻¹ * ⟪a, N⟫`).
* `Meusnier.meusnier_unit_speed`: for a unit-speed curve (`‖γ' t₀‖ = 1`),
  `⟪a, N⟫ = -⟪H (γ' t₀), γ' t₀⟫ / ‖∇F(γ t₀)‖`.
* `Meusnier.meusnier_angle`: **Meusnier's theorem (`κ * cos θ = κ_n`)**: for a unit-speed curve,
  `‖a‖ * Real.cos (InnerProductGeometry.angle a N) = -⟪H (γ' t₀), γ' t₀⟫ / ‖∇F(γ t₀)‖`.
* `Meusnier.meusnier_invariance`: any two regular `C²` curves on `{x | F x = 0}` passing through
  the same point with the same unit tangent direction have the same normal curvature.
* `Meusnier.meusnier_euclidean3`: explicit `EuclideanSpace ℝ (Fin 3)` specialization.
-/

public section

namespace Meusnier

open Filter InnerProductGeometry
open scoped Topology RealInnerProductSpace

section GeneralInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The velocity of a differentiable curve lying on the level set `{x | F x = 0}` is orthogonal
to the gradient of `F`. -/
theorem inner_grad_vel_eq_zero {F : E → ℝ} {γ : ℝ → E} {t₀ : ℝ} {v g : E}
    (hsurf : ∀ᶠ t in 𝓝 t₀, F (γ t) = 0)
    (hγ : HasDerivAt γ v t₀)
    (hgrad : HasGradientAt F g (γ t₀)) :
    ⟪g, v⟫ = 0 := by
  have hcomp : HasDerivAt (fun t => F (γ t)) (⟪g, v⟫) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := γ) t₀ hgrad.hasFDerivAt hγ
  have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t₀ := hasDerivAt_const t₀ (0 : ℝ)
  have hcomp0 : HasDerivAt (fun t => F (γ t)) 0 t₀ :=
    hzero.congr_of_eventuallyEq hsurf
  exact hcomp.unique hcomp0

/-- **Second-derivative surface identity**: for a `C²` curve `γ` lying on `{x | F x = 0}` near `t₀`
with gradient field `gradF` and Hessian operator `H` at `γ t₀`,
`⟪a, gradF (γ t₀)⟫ = -⟪H (γ' t₀), γ' t₀⟫`. -/
theorem inner_accel_grad_eq_neg_hess {F : E → ℝ} {gradF : E → E} {H : E →L[ℝ] E}
    {γ γ' : ℝ → E} {t₀ : ℝ} {a : E}
    (hsurf : ∀ᶠ t in 𝓝 t₀, F (γ t) = 0)
    (hγ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ₂ : HasDerivAt γ' a t₀)
    (hgrad : ∀ᶠ x in 𝓝 (γ t₀), HasGradientAt F (gradF x) x)
    (hH : HasFDerivAt gradF H (γ t₀)) :
    ⟪a, gradF (γ t₀)⟫ = -⟪H (γ' t₀), γ' t₀⟫ := by
  have hγ_t₀ : HasDerivAt γ (γ' t₀) t₀ := hγ₁.self_of_nhds
  have hγ_cont : ContinuousAt γ t₀ := hγ_t₀.continuousAt
  have hgrad_ev : ∀ᶠ t in 𝓝 t₀, HasGradientAt F (gradF (γ t)) (γ t) :=
    hγ_cont.eventually hgrad
  have hsurf_ev : ∀ᶠ t in 𝓝 t₀, ∀ᶠ s in 𝓝 t, F (γ s) = 0 :=
    eventually_eventually_nhds.mpr hsurf
  have horth_ev : ∀ᶠ t in 𝓝 t₀, ⟪gradF (γ t), γ' t⟫ = 0 := by
    filter_upwards [hsurf_ev, hγ₁, hgrad_ev] with t ht_surf ht_γ ht_grad
    exact inner_grad_vel_eq_zero ht_surf ht_γ ht_grad
  have hgrad_comp : HasDerivAt (fun t => gradF (γ t)) (H (γ' t₀)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (f := γ) t₀ hH hγ_t₀
  have hprod : HasDerivAt (fun t => ⟪gradF (γ t), γ' t⟫)
      (⟪gradF (γ t₀), a⟫ + ⟪H (γ' t₀), γ' t₀⟫) t₀ :=
    hgrad_comp.inner ℝ hγ₂
  have hzero : HasDerivAt (fun t => ⟪gradF (γ t), γ' t⟫) 0 t₀ :=
    (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq horth_ev
  have hsum : ⟪gradF (γ t₀), a⟫ + ⟪H (γ' t₀), γ' t₀⟫ = 0 := hprod.unique hzero
  rw [real_inner_comm]
  linarith

/-- **Meusnier's theorem (general regular curve)**:
for any regular `C²` curve `γ` (`γ' t₀ ≠ 0`) on `{x | F x = 0}` with nonvanishing gradient
`gradF (γ t₀) ≠ 0`, unit normal `N = ‖gradF (γ t₀)‖⁻¹ • gradF (γ t₀)`, and unit tangent
`v = ‖γ' t₀‖⁻¹ • γ' t₀`, the normal curvature `(‖γ' t₀‖ ^ 2)⁻¹ * ⟪a, N⟫` depends only on the
surface and unit tangent `v`:
`(‖γ' t₀‖ ^ 2)⁻¹ * ⟪a, N⟫ = -⟪H v, v⟫ / ‖gradF (γ t₀)‖`. -/
theorem meusnier_general {F : E → ℝ} {gradF : E → E} {H : E →L[ℝ] E}
    {γ γ' : ℝ → E} {t₀ : ℝ} {a : E}
    (hsurf : ∀ᶠ t in 𝓝 t₀, F (γ t) = 0)
    (hγ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ₂ : HasDerivAt γ' a t₀)
    (hgrad : ∀ᶠ x in 𝓝 (γ t₀), HasGradientAt F (gradF x) x)
    (hH : HasFDerivAt gradF H (γ t₀))
    (hv_ne : γ' t₀ ≠ 0) (hg_ne : gradF (γ t₀) ≠ 0) :
    let N := ‖gradF (γ t₀)‖⁻¹ • gradF (γ t₀)
    let v := ‖γ' t₀‖⁻¹ • γ' t₀
    (‖γ' t₀‖ ^ 2)⁻¹ * ⟪a, N⟫ = -⟪H v, v⟫ / ‖gradF (γ t₀)‖ := by
  intro N v
  have hcore := inner_accel_grad_eq_neg_hess hsurf hγ₁ hγ₂ hgrad hH
  have hv_norm : ‖γ' t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have hg_norm : ‖gradF (γ t₀)‖ ≠ 0 := norm_ne_zero_iff.mpr hg_ne
  dsimp only [N, v]
  rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right, hcore]
  simp only [conj_trivial]
  field_simp [hv_norm, hg_norm]

/-- **Meusnier's theorem (unit-speed curve)**:
if `‖γ' t₀‖ = 1`, then `⟪a, N⟫ = -⟪H (γ' t₀), γ' t₀⟫ / ‖gradF (γ t₀)‖`. -/
theorem meusnier_unit_speed {F : E → ℝ} {gradF : E → E} {H : E →L[ℝ] E}
    {γ γ' : ℝ → E} {t₀ : ℝ} {a : E}
    (hsurf : ∀ᶠ t in 𝓝 t₀, F (γ t) = 0)
    (hγ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ₂ : HasDerivAt γ' a t₀)
    (hgrad : ∀ᶠ x in 𝓝 (γ t₀), HasGradientAt F (gradF x) x)
    (hH : HasFDerivAt gradF H (γ t₀))
    (hunit : ‖γ' t₀‖ = 1) (hg_ne : gradF (γ t₀) ≠ 0) :
    let N := ‖gradF (γ t₀)‖⁻¹ • gradF (γ t₀)
    ⟪a, N⟫ = -⟪H (γ' t₀), γ' t₀⟫ / ‖gradF (γ t₀)‖ := by
  have hv_ne : γ' t₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hunit; norm_num at hunit
  have h := meusnier_general hsurf hγ₁ hγ₂ hgrad hH hv_ne hg_ne
  simpa [hunit] using h

/-- **Meusnier's theorem (`κ * cos θ = κ_n`)**:
for a unit-speed `C²` curve on `{x | F x = 0}` with curvature `κ = ‖a‖`, unit surface normal
`N = ‖gradF (γ t₀)‖⁻¹ • gradF (γ t₀)`, and angle `θ = InnerProductGeometry.angle a N`,
`‖a‖ * Real.cos (InnerProductGeometry.angle a N) = -⟪H (γ' t₀), γ' t₀⟫ / ‖gradF (γ t₀)‖`. -/
theorem meusnier_angle {F : E → ℝ} {gradF : E → E} {H : E →L[ℝ] E}
    {γ γ' : ℝ → E} {t₀ : ℝ} {a : E}
    (hsurf : ∀ᶠ t in 𝓝 t₀, F (γ t) = 0)
    (hγ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ₂ : HasDerivAt γ' a t₀)
    (hgrad : ∀ᶠ x in 𝓝 (γ t₀), HasGradientAt F (gradF x) x)
    (hH : HasFDerivAt gradF H (γ t₀))
    (hunit : ‖γ' t₀‖ = 1) (hg_ne : gradF (γ t₀) ≠ 0) :
    let N := ‖gradF (γ t₀)‖⁻¹ • gradF (γ t₀)
    ‖a‖ * Real.cos (angle a N) = -⟪H (γ' t₀), γ' t₀⟫ / ‖gradF (γ t₀)‖ := by
  intro N
  have hN_norm : ‖N‖ = 1 := by
    dsimp only [N]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hg_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
  have hcos : ⟪a, N⟫ = ‖a‖ * Real.cos (angle a N) := by
    rw [cos_angle, hN_norm, mul_one]
    by_cases ha : ‖a‖ = 0
    · have ha0 : a = 0 := norm_eq_zero.mp ha
      simp [ha0]
    · field_simp [ha]
  rw [← hcos]
  exact meusnier_unit_speed hsurf hγ₁ hγ₂ hgrad hH hunit hg_ne

/-- **Meusnier's normal-curvature invariance**:
any two regular `C²` curves `γ₁, γ₂` on `{x | F x = 0}` passing through the same point
`p = γ₁ t₁ = γ₂ t₂` with the same unit tangent direction `‖γ₁' t₁‖⁻¹ • γ₁' t₁ = ‖γ₂' t₂‖⁻¹ • γ₂' t₂`
have the exact same normal curvature `(‖γ'‖ ^ 2)⁻¹ * ⟪a, N⟫`. -/
theorem meusnier_invariance {F : E → ℝ} {gradF : E → E} {H : E →L[ℝ] E}
    {γ₁ γ₁' γ₂ γ₂' : ℝ → E} {t₁ t₂ : ℝ} {a₁ a₂ : E}
    (hp : γ₁ t₁ = γ₂ t₂)
    (hsurf₁ : ∀ᶠ t in 𝓝 t₁, F (γ₁ t) = 0)
    (hγ₁ : ∀ᶠ t in 𝓝 t₁, HasDerivAt γ₁ (γ₁' t) t)
    (hγ₁' : HasDerivAt γ₁' a₁ t₁)
    (hsurf₂ : ∀ᶠ t in 𝓝 t₂, F (γ₂ t) = 0)
    (hγ₂ : ∀ᶠ t in 𝓝 t₂, HasDerivAt γ₂ (γ₂' t) t)
    (hγ₂' : HasDerivAt γ₂' a₂ t₂)
    (hgrad : ∀ᶠ x in 𝓝 (γ₁ t₁), HasGradientAt F (gradF x) x)
    (hH : HasFDerivAt gradF H (γ₁ t₁))
    (hv₁ : γ₁' t₁ ≠ 0) (hv₂ : γ₂' t₂ ≠ 0)
    (htan : ‖γ₁' t₁‖⁻¹ • γ₁' t₁ = ‖γ₂' t₂‖⁻¹ • γ₂' t₂)
    (hg_ne : gradF (γ₁ t₁) ≠ 0) :
    let N := ‖gradF (γ₁ t₁)‖⁻¹ • gradF (γ₁ t₁)
    (‖γ₁' t₁‖ ^ 2)⁻¹ * ⟪a₁, N⟫ = (‖γ₂' t₂‖ ^ 2)⁻¹ * ⟪a₂, N⟫ := by
  have h1 := meusnier_general hsurf₁ hγ₁ hγ₁' hgrad hH hv₁ hg_ne
  have h2 := meusnier_general hsurf₂ hγ₂ hγ₂' (hp ▸ hgrad) (hp ▸ hH) hv₂ (hp ▸ hg_ne)
  dsimp only at h1 h2 ⊢
  rw [h1, hp, h2, ← hp, htan]

end GeneralInnerProductSpace

section Euclidean3

/-- **Meusnier's theorem in `ℝ³` (`EuclideanSpace ℝ (Fin 3)`)**:
for any unit-speed `C²` curve `γ` on an implicit surface `{x | F x = 0}` in `ℝ³` with
`gradF (γ t₀) ≠ 0`, `‖a‖ * Real.cos (angle a N) = -⟪H (γ' t₀), γ' t₀⟫ / ‖gradF (γ t₀)‖`. -/
theorem meusnier_euclidean3
    {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} {a : EuclideanSpace ℝ (Fin 3)}
    (hsurf : ∀ᶠ t in 𝓝 t₀, F (γ t) = 0)
    (hγ₁ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (γ' t) t)
    (hγ₂ : HasDerivAt γ' a t₀)
    (hgrad : ∀ᶠ x in 𝓝 (γ t₀), HasGradientAt F (gradF x) x)
    (hH : HasFDerivAt gradF H (γ t₀))
    (hunit : ‖γ' t₀‖ = 1) (hg_ne : gradF (γ t₀) ≠ 0) :
    let N := ‖gradF (γ t₀)‖⁻¹ • gradF (γ t₀)
    ‖a‖ * Real.cos (angle a N) = -⟪H (γ' t₀), γ' t₀⟫ / ‖gradF (γ t₀)‖ :=
  meusnier_angle hsurf hγ₁ hγ₂ hgrad hH hunit hg_ne

end Euclidean3

end Meusnier

end
