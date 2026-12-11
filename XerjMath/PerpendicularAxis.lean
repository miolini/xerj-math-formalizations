module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perpendicular axis theorem

This file proves the perpendicular axis theorem (`Q995926` in the Xerj Math observatory /
Mathlib 1000+ list) in any 3-dimensional real inner product space with an orthonormal basis
`e : OrthonormalBasis (Fin 3) ℝ E` (including `EuclideanSpace ℝ (Fin 3)`):

* `PerpendicularAxis.perpDistSq`: squared perpendicular distance from a point `x` to the axis
  through `p` with direction `u`.
* `PerpendicularAxis.axisInertiaDiscrete` / `PerpendicularAxis.axisInertiaIntegral`: discrete and
  measure-theoretic moments of inertia about an axis `(p, u)`.
* `PerpendicularAxis.perpendicular_axis_discrete_3d`: general 3D identity
  `I(p, e 0) + I(p, e 1) = I(p, e 2) + 2 * ∑ i ∈ s, m i * ⟪r i - p, e 2⟫ ^ 2`.
* `PerpendicularAxis.perpendicular_axis_discrete`: **Perpendicular axis theorem (discrete planar
  lamina)** — if all masses lie in the plane `⟪r i - p, e 2⟫ = 0`, then
  `I(p, e 2) = I(p, e 0) + I(p, e 1)`.
* `PerpendicularAxis.perpendicular_axis_discrete_le` & `perpendicular_axis_discrete_eq_iff`:
  general 3D triangle inequality `I(p, e 2) ≤ I(p, e 0) + I(p, e 1)` for nonnegative masses,
  with equality iff every positive mass lies in the plane `⟪r i - p, e 2⟫ = 0`.
* `PerpendicularAxis.perpendicular_axis_integral_3d`, `perpendicular_axis_integral`,
  `perpendicular_axis_integral_le`, `perpendicular_axis_integral_eq_iff`: the continuous /
  measure-theoretic analogues for any measure `μ` with `Integrable (fun x => ‖x - p‖ ^ 2) μ`.
-/

open MeasureTheory Finset

public section

namespace PerpendicularAxis

/-- Squared perpendicular distance from a point `x : E` to the axis through `p : E` in direction
`u : E`: `‖(x - p) - ⟪x - p, u⟫ • u‖ ^ 2`. -/
noncomputable def perpDistSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p u x : E) : ℝ :=
  ‖(x - p) - inner ℝ (x - p) u • u‖ ^ 2

/-- Discrete moment of inertia of a finite system of point masses `(m i, r i)` about the axis
through `p` in direction `u`. -/
noncomputable def axisInertiaDiscrete {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (m : ι → ℝ) (r : ι → E) (p u : E) : ℝ :=
  ∑ i ∈ s, m i * perpDistSq p u (r i)

/-- Continuous (measure-theoretic) moment of inertia of a mass distribution `μ` about the axis
through `p` in direction `u`. -/
noncomputable def axisInertiaIntegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (p u : E) : ℝ :=
  ∫ x, perpDistSq p u x ∂μ

end PerpendicularAxis

end

namespace PerpendicularAxis

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a unit vector `u` (`‖u‖ = 1`), `perpDistSq p u x = ‖x - p‖ ^ 2 - ⟪x - p, u⟫ ^ 2`. -/
private lemma perpDistSq_eq_sub_sq {p u x : E} (hu : ‖u‖ = 1) :
    perpDistSq p u x = ‖x - p‖ ^ 2 - (inner ℝ (x - p) u) ^ 2 := by
  unfold perpDistSq
  rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right]
  ring

/-- Pointwise 3D Parseval identity for the three axes of an orthonormal basis `e` of `E`:
`perpDistSq p (e 0) x + perpDistSq p (e 1) x = perpDistSq p (e 2) x + 2 * ⟪x - p, e 2⟫ ^ 2`. -/
private lemma perpDistSq_add_eq (e : OrthonormalBasis (Fin 3) ℝ E) (p x : E) :
    perpDistSq p (e 0) x + perpDistSq p (e 1) x =
      perpDistSq p (e 2) x + 2 * (inner ℝ (x - p) (e 2)) ^ 2 := by
  have hnorm_e : ∀ i : Fin 3, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  rw [perpDistSq_eq_sub_sq (hnorm_e 0), perpDistSq_eq_sub_sq (hnorm_e 1),
    perpDistSq_eq_sub_sq (hnorm_e 2)]
  have hparseval : ‖x - p‖ ^ 2 =
      (inner ℝ (x - p) (e 0)) ^ 2 + (inner ℝ (x - p) (e 1)) ^ 2 + (inner ℝ (x - p) (e 2)) ^ 2 := by
    have hp := e.sum_sq_norm_inner_right (x - p)
    rw [Fin.sum_univ_three] at hp
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hp.symm
  linarith

/-- Pointwise trace identity: `∑ i : Fin 3, perpDistSq p (e i) x = 2 * ‖x - p‖ ^ 2`. -/
private lemma perpDistSq_sum_three (e : OrthonormalBasis (Fin 3) ℝ E) (p x : E) :
    perpDistSq p (e 0) x + perpDistSq p (e 1) x + perpDistSq p (e 2) x = 2 * ‖x - p‖ ^ 2 := by
  have hnorm_e : ∀ i : Fin 3, ‖e i‖ = 1 := fun i => e.orthonormal.1 i
  rw [perpDistSq_eq_sub_sq (hnorm_e 0), perpDistSq_eq_sub_sq (hnorm_e 1),
    perpDistSq_eq_sub_sq (hnorm_e 2)]
  have hparseval : ‖x - p‖ ^ 2 =
      (inner ℝ (x - p) (e 0)) ^ 2 + (inner ℝ (x - p) (e 1)) ^ 2 + (inner ℝ (x - p) (e 2)) ^ 2 := by
    have hp := e.sum_sq_norm_inner_right (x - p)
    rw [Fin.sum_univ_three] at hp
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hp.symm
  linarith

private lemma integrable_inner_sq_of_integrable_norm_sq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {p u : E} (hu : ‖u‖ = 1)
    (hint : Integrable (fun x => ‖x - p‖ ^ 2) μ) :
    Integrable (fun x => (inner ℝ (x - p) u) ^ 2) μ := by
  refine hint.mono' ?_ ?_
  · have hcont : Continuous (fun x : E => (inner ℝ (x - p) u) ^ 2) :=
      ((continuous_id.sub continuous_const).inner continuous_const).pow 2
    exact hcont.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := abs_real_inner_le_norm (x - p) u
    rw [hu, mul_one] at hcs
    have hsq : |inner ℝ (x - p) u| ^ 2 ≤ ‖x - p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rwa [sq_abs] at hsq

private lemma integrable_perpDistSq_of_integrable_norm_sq [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {p u : E} (hu : ‖u‖ = 1)
    (hint : Integrable (fun x => ‖x - p‖ ^ 2) μ) :
    Integrable (fun x => perpDistSq p u x) μ := by
  have hrew : (fun x => perpDistSq p u x) = fun x => ‖x - p‖ ^ 2 - (inner ℝ (x - p) u) ^ 2 := by
    ext x; exact perpDistSq_eq_sub_sq hu
  rw [hrew]
  exact hint.sub (integrable_inner_sq_of_integrable_norm_sq hu hint)

end Helpers

end PerpendicularAxis

public section

namespace PerpendicularAxis

/-! ### Discrete forms -/

/-- General 3D discrete identity relating the three principal-axis moments of inertia:
`I(p, e 0) + I(p, e 1) = I(p, e 2) + 2 * ∑ i ∈ s, m i * ⟪r i - p, e 2⟫ ^ 2`. -/
theorem perpendicular_axis_discrete_3d {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (s : Finset ι) (m : ι → ℝ) (r : ι → E) (p : E) :
    axisInertiaDiscrete s m r p (e 0) + axisInertiaDiscrete s m r p (e 1) =
      axisInertiaDiscrete s m r p (e 2) +
        2 * ∑ i ∈ s, m i * (inner ℝ (r i - p) (e 2)) ^ 2 := by
  unfold axisInertiaDiscrete
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := perpDistSq_add_eq e p (r i)
  linarith [congrArg (m i * ·) h]

/-- **Perpendicular axis theorem** (discrete planar lamina): if every point mass lies in the
plane `⟪r i - p, e 2⟫ = 0`, then `I(p, e 2) = I(p, e 0) + I(p, e 1)`. -/
theorem perpendicular_axis_discrete {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (s : Finset ι) (m : ι → ℝ) (r : ι → E) (p : E)
    (hplanar : ∀ i ∈ s, inner ℝ (r i - p) (e 2) = 0) :
    axisInertiaDiscrete s m r p (e 2) =
      axisInertiaDiscrete s m r p (e 0) + axisInertiaDiscrete s m r p (e 1) := by
  have h3d := perpendicular_axis_discrete_3d e s m r p
  have hzero : ∑ i ∈ s, m i * (inner ℝ (r i - p) (e 2)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hplanar i hi, zero_pow (by decide), mul_zero]
  linarith

/-- General 3D triangle inequality for moments of inertia of nonnegative point masses:
`I(p, e 2) ≤ I(p, e 0) + I(p, e 1)`. -/
theorem perpendicular_axis_discrete_le {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (s : Finset ι) (m : ι → ℝ) (r : ι → E) (p : E)
    (hm : ∀ i ∈ s, 0 ≤ m i) :
    axisInertiaDiscrete s m r p (e 2) ≤
      axisInertiaDiscrete s m r p (e 0) + axisInertiaDiscrete s m r p (e 1) := by
  have h3d := perpendicular_axis_discrete_3d e s m r p
  have hnn : 0 ≤ ∑ i ∈ s, m i * (inner ℝ (r i - p) (e 2)) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hm i hi) (sq_nonneg _)
  linarith

/-- Equality characterization in the 3D discrete triangle inequality: for nonnegative masses,
`I(p, e 2) = I(p, e 0) + I(p, e 1)` iff every mass with `m i ≠ 0` lies in the plane
`⟪r i - p, e 2⟫ = 0`. -/
theorem perpendicular_axis_discrete_eq_iff {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (s : Finset ι) (m : ι → ℝ) (r : ι → E) (p : E)
    (hm : ∀ i ∈ s, 0 ≤ m i) :
    axisInertiaDiscrete s m r p (e 2) =
        axisInertiaDiscrete s m r p (e 0) + axisInertiaDiscrete s m r p (e 1) ↔
      ∀ i ∈ s, m i = 0 ∨ inner ℝ (r i - p) (e 2) = 0 := by
  have h3d := perpendicular_axis_discrete_3d e s m r p
  constructor
  · intro heq i hi
    have hsum0 : ∑ j ∈ s, m j * (inner ℝ (r j - p) (e 2)) ^ 2 = 0 := by linarith
    have hterm0 : m i * (inner ℝ (r i - p) (e 2)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
        mul_nonneg (hm j hj) (sq_nonneg _)).mp hsum0 i hi
    rcases mul_eq_zero.mp hterm0 with hm0 | hsq0
    · exact Or.inl hm0
    · exact Or.inr (sq_eq_zero_iff.mp hsq0)
  · intro hall
    have hsum0 : ∑ i ∈ s, m i * (inner ℝ (r i - p) (e 2)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases hall i hi with hm0 | h0
      · rw [hm0, zero_mul]
      · rw [h0, zero_pow (by decide), mul_zero]
    linarith

/-! ### Continuous / measure-theoretic forms -/

/-- General 3D measure-theoretic identity:
`I(p, e 0) + I(p, e 1) = I(p, e 2) + 2 * ∫ x, ⟪x - p, e 2⟫ ^ 2 ∂μ`. -/
theorem perpendicular_axis_integral_3d {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Measure E) (p : E) (hint : Integrable (fun x => ‖x - p‖ ^ 2) μ) :
    axisInertiaIntegral μ p (e 0) + axisInertiaIntegral μ p (e 1) =
      axisInertiaIntegral μ p (e 2) + 2 * ∫ x, (inner ℝ (x - p) (e 2)) ^ 2 ∂μ := by
  unfold axisInertiaIntegral
  have hi0 := integrable_perpDistSq_of_integrable_norm_sq (e.orthonormal.1 0) hint
  have hi1 := integrable_perpDistSq_of_integrable_norm_sq (e.orthonormal.1 1) hint
  have hi2 := integrable_perpDistSq_of_integrable_norm_sq (e.orthonormal.1 2) hint
  have hz2 := integrable_inner_sq_of_integrable_norm_sq (e.orthonormal.1 2) hint
  rw [← integral_add hi0 hi1, ← integral_const_mul, ← integral_add hi2 (hz2.const_mul 2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => perpDistSq_add_eq e p x)

/-- **Perpendicular axis theorem** (continuous / measure-theoretic planar lamina): if `μ` is
supported on the plane `⟪x - p, e 2⟫ = 0` (`μ`-a.e.), then `I(p, e 2) = I(p, e 0) + I(p, e 1)`. -/
theorem perpendicular_axis_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Measure E) (p : E) (hint : Integrable (fun x => ‖x - p‖ ^ 2) μ)
    (hplanar : (fun x => inner ℝ (x - p) (e 2)) =ᵐ[μ] 0) :
    axisInertiaIntegral μ p (e 2) =
      axisInertiaIntegral μ p (e 0) + axisInertiaIntegral μ p (e 1) := by
  have h3d := perpendicular_axis_integral_3d e μ p hint
  have hzero : ∫ x, (inner ℝ (x - p) (e 2)) ^ 2 ∂μ = 0 := by
    have hae : (fun x => (inner ℝ (x - p) (e 2)) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [hplanar] with x hx
      simp [hx]
    rw [integral_congr_ae hae]
    simp
  linarith

/-- General 3D triangle inequality for continuous mass distributions:
`I(p, e 2) ≤ I(p, e 0) + I(p, e 1)`. -/
theorem perpendicular_axis_integral_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Measure E) (p : E) (hint : Integrable (fun x => ‖x - p‖ ^ 2) μ) :
    axisInertiaIntegral μ p (e 2) ≤
      axisInertiaIntegral μ p (e 0) + axisInertiaIntegral μ p (e 1) := by
  have h3d := perpendicular_axis_integral_3d e μ p hint
  have hnn : 0 ≤ ∫ x, (inner ℝ (x - p) (e 2)) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  linarith

/-- Equality characterization in the 3D continuous triangle inequality:
`I(p, e 2) = I(p, e 0) + I(p, e 1)` iff `(fun x => ⟪x - p, e 2⟫) =ᵐ[μ] 0`. -/
theorem perpendicular_axis_integral_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Measure E) (p : E) (hint : Integrable (fun x => ‖x - p‖ ^ 2) μ) :
    axisInertiaIntegral μ p (e 2) =
        axisInertiaIntegral μ p (e 0) + axisInertiaIntegral μ p (e 1) ↔
      (fun x => inner ℝ (x - p) (e 2)) =ᵐ[μ] 0 := by
  have h3d := perpendicular_axis_integral_3d e μ p hint
  have hz2 := integrable_inner_sq_of_integrable_norm_sq (e.orthonormal.1 2) hint
  constructor
  · intro heq
    have hint0 : ∫ x, (inner ℝ (x - p) (e 2)) ^ 2 ∂μ = 0 := by linarith
    have hae0 : (fun x => (inner ℝ (x - p) (e 2)) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
        hz2).mp hint0
    filter_upwards [hae0] with x hx
    exact sq_eq_zero_iff.mp hx
  · exact perpendicular_axis_integral e μ p hint

/-- 3D trace identity (continuous form):
`I(p, e 0) + I(p, e 1) + I(p, e 2) = 2 * ∫ x, ‖x - p‖ ^ 2 ∂μ`. -/
theorem trace_inertia_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : OrthonormalBasis (Fin 3) ℝ E)
    (μ : Measure E) (p : E) (hint : Integrable (fun x => ‖x - p‖ ^ 2) μ) :
    axisInertiaIntegral μ p (e 0) + axisInertiaIntegral μ p (e 1) +
        axisInertiaIntegral μ p (e 2) =
      2 * ∫ x, ‖x - p‖ ^ 2 ∂μ := by
  unfold axisInertiaIntegral
  have hi0 := integrable_perpDistSq_of_integrable_norm_sq (e.orthonormal.1 0) hint
  have hi1 := integrable_perpDistSq_of_integrable_norm_sq (e.orthonormal.1 1) hint
  have hi2 := integrable_perpDistSq_of_integrable_norm_sq (e.orthonormal.1 2) hint
  have hi01 : Integrable (fun x => perpDistSq p (e 0) x + perpDistSq p (e 1) x) μ := hi0.add hi1
  rw [← integral_add hi0 hi1, ← integral_add hi01 hi2, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => perpDistSq_sum_three e p x)

end PerpendicularAxis

end
