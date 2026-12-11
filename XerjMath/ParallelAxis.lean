module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Parallel axis theorem (Huygens–Steiner theorem)

This file proves the **Parallel axis theorem** (also known as the **Huygens–Steiner theorem**,
`Q828284` in the Xerj Math observatory) in any real inner product space `E`, in both discrete
point-mass and continuous measure-theoretic forms:

* `ParallelAxis.point_inertia_discrete`: for a finite mass system with total mass
  `M = ∑ i ∈ s, m i ≠ 0` and center of mass `r_cm = M⁻¹ • ∑ i ∈ s, m i • r i`,
  `∑ i ∈ s, m i * ‖r i - p‖ ^ 2 = (∑ i ∈ s, m i * ‖r i - r_cm‖ ^ 2) + M * ‖r_cm - p‖ ^ 2`.
* `ParallelAxis.parallel_axis_discrete`: for an axis through `p` with direction `u`,
  `∑ i ∈ s, m i * ‖(r i - p) - inner ℝ (r i - p) u • u‖ ^ 2 =`
  `(∑ i ∈ s, m i * ‖(r i - r_cm) - inner ℝ (r i - r_cm) u • u‖ ^ 2) + M * ‖(r_cm - p) - inner ℝ (r_cm - p) u • u‖ ^ 2`.
* `ParallelAxis.point_inertia_integral`: measure-theoretic point-inertia version for any finite
  measure `μ` on `E` with `μ.real Set.univ ≠ 0`, `Integrable id μ`, and
  `Integrable (fun x => ‖x‖ ^ 2) μ`.
* `ParallelAxis.parallel_axis_integral`: measure-theoretic parallel axis theorem for any finite
  measure `μ` on `E`.
-/

open MeasureTheory

namespace ParallelAxis

section Private

private noncomputable def projPerpCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u

private lemma projPerpCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : projPerpCLM u x = x - inner ℝ u x • u := rfl

private lemma projPerpCLM_apply' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x : E) : projPerpCLM u x = x - inner ℝ x u • u := by
  rw [projPerpCLM_apply, real_inner_comm]

private lemma integrable_norm_clm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (L : E →L[ℝ] E) (p : E)
    (hi1 : Integrable (fun x : E => x) μ)
    (hi2 : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    Integrable (fun x : E => ‖L (x - p)‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun x : E => ‖L (x - p)‖ ^ 2) μ := by
    have hsub : AEStronglyMeasurable (fun x : E => x - p) μ :=
      hi1.aestronglyMeasurable.sub aestronglyMeasurable_const
    exact ((L.continuous.comp_aestronglyMeasurable hsub).norm).pow 2
  have hdom : Integrable (fun x : E => (2 * ‖L‖ ^ 2) * ‖x‖ ^ 2 + (2 * ‖L‖ ^ 2 * ‖p‖ ^ 2)) μ :=
    (hi2.const_mul (2 * ‖L‖ ^ 2)).add (integrable_const _)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖L (x - p)‖ ≤ ‖L‖ * ‖x - p‖ := L.le_opNorm (x - p)
  have h2 : ‖x - p‖ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
  have h12 : ‖L (x - p)‖ ≤ ‖L‖ * (‖x‖ + ‖p‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg L))
  have h3 : (‖x‖ + ‖p‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖p‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖p‖)]
  have h4 : ‖L (x - p)‖ ^ 2 ≤ (‖L‖ * (‖x‖ + ‖p‖)) ^ 2 :=
    sq_le_sq' (by nlinarith [norm_nonneg (L (x - p)), norm_nonneg L, norm_nonneg x, norm_nonneg p])
      h12
  have h5 : (‖L‖ * (‖x‖ + ‖p‖)) ^ 2 = ‖L‖ ^ 2 * (‖x‖ + ‖p‖) ^ 2 := by ring
  nlinarith [sq_nonneg ‖L‖]

end Private

public section

/-- **Parallel axis theorem** (discrete point-inertia form): for a finite system of masses `m` at
positions `r` in a real inner product space `E` with total mass `M = ∑ i ∈ s, m i ≠ 0` and center
of mass `r_cm = M⁻¹ • ∑ i ∈ s, m i • r i`, the second moment about any point `p` equals the
second moment about `r_cm` plus `M * ‖r_cm - p‖ ^ 2`. -/
theorem point_inertia_discrete {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (m : ι → ℝ) (r : ι → E) (p : E)
    (hM : ∑ i ∈ s, m i ≠ 0) :
    let M : ℝ := ∑ i ∈ s, m i
    let r_cm : E := M⁻¹ • ∑ i ∈ s, m i • r i
    ∑ i ∈ s, m i * ‖r i - p‖ ^ 2 =
      (∑ i ∈ s, m i * ‖r i - r_cm‖ ^ 2) + M * ‖r_cm - p‖ ^ 2 := by
  intro M r_cm
  have hcm0 : ∑ i ∈ s, m i • (r i - r_cm) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change (∑ i ∈ s, m i • r i) - M • (M⁻¹ • ∑ i ∈ s, m i • r i) = 0
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
  have hcross : ∑ i ∈ s, m i * (2 * inner ℝ (r i - r_cm) (r_cm - p)) = 0 := by
    calc
      ∑ i ∈ s, m i * (2 * inner ℝ (r i - r_cm) (r_cm - p))
        = 2 * ∑ i ∈ s, inner ℝ (m i • (r i - r_cm)) (r_cm - p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
      _ = 2 * inner ℝ (∑ i ∈ s, m i • (r i - r_cm)) (r_cm - p) := by rw [sum_inner]
      _ = 0 := by rw [hcm0, inner_zero_left, mul_zero]
  have hexpand : ∀ i ∈ s,
      m i * ‖r i - p‖ ^ 2 =
        m i * ‖r i - r_cm‖ ^ 2 +
          m i * (2 * inner ℝ (r i - r_cm) (r_cm - p)) +
          m i * ‖r_cm - p‖ ^ 2 := by
    intro i _
    have hsub : r i - p = (r i - r_cm) + (r_cm - p) := by abel
    rw [hsub, norm_add_sq_real]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hcross, add_zero, ← Finset.sum_mul]

/-- **Parallel axis theorem** (Huygens–Steiner theorem, discrete axis form): for a finite system
of masses `m` at positions `r` in a real inner product space `E` with total mass
`M = ∑ i ∈ s, m i ≠ 0` and center of mass `r_cm = M⁻¹ • ∑ i ∈ s, m i • r i`, the moment of
inertia about the axis through `p` with direction `u` (when `‖u‖ = 1`, `‖(x - p) - inner ℝ (x - p) u • u‖`
is the perpendicular distance from `x` to the axis) equals the moment of inertia about the parallel
axis through `r_cm` plus `M` times the squared perpendicular distance between the two axes. -/
theorem parallel_axis_discrete {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (m : ι → ℝ) (r : ι → E) (p u : E)
    (hM : ∑ i ∈ s, m i ≠ 0) :
    let M : ℝ := ∑ i ∈ s, m i
    let r_cm : E := M⁻¹ • ∑ i ∈ s, m i • r i
    ∑ i ∈ s, m i * ‖(r i - p) - inner ℝ (r i - p) u • u‖ ^ 2 =
      (∑ i ∈ s, m i * ‖(r i - r_cm) - inner ℝ (r i - r_cm) u • u‖ ^ 2) +
        M * ‖(r_cm - p) - inner ℝ (r_cm - p) u • u‖ ^ 2 := by
  intro M r_cm
  let L : E →L[ℝ] E := projPerpCLM u
  have hL : ∀ x : E, x - inner ℝ x u • u = L x := fun x => (projPerpCLM_apply' u x).symm
  simp_rw [hL]
  have hcm0 : ∑ i ∈ s, m i • L (r i - r_cm) = 0 := by
    have hsum : ∑ i ∈ s, m i • (r i - r_cm) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      change (∑ i ∈ s, m i • r i) - M • (M⁻¹ • ∑ i ∈ s, m i • r i) = 0
      rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
    calc
      ∑ i ∈ s, m i • L (r i - r_cm) = ∑ i ∈ s, L (m i • (r i - r_cm)) :=
        Finset.sum_congr rfl fun i _ => (map_smul L (m i) (r i - r_cm)).symm
      _ = L (∑ i ∈ s, m i • (r i - r_cm)) := (map_sum L _ _).symm
      _ = 0 := by rw [hsum, map_zero]
  have hcross : ∑ i ∈ s, m i * (2 * inner ℝ (L (r i - r_cm)) (L (r_cm - p))) = 0 := by
    calc
      ∑ i ∈ s, m i * (2 * inner ℝ (L (r i - r_cm)) (L (r_cm - p)))
        = 2 * ∑ i ∈ s, inner ℝ (m i • L (r i - r_cm)) (L (r_cm - p)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
      _ = 2 * inner ℝ (∑ i ∈ s, m i • L (r i - r_cm)) (L (r_cm - p)) := by rw [sum_inner]
      _ = 0 := by rw [hcm0, inner_zero_left, mul_zero]
  have hexpand : ∀ i ∈ s,
      m i * ‖L (r i - p)‖ ^ 2 =
        m i * ‖L (r i - r_cm)‖ ^ 2 +
          m i * (2 * inner ℝ (L (r i - r_cm)) (L (r_cm - p))) +
          m i * ‖L (r_cm - p)‖ ^ 2 := by
    intro i _
    have hsub : L (r i - p) = L (r i - r_cm) + L (r_cm - p) := by
      rw [← map_add, show (r i - r_cm) + (r_cm - p) = r i - p by abel]
    rw [hsub, norm_add_sq_real]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hcross, add_zero, ← Finset.sum_mul]

/-- **Parallel axis theorem** (measure-theoretic point-inertia form): for a finite measure `μ` on
a complete real inner product space `E` with total mass `M = μ.real Set.univ ≠ 0`,
`Integrable id μ`, and `Integrable (fun x => ‖x‖ ^ 2) μ`, letting `r_cm = M⁻¹ • ∫ x, x ∂μ`,
we have `∫ x, ‖x - p‖ ^ 2 ∂μ = (∫ x, ‖x - r_cm‖ ^ 2 ∂μ) + M * ‖r_cm - p‖ ^ 2`. -/
theorem point_inertia_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (p : E)
    (hM : μ.real Set.univ ≠ 0)
    (hi1 : Integrable (fun x : E => x) μ)
    (hi2 : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    let M : ℝ := μ.real Set.univ
    let r_cm : E := M⁻¹ • ∫ x, x ∂μ
    ∫ x, ‖x - p‖ ^ 2 ∂μ = (∫ x, ‖x - r_cm‖ ^ 2 ∂μ) + M * ‖r_cm - p‖ ^ 2 := by
  intro M r_cm
  have hcm0 : ∫ x, (x - r_cm) ∂μ = 0 := by
    rw [integral_sub hi1 (integrable_const r_cm), integral_const]
    change (∫ x, x ∂μ) - M • (M⁻¹ • ∫ x, x ∂μ) = 0
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
  let f : E →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (r_cm - p)
  have hsub_int : Integrable (fun x : E => x - r_cm) μ := hi1.sub (integrable_const r_cm)
  have hf_int : Integrable (fun x : E => f (x - r_cm)) μ := f.integrable_comp hsub_int
  have hfeq : (fun x : E => 2 * inner ℝ (x - r_cm) (r_cm - p)) = fun x => f (x - r_cm) := by
    ext x
    change 2 * inner ℝ (x - r_cm) (r_cm - p) = 2 * inner ℝ (r_cm - p) (x - r_cm)
    rw [real_inner_comm]
  have hcross : ∫ x, 2 * inner ℝ (x - r_cm) (r_cm - p) ∂μ = 0 := by
    rw [hfeq, f.integral_comp_comm hsub_int, hcm0, map_zero]
  have hI1 : Integrable (fun x : E => ‖x - r_cm‖ ^ 2) μ := by
    simpa using integrable_norm_clm_sq (ContinuousLinearMap.id ℝ E) r_cm hi1 hi2
  have hI2 : Integrable (fun x : E => 2 * inner ℝ (x - r_cm) (r_cm - p)) μ := by
    rwa [hfeq]
  have hI12 : Integrable (fun x : E => ‖x - r_cm‖ ^ 2 + 2 * inner ℝ (x - r_cm) (r_cm - p)) μ :=
    hI1.add hI2
  have hexpand : (fun x : E => ‖x - p‖ ^ 2) =
      fun x => (‖x - r_cm‖ ^ 2 + 2 * inner ℝ (x - r_cm) (r_cm - p)) + ‖r_cm - p‖ ^ 2 := by
    ext x
    have hsub : x - p = (x - r_cm) + (r_cm - p) := by abel
    rw [hsub, norm_add_sq_real]
  rw [hexpand, integral_add hI12 (integrable_const _), integral_add hI1 hI2,
    hcross, add_zero, integral_const, smul_eq_mul]

/-- **Parallel axis theorem** (Huygens–Steiner theorem, measure-theoretic axis form): for a finite
measure `μ` on a complete real inner product space `E` with total mass `M = μ.real Set.univ ≠ 0`,
`Integrable id μ`, and `Integrable (fun x => ‖x‖ ^ 2) μ`, letting `r_cm = M⁻¹ • ∫ x, x ∂μ`, for
any point `p` and axis direction `u`,
`∫ x, ‖(x - p) - inner ℝ (x - p) u • u‖ ^ 2 ∂μ =`
`(∫ x, ‖(x - r_cm) - inner ℝ (x - r_cm) u • u‖ ^ 2 ∂μ) + M * ‖(r_cm - p) - inner ℝ (r_cm - p) u • u‖ ^ 2`. -/
theorem parallel_axis_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (p u : E)
    (hM : μ.real Set.univ ≠ 0)
    (hi1 : Integrable (fun x : E => x) μ)
    (hi2 : Integrable (fun x : E => ‖x‖ ^ 2) μ) :
    let M : ℝ := μ.real Set.univ
    let r_cm : E := M⁻¹ • ∫ x, x ∂μ
    ∫ x, ‖(x - p) - inner ℝ (x - p) u • u‖ ^ 2 ∂μ =
      (∫ x, ‖(x - r_cm) - inner ℝ (x - r_cm) u • u‖ ^ 2 ∂μ) +
        M * ‖(r_cm - p) - inner ℝ (r_cm - p) u • u‖ ^ 2 := by
  intro M r_cm
  let L : E →L[ℝ] E := projPerpCLM u
  have hL : ∀ x : E, x - inner ℝ x u • u = L x := fun x => (projPerpCLM_apply' u x).symm
  simp_rw [hL]
  have hcm0 : ∫ x, (x - r_cm) ∂μ = 0 := by
    rw [integral_sub hi1 (integrable_const r_cm), integral_const]
    change (∫ x, x ∂μ) - M • (M⁻¹ • ∫ x, x ∂μ) = 0
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, sub_self]
  let f : E →L[ℝ] ℝ := ((2 : ℝ) • innerSL ℝ (L (r_cm - p))).comp L
  have hsub_int : Integrable (fun x : E => x - r_cm) μ := hi1.sub (integrable_const r_cm)
  have hf_int : Integrable (fun x : E => f (x - r_cm)) μ := f.integrable_comp hsub_int
  have hfeq : (fun x : E => 2 * inner ℝ (L (x - r_cm)) (L (r_cm - p))) =
      fun x => f (x - r_cm) := by
    ext x
    change 2 * inner ℝ (L (x - r_cm)) (L (r_cm - p)) = 2 * inner ℝ (L (r_cm - p)) (L (x - r_cm))
    rw [real_inner_comm]
  have hcross : ∫ x, 2 * inner ℝ (L (x - r_cm)) (L (r_cm - p)) ∂μ = 0 := by
    rw [hfeq, f.integral_comp_comm hsub_int, hcm0, map_zero]
  have hI1 : Integrable (fun x : E => ‖L (x - r_cm)‖ ^ 2) μ :=
    integrable_norm_clm_sq L r_cm hi1 hi2
  have hI2 : Integrable (fun x : E => 2 * inner ℝ (L (x - r_cm)) (L (r_cm - p))) μ := by
    rwa [hfeq]
  have hI12 : Integrable
      (fun x : E => ‖L (x - r_cm)‖ ^ 2 + 2 * inner ℝ (L (x - r_cm)) (L (r_cm - p))) μ :=
    hI1.add hI2
  have hexpand : (fun x : E => ‖L (x - p)‖ ^ 2) =
      fun x => (‖L (x - r_cm)‖ ^ 2 + 2 * inner ℝ (L (x - r_cm)) (L (r_cm - p))) +
        ‖L (r_cm - p)‖ ^ 2 := by
    ext x
    have hsub : L (x - p) = L (x - r_cm) + L (r_cm - p) := by
      rw [← map_add, show (x - r_cm) + (r_cm - p) = x - p by abel]
    rw [hsub, norm_add_sq_real]
  rw [hexpand, integral_add hI12 (integrable_const _), integral_add hI1 hI2,
    hcross, add_zero, integral_const, smul_eq_mul]

end

end ParallelAxis
