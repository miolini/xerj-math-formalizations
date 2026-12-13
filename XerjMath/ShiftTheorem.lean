/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Ring

/-!
# Shift Theorems (Fourier and Laplace Transforms)

This file formalizes the four classical shift theorems (Q7496252) for the Fourier
and Laplace transforms on `ℝ`.

## Main Results

* `ShiftTheorem.fourier_time_shift`:
  `∫ t : ℝ, f (t - a) * exp (-2 * π * I * ξ * t) = exp (-2 * π * I * a * ξ) * ∫ t : ℝ, f t * exp (-2 * π * I * ξ * t)`.
* `ShiftTheorem.fourier_frequency_shift`:
  `∫ t : ℝ, (exp (2 * π * I * b * t) * f t) * exp (-2 * π * I * ξ * t) = ∫ t : ℝ, f t * exp (-2 * π * I * (ξ - b) * t)`.
* `ShiftTheorem.laplace_time_shift`: for `a ≥ 0`,
  `∫ t in Ioi 0, (if a ≤ t then f (t - a) else 0) * exp (-s * t) = exp (-a * s) * ∫ t in Ioi 0, f t * exp (-s * t)`.
* `ShiftTheorem.laplace_frequency_shift`:
  `∫ t in Ioi 0, (exp (b * t) * f t) * exp (-s * t) = ∫ t in Ioi 0, f t * exp (-(s - b) * t)`.
-/

public section

namespace ShiftTheorem

open MeasureTheory Complex

/-- **Fourier Time-Shift Theorem** (Q7496252):
`∫ t : ℝ, f (t - a) * exp (-2 * π * I * ξ * t) = exp (-2 * π * I * a * ξ) * ∫ t : ℝ, f t * exp (-2 * π * I * ξ * t)`. -/
public theorem fourier_time_shift (f : ℝ → ℂ) (a ξ : ℝ) :
    (∫ t : ℝ, f (t - a) * Complex.exp (-2 * Real.pi * Complex.I * ξ * t)) =
      Complex.exp (-2 * Real.pi * Complex.I * a * ξ) *
        (∫ t : ℝ, f t * Complex.exp (-2 * Real.pi * Complex.I * ξ * t)) := by
  let g : ℝ → ℂ := fun t => f t * Complex.exp (-2 * Real.pi * Complex.I * ξ * (t + a))
  have hg_sub : (fun t : ℝ => g (t - a)) =
      (fun t : ℝ => f (t - a) * Complex.exp (-2 * Real.pi * Complex.I * ξ * t)) := by
    ext t
    simp only [g]
    congr 3
    push_cast
    ring
  have hg_mul : g = fun t : ℝ =>
      Complex.exp (-2 * Real.pi * Complex.I * a * ξ) *
        (f t * Complex.exp (-2 * Real.pi * Complex.I * ξ * t)) := by
    ext t
    simp only [g]
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * ξ * (t + a)) =
        Complex.exp (-2 * Real.pi * Complex.I * a * ξ) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * t) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have htrans : (∫ t : ℝ, g (t - a)) = ∫ t : ℝ, g t :=
    (measurePreserving_sub_right volume a).integral_comp
      (MeasurableEquiv.subRight a).measurableEmbedding g
  rw [← hg_sub, htrans, hg_mul, integral_const_mul]

/-- **Fourier Frequency-Shift Theorem** (Q7496252):
`∫ t : ℝ, (exp (2 * π * I * b * t) * f t) * exp (-2 * π * I * ξ * t) = ∫ t : ℝ, f t * exp (-2 * π * I * (ξ - b) * t)`. -/
public theorem fourier_frequency_shift (f : ℝ → ℂ) (b ξ : ℝ) :
    (∫ t : ℝ, (Complex.exp (2 * Real.pi * Complex.I * b * t) * f t) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * t)) =
      (∫ t : ℝ, f t * Complex.exp (-2 * Real.pi * Complex.I * (ξ - b) * t)) := by
  congr 1
  ext t
  have hexp : Complex.exp (2 * Real.pi * Complex.I * b * t) *
      Complex.exp (-2 * Real.pi * Complex.I * ξ * t) =
      Complex.exp (-2 * Real.pi * Complex.I * (ξ - b) * t) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [mul_assoc, mul_comm (f t), ← mul_assoc, mul_comm (f t), hexp]

/-- **Laplace Time-Shift (Heaviside Delay) Theorem** (Q7496252): for `a ≥ 0`,
`∫ t in Ioi 0, (if a ≤ t then f (t - a) else 0) * exp (-s * t) = exp (-a * s) * ∫ t in Ioi 0, f t * exp (-s * t)`. -/
public theorem laplace_time_shift (f : ℝ → ℂ) {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    (∫ t in Set.Ioi (0 : ℝ),
        (if a ≤ t then f (t - a) else 0) * Complex.exp (-s * t)) =
      Complex.exp (-a * s) *
        (∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t)) := by
  let h : ℝ → ℂ := fun t => f (t - a) * Complex.exp (-s * t)
  have h_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (if a ≤ t then f (t - a) else 0) * Complex.exp (-s * t) =
        Set.indicator (Set.Ioi a) h t := by
    have hne : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ a :=
      ae_iff.mpr (by simp)
    filter_upwards [hne] with t ht
    by_cases hle : a ≤ t
    · have hgt : a < t := lt_of_le_of_ne hle ht.symm
      simp [hle, Set.indicator_of_mem (Set.mem_Ioi.mpr hgt), h]
    · simp [hle, Set.indicator_of_notMem (show t ∉ Set.Ioi a from fun hmem => hle (le_of_lt hmem))]
  rw [integral_congr_ae h_ae]
  rw [setIntegral_indicator (measurableSet_Ioi)]
  rw [Set.Ioi_inter_Ioi, max_eq_right ha]
  rw [← integral_indicator measurableSet_Ioi]
  let g : ℝ → ℂ := fun t => Set.indicator (Set.Ioi a) h t
  have htrans : (∫ t : ℝ, g (t + a)) = ∫ t : ℝ, g t :=
    (measurePreserving_add_right volume a).integral_comp
      (MeasurableEquiv.addRight a).measurableEmbedding g
  rw [← htrans]
  have hg_shift : (fun t : ℝ => g (t + a)) =
      Set.indicator (Set.Ioi (0 : ℝ))
        (fun t : ℝ => Complex.exp (-a * s) * (f t * Complex.exp (-s * t))) := by
    ext t
    simp only [g, Set.indicator, Set.mem_Ioi]
    by_cases ht : 0 < t
    · have hta : a < t + a := lt_add_of_pos_left a ht
      simp only [hta, ht, ↓reduceIte, h, add_sub_cancel_right]
      have hexp : Complex.exp (-s * ↑(t + a)) =
          Complex.exp (-a * s) * Complex.exp (-s * t) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    · have hta : ¬ a < t + a := fun h => ht (by linarith)
      simp [hta, ht]
  rw [hg_shift, integral_indicator measurableSet_Ioi, integral_const_mul]

/-- **Laplace Frequency-Shift Theorem** (Q7496252):
`∫ t in Ioi 0, (exp (b * t) * f t) * exp (-s * t) = ∫ t in Ioi 0, f t * exp (-(s - b) * t)`. -/
public theorem laplace_frequency_shift (f : ℝ → ℂ) (b s : ℂ) :
    (∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp (b * t) * f t) * Complex.exp (-s * t)) =
      (∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-(s - b) * t)) := by
  congr 1
  ext t
  have hexp : Complex.exp (b * t) * Complex.exp (-s * t) =
      Complex.exp (-(s - b) * t) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [mul_assoc, mul_comm (f t), ← mul_assoc, mul_comm (f t), hexp]

end ShiftTheorem
