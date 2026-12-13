module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wirtinger's Inequality and the Planar Isoperimetric Theorem

This file formalizes Hurwitz's Fourier-analytic proof of **Wirtinger's inequality** and the
**planar isoperimetric theorem** (`Q617417`):

1. **Wirtinger's inequality (`wirtinger_inequality`)**:
   For any `C¹` function `f : ℝ → ℝ` on `[0, 2π]` with `f (2 * π) = f 0`, continuous
   derivative `f'`, and zero mean `∫ t in 0..2*π, f t = 0`,
   ```
   ∫ t in 0..2*π, f t ^ 2 ≤ ∫ t in 0..2*π, f' t ^ 2.
   ```
2. **Energy-area isoperimetric inequality (`isoperimetric_energy`)**:
   For any `C¹` closed curve `(x, y)` on `[0, 2π]` with `x (2 * π) = x 0` and `y (2 * π) = y 0`,
   let `A = (1 / 2) * ∫ t in 0..2*π, (x t * y' t - y t * x' t)` be the signed enclosed area.
   Then `2 * |A| ≤ ∫ t in 0..2*π, (x' t ^ 2 + y' t ^ 2)`.
3. **Isoperimetric inequality (`isoperimetric_inequality`)**:
   For any constant-speed `C¹` closed curve `(x, y)` on `[0, 2π]` of length `L ≥ 0`
   (meaning `∀ t ∈ [0, 2π], x' t ^ 2 + y' t ^ 2 = (L / (2 * π)) ^ 2`),
   `4 * π * |A| ≤ L ^ 2`.
4. **Circle equality (`isoperimetric_circle_eq`)**:
   A circle of radius `R ≥ 0` achieves exact equality `4 * π * |A| = L ^ 2`.
-/

@[expose] public section

namespace Isoperimetric

open MeasureTheory Real

private lemma memLp_two_of_continuousOn {a b : ℝ} (_hab : a ≤ b) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    MemLp g 2 (volume.restrict (Set.Ioc a b)) := by
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hcont_Ioc : ContinuousOn g (Set.Ioc a b) := hg.mono Set.Ioc_subset_Icc_self
  have hae : AEStronglyMeasurable g (volume.restrict (Set.Ioc a b)) :=
    hcont_Ioc.aestronglyMeasurable measurableSet_Ioc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg
  refine MemLp.of_bound hae C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

/-- **Wirtinger's Inequality**:
If `f, f' : ℝ → ℝ` satisfy `HasDerivAt f (f' t) t` on `[0, 2 * π]`, `f' ` is continuous on
`[0, 2 * π]`, `f (2 * π) = f 0`, and `∫ t in (0 : ℝ)..(2 * π), f t = 0`, then
`∫ t in (0 : ℝ)..(2 * π), f t ^ 2 ≤ ∫ t in (0 : ℝ)..(2 * π), f' t ^ 2`. -/
theorem wirtinger_inequality {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), HasDerivAt f (f' t) t)
    (hcont' : ContinuousOn f' (Set.Icc (0 : ℝ) (2 * π)))
    (hper : f (2 * π) = f 0)
    (hmean : (∫ t in (0 : ℝ)..(2 * π), f t) = 0) :
    (∫ t in (0 : ℝ)..(2 * π), f t ^ 2) ≤ ∫ t in (0 : ℝ)..(2 * π), f' t ^ 2 := by
  have hpos : (0 : ℝ) < 2 * π := Real.two_pi_pos
  let fc : ℝ → ℂ := fun t => (f t : ℂ)
  let fc' : ℝ → ℂ := fun t => (f' t : ℂ)
  have hcont_f : ContinuousOn f (Set.Icc 0 (2 * π)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hL2_f : MemLp fc 2 (volume.restrict (Set.Ioc 0 (2 * π))) :=
    memLp_two_of_continuousOn hpos.le (Complex.continuous_ofReal.comp_continuousOn hcont_f)
  have hL2_f' : MemLp fc' 2 (volume.restrict (Set.Ioc 0 (2 * π))) :=
    memLp_two_of_continuousOn hpos.le (Complex.continuous_ofReal.comp_continuousOn hcont')
  have hsum_f := AddCircle.hasSum_sq_fourierCoeffOn hpos hL2_f
  have hsum_f' := AddCircle.hasSum_sq_fourierCoeffOn hpos hL2_f'
  have hc0 : AddCircle.fourierCoeffOn hpos fc 0 = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    have h0 : (fun t : ℝ => AddCircle.fourier (-0 : ℤ) (t : AddCircle (2 * π - 0)) • fc t) = fc := by
      ext t; simp
    rw [h0]
    have hint : (∫ t in (0 : ℝ)..(2 * π), fc t) = ((∫ t in (0 : ℝ)..(2 * π), f t : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [hint, hmean, Complex.ofReal_zero, smul_zero]
  have hterm : ∀ n : ℤ,
      ‖AddCircle.fourierCoeffOn hpos fc n‖ ^ 2 ≤ ‖AddCircle.fourierCoeffOn hpos fc' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn; rw [hc0, norm_zero, sq, zero_mul]; exact sq_nonneg _
    · have hderiv_c : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt fc (fc' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hpos.le] at ht
        exact (hderiv t ht).ofReal_comp
      have hint_c : IntervalIntegrable fc' volume 0 (2 * π) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hpos.le]
        exact Complex.continuous_ofReal.comp_continuousOn hcont'
      have hcoeff := AddCircle.fourierCoeffOn_of_hasDerivAt hpos hn hderiv_c hint_c
      have hper_c : fc (2 * π) - fc 0 = 0 := by
        simp [fc, hper]
      rw [hper_c, mul_zero, zero_sub] at hcoeff
      have hsimp : (1 / (-2 * ↑π * Complex.I * ↑n) *
          (-((↑(2 * π) - ↑(0 : ℝ) : ℂ) * AddCircle.fourierCoeffOn hpos fc' n))) =
          (1 / (Complex.I * ↑n)) * AddCircle.fourierCoeffOn hpos fc' n := by
        have hpi0 : (2 * π : ℂ) ≠ 0 := by
          norm_num [Real.pi_ne_zero]
        have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        field_simp [hpi0, Complex.I_ne_zero, hn0]
        simp
      rw [hcoeff, hsimp, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_intCast]
      have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        exact_mod_cast h1
      have hle : 1 / |(n : ℝ)| * ‖AddCircle.fourierCoeffOn hpos fc' n‖ ≤
          1 * ‖AddCircle.fourierCoeffOn hpos fc' n‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_le_one (by positivity)]
        exact hge1
      rw [one_mul] at hle
      exact pow_le_pow_left₀ (by positivity) hle 2
  have htsum : (∑' n : ℤ, ‖AddCircle.fourierCoeffOn hpos fc n‖ ^ 2) ≤
      ∑' n : ℤ, ‖AddCircle.fourierCoeffOn hpos fc' n‖ ^ 2 :=
    hsum_f.summable.tsum_le_tsum hterm hsum_f'.summable
  rw [hsum_f.tsum_eq, hsum_f'.tsum_eq] at htsum
  have h2pi_pos : (0 : ℝ) < (2 * π - 0)⁻¹ := by
    rw [sub_zero]; positivity
  have hint_le : (∫ t in (0 : ℝ)..(2 * π), ‖fc t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..(2 * π), ‖fc' t‖ ^ 2 := by
    change (2 * π - 0)⁻¹ * (∫ t in (0 : ℝ)..(2 * π), ‖fc t‖ ^ 2) ≤
      (2 * π - 0)⁻¹ * (∫ t in (0 : ℝ)..(2 * π), ‖fc' t‖ ^ 2) at htsum
    exact le_of_mul_le_mul_left htsum h2pi_pos
  simpa only [fc, fc', Complex.norm_real, Real.norm_eq_abs, sq_abs] using hint_le

/-- Signed enclosed area of a closed `C¹` planar curve `(x, y)` on `[0, 2 * π]`:
`A = (1 / 2) * ∫ t in 0..2*π, (x t * y' t - y t * x' t)`. -/
noncomputable def signedArea (x x' y y' : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(2 * π), (x t * y' t - y t * x' t)

/-- **Energy-Area Isoperimetric Inequality**:
For any `C¹` closed curve `(x, y)` on `[0, 2 * π]` (`x (2 * π) = x 0`, `y (2 * π) = y 0`,
continuous derivatives `x', y'`), the signed enclosed area satisfies
`2 * |signedArea x x' y y'| ≤ ∫ t in (0 : ℝ)..(2 * π), (x' t ^ 2 + y' t ^ 2)`. -/
theorem isoperimetric_energy {x x' y y' : ℝ → ℝ}
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), HasDerivAt x (x' t) t)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), HasDerivAt y (y' t) t)
    (hcx' : ContinuousOn x' (Set.Icc (0 : ℝ) (2 * π)))
    (hcy' : ContinuousOn y' (Set.Icc (0 : ℝ) (2 * π)))
    (hpx : x (2 * π) = x 0) (hpy : y (2 * π) = y 0) :
    2 * |signedArea x x' y y'| ≤ ∫ t in (0 : ℝ)..(2 * π), (x' t ^ 2 + y' t ^ 2) := by
  have hpos : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hcx : ContinuousOn x (Set.Icc 0 (2 * π)) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have hcy : ContinuousOn y (Set.Icc 0 (2 * π)) :=
    fun t ht => (hy t ht).continuousAt.continuousWithinAt
  let x0 : ℝ := (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), x t
  let xShift : ℝ → ℝ := fun t => x t - x0
  have hdxShift : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), HasDerivAt xShift (x' t) t := fun t ht =>
    (hx t ht).sub_const x0
  have hpxShift : xShift (2 * π) = xShift 0 := by simp [xShift, hpx]
  have hmean_xShift : (∫ t in (0 : ℝ)..(2 * π), xShift t) = 0 := by
    have hint_x : IntervalIntegrable x volume 0 (2 * π) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hpos.le]; exact hcx
    have hint_c : IntervalIntegrable (fun _ : ℝ => x0) volume 0 (2 * π) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hint_x hint_c, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    have h2pi_ne : (2 * π : ℝ) ≠ 0 := hpos.ne'
    dsimp [x0]
    field_simp [h2pi_ne]
    ring
  have hwirt : (∫ t in (0 : ℝ)..(2 * π), xShift t ^ 2) ≤ ∫ t in (0 : ℝ)..(2 * π), x' t ^ 2 :=
    wirtinger_inequality hdxShift hcx' hpxShift hmean_xShift
  -- Integrability helpers
  have hint_xShift : IntervalIntegrable xShift volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcx.sub continuousOn_const
  have hint_y : IntervalIntegrable y volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcy
  have hint_x' : IntervalIntegrable x' volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcx'
  have hint_y' : IntervalIntegrable y' volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcy'
  have hint_xy' : IntervalIntegrable (fun t => x t * y' t) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcx.mul hcy'
  have hint_yx' : IntervalIntegrable (fun t => y t * x' t) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcy.mul hcx'
  have hint_xShifty' : IntervalIntegrable (fun t => xShift t * y' t) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact (hcx.sub continuousOn_const).mul hcy'
  have hint_yxShift' : IntervalIntegrable (fun t => y t * x' t) volume 0 (2 * π) := hint_yx'
  have hint_xShiftsq : IntervalIntegrable (fun t => xShift t ^ 2) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact (hcx.sub continuousOn_const).pow 2
  have hint_x'sq : IntervalIntegrable (fun t => x' t ^ 2) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcx'.pow 2
  have hint_y'sq : IntervalIntegrable (fun t => y' t ^ 2) volume 0 (2 * π) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hpos.le]; exact hcy'.pow 2
  -- Show signedArea = ∫ xShift * y'
  have hibp : (∫ t in (0 : ℝ)..(2 * π), (xShift t * y' t + y t * x' t)) = 0 := by
    have hderiv_prod : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun s => xShift s * y s) (xShift t * y' t + y t * x' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hpos.le] at ht
      have hp := (hdxShift t ht).mul (hy t ht)
      convert hp using 1
      ring
    have hint_prod : IntervalIntegrable (fun t => xShift t * y' t + y t * x' t) volume 0 (2 * π) :=
      hint_xShifty'.add hint_yxShift'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod hint_prod, hpxShift, hpy, sub_self]
  have hneg_yx' : (∫ t in (0 : ℝ)..(2 * π), y t * x' t) = -∫ t in (0 : ℝ)..(2 * π), xShift t * y' t := by
    rw [intervalIntegral.integral_add hint_xShifty' hint_yxShift'] at hibp
    linarith
  have hy'_int0 : (∫ t in (0 : ℝ)..(2 * π), y' t) = 0 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt y (y' t) t := fun t ht => by
      rw [Set.uIcc_of_le hpos.le] at ht; exact hy t ht
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_y', hpy, sub_self]
  have harea_eq : signedArea x x' y y' = ∫ t in (0 : ℝ)..(2 * π), xShift t * y' t := by
    unfold signedArea
    rw [intervalIntegral.integral_sub hint_xy' hint_yx']
    have hshift : (∫ t in (0 : ℝ)..(2 * π), x t * y' t) =
        ∫ t in (0 : ℝ)..(2 * π), xShift t * y' t := by
      have hdecomp : (fun t => x t * y' t) = fun t => xShift t * y' t + x0 * y' t := by
        ext t; simp [xShift]; ring
      rw [hdecomp, intervalIntegral.integral_add hint_xShifty' (hint_y'.const_mul x0),
        intervalIntegral.integral_const_mul, hy'_int0, mul_zero, add_zero]
    rw [hshift, hneg_yx']
    ring
  -- Bound |2 * ∫ xShift y'| ≤ ∫ xShift^2 + ∫ y'^2
  have hpos_bound : 2 * signedArea x x' y y' ≤ ∫ t in (0 : ℝ)..(2 * π), (x' t ^ 2 + y' t ^ 2) := by
    have hsq : 0 ≤ ∫ t in (0 : ℝ)..(2 * π), (xShift t - y' t) ^ 2 :=
      intervalIntegral.integral_nonneg hpos.le (fun t _ => sq_nonneg _)
    have hexp : (fun t => (xShift t - y' t) ^ 2) = fun t => (xShift t ^ 2 + y' t ^ 2) - 2 * (xShift t * y' t) := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_sub (hint_xShiftsq.add hint_y'sq) (hint_xShifty'.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_xShiftsq hint_y'sq] at hsq
    rw [harea_eq, intervalIntegral.integral_add hint_x'sq hint_y'sq]
    linarith
  have hneg_bound : -(2 * signedArea x x' y y') ≤ ∫ t in (0 : ℝ)..(2 * π), (x' t ^ 2 + y' t ^ 2) := by
    have hsq : 0 ≤ ∫ t in (0 : ℝ)..(2 * π), (xShift t + y' t) ^ 2 :=
      intervalIntegral.integral_nonneg hpos.le (fun t _ => sq_nonneg _)
    have hexp : (fun t => (xShift t + y' t) ^ 2) = fun t => (xShift t ^ 2 + y' t ^ 2) + 2 * (xShift t * y' t) := by
      ext t; ring
    rw [hexp, intervalIntegral.integral_add (hint_xShiftsq.add hint_y'sq) (hint_xShifty'.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_xShiftsq hint_y'sq] at hsq
    rw [harea_eq, intervalIntegral.integral_add hint_x'sq hint_y'sq]
    linarith
  rcases abs_cases (signedArea x x' y y') with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith

/-- **Planar Isoperimetric Inequality**:
For any constant-speed `C¹` closed curve `(x, y)` on `[0, 2 * π]` of length `L`
(i.e. `∀ t ∈ [0, 2 * π], x' t ^ 2 + y' t ^ 2 = (L / (2 * π)) ^ 2`),
```
4 * π * |signedArea x x' y y'| ≤ L ^ 2.
``` -/
theorem isoperimetric_inequality {x x' y y' : ℝ → ℝ} {L : ℝ}
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), HasDerivAt x (x' t) t)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), HasDerivAt y (y' t) t)
    (hcx' : ContinuousOn x' (Set.Icc (0 : ℝ) (2 * π)))
    (hcy' : ContinuousOn y' (Set.Icc (0 : ℝ) (2 * π)))
    (hpx : x (2 * π) = x 0) (hpy : y (2 * π) = y 0)
    (hspeed : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), x' t ^ 2 + y' t ^ 2 = (L / (2 * π)) ^ 2) :
    4 * π * |signedArea x x' y y'| ≤ L ^ 2 := by
  have hpos : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have henergy := isoperimetric_energy hx hy hcx' hcy' hpx hpy
  have hint_const : (∫ t in (0 : ℝ)..(2 * π), (x' t ^ 2 + y' t ^ 2)) =
      (2 * π) * (L / (2 * π)) ^ 2 := by
    have hcongr : ∫ t in (0 : ℝ)..(2 * π), (x' t ^ 2 + y' t ^ 2) =
        ∫ _ in (0 : ℝ)..(2 * π), (L / (2 * π)) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hpos.le] at ht
      exact hspeed t ht
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hint_const] at henergy
  have hmul := mul_le_mul_of_nonneg_left henergy hpos.le
  have h2pi_ne : (2 * π : ℝ) ≠ 0 := hpos.ne'
  calc 4 * π * |signedArea x x' y y'|
      = (2 * π) * (2 * |signedArea x x' y y'|) := by ring
    _ ≤ (2 * π) * ((2 * π) * (L / (2 * π)) ^ 2) := hmul
    _ = L ^ 2 := by field_simp [h2pi_ne]

/-- **Equality for a circle**:
For the circle `x(t) = x₀ + R * cos t`, `y(t) = y₀ + R * sin t` (`R ≥ 0`), the length is
`L = 2 * π * R`, the enclosed area is `π * R ^ 2`, and `4 * π * |A| = L ^ 2`. -/
theorem isoperimetric_circle_eq (x₀ y₀ : ℝ) {R : ℝ} (_hR : 0 ≤ R) :
    let x := fun t : ℝ => x₀ + R * Real.cos t
    let x' := fun t : ℝ => -R * Real.sin t
    let y := fun t : ℝ => y₀ + R * Real.sin t
    let y' := fun t : ℝ => R * Real.cos t
    signedArea x x' y y' = π * R ^ 2 ∧
      4 * π * |signedArea x x' y y'| = (2 * π * R) ^ 2 := by
  intro x x' y y'
  have harea : signedArea x x' y y' = π * R ^ 2 := by
    unfold signedArea
    have hid : (fun t : ℝ => x t * y' t - y t * x' t) =
        fun t : ℝ => R ^ 2 + (x₀ * R * Real.cos t + y₀ * R * Real.sin t) := by
      ext t
      have hsc := Real.sin_sq_add_cos_sq t
      calc (x₀ + R * Real.cos t) * (R * Real.cos t) - (y₀ + R * Real.sin t) * (-R * Real.sin t)
          = R ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + (x₀ * R * Real.cos t + y₀ * R * Real.sin t) := by
            ring
        _ = R ^ 2 + (x₀ * R * Real.cos t + y₀ * R * Real.sin t) := by rw [hsc, mul_one]
    rw [hid, intervalIntegral.integral_add intervalIntegrable_const ?_]
    · simp [integral_cos, integral_sin]
      ring
    · exact ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).intervalIntegrable 0 (2 * π)
  refine ⟨harea, ?_⟩
  rw [harea, abs_of_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg R))]
  ring

end Isoperimetric

end
